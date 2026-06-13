using Test
using CQL

@testset "Review fixes: query layer" begin

    @testset "Query results checked against target schema equations" begin
        violating = """
        typeside Ty = literal {
            types
                string
        }

        schema Src = literal : Ty {
            entities
                A
            foreign_keys
                h : A -> A
        }

        schema Tgt = literal : Ty {
            entities
                E
            foreign_keys
                f : E -> E
            path_equations
                f.f = f
        }

        instance I = literal : Src {
            generators
                a1 a2 a3 : A
            equations
                h(a1) = a2
                h(a2) = a3
                h(a3) = a3
        }

        query Q = literal : Src -> Tgt {
            entity E -> {
                from
                    a : A
                foreign_keys
                    f -> { a -> h(a) }
            }
        }

        instance J = eval Q I
        """
        # f(q1) = q2 but f(f(q1)) = q3, so the result violates f.f = f
        @test_throws CQLException run_program(violating)

        satisfying = """
        typeside Ty = literal {
            types
                string
        }

        schema Src = literal : Ty {
            entities
                A
            foreign_keys
                h : A -> A
        }

        schema Tgt = literal : Ty {
            entities
                E
            foreign_keys
                f : E -> E
            path_equations
                f.f = f
        }

        instance I = literal : Src {
            generators
                a1 a2 a3 : A
            equations
                h(a1) = a2
                h(a2) = a2
                h(a3) = a3
        }

        query Q = literal : Src -> Tgt {
            entity E -> {
                from
                    a : A
                foreign_keys
                    f -> { a -> h(a) }
            }
        }

        instance J = eval Q I
        """
        env = run_program(satisfying)
        @test length(carrier(env.J.algebra, :E)) == 3

        # The escape hatch must skip validation
        unsafe = """
        options
            dont_validate_unsafe = true
        """ * violating
        env2 = run_program(unsafe)
        @test length(carrier(env2.J.algebra, :E)) == 3
    end

    @testset "Sub-query attribute without aggregate is rejected at parse time" begin
        header = """
        typeside Ty = literal {
            types
                string
            constants
                foo : string
        }

        schema S = literal : Ty {
            entities
                A
            attributes
                x : A -> string
        }
        """

        no_agg = header * """
        query Q = literal : S -> S {
            entity A -> {
                from a : A
                attributes
                    x -> from b : A where b = a return b.x
            }
        }
        """
        @test_throws CQLException CQL.parse_program(no_agg)
        err = try
            CQL.parse_program(no_agg)
            nothing
        catch e
            e
        end
        @test err isa CQLException
        @test contains(err.msg, "aggregate")

        agg_no_lambda = header * """
        query Q = literal : S -> S {
            entity A -> {
                from a : A
                attributes
                    x -> from b : A return b.x aggregate foo
            }
        }
        """
        @test_throws CQLException CQL.parse_program(agg_no_lambda)
        err2 = try
            CQL.parse_program(agg_no_lambda)
            nothing
        catch e
            e
        end
        @test err2 isa CQLException
        @test contains(err2.msg, "lambda")
    end

    @testset "attributes * wildcard" begin
        src = """
        typeside Ty = literal {
            types
                string
            constants
                foo bar : string
        }

        schema Src = literal : Ty {
            entities
                A
            attributes
                x : A -> string
                y : A -> string
        }

        schema Tgt = literal : Ty {
            entities
                B
            attributes
                x : B -> string
                y : B -> string
        }

        instance I = literal : Src {
            generators
                a1 : A
            equations
                x(a1) = foo
                y(a1) = bar
        }

        query Q = literal : Src -> Tgt {
            entity B -> {
                from a : A
                attributes *
                    y -> a.x
            }
        }

        instance J = eval Q I
        """
        env = run_program(src)
        alg = env.J.algebra
        rows = Base.collect(carrier(alg, :B))
        @test length(rows) == 1
        b = rows[1]
        # '*' supplies x -> a.x; the explicit mapping y -> a.x is not overridden
        @test eval_att(alg, :x, b) == CQL.CQLSym(:foo, CQL.CQLTerm[])
        @test eval_att(alg, :y, b) == CQL.CQLSym(:foo, CQL.CQLTerm[])

        # Flat simple queries cannot expand '*' (auto-generated target schema)
        star_simple = """
        typeside Ty = literal {
            types
                string
        }

        schema Src = literal : Ty {
            entities
                A
            attributes
                x : A -> string
        }

        query Q = simple : Src {
            from a : A
            attributes *
        }
        """
        @test_throws CQLException CQL.parse_program(star_simple)
    end

    @testset "distinct merges observationally-equal rows" begin
        src = """
        typeside Ty = literal {
            types
                string
            constants
                u w p q : string
        }

        schema S = literal : Ty {
            entities
                A B
            foreign_keys
                f : A -> B
            attributes
                nm : A -> string
                t : B -> string
        }

        instance I = literal : S {
            generators
                a1 a2 a3 : A
                b1 b2 b3 : B
            equations
                t(b1) = u
                t(b2) = u
                t(b3) = w
                nm(a1) = p
                nm(a2) = p
                nm(a3) = q
                f(a1) = b1
                f(a2) = b2
                f(a3) = b3
        }

        instance D = distinct I
        """
        env = run_program(src)

        # Before distinct: all rows present
        @test length(carrier(env.I.algebra, :A)) == 3
        @test length(carrier(env.I.algebra, :B)) == 3

        # After distinct: b1 = b2 (equal atts), then a1 = a2 (equal atts and
        # FK images merged); a3/b3 stay distinct
        alg = env.D.algebra
        @test length(carrier(alg, :B)) == 2
        @test length(carrier(alg, :A)) == 2

        att_vals_A = Set(eval_att(alg, :nm, x) for x in carrier(alg, :A))
        @test att_vals_A == Set([CQL.CQLSym(:p, CQL.CQLTerm[]), CQL.CQLSym(:q, CQL.CQLTerm[])])
        att_vals_B = Set(eval_att(alg, :t, x) for x in carrier(alg, :B))
        @test att_vals_B == Set([CQL.CQLSym(:u, CQL.CQLTerm[]), CQL.CQLSym(:w, CQL.CQLTerm[])])

        # distinct on an already-distinct instance is a no-op
        src_noop = src * "\ninstance D2 = distinct D\n"
        env2 = run_program(src_noop)
        @test length(carrier(env2.D2.algebra, :A)) == 2
        @test length(carrier(env2.D2.algebra, :B)) == 2
    end

    @testset "eval of a query on a transform" begin
        src = """
        typeside Ty = literal {
            types
                string
            constants
                p q : string
        }

        schema S = literal : Ty {
            entities
                A
            attributes
                nm : A -> string
        }

        instance I = literal : S {
            generators
                a1 : A
            equations
                nm(a1) = p
        }

        instance J = literal : S {
            generators
                b1 b2 : A
            equations
                nm(b1) = p
                nm(b2) = q
        }

        transform h = literal : I -> J {
            generators
                a1 -> b1
        }

        query Q = literal : S -> S {
            entity A -> {
                from a : A
                attributes
                    nm -> a.nm
            }
        }

        transform h2 = eval Q h
        """
        env = run_program(src)
        h2 = env.h2
        @test length(carrier(h2.src.algebra, :A)) == 1
        @test length(carrier(h2.dst.algebra, :A)) == 2
        # The single source row (image of a1) maps to the row whose nm is p
        src_gen = first(keys(h2.src.pres.gens))
        img = h2.gens[src_gen]
        @test img isa CQL.CQLGen
        img_elem = CQL.eval_gen(h2.dst.algebra, img.gen)
        @test eval_att(h2.dst.algebra, :nm, img_elem) == CQL.CQLSym(:p, CQL.CQLTerm[])
    end

    @testset "Aggregation zero is grounded with the outer assignment" begin
        # The zero term references the outer variable; the entity Other has an
        # empty carrier so the aggregation returns the (grounded) zero.
        src = """
        typeside Ty = literal {
            types
                string
            constants
                p q : string
        }

        schema S = literal : Ty {
            entities
                A Other
            attributes
                nm : A -> string
        }

        instance I = literal : S {
            generators
                a1 a2 : A
            equations
                nm(a1) = p
                nm(a2) = q
        }

        query Q = literal : S -> S {
            entity A -> {
                from a : A
                attributes
                    nm -> from o : Other return a.nm aggregate a.nm lambda u v. u
            }
            entity Other -> {
                from o : Other
            }
        }

        instance J = eval Q I
        """
        env = run_program(src)
        alg = env.J.algebra
        vals = Set(eval_att(alg, :nm, x) for x in carrier(alg, :A))
        # Before the fix the ungrounded zero a.nm leaked the outer variable;
        # now each row's aggregation zero is that row's own nm value
        @test vals == Set([CQL.CQLSym(:p, CQL.CQLTerm[]), CQL.CQLSym(:q, CQL.CQLTerm[])])
    end
end
