using Test
using CQL

@testset "Review fixes: delta migration and query adjunction" begin

    # Fixture: schemas S and T related by a renaming mapping, instance on T
    env = cql"""
    typeside Ty = literal {
        types Str
        constants v1 v2 w1 : Str
    }

    schema S = literal : Ty {
        entities A B
        foreign_keys g : A -> B
        attributes
            aa : A -> Str
            ba : B -> Str
    }

    schema T = literal : Ty {
        entities E F
        foreign_keys f : E -> F
        attributes
            ea : E -> Str
            fa : F -> Str
    }

    mapping M = literal : S -> T {
        entity A -> E
            foreign_keys g -> f
            attributes aa -> ea
        entity B -> F
            attributes ba -> fa
    }

    instance J = literal : T {
        generators
            e1 e2 : E
            f1 : F
        equations
            f(e1) = f1
            f(e2) = f1
            ea(e1) = v1
            ea(e2) = v2
            fa(f1) = w1
    }

    instance I = literal : T {
        generators
            i1 : E
            if1 : F
        equations
            f(i1) = if1
            ea(i1) = v2
            fa(if1) = w1
    }

    transform h = literal : I -> J {
        generators
            i1 -> e2
            if1 -> f1
    }
    """

    m = env.M
    j = env.J
    opts = default_options()

    delta = CQL.eval_delta_instance(m, j, opts)

    @testset "delta repr_x agrees with presentation (fix 2)" begin
        @test length(carrier(delta.algebra, :A)) == 2
        @test length(carrier(delta.algebra, :B)) == 1
        for (en, xs) in delta.algebra.en
            for x in xs
                r = repr_x(delta.algebra, x)
                @test r isa CQLGen
                @test haskey(delta.pres.gens, r.gen)
                @test delta.pres.gens[r.gen] == en
            end
        end
        # gen interpretation and repr_x are mutually inverse
        for (g, elem) in delta.algebra.gen
            @test repr_x(delta.algebra, elem) == CQLGen(g)
        end
    end

    @testset "delta does not alias source algebra (fix 5)" begin
        @test delta.algebra.ty !== j.algebra.ty
        for (ty, ys) in delta.algebra.ty
            @test ys !== get(j.algebra.ty, ty, nothing)
        end
        @test delta.algebra.repr_y !== j.algebra.repr_y
        @test delta.algebra.teqs !== j.algebra.teqs
    end

    @testset "delta decision procedure (fix 1)" begin
        a_gens = sort([g for (g, en) in delta.pres.gens if en == :A])
        b_gens = [g for (g, en) in delta.pres.gens if en == :B]
        @test length(a_gens) == 2
        @test length(b_gens) == 1
        b = b_gens[1]
        # FK facts hold
        for a in a_gens
            @test delta.dp(Equation(CQLFk(:g, CQLGen(a)), CQLGen(b)))
        end
        # Distinct elements are not equal
        @test !delta.dp(Equation(CQLGen(a_gens[1]), CQLGen(a_gens[2])))
        # Type-side: each attribute equals its algebra value
        for a in a_gens
            val = eval_att(delta.algebra, :aa, delta.algebra.gen[a])
            @test delta.dp(Equation(CQLAtt(:aa, CQLGen(a)), val))
        end
        # Distinct attribute values are not equal
        @test !delta.dp(Equation(CQLAtt(:aa, CQLGen(a_gens[1])),
                                 CQLAtt(:aa, CQLGen(a_gens[2]))))
    end

    @testset "delta presentation keeps attributes; sigma round-trip (fix 3)" begin
        att_eqs = [eq for eq in delta.pres.eqs if eq.lhs isa CQLAtt]
        @test length(att_eqs) == 3  # aa for two A elements, ba for one B element

        sigma_delta = CQL.eval_sigma_instance(m, delta, opts)
        @test length(carrier(sigma_delta.algebra, :E)) == 2
        @test length(carrier(sigma_delta.algebra, :F)) == 1

        e_vals = Set([eval_att(sigma_delta.algebra, :ea, x)
                      for x in carrier(sigma_delta.algebra, :E)])
        @test CQLSym(:v1, CQLTerm[]) in e_vals
        @test CQLSym(:v2, CQLTerm[]) in e_vals
        f_vals = [eval_att(sigma_delta.algebra, :fa, x)
                  for x in carrier(sigma_delta.algebra, :F)]
        @test f_vals == [CQLSym(:w1, CQLTerm[])]
    end

    @testset "delta on a transform follows h (fix 4)" begin
        h = env.h
        dtr = CQL.eval_delta_transform(m, h, opts)

        # The single A generator of delta(I) must map to the delta(J)
        # generator for (A, h(i1)) = (A, e2), not to a same-named generator.
        gA = only([g for (g, en) in dtr.src.pres.gens if en == :A])
        imgA = dtr.gens[gA]
        @test imgA isa CQLGen
        @test dtr.dst.algebra.gen[imgA.gen] == (:A, CQL.eval_gen(j.algebra, :e2))

        gB = only([g for (g, en) in dtr.src.pres.gens if en == :B])
        imgB = dtr.gens[gB]
        @test imgB isa CQLGen
        @test dtr.dst.algebra.gen[imgB.gen] == (:B, CQL.eval_gen(j.algebra, :f1))
    end

    # Fixture for unit_query / counit_query: 2-row instance whose rows are
    # distinguished by an attribute, so a "first tuple wins" bug is caught.
    env2 = cql"""
    typeside Ty = literal {
        types Str
        constants p q : Str
    }

    schema R = literal : Ty {
        entities E
        attributes ea : E -> Str
    }

    query Q = identity R

    instance J2 = literal : R {
        generators
            a b : E
        equations
            ea(a) = p
            ea(b) = q
    }

    transform u = unit_query Q J2
    transform c = counit_query Q J2
    """

    @testset "unit_query matches each row to its own tuple (fix 6)" begin
        u = env2.u
        @test Set(keys(u.gens)) == Set([:a, :b])
        img_a = u.gens[:a]
        img_b = u.gens[:b]
        @test img_a isa CQLGen
        @test img_b isa CQLGen
        @test img_a != img_b
        @test haskey(u.dst.pres.gens, img_a.gen)
        @test haskey(u.dst.pres.gens, img_b.gen)
        # Attributes are preserved along the unit
        for g in (:a, :b)
            val_src = eval_att(u.src.algebra, :ea, CQL.eval_gen(u.src.algebra, g))
            img = u.gens[g]
            val_dst = eval_att(u.dst.algebra, :ea, CQL.eval_gen(u.dst.algebra, img.gen))
            @test val_src == val_dst
        end
    end

    @testset "counit_query maps tuples back to matching J elements (fix 7)" begin
        c = env2.c
        e_gens = [g for (g, en) in c.src.pres.gens if en == :E]
        @test length(e_gens) == 2
        images = Set{CQLTerm}()
        for g in e_gens
            img = c.gens[g]
            @test img isa CQLGen
            push!(images, img)
            # Attribute of the source tuple equals attribute of the J element
            val_src = eval_att(c.src.algebra, :ea, CQL.eval_gen(c.src.algebra, g))
            val_dst = eval_att(c.dst.algebra, :ea, CQL.eval_gen(c.dst.algebra, img.gen))
            @test val_src == val_dst
        end
        @test length(images) == 2
    end

    # Fixture for rext: entity block with TWO from-variables of the same
    # entity, whose attributes must not be collapsed onto one variable.
    env3 = cql"""
    typeside Ty = literal {
        types Str
        constants s1 s2 : Str
    }

    schema A2 = literal : Ty {
        entities X
        attributes xa : X -> Str
    }

    schema C2 = literal : Ty {
        entities P
        attributes
            pa1 : P -> Str
            pa2 : P -> Str
    }

    query Q2 = literal : A2 -> C2 {
        entity P -> {
            from x : X y : X
            attributes
                pa1 -> xa(x)
                pa2 -> xa(y)
        }
    }

    query RQ = rext (identity A2) Q2
    """

    @testset "rext keeps same-entity variables distinct (fix 8)" begin
        rq = env3.RQ
        @test haskey(rq.atts, :pa1)
        @test haskey(rq.atts, :pa2)
        # The two attributes must reference different from-variables
        @test rq.atts[:pa1] != rq.atts[:pa2]

        # The where-clause links each rext variable to the frozen variable it
        # came from via the frozen instance's labelled null ("x.xa" / "y.xa").
        # pa1 was xa(x) and pa2 was xa(y), so the rext attribute terms must
        # reference exactly the variables linked to x and y respectively.
        (ctx, wheres) = rq.ens[:P]
        @test length(ctx) == 2
        var_for = Dict{String, Symbol}()
        for eq in wheres
            (att_side, sk_side) = eq.lhs isa CQLSk ? (eq.rhs, eq.lhs) : (eq.lhs, eq.rhs)
            if att_side isa CQLAtt && att_side.arg isa CQLVar && sk_side isa CQLSk
                if startswith(string(sk_side.sk), "x.")
                    var_for["x"] = att_side.arg.name
                elseif startswith(string(sk_side.sk), "y.")
                    var_for["y"] = att_side.arg.name
                end
            end
        end
        @test haskey(var_for, "x")
        @test haskey(var_for, "y")
        @test var_for["x"] != var_for["y"]
        @test rq.atts[:pa1] == CQLAtt(:xa, CQLVar(var_for["x"]))
        @test rq.atts[:pa2] == CQLAtt(:xa, CQLVar(var_for["y"]))
    end

    @testset "sigma threads require_consistency through initial_instance" begin
        inconsistent = """
        typeside Ty = literal {
            types Str
            constants Alice Bob : Str
        }
        schema S = literal : Ty {
            entities E
            attributes name : E -> Str
        }
        instance I = literal : S {
            generators e1 e2 : E
            equations
                name(e1) = Alice
                name(e2) = Bob
                e1 = e2
            options
                require_consistency = false
        }
        """

        env4 = CQL.run_program(inconsistent)
        ident = CQL.identity_mapping(env4.S)

        relaxed = default_options()
        relaxed.bool_ops[CQL.REQUIRE_CONSISTENCY] = false
        sigma_relaxed = CQL.eval_sigma_instance(ident, env4.I, relaxed)
        @test length(carrier(sigma_relaxed.algebra, :E)) == 1

        @test_throws CQLException CQL.eval_sigma_instance(ident, env4.I, default_options())
    end
end
