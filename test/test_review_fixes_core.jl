using Test
using CQL

# Regression tests for core-semantics fixes:
# - require_consistency: conflicting constant data errors instead of merging
# - saturated-instance dp consults the instance's own facts
# - include transforms reject non-subset sources
# - coequalize validates its parallel pair

@testset "Core review fixes" begin

@testset "require_consistency rejects conflicting constants" begin
    bad = """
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
    }
    """
    @test_throws CQLException run_program(bad)

    # The explicit escape hatch still allows the merge
    allowed = """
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
    env = run_program(allowed)
    @test length(carrier(env.I.algebra, :E)) == 1

    # Consistent data is unaffected
    good = """
    typeside Ty = literal {
        types Str
        constants Alice : Str
    }
    schema S = literal : Ty {
        entities E
        attributes name : E -> Str
    }
    instance I = literal : S {
        generators e1 e2 : E
        equations
            name(e1) = Alice
            name(e2) = Alice
            e1 = e2
    }
    """
    env2 = run_program(good)
    @test length(carrier(env2.I.algebra, :E)) == 1
end

@testset "schema equations apply to FK-derived elements" begin
    # f : A -> B, g : B -> A with x.f.g = x, and an instance inhabiting only B:
    # the element g(b1) is FK-derived (not a generator). With generator-only
    # grounding the equation was silently dropped and carrier closure spun to
    # its size limit; it must terminate with finite carriers satisfying the law
    prog = """
    typeside Ty = literal { types Str }
    schema S = literal : Ty {
        entities A B
        foreign_keys
            f : A -> B
            g : B -> A
        path_equations g.f = B
    }
    instance I = literal : S {
        generators b1 : B
    }
    """
    env = run_program(prog)
    alg = env.I.algebra
    @test length(carrier(alg, :B)) == 1
    @test length(carrier(alg, :A)) == 1
    for b in carrier(alg, :B)
        a = eval_fk(alg, :g, b)
        @test eval_fk(alg, :f, a) == b
    end
end

@testset "saturated instance dp evaluates facts" begin
    prog = """
    typeside Ty = literal { types Str }
    schema S = literal : Ty {
        entities A B
        foreign_keys f : A -> B
    }
    instance I = literal : S {
        generators a1 : A  b1 : B
        equations f(a1) = b1
        options interpret_as_algebra = true
    }
    """
    env = run_program(prog)
    inst = env.I
    @test inst.dp(Equation(CQLFk(:f, CQLGen(:a1)), CQLGen(:b1)))
    @test !inst.dp(Equation(CQLGen(:a1), CQLGen(:a1_other)))
end

end
