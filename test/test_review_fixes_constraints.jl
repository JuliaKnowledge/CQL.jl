using Test
using CQL

# Regression tests for chase/constraints fixes:
# - 'exists unique' merges duplicate witnesses (plain 'exists' does not)
# - re-chasing a chased instance must not collide chase_sk_N generator names
# - 'check' commands actually verify constraints instead of being skipped
# - 'fromSchema' constraints derive the schema's equations

@testset "Constraints review fixes" begin

@testset "exists unique merges duplicate witnesses" begin
    prog = """
    typeside Ty = literal { types Str }

    schema S = literal : Ty {
        entities A B
        foreign_keys f : B -> A
    }

    instance I = literal : S {
        generators a1 : A  b1 b2 : B
        equations f(b1) = a1  f(b2) = a1
    }

    constraints Cu = literal : S {
        forall a:A
        -> exists unique b:B where f(b) = a
    }

    constraints Cp = literal : S {
        forall a:A
        -> exists b:B where f(b) = a
    }

    instance ChasedUnique = chase Cu I
    instance ChasedPlain = chase Cp I
    """
    env = run_program(prog)

    # unique: b1 and b2 both witness f(b) = a1, so they get merged
    @test length(carrier(env.ChasedUnique.algebra, :B)) == 1
    # plain exists: both witnesses stay
    @test length(carrier(env.ChasedPlain.algebra, :B)) == 2
end

@testset "Re-chasing does not corrupt chase_sk names" begin
    prog = """
    typeside Ty = literal { types Str }

    schema S = literal : Ty {
        entities A B
        foreign_keys f : A -> B
    }

    instance I = literal : S {
        generators a1 : A
    }

    constraints C = literal : S {
        forall a:A
        -> exists b:B where f(a) = b
    }

    instance Once = chase C I
    instance Twice = chase C Once
    """
    env = run_program(prog)

    # The first chase creates a chase_sk witness; the second chase must
    # neither rebind it nor create a duplicate
    @test length(carrier(env.Once.algebra, :B)) == 1
    @test length(carrier(env.Twice.algebra, :B)) == 1
    @test length(carrier(env.Twice.algebra, :A)) == 1
end

@testset "check command verifies constraints" begin
    satisfied = """
    typeside Ty = literal { types Str }
    schema S = literal : Ty {
        entities A B
        foreign_keys f : B -> A
    }
    instance I = literal : S {
        generators a1 : A  b1 : B
        equations f(b1) = a1
    }
    constraints C = literal : S {
        forall a:A -> exists b:B where f(b) = a
    }
    command ok = check C I
    """
    env = run_program(satisfied)
    @test env.I isa CQLInstance

    violated = """
    typeside Ty = literal { types Str }
    schema S = literal : Ty {
        entities A B
        foreign_keys f : B -> A
    }
    instance I = literal : S {
        generators a1 : A
    }
    constraints C = literal : S {
        forall a:A -> exists b:B where f(b) = a
    }
    command bad = check C I
    """
    @test_throws CQLException run_program(violated)
end

@testset "fromSchema derives schema equations as constraints" begin
    prog = """
    typeside Ty = literal { types Str }
    schema S = literal : Ty {
        entities A
        foreign_keys f : A -> A
        path_equations f.f = f
    }
    instance Good = literal : S {
        generators a1 : A
        equations f(a1) = a1
    }
    constraints C = fromSchema S
    command ok = check C Good
    """
    env = run_program(prog)
    @test length(env.C.egds) == 1
end

end
