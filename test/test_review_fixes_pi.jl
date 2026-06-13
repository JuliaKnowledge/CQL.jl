using Test
using CQL

# Tests for pi (right adjoint) data migration along non-identity mappings.

@testset "Pi migrations" begin

@testset "Pi along a discrete collapse is a cartesian product" begin
    # S has two unrelated entities A, B; T has one entity C; F maps both to C.
    # The comma category (C ↓ F) is {(A, id), (B, id)}, so Π(I)(C) = I(A) × I(B).
    env = cql"""
    typeside Ty = literal { types Str }

    schema S = literal : Ty {
        entities A B
    }

    schema T = literal : Ty {
        entities C
    }

    mapping F = literal : S -> T {
        entity A -> C
        entity B -> C
    }

    instance I = literal : S {
        generators
            a1 a2 : A
            b1 b2 b3 : B
    }

    instance P = pi F I
    """
    @test length(carrier(env.P.algebra, :C)) == 6
end

@testset "Pi along a bijective renaming transports the instance" begin
    env = cql"""
    typeside Ty = literal {
        types Str
        constants Alice Bob : Str
    }

    schema S = literal : Ty {
        entities A B
        foreign_keys f : A -> B
        attributes nm : A -> Str
    }

    schema T = literal : Ty {
        entities A2 B2
        foreign_keys f2 : A2 -> B2
        attributes nm2 : A2 -> Str
    }

    mapping F = literal : S -> T {
        entity A -> A2
            foreign_keys f -> f2
            attributes nm -> nm2
        entity B -> B2
    }

    instance I = literal : S {
        generators
            a1 a2 : A
            b1 : B
        equations
            f(a1) = b1
            f(a2) = b1
            nm(a1) = Alice
            nm(a2) = Bob
    }

    instance P = pi F I
    """
    alg = env.P.algebra
    @test length(carrier(alg, :A2)) == 2
    @test length(carrier(alg, :B2)) == 1
    # FK structure transported: both A2 rows point at the single B2 row
    b = first(carrier(alg, :B2))
    for a in carrier(alg, :A2)
        @test eval_fk(alg, :f2, a) == b
    end
    # Attribute values transported through the unique factorization
    vals = Set(eval_att(alg, :nm2, a) for a in carrier(alg, :A2))
    @test vals == Set([CQLSym(:Alice, CQLTerm[]), CQLSym(:Bob, CQLTerm[])])
end

@testset "Pi with an empty source carrier is empty" begin
    env = cql"""
    typeside Ty = literal { types Str }

    schema S = literal : Ty {
        entities A B
    }

    schema T = literal : Ty {
        entities C
    }

    mapping F = literal : S -> T {
        entity A -> C
        entity B -> C
    }

    instance I = literal : S {
        generators a1 : A
        options allow_empty_sorts_unsafe = true
    }

    instance P = pi F I
    """
    # I(B) is empty and (B, id) is in the comma category of C, so the product
    # A x B is empty
    @test isempty(carrier(env.P.algebra, :C))
end

@testset "Pi on transforms: componentwise action on product families" begin
    # S = {A, B} discrete, T = {C}, F collapses both to C, so Π(-)(C) is a
    # product. h : I -> J collapses I's two B-rows onto J's single B-row, so
    # Π(h) must send both I-families to the same J-family.
    env = cql"""
    typeside Ty = literal { types Str }

    schema S = literal : Ty {
        entities A B
    }

    schema T = literal : Ty {
        entities C
    }

    mapping F = literal : S -> T {
        entity A -> C
        entity B -> C
    }

    instance I = literal : S {
        generators
            a1 : A
            b1 b2 : B
    }

    instance J = literal : S {
        generators
            a1 : A
            b1 : B
    }

    transform h = literal : I -> J {
        generators
            a1 -> a1
            b1 -> b1
            b2 -> b1
    }

    transform Ph = pi F h
    """
    ph = env.Ph
    @test ph isa CQLTransform
    @test length(carrier(ph.src.algebra, :C)) == 2   # 1 x 2 product
    @test length(carrier(ph.dst.algebra, :C)) == 1   # 1 x 1 product
    # Both source families collapse onto the single target family
    @test length(ph.gens) == 2
    @test length(unique(values(ph.gens))) == 1
end

@testset "Pi on transforms: renaming transport with attributes" begin
    env = cql"""
    typeside Ty = literal {
        types Str
        constants Alice Bob : Str
    }

    schema S = literal : Ty {
        entities A
        attributes nm : A -> Str
    }

    schema T = literal : Ty {
        entities A2
        attributes nm2 : A2 -> Str
    }

    mapping F = literal : S -> T {
        entity A -> A2
            attributes nm -> nm2
    }

    instance I = literal : S {
        generators a1 : A
        equations nm(a1) = Alice
    }

    instance J = literal : S {
        generators a1 a2 : A
        equations
            nm(a1) = Alice
            nm(a2) = Bob
    }

    transform h = literal : I -> J {
        generators a1 -> a1
    }

    transform Ph = pi F h
    """
    ph = env.Ph
    @test length(carrier(ph.src.algebra, :A2)) == 1
    @test length(carrier(ph.dst.algebra, :A2)) == 2
    # The single source row maps to the row carrying Alice, and the transform
    # preserves attribute observations
    CQL.validate_transform(ph)
    (g, img) = first(ph.gens)
    src_val = eval_att(ph.src.algebra, :nm2, ph.src.algebra.gen[g])
    dst_val = eval_att(ph.dst.algebra, :nm2, ph.dst.algebra.gen[img.gen])
    @test src_val == dst_val == CQLSym(:Alice, CQLTerm[])
end

@testset "Pi on the identity transform is the identity" begin
    env = cql"""
    typeside Ty = literal { types Str }

    schema S = literal : Ty {
        entities A B
    }

    schema T = literal : Ty {
        entities C
    }

    mapping F = literal : S -> T {
        entity A -> C
        entity B -> C
    }

    instance I = literal : S {
        generators
            a1 a2 : A
            b1 : B
    }

    transform h = identity I

    transform Ph = pi F h
    """
    ph = env.Ph
    @test length(ph.gens) == 2
    for (g, img) in ph.gens
        @test img == CQLGen(g)
    end
end

@testset "Pi along identity is identity" begin
    env = cql"""
    typeside Ty = literal { types Str }

    schema S = literal : Ty {
        entities A
    }

    mapping F = identity S

    instance I = literal : S {
        generators a1 a2 : A
    }

    instance P = pi F I
    """
    @test length(carrier(env.P.algebra, :A)) == 2
end

@testset "Non-factoring target attribute becomes a labelled null" begin
    env = cql"""
    typeside Ty = literal { types Str }

    schema S = literal : Ty {
        entities A
    }

    schema T = literal : Ty {
        entities C
        attributes extra : C -> Str
    }

    mapping F = literal : S -> T {
        entity A -> C
    }

    instance I = literal : S {
        generators a1 : A
    }

    instance P = pi F I
    """
    alg = env.P.algebra
    @test length(carrier(alg, :C)) == 1
    c = first(carrier(alg, :C))
    # The attribute has no factorization through F, so its value is a Skolem
    @test eval_att(alg, :extra, c) isa CQLSk
end

end
