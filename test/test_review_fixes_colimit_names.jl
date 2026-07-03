using Test
using CQL

@testset "Review fixes: colimit name simplification" begin

@testset "Entity/FK/att names containing underscores" begin
    env = cql"""
    typeside Ty = literal {
        types Str
    }

    schema A = literal : Ty {
        entities B_C
        attributes my_att : B_C -> Str
    }

    schema D = literal : Ty {
        entities E F
        foreign_keys f_link : E -> F
        attributes nm : E -> Str
    }

    schema_colimit Col = quotient A + D : Ty {
        options simplify_names = true
    }

    schema Combined = getSchema Col
    """

    combined = env.Combined
    # All names are unique across schemas, so prefixes must be fully stripped
    # even though entity/FK/att names themselves contain underscores.
    @test combined.ens == Set([:B_C, :E, :F])
    @test haskey(combined.atts, :my_att)
    @test combined.atts[:my_att] == (:B_C, :Str)
    @test haskey(combined.fks, :f_link)
    @test combined.fks[:f_link] == (:E, :F)
    @test haskey(combined.atts, :nm)
    @test combined.atts[:nm] == (:E, :Str)
end

@testset "Schema name containing underscore" begin
    env = cql"""
    typeside Ty = literal {
        types Str
    }

    schema My_S = literal : Ty {
        entities X
        attributes a : X -> Str
    }

    schema T = literal : Ty {
        entities Y
        attributes b : Y -> Str
    }

    schema_colimit Col = quotient My_S + T : Ty {
        options simplify_names = true
    }

    schema Combined = getSchema Col
    """

    combined = env.Combined
    # Old splitting code would have produced :S_X (stripping only "My_")
    @test combined.ens == Set([:X, :Y])
    @test haskey(combined.atts, :a)
    @test combined.atts[:a] == (:X, :Str)
    @test haskey(combined.atts, :b)
    @test combined.atts[:b] == (:Y, :Str)
end

@testset "Underscore names colliding across schemas stay prefixed" begin
    env = cql"""
    typeside Ty = literal {
        types Str
    }

    schema S1 = literal : Ty {
        entities B_C
        attributes my_att : B_C -> Str
    }

    schema S2 = literal : Ty {
        entities B_C
        attributes my_att : B_C -> Str
    }

    schema_colimit Col = quotient S1 + S2 : Ty {
        options simplify_names = true
    }

    schema Combined = getSchema Col
    """

    combined = env.Combined
    # The simplified names would collide, so the prefixed names must be kept.
    @test combined.ens == Set([:S1_B_C, :S2_B_C])
    @test haskey(combined.atts, :S1_B_C_my_att)
    @test haskey(combined.atts, :S2_B_C_my_att)
    @test !haskey(combined.atts, :my_att)
end

@testset "Control: names without underscores simplify as before" begin
    env = cql"""
    typeside Ty = literal {
        types Str
    }

    schema S1 = literal : Ty {
        entities P
        attributes nm : P -> Str
            age : P -> Str
    }

    schema S2 = literal : Ty {
        entities P Q
        attributes nm : Q -> Str
    }

    schema_colimit Col = quotient S1 + S2 : Ty {
        options simplify_names = true
    }

    schema Combined = getSchema Col
    """

    combined = env.Combined
    # P appears in both schemas: stays prefixed. Q is unique: simplified.
    @test :S1_P in combined.ens
    @test :S2_P in combined.ens
    @test :Q in combined.ens
    # nm would collide: stays prefixed. age is unique: simplified.
    @test haskey(combined.atts, :S1_P_nm)
    @test haskey(combined.atts, :S2_Q_nm)
    @test haskey(combined.atts, :age)
    @test combined.atts[:age] == (:S1_P, :Str)
end

@testset "Ambiguous observation equations require an explicit entity annotation" begin
    prog = """
    typeside Ty = literal {
        types Str
    }

    schema S1 = literal : Ty {
        entities A
    }

    schema S2 = literal : Ty {
        entities B
    }

    schema_colimit Col = coproduct S1 + S2 : Ty {
        observation_equations
            forall x. x = x
    }
    """

    err = try
        CQL.run_program(prog)
        nothing
    catch e
        e
    end
    @test err isa CQLException
    @test occursin("annotate the variable", err.msg)
end

@testset "Modified pseudo-colimits retain entity isomorphism metadata" begin
    env = cql"""
    typeside Ty = literal {
        types Str
    }

    schema S1 = literal : Ty {
        entities A
    }

    schema S2 = literal : Ty {
        entities A
    }

    schema_colimit Base = pseudo_quotient S1 + S2 : Ty {
        entity_isomorphisms
            iso : S1.A -> S2.A
    }

    schema_colimit Renamed = modify Base {
        rename entities
            S1_A -> LeftA
    }

    mapping P = getPseudo Renamed
    """

    @test length(env.P.src.ens) == 2
    @test length(env.P.dst.ens) == 1
end

end
