using Test
using CQL

@testset "Parser and instance review fixes" begin

    @testset "export_rdf_instance_xml external_types parses names starting with o" begin
        prog = CQL.parse_program("""
        command exportXml = export_rdf_instance_xml I "file.xml" {
            external_types
                order -> "http://example.com/order" "x => x"
            options
                start_ids_at = 1
        }
        """)

        @test length(prog.exps) == 1
        cmd = prog.exps[1].body
        @test cmd isa CQL.CommandExportRdfInstanceXml
        @test cmd.external_types == Dict("order" => "http://example.com/order")
    end

    @testset "html/md declarations use the shared declaration skipper" begin
        prog = CQL.parse_program("""
        html { (* "schema Fake = literal : T { entities X }" *) }
        md { (* "command bogus = export_rdf_instance_xml I \\"x.xml\\" { external_types order -> \\"u\\" }" *) }
        typeside Ty = literal { types Str }
        schema S = literal : Ty { entities E }
        """)

        @test [exp.name for exp in prog.exps if exp.kind == CQL.TYPESIDE] == ["Ty"]
        @test [exp.name for exp in prog.exps if exp.kind == CQL.SCHEMA] == ["S"]
    end

    @testset "modify schema_colimit options fail explicitly" begin
        prog = """
        typeside Ty = literal { types Str }
        schema A = literal : Ty { entities E }
        schema_colimit C = quotient A : Ty { }
        schema_colimit D = modify C {
            options
                simplify_names = true
        }
        """
        err = try
            CQL.run_program(prog)
            nothing
        catch e
            e
        end
        @test err isa CQLException
        @test occursin("modify schema_colimit options are not supported", err.msg)
    end

    @testset "ambiguous instance FK/attribute names require qualification" begin
        ts_raw = CQL.TypesideRaw(["Str"], [], [], [], [], [], [])
        ts = CQL.eval_typeside_raw(default_options(), ts_raw)
        sch_raw = CQL.SchemaRaw(
            nothing,
            ["A", "B"],
            [("next", ("A", "A")), ("next", ("B", "B"))],
            [("name", ("A", "Str")), ("name", ("B", "Str"))],
            [], [], [], [],
        )
        sch = CQL.eval_schema_raw(default_options(), ts, sch_raw)
        gen_names = Set([:x])
        x_raw = CQL.RawTerm("x", CQL.RawTerm[])

        fk_err = try
            CQL._trans_inst_path(sch, gen_names, CQL.RawTerm("next", CQL.RawTerm[x_raw]);
                                 gens_dict=nothing)
            nothing
        catch e
            e
        end
        @test fk_err isa CQLException
        @test occursin("Ambiguous foreign key name next", fk_err.msg)

        att_err = try
            CQL._trans_inst_term(sch, gen_names, Set{Symbol}(),
                                 CQL.RawTerm("name", CQL.RawTerm[x_raw]); gens_dict=nothing)
            nothing
        catch e
            e
        end
        @test att_err isa CQLException
        @test occursin("Ambiguous attribute name name", att_err.msg)

        @test CQL._trans_inst_path(sch, gen_names,
                                   CQL.RawTerm("A__next", CQL.RawTerm[x_raw]);
                                   gens_dict=nothing) == CQLFk(:A__next, CQLGen(:x))
        @test CQL._trans_inst_term(sch, gen_names, Set{Symbol}(),
                                   CQL.RawTerm("A__name", CQL.RawTerm[x_raw]);
                                   gens_dict=nothing) == CQLAtt(:A__name, CQLGen(:x))
    end
end
