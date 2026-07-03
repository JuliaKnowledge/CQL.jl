using Test
using CQL

@testset "RDF/XML review fixes" begin

    @testset "typed literals and language tags survive RDF/XML round-trip" begin
        triples = CQL.RDFTriple[
            CQL._rdf_literal_triple("urn:s", "http://example.com/age", "42";
                                    datatype="http://www.w3.org/2001/XMLSchema#integer"),
            CQL._rdf_literal_triple("urn:s", "http://example.com/label", "bonjour";
                                    lang="fr"),
        ]

        xml = CQL._triples_to_rdf_xml(triples)
        parsed = CQL._parse_rdf_xml(xml)

        @test any(t -> t.subject == "urn:s" &&
                       t.predicate == "http://example.com/age" &&
                       t.literal_value == "42" &&
                       t.literal_datatype == "http://www.w3.org/2001/XMLSchema#integer",
                  parsed)
        @test any(t -> t.subject == "urn:s" &&
                       t.predicate == "http://example.com/label" &&
                       t.literal_value == "bonjour" &&
                       t.literal_lang == "fr",
                  parsed)
    end

    @testset "namespace lookup walks ancestors and nested child nodes are all visited" begin
        xml = """
        <rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
                 xmlns:ex="http://example.com/">
          <rdf:Description rdf:about="urn:s">
            <ex:wrapper xmlns:inner="http://inner.example/">
              <rdf:Description rdf:about="urn:o1">
                <inner:name>one</inner:name>
              </rdf:Description>
              <rdf:Description rdf:about="urn:o2">
                <inner:name>two</inner:name>
              </rdf:Description>
            </ex:wrapper>
          </rdf:Description>
        </rdf:RDF>
        """

        triples = CQL._parse_rdf_xml(xml)

        wrapper_links = [(t.subject, t.predicate, t.object_uri) for t in triples
                         if t.predicate == "http://example.com/wrapper" && t.object_uri !== nothing]
        @test ("urn:s", "http://example.com/wrapper", "urn:o1") in wrapper_links
        @test ("urn:s", "http://example.com/wrapper", "urn:o2") in wrapper_links

        @test any(t -> t.subject == "urn:o1" &&
                       t.predicate == "http://inner.example/name" &&
                       t.literal_value == "one",
                  triples)
        @test any(t -> t.subject == "urn:o2" &&
                       t.predicate == "http://inner.example/name" &&
                       t.literal_value == "two",
                  triples)
    end
end
