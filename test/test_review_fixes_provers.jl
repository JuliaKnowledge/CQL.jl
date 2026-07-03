using Test
using CQL

# Regression tests for prover soundness fixes:
# - the orthogonal prover must reject overlapping (non-confluent) systems
#   instead of unsoundly denying instances of its own axioms
# - the orthogonal prover must reject equal-size rule systems that cycle
# - KB completion must not present a resource-limited partial rule set as a
#   definitive "not equal"

_mk_collage(eqs; syms=Dict{Symbol, Tuple{Vector{Symbol}, Symbol}}(),
            sks=Dict{Symbol, Symbol}()) = CQL.Collage(
    Set{Tuple{CQL.Ctx, Equation}}(eqs),
    Set{Symbol}([:T]),
    Set{Symbol}(),
    syms,
    Dict{Symbol, Tuple{Symbol, Symbol}}(),
    Dict{Symbol, Tuple{Symbol, Symbol}}(),
    Dict{Symbol, Symbol}(),
    sks,
)

@testset "Prover soundness regressions" begin
    f(t) = CQLSym(:f, CQLTerm[t])
    g(t) = CQLSym(:g, CQLTerm[t])
    x = CQLVar(:x)
    a = CQLSym(:a, CQLTerm[])

    fn_sigs = Dict{Symbol, Tuple{Vector{Symbol}, Symbol}}(
        :f => ([:T], :T), :g => ([:T], :T), :a => (Symbol[], :T))

    @testset "Orthogonal prover rejects overlapping systems" begin
        # {f(f(x)) = x, f(f(x)) = f(x)}: both size-decreasing, but the LHSs
        # overlap; an overlap-blind prover denies f(f(a)) = f(a), an instance
        # of its own second axiom.
        ctx = CQL.Ctx(:x => CQL.Left(:T))
        col = _mk_collage([(ctx, Equation(f(f(x)), x)),
                           (ctx, Equation(f(f(x)), f(x)))]; syms=fn_sigs)
        @test_throws CQLException CQL.orthogonal_prover(col, default_options())

        # The AUTO selector must still produce a sound prover for this theory
        prover = CQL.create_prover(col, default_options())
        @test prover(CQL.Ctx(), Equation(f(f(a)), f(a)))
    end

    @testset "Orthogonal prover rejects cyclic equal-size systems" begin
        # {f(x) = g(x), g(x) = f(x)} passes any per-rule check but loops
        ctx = CQL.Ctx(:x => CQL.Left(:T))
        col = _mk_collage([(ctx, Equation(f(x), g(x))),
                           (ctx, Equation(g(x), f(x)))]; syms=fn_sigs)
        @test_throws CQLException CQL.orthogonal_prover(col, default_options())
    end

    @testset "KB completion reports incompleteness instead of wrong false" begin
        # A tiny theory completes fine and decides equalities both ways
        ctx = CQL.Ctx(:x => CQL.Left(:T))
        col = _mk_collage([(ctx, Equation(f(f(x)), f(x)))]; syms=fn_sigs)
        prover = CQL.kb_completion_prover(col, default_options())
        @test prover(CQL.Ctx(), Equation(f(f(a)), f(a)))
        @test !prover(CQL.Ctx(), Equation(f(a), a))

        # kb_complete reports completion status
        (_, _, complete) = CQL.kb_complete(
            [Equation(f(f(x)), f(x))], CQL.build_default_precedence([Equation(f(f(x)), f(x))]))
        @test complete

        # With a starved iteration budget the run must be flagged incomplete
        (_, _, starved) = CQL.kb_complete(
            [Equation(f(f(x)), f(x)), Equation(g(g(x)), g(x))],
            CQL.build_default_precedence([Equation(f(f(x)), f(x))]);
            max_iters=1)
        @test !starved
    end

    @testset "Size-fallback orientation respects the variable condition" begin
        # f(g(x)) = h(y): size-orientable but RHS has a fresh variable; the
        # rule must NOT be created (would break rewriting); the equation goes
        # passive and completion still terminates
        h(t) = CQLSym(:h, CQLTerm[t])
        y = CQLVar(:y)
        eqs = [Equation(f(g(x)), h(y))]
        (rules, passive, _) = CQL.kb_complete(eqs, CQL.build_default_precedence(eqs))
        for r in rules
            @test issubset(Set(CQL.term_vars(r.rhs)), Set(CQL.term_vars(r.lhs)))
        end
    end

    @testset "KB cache stores only converged runs" begin
        empty!(CQL._KB_CACHE)
        empty!(CQL._KB_PREC_HINT)

        o(a, b) = CQLSym(:o, CQLTerm[a, b])
        e = CQLSym(:e, CQLTerm[])
        I(a) = CQLSym(:I, CQLTerm[a])
        x = CQLVar(:x)
        y = CQLVar(:y)
        z = CQLVar(:z)
        eqs = [
            Equation(o(o(x, y), z), o(x, o(y, z))),
            Equation(o(e, x), x),
            Equation(o(I(x), x), e),
        ]
        prec = Dict(:o => 30, :I => 20, :e => 10)
        (_, _, complete) = CQL.kb_complete(eqs, prec; timeout_seconds=0)
        @test !complete

        fn_sigs = Dict{Symbol, Tuple{Vector{Symbol}, Symbol}}(
            :o => ([:T, :T], :T), :I => ([:T], :T), :e => (Symbol[], :T))
        ctx_xyz = CQL.Ctx(:x => CQL.Left(:T), :y => CQL.Left(:T), :z => CQL.Left(:T))
        col = _mk_collage([(ctx_xyz, eqs[1]),
                           (CQL.Ctx(:x => CQL.Left(:T)), eqs[2]),
                           (CQL.Ctx(:x => CQL.Left(:T)), eqs[3])];
                          syms=fn_sigs)
        opts = default_options()
        opts.int_ops[CQL.TIMEOUT] = 0
        opts.str_ops[CQL.COMPLETION_PRECEDENCE] = "o I e"
        CQL.kb_completion_prover(col, opts)

        @test all(value[3] for value in values(CQL._KB_CACHE))
    end
end
