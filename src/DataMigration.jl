"""
Functorial data migration: Delta (pullback) and Sigma (pushforward) operations.

Given a mapping F: S -> T:
- Delta_F: instances on T -> instances on S  (restriction/pullback)
- Sigma_F: instances on S -> instances on T  (extension/pushforward)
"""

# ============================================================================
# Delta (pullback)
# ============================================================================

"""
Evaluate delta instance: pull back an instance along a mapping.

Given F: S -> T and instance I on T, produces an instance on S where:
- Carrier of entity e in S = Carrier of F(e) in T
- FK f in S interpreted via composition with F(f)
"""
function eval_delta_instance(m::CQLMapping, inst::CQLInstance{X0,Y0}, opts::CQLOptions) where {X0,Y0}
    src = m.src
    alg = inst.algebra

    # The carrier type for delta is Tuple{Symbol, X0} (entity tag + original element)
    DX = Tuple{Symbol, X0}

    # Entity carriers: en_S -> carrier of F(en_S) in T
    new_en = Dict{Symbol, Set{DX}}()
    for en in src.ens
        en_t = m.ens[en]
        new_en[en] = Set{DX}([(en, x) for x in carrier(alg, en_t)])
    end

    # One shared (entity, element) -> generator-name map, used by both the
    # presentation and the algebra (gen/repr_x) so the names agree.
    # Deterministic ordering so results are reproducible.
    elem_to_gen = Dict{DX, Symbol}()
    gen_order = Symbol[]
    gen_id = Ref(0)
    for en in sort(collect(keys(new_en)))
        for elem in sort(collect(new_en[en]); by=string)
            gen_id[] += 1
            g = Symbol("delta_", gen_id[])
            elem_to_gen[elem] = g
            push!(gen_order, g)
        end
    end

    # Generator interpretation: generator name -> carrier element
    new_gen = Dict{Symbol, DX}(g => elem for (elem, g) in elem_to_gen)

    # FK interpretation
    new_fk = Dict{Symbol, Dict{DX, DX}}()
    for (fk, (fk_src, fk_tgt)) in src.fks
        new_fk[fk] = Dict{DX, DX}()
        src_en_t = m.ens[fk_src]
        for x in carrier(alg, src_en_t)
            result_x = _eval_path_in_algebra(alg, m.fks[fk], x)
            new_fk[fk][(fk_src, x)] = (fk_tgt, result_x)
        end
    end

    # repr: each element is represented by its own presentation generator
    new_repr = Dict{DX, CQLTerm}()
    for (elem, g) in elem_to_gen
        new_repr[elem] = CQLGen(g)
    end

    # Type carriers: defensive copies so the delta instance does not alias
    # the source algebra's mutable state
    new_ty = Dict{Symbol, Set{Y0}}(ty => copy(ys) for (ty, ys) in alg.ty)
    new_repr_y = copy(alg.repr_y)
    new_teqs = copy(alg.teqs)

    # nf_y: for attributes, compose with mapping
    new_nf_y = function(e)
        if is_left(e)
            alg.nf_y(e)  # Skolems pass through
        else
            ((en, x), att) = get_right(e)
            att_term = m.atts[att]
            _eval_type_path_in_algebra(alg, att_term, x)
        end
    end

    new_alg = Algebra{DX, Y0}(
        src, new_en, new_gen, new_fk, new_repr,
        new_ty, new_nf_y, new_repr_y, new_teqs,
    )

    # Build presentation from the algebra (generators, FK and attribute
    # equations), sharing the same element-to-generator naming
    pres = _delta_presentation(src, new_alg, elem_to_gen, gen_order)

    # Decision procedure: evaluate both sides in the delta instance's own
    # algebra and compare normal forms.  Type-side equalities that are not
    # syntactically equal after normalization fall back to the target
    # instance's prover on the translated equation.
    dp = function(eq)
        if _is_type_level(eq.lhs) || _is_type_level(eq.rhs)
            lhs_nf = nf_type(new_alg, eq.lhs)
            rhs_nf = nf_type(new_alg, eq.rhs)
            lhs_nf == rhs_nf && return true
            inst.dp(Equation(_translate_delta_term(m, alg, new_gen, eq.lhs),
                             _translate_delta_term(m, alg, new_gen, eq.rhs)))
        else
            nf_entity(new_alg, eq.lhs) == nf_entity(new_alg, eq.rhs)
        end
    end

    CQLInstance{DX, Y0}(src, pres, dp, new_alg)
end

"""Evaluate a path term (Var/Fk chain) in an algebra starting from element x."""
function _eval_path_in_algebra(alg::Algebra, t::CQLTerm, x)
    if t isa CQLVar
        x
    elseif t isa CQLFk
        inner = _eval_path_in_algebra(alg, t.arg, x)
        eval_fk(alg, t.fk, inner)
    else
        error("Expected path term in _eval_path_in_algebra, got: $t")
    end
end

"""Evaluate a type-side term in an algebra starting from element x."""
function _eval_type_path_in_algebra(alg::Algebra, t::CQLTerm, x)::CQLTerm
    if t isa CQLAtt
        inner = _eval_path_in_algebra(alg, t.arg, x)
        eval_att(alg, t.att, inner)
    elseif t isa CQLSym
        CQLSym(t.sym, CQLTerm[_eval_type_path_in_algebra(alg, a, x) for a in t.args])
    elseif t isa CQLVar
        repr_x(alg, x)
    else
        error("Expected type path term, got: $t")
    end
end

"""Build a presentation for a delta instance from its algebra and the shared
element-to-generator-name map."""
function _delta_presentation(src, alg::Algebra, elem_to_gen, gen_order::Vector{Symbol})
    gens = Dict{Symbol, Symbol}()
    sks = Dict{Symbol, Symbol}()
    eqs = Set{Equation}()

    for (elem, g) in elem_to_gen
        gens[g] = elem[1]
    end

    # FK equations
    for (fk, fk_map) in alg.fk
        for (from_elem, to_elem) in fk_map
            haskey(elem_to_gen, from_elem) ||
                throw(CQLException("Delta: no generator for element $from_elem"))
            haskey(elem_to_gen, to_elem) ||
                throw(CQLException("Delta: no generator for element $to_elem"))
            push!(eqs, Equation(
                CQLFk(fk, CQLGen(elem_to_gen[from_elem])),
                CQLGen(elem_to_gen[to_elem]),
            ))
        end
    end

    # Attribute equations: Att(Gen) = ground type-side value from the algebra.
    # Skolem (labelled-null) values are declared as presentation Skolems so
    # sigma over a delta instance keeps all attribute data.
    for (att, (att_en, att_ty)) in src.atts
        haskey(alg.en, att_en) || continue
        for elem in alg.en[att_en]
            g = elem_to_gen[elem]
            val = eval_att(alg, att, elem)
            push!(eqs, Equation(CQLAtt(att, CQLGen(g)), val))
            _collect_coeval_sks!(sks, val, att_ty)
        end
    end

    Presentation(gens, sks, eqs, gen_order)
end

"""Convert a normalized type-algebra term to a presentation term,
registering any Skolem variables encountered."""
function _nf_to_pres_term(t::CQLTerm, repr_y, sks::Dict{Symbol,Symbol})::CQLTerm
    if t isa CQLSk
        # Skolem variable — register in sks if not already there
        # Try to get the type from repr_y
        sk_name = t.sk
        if !haskey(sks, sk_name)
            # Check if repr_y maps a TalgGen with this normalized form
            # For now, keep as CQLSk and let the prover handle it
        end
        t
    elseif t isa CQLSym
        CQLSym(t.sym, CQLTerm[_nf_to_pres_term(a, repr_y, sks) for a in t.args])
    elseif t isa CQLAtt
        # Attribute of a generator — keep as-is
        t
    else
        t
    end
end

"""Translate a delta instance term back to the target schema, using the
delta algebra's generator map (delta generator name -> (entity, element))."""
function _translate_delta_term(m::CQLMapping, alg::Algebra, gen_map::Dict, t::CQLTerm)::CQLTerm
    if t isa CQLGen
        haskey(gen_map, t.gen) ||
            throw(CQLException("Unknown delta generator: $(t.gen)"))
        (_, x) = gen_map[t.gen]
        repr_x(alg, x)
    elseif t isa CQLFk
        subst_term(m.fks[t.fk], _translate_delta_term(m, alg, gen_map, t.arg))
    elseif t isa CQLAtt
        subst_term(m.atts[t.att], _translate_delta_term(m, alg, gen_map, t.arg))
    elseif t isa CQLSym
        CQLSym(t.sym, CQLTerm[_translate_delta_term(m, alg, gen_map, a) for a in t.args])
    elseif t isa CQLSk
        t
    else
        error("Cannot translate delta term: $t")
    end
end

# ============================================================================
# Sigma (pushforward)
# ============================================================================

"""
Evaluate sigma instance: push forward an instance along a mapping.

Given F: S -> T and instance I on S, produces an instance on T by:
- Remapping generators according to F
- Rewriting equations according to F
- Computing the initial algebra of the result
"""
function eval_sigma_instance(m::CQLMapping, inst::CQLInstance, opts::CQLOptions)
    # Build sigma presentation by substituting mapping into presentation
    new_pres = _sigma_presentation(m, inst.pres)

    # Create prover and initial instance on target schema
    col = presentation_to_collage(m.dst, new_pres)
    prover = create_prover(col, opts)
    dp_fn = eq -> prover(Ctx(), eq)

    initial_instance(new_pres, dp_fn, m.dst;
                     timeout_seconds=get_int(opts, TIMEOUT),
                     require_consistency=get_bool(opts, REQUIRE_CONSISTENCY))
end

"""Build a sigma presentation by remapping generators and equations."""
function _sigma_presentation(m::CQLMapping, pres::Presentation)::Presentation
    # Remap generators
    new_gens = Dict{Symbol,Symbol}()
    for (g, en) in pres.gens
        new_gens[g] = m.ens[en]
    end

    # Remap equations
    new_eqs = Set{Equation}()
    for eq in pres.eqs
        new_lhs = _change_en(m.fks, m.atts, eq.lhs)
        new_rhs = _change_en(m.fks, m.atts, eq.rhs)
        push!(new_eqs, Equation(new_lhs, new_rhs))
    end

    Presentation(new_gens, pres.sks, new_eqs, copy(pres.gen_order))
end

"""Rewrite a term by substituting FK and attribute references according to a mapping."""
function _change_en(fk_map, att_map, t::CQLTerm)::CQLTerm
    if t isa CQLSym
        # Avoid allocation if no args change
        changed = false
        new_args = t.args
        for (i, a) in enumerate(t.args)
            na = _change_en(fk_map, att_map, a)
            if na !== a
                if !changed
                    new_args = copy(t.args)
                    changed = true
                end
                new_args[i] = na
            end
        end
        changed ? CQLSym(t.sym, new_args) : t
    elseif t isa CQLSk
        t
    elseif t isa CQLGen
        t
    elseif t isa CQLFk
        inner = _change_en(fk_map, att_map, t.arg)
        subst_term(fk_map[t.fk], inner)
    elseif t isa CQLAtt
        inner = _change_en(fk_map, att_map, t.arg)
        subst_term(att_map[t.att], inner)
    elseif t isa CQLVar
        t  # Variables pass through unchanged
    else
        error("Cannot change_en: $t")
    end
end

# ============================================================================
# Delta/Sigma on transforms
# ============================================================================

"""Evaluate sigma on a transform."""
function eval_sigma_transform(m::CQLMapping, tr::CQLTransform, opts::CQLOptions)
    src_sigma = eval_sigma_instance(m, tr.src, opts)
    dst_sigma = eval_sigma_instance(m, tr.dst, opts)

    # Transform generators and skolems through the mapping
    new_gens = Dict{Symbol,CQLTerm}()
    for (g, term) in tr.gens
        new_gens[g] = _change_en_entity(m.fks, term)
    end

    new_sks = Dict{Symbol,CQLTerm}()
    for (s, term) in tr.sks
        new_sks[s] = _change_en(m.fks, m.atts, term)
    end

    CQLTransform(src_sigma, dst_sigma, new_gens, new_sks)
end

"""Rewrite an entity-side term according to FK mapping."""
function _change_en_entity(fk_map, t::CQLTerm)::CQLTerm
    if t isa CQLGen
        t
    elseif t isa CQLFk
        inner = _change_en_entity(fk_map, t.arg)
        subst_term(fk_map[t.fk], inner)
    else
        error("Cannot change_en_entity: $t")
    end
end

"""
Evaluate the unit of the Δ ⊣ Σ adjunction: η_I : I → Δ_F(Σ_F(I)).

Given mapping F: S → T and instance I on S, produces a transform from I
to Δ_F(Σ_F(I)) by tracing each generator through sigma then back through delta.
"""
function eval_unit_transform(m::CQLMapping, inst::CQLInstance, opts::CQLOptions)
    sigma_inst = eval_sigma_instance(m, inst, opts)
    delta_sigma = eval_delta_instance(m, sigma_inst, opts)

    # Build reverse map: delta element -> delta generator name
    elem_to_gen = Dict()
    for (g, elem) in delta_sigma.algebra.gen
        elem_to_gen[elem] = g
    end

    # For each generator g : E in I:
    #   sigma maps g to sigma_inst.algebra.gen[g] in carrier of F(E)
    #   delta has element (E, sigma_elem) in carrier of E
    gens = Dict{Symbol, CQLTerm}()
    for (g, en) in inst.pres.gens
        sigma_elem = sigma_inst.algebra.gen[g]
        delta_elem = (en, sigma_elem)
        delta_gen = elem_to_gen[delta_elem]
        gens[g] = CQLGen(delta_gen)
    end

    sks = Dict{Symbol, CQLTerm}()
    for (s, _) in inst.pres.sks
        sks[s] = CQLSk(s)
    end

    CQLTransform(inst, delta_sigma, gens, sks)
end

"""
Evaluate the counit of the Δ ⊣ Σ adjunction: ε_J : Σ_F(Δ_F(J)) → J.

Given mapping F: S → T and instance J on T, produces a transform from
Σ_F(Δ_F(J)) to J by mapping delta generators back to their original elements.
"""
function eval_counit_transform(m::CQLMapping, inst::CQLInstance, opts::CQLOptions)
    delta_inst = eval_delta_instance(m, inst, opts)
    sigma_delta = eval_sigma_instance(m, delta_inst, opts)

    # For each generator g in sigma_delta (same names as delta_inst's generators):
    #   delta_inst.algebra.gen[g] = (en_S, x) where x ∈ carrier(inst, F(en_S))
    #   Map g to repr_x(inst.algebra, x) — the J-term for element x
    gens = Dict{Symbol, CQLTerm}()
    for (g, en_T) in sigma_delta.pres.gens
        if haskey(delta_inst.algebra.gen, g)
            delta_elem = delta_inst.algebra.gen[g]
            (en_S, x) = delta_elem
            gens[g] = repr_x(inst.algebra, x)
        else
            gens[g] = CQLGen(g)
        end
    end

    sks = Dict{Symbol, CQLTerm}()
    for (s, _) in sigma_delta.pres.sks
        sks[s] = CQLSk(s)
    end

    CQLTransform(sigma_delta, inst, gens, sks)
end

"""Evaluate delta on a transform.

Given h : I → J over the target schema, Δ_F(h) sends the delta generator for
(e, x) — where x is an element of I at entity F(e) — to the delta generator
for (e, h(x)).  h(x) is computed by mapping x's representation through h's
generator assignments and normalizing in J's algebra."""
function eval_delta_transform(m::CQLMapping, tr::CQLTransform, opts::CQLOptions)
    src_delta = eval_delta_instance(m, tr.src, opts)
    dst_delta = eval_delta_instance(m, tr.dst, opts)

    # Reverse map for the destination delta: (entity, element) -> generator name
    dst_elem_to_gen = Dict{Any, Symbol}()
    for (g, elem) in dst_delta.algebra.gen
        dst_elem_to_gen[elem] = g
    end

    new_gens = Dict{Symbol,CQLTerm}()
    src_to_dst_elem = Dict{Symbol, Any}()  # src delta gen -> dst delta element
    for (g, en) in src_delta.pres.gens
        (e, x) = src_delta.algebra.gen[g]
        x_term = repr_x(tr.src.algebra, x)
        mapped_term = _apply_transform_subst(tr, x_term)
        x_mapped = _eval_gen_term_in_algebra(tr.dst.algebra, mapped_term)
        x_mapped === nothing && throw(CQLException(
            "delta transform: cannot evaluate image of generator $g (term $mapped_term)"))
        dst_gen = get(dst_elem_to_gen, (e, x_mapped), nothing)
        dst_gen === nothing && throw(CQLException(
            "delta transform: no generator for element ($e, $x_mapped) in codomain delta instance"))
        new_gens[g] = CQLGen(dst_gen)
        src_to_dst_elem[g] = (e, x_mapped)
    end

    # Map attribute-derived Skolems: the labelled null observed at (e, x).att
    # maps to the value observed at (e, h(x)).att in the codomain delta.
    new_sks = Dict{Symbol,CQLTerm}()
    for (g, en) in src_delta.pres.gens
        elem = src_delta.algebra.gen[g]
        for (att, (att_en, _)) in m.src.atts
            att_en == en || continue
            val = eval_att(src_delta.algebra, att, elem)
            if val isa CQLSk && haskey(src_delta.pres.sks, val.sk) && !haskey(new_sks, val.sk)
                new_sks[val.sk] = eval_att(dst_delta.algebra, att, src_to_dst_elem[g])
            end
        end
    end
    for (s, _) in src_delta.pres.sks
        haskey(new_sks, s) || throw(CQLException(
            "delta transform: cannot map Skolem $s of domain delta instance"))
    end

    CQLTransform(src_delta, dst_delta, new_gens, new_sks)
end
