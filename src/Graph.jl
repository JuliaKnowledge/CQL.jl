"""
Simple graph with topological sort for dependency resolution.
"""

struct SimpleGraph{T}
    vertices::Vector{T}
    edges::Vector{Tuple{T,T}}
end

"""Get outbound edges from a vertex."""
function outbound(v, g::SimpleGraph)
    [(s, t) for (s, t) in g.edges if s == v]
end

"""Get inbound edges to a vertex."""
function inbound(v, g::SimpleGraph)
    [(s, t) for (s, t) in g.edges if t == v]
end

"""Remove an edge from the graph."""
function remove_edge(g::SimpleGraph{T}, e::Tuple{T,T}) where T
    SimpleGraph(g.vertices, filter(!=(e), g.edges))
end

"""Topological sort. Returns sorted vertices or throws on cycle."""
function tsort(g::SimpleGraph{T}) where T
    # Deduplicate: callers may register the same dependency edge more than
    # once, which must not make a vertex appear twice in the result
    verts = unique(g.vertices)
    edges = unique(g.edges)

    indeg = Dict{T,Int}(v => 0 for v in verts)
    out = Dict{T,Vector{T}}(v => T[] for v in verts)
    for (s, t) in edges
        push!(out[s], t)
        indeg[t] += 1
    end

    queue = [v for v in verts if indeg[v] == 0]
    result = T[]
    while !isempty(queue)
        n = popfirst!(queue)
        push!(result, n)
        for m in out[n]
            indeg[m] -= 1
            indeg[m] == 0 && push!(queue, m)
        end
    end

    if length(result) != length(verts)
        throw(CQLException("There is at least one cycle in the graph."))
    end

    result
end
