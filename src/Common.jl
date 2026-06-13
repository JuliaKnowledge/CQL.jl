"""
Common types and utilities for CQL.
"""

"""CQL expression kinds for dependency tracking."""
@enum Kind begin
    TYPESIDE
    SCHEMA
    INSTANCE
    MAPPING
    TRANSFORM
    QUERY
    COMMAND
    GRAPH
    COMMENT
    SCHEMA_COLIMIT
    CONSTRAINTS
end

"""Base exception type for CQL errors."""
struct CQLException <: Exception
    msg::String
end
Base.showerror(io::IO, e::CQLException) = print(io, "CQLError: ", e.msg)

"""Convert a list of pairs to a Dict, erroring on duplicate keys."""
function to_dict_safely(pairs)
    d = Dict{typeof(first(first(pairs))), typeof(last(first(pairs)))}()
    for (k, v) in pairs
        if haskey(d, k)
            throw(CQLException("Duplicate binding: $k"))
        end
        d[k] = v
    end
    d
end

function to_dict_safely(pairs::Vector{Tuple{K,V}}) where {K,V}
    d = Dict{K,V}()
    for (k, v) in pairs
        if haskey(d, k)
            throw(CQLException("Duplicate binding: $k"))
        end
        d[k] = v
    end
    d
end

function to_dict_safely(pairs::Vector{Pair{K,V}}) where {K,V}
    d = Dict{K,V}()
    for (k, v) in pairs
        if haskey(d, k)
            throw(CQLException("Duplicate binding: $k"))
        end
        d[k] = v
    end
    d
end

function to_dict_safely(pairs::Vector{Any})
    isempty(pairs) && return Dict{Symbol,Any}()
    d = Dict{Any,Any}()
    for (k, v) in pairs
        if haskey(d, k)
            throw(CQLException("Duplicate binding: $k"))
        end
        d[k] = v
    end
    d
end

"""Either type - used for ty+en sort distinction."""
struct Left{T}
    val::T
end

struct Right{T}
    val::T
end

const Either{L,R} = Union{Left{L}, Right{R}}

is_left(::Left) = true
is_left(::Right) = false
is_right(::Left) = false
is_right(::Right) = true

get_left(x::Left) = x.val
get_right(x::Right) = x.val

Base.:(==)(a::Left, b::Left) = a.val == b.val
Base.:(==)(a::Right, b::Right) = a.val == b.val
Base.:(==)(::Left, ::Right) = false
Base.:(==)(::Right, ::Left) = false
Base.hash(x::Left, h::UInt) = hash(x.val, hash(0x4c656674, h))  # "Left" tag
Base.hash(x::Right, h::UInt) = hash(x.val, hash(0x52696768, h))  # "Right" tag
Base.show(io::IO, x::Left) = print(io, "Left(", x.val, ")")
Base.show(io::IO, x::Right) = print(io, "Right(", x.val, ")")
