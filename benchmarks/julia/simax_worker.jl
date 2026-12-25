# Binary request/response worker. Julia owns the timer for each package call.
import FastPolynomialRoots
import PolynomialRoots
import LinearAlgebra
using Random

LinearAlgebra.BLAS.set_num_threads(1)
Random.seed!(281117)
solve(::Val{1}, c) = FastPolynomialRoots.rootsFastPolynomialRoots(c)
solve(::Val{2}, c) = PolynomialRoots.roots(c)

function trial(tag::Val{K}, c::Vector{T}) where {K,T}
    t = time_ns()
    try
        z = solve(tag, c)
        ns = time_ns() - t
        return ns, ComplexF64.(z)
    catch e
        e isa InterruptException && rethrow()
        ns = time_ns() - t
        println(stderr, "method $K threw ", typeof(e))
        return ns, ComplexF64[]
    end
end

function run(src, dst)
    for T in (Float64, ComplexF64), k in 1:2
        _, z = trial(Val(k), randn(T, 32))
        length(z) == 31 || error("Julia warmup failed")
    end
    println(dst, VERSION, " ", Base.pkgversion(FastPolynomialRoots), " ", Base.pkgversion(PolynomialRoots))
    flush(dst)
    while !eof(src)
        k = Int(read(src, Int32))
        n = Int(read(src, Int32))
        T = read(src, Int32) == 1 ? ComplexF64 : Float64
        c = read!(src, Vector{T}(undef, n+1))
        ns, z = trial(Val(k), c)
        println(dst, "\nROOTS-RESULT")
        write(dst, UInt64(ns), Int32(length(z)), z)
        flush(dst)
    end
end
run(stdin, stdout)
