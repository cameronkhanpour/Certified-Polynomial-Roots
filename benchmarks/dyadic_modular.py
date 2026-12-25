"""Optional binary64 modular selector.

A degree-preserving reduction is a proof of simplicity for the actual
binary64 proposal. Only a successful new product test on the original
input can accept its numerical roots. The general integer restart makes
no assumption about this selector or its iteration.
"""
from dataclasses import dataclass
import math

import numpy as np
from flint import nmod_poly

from finite_charts import _PRIME, _residue
from five_stage import FiveStageResult
from packed_check import CheckedFailure


@dataclass(slots=True)
class ModularProposal:
    endpoint: int
    before: complex
    after: complex
    embedding: int
    trials: int


def choose(a, bits):
    """Change one component at an endpoint on a short representable grid.

    The opposite endpoint and the entire interior stay fixed. Stop at the
    first square-free image, or decline. a has no exact origin factors.
    """
    n = len(a)-1
    if not 1 <= bits <= 51 or n < 1 or n > min(4096,16*(bits+128+n.bit_length())):
        return None
    if not a[0] or not a[n] or not np.all(np.isfinite(a)):
        return None
    parts = [(_residue(c.real),_residue(c.imag)) for c in a]
    tries = 0
    for imag in (256,-256):
        terms = [(x+imag*y)%_PRIME for x,y in parts]
        for k in (0,n):
            if not terms[n-k]:
                continue
            v = complex(a[k])
            change_real = abs(v.real) >= abs(v.imag)
            x = v.real if change_real else v.imag
            # Binary scaling of the exact difference is checked below.
            y = x-math.ldexp(x,-bits-3)
            if y == x:
                y = math.nextafter(x,0.)
            for _ in range(min(8,n)):
                if not y or abs(x-y)*2.**(bits+2) > abs(x):
                    break
                w = complex(y,v.imag) if change_real else complex(v.real,y)
                image = (_residue(w.real)+imag*_residue(w.imag))%_PRIME
                if image:
                    row = terms.copy()
                    row[k] = image
                    f = nmod_poly(row,_PRIME)
                    tries += 1
                    if f.degree()==n and f.gcd(f.derivative()).degree()==0:
                        return ModularProposal(k,v,w,imag,tries)
                y = math.nextafter(y,0.)
    return None


def attempt(verifier, a, bits):
    """One native solve on a proved-simple proposal. Return None on a miss."""
    a = np.asarray(a,dtype=complex if np.iscomplexobj(a) else float)
    if (a.ndim != 1 or len(a)<2 or not a[-1] or not np.all(np.isfinite(a))
            or not isinstance(bits,int) or not 1 <= bits <= 1074):
        raise ValueError("expected a finite polynomial of positive degree and 1 to 1074 bits")
    k = int(np.flatnonzero(a)[0])
    choice = choose(a[k:],bits)
    if choice is None:
        return None
    q = a.copy()
    j = k+choice.endpoint
    q[j] = choice.after if np.iscomplexobj(q) else choice.after.real
    tol = math.ldexp(1.,-bits)
    try:
        z,_,_ = verifier.solve(q,max(tol,1.e-10))
        nb,eb,path = verifier.check(a,z,tol)
    except CheckedFailure as exc:
        if exc.status == -1:
            raise
        return None
    except ArithmeticError:
        return None
    if not (nb <= tol and eb <= tol):
        return None
    # The optional forward result on q cannot be transferred to a.
    return FiveStageResult(z,nb,eb,"accelerated","modular-"+path,choice)
