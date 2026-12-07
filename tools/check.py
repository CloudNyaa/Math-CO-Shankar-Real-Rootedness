"""Exact computational checks for a proof of Shankar's Conjecture 9.1.

Python 3.8+, standard library only.  The finite Sturm checks for 3 <= k <= 11
complete the exceptional cases in the original analytic proof for k >= 12.
The revised manuscript covers k >= 6 analytically. DP comparisons are
diagnostic checks, not a proof for general k.
"""
from fractions import Fraction as F
from math import comb


def C(n, r):
    return comb(n, r) if 0 <= r <= n else 0


def coefficients(k):
    return [C(2*k-2, d)*C(k, d)
            - 2*C(2*k-2, d-1)*C(k, d+1)
            + C(2*k-2, d-2)*C(k, d+2)
            for d in range(k+1)]


def dp(k):
    # a_j counts the non-2 letters preceding the j-th 2.
    # j <= a_j <= j+k-1; a_j is nondecreasing.
    # Each new occupied gap other than gap k contributes one descent.
    zero = [0]*(k+1)
    old = {0: [1]+[0]*k}
    for j in range(1, k+1):
        new, acc = {}, zero[:]
        for t in range(j+k):
            prev = old.get(t, zero)
            if t >= j:
                term = acc if t == k else [0]+acc[:-1]
                new[t] = [a+b for a,b in zip(prev, term)]
            acc = [a+b for a,b in zip(acc, prev)]
        old = new
    return [sum(p[i] for p in old.values()) for i in range(k+1)]


def brute(k):
    out = [0]*(k+1)
    def visit(a,b,c,last,d):
        if a == b == c == k:
            out[d] += 1
            return
        if a < k:
            visit(a+1,b,c,1,d+(last>1))
        if b < a:
            visit(a,b+1,c,2,d+(last>2))
        if a == k and c < b:
            visit(a,b,c+1,3,d)
    visit(0,0,0,0,0)
    return out


def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def remainder(p,q):
    p = p[:]
    while p and len(p) >= len(q):
        shift = len(p)-len(q)
        a = p[-1]/q[-1]
        for i,b in enumerate(q):
            p[i+shift] -= a*b
        trim(p)
    return p


def sturm(p):
    p = trim(list(map(F,p)))
    q = trim([i*p[i] for i in range(1,len(p))])
    seq = [p]
    if q:
        seq.append(q)
    while q:
        r = [-v for v in remainder(p,q)]
        if not r:
            break
        seq.append(r)
        p,q = q,r
    return seq


def sign(v):
    return (v>0)-(v<0)


def variations(a):
    a = [x for x in a if x]
    return sum(x!=y for x,y in zip(a,a[1:]))


def fmt(a):
    return ''.join({-1:'-',0:'0',1:'+'}[i] for i in a)


if __name__ == '__main__':
    for k in range(1,7):
        assert brute(k) == coefficients(k), k
    for k in range(1,41):
        q=coefficients(k)
        assert dp(k) == q, k
        A=k*k-k+4; b=3*k*k-13*k+2; c=8*k*k-4*k
        D=2*k*(2*k-1)*(k+1)*(k+2)
        for d in range(k+1):
            assert D*q[d] == C(2*k,d)*C(k+2,d+2)*(A*d*d+b*d+c)
    print('Direct enumeration (k=1..6), DP and coefficient identities (k=1..40): PASS')
    assert trim(coefficients(1)) == [1]
    assert coefficients(2) == [1,2,1]
    print('k=1: constant; k=2: (1+x)^2')
    print('k  signs at -infinity  signs at 0  V(-infinity)-V(0)')
    for k in range(3,12):
        seq=sturm(coefficients(k))
        left=[sign(q[-1])*(-1)**(len(q)-1) for q in seq]
        right=[sign(q[0]) for q in seq]
        n=variations(left)-variations(right)
        assert n==k and len(seq[-1])==1, (k,n)
        print(f'{k:2} {fmt(left):18} {fmt(right):12} {n}')
    print('All finite exceptional cases certified by exact rational arithmetic.')
