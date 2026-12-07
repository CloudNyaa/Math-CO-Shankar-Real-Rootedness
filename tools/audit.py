"""Independent arithmetic audit of Shankar Conjecture 9.1 (arXiv:2608.30002).

Python 3.9+, standard library only. No floating-point arithmetic.
The finite sign certificates also cover the exceptional cases in the
original proof for k >= 12. The revised paper handles k >= 6 analytically.
The DP checks are diagnostics, not a general proof.
"""
from functools import lru_cache
from math import comb


def C(n, r):
    return comb(n, r) if 0 <= r <= n else 0


def explicit(k):
    return tuple(C(2*k-2,d)*C(k,d)
                 - 2*C(2*k-2,d-1)*C(k,d+1)
                 + C(2*k-2,d-2)*C(k,d+2)
                 for d in range(k+1))


def word_dp(k):
    """Count directly from legal prefixes, not from the proposed formula."""
    @lru_cache(None)
    def go(a,b,c,last):
        if (a,b,c) == (k,k,k):
            return (1,) + (0,)*k
        out = [0]*(k+1)
        options = ((1,a<k,(a+1,b,c)), (2,b<a,(a,b+1,c)),
                   (3,a==k and c<b,(a,b,c+1)))
        for nxt,legal,counts in options:
            if legal:
                q = go(*counts,nxt)
                shift = int(last > nxt)
                assert all(v == 0 for v in q[k+1-shift:])
                for d in range(k+1-shift):
                    out[d+shift] += q[d]
        return tuple(out)
    return go(0,0,0,0)


# For each k, increasing integers j with alternating signs at t=j/32.
CERTIFICATES = {
    3: [0,8,11,21],
    4: [0,5,7,14,22],
    5: [0,3,5,10,17,24],
    6: [0,2,4,7,13,18,24],
    7: [0,2,3,6,10,15,20,25],
    8: [0,2,3,5,8,12,16,21,25],
    9: [0,1,2,4,6,10,13,17,21,26],
    10: [0,1,2,3,5,8,11,15,18,22,26],
    11: [0,1,2,3,5,7,10,13,16,19,23,26],
}


def integer_eval(k, j):
    # Equals (32-j)^k * B_k(-j/(32-j)).
    return sum(b*(-j)**d*(32-j)**(k-d)
               for d,b in enumerate(explicit(k)))


def main():
    for k in range(1,41):
        p = explicit(k)
        assert word_dp(k) == p, k
        assert sum(p) == C(3*k,k)-2*C(3*k,k-1)+C(3*k,k-2), k
    print('Direct legal-prefix DP and total counts, k=1..40: PASS')
    assert explicit(1) == (1,0)
    assert explicit(2) == (1,2,1)
    print('k=1,2: PASS')
    for k,js in CERTIFICATES.items():
        assert len(js) == k+1 and js == sorted(set(js))
        assert all(0 <= j < 32 for j in js)
        assert explicit(k)[-1] > 0
        for i,j in enumerate(js):
            assert (-1)**i*integer_eval(k,j) > 0, (k,i,j)
        print(f'k={k:2}: {k} distinct negative roots certified; j={js}')
    print('All finite cases certified by exact integer signs.')


if __name__ == '__main__':
    main()
