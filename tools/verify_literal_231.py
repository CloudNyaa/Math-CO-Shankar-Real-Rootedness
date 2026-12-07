"""Independent finite audit of the literal 231-avoidance definition.

Enumerates ALL multiset words for k=1..5, without pruning by ballot
conditions or by the no-3-before-1 condition. Uses exact arithmetic.
This is a diagnostic, not a proof for unbounded k.
"""
from fractions import Fraction
from math import comb


def choose(n, d):
    return comb(n, d) if 0 <= d <= n else 0


def coefficient(k, d):
    return (choose(2*k-2, d)*choose(k, d)
            - 2*choose(2*k-2, d-1)*choose(k, d+1)
            + choose(2*k-2, d-2)*choose(k, d+2))


def multiset_words(k):
    word = [0]*(3*k)
    remaining = [k]*3

    def visit(t):
        if t == len(word):
            yield word
            return
        for i in range(3):
            if remaining[i]:
                remaining[i] -= 1
                word[t] = i+1
                yield from visit(t+1)
                remaining[i] += 1

    yield from visit(0)


def lattice(w):
    a = b = c = 0
    for x in w:
        a += x == 1
        b += x == 2
        c += x == 3
        if a < b or b < c:
            return False
    return True


def contains231(w):
    return any(w[i] == 2 and w[j] == 3 and w[l] == 1
               for j in range(len(w)) if w[j] == 3
               for l in range(j+1, len(w)) if w[l] == 1
               for i in range(j))


def no3before1(w):
    return not any(w[j] == 3 and w[l] == 1
                   for j in range(len(w)) for l in range(j+1, len(w)))


def main():
    for k in range(1, 6):
        all_count = lattice_count = valid_count = 0
        counts = [0]*(3*k)
        for w in multiset_words(k):
            all_count += 1
            if not lattice(w):
                continue
            lattice_count += 1
            avoid = not contains231(w)
            assert avoid == no3before1(w), (k, w)
            if avoid:
                valid_count += 1
                counts[sum(a > b for a, b in zip(w, w[1:]))] += 1
        assert all_count == comb(3*k, k)*comb(2*k, k)
        assert counts == [coefficient(k, d) for d in range(3*k)]
        print(f'k={k}: all={all_count}, lattice={lattice_count}, valid={valid_count}, coefficients={counts[:k+1]}')
    samples = {
        3: [0, Fraction(-1,3), -1, -2],
        4: [0, Fraction(-1,4), Fraction(-1,2), -1, -3],
        5: [0, Fraction(-1,6), Fraction(-1,3), Fraction(-1,2), -2, -3],
    }
    for k, xs in samples.items():
        values = [sum(coefficient(k,d)*Fraction(x)**d for d in range(k+1)) for x in xs]
        assert all((-1)**i*v > 0 for i,v in enumerate(values))
        print(f'k={k}: exact sign samples = {[str(v) for v in values]}')
    print('Literal 231 and exact sign diagnostic passed (finite cases only).')


if __name__ == '__main__':
    main()
