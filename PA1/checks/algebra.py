"""Small deterministic consistency tests. No dependencies or floating point."""
from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import comb, prod


def cycles(perm):
    seen = set()
    count = 0
    for i in range(len(perm)):
        if i not in seen:
            count += 1
            while i not in seen:
                seen.add(i)
                i = perm[i]
    return count


def sign(perm):
    inv = sum(x > y for i, x in enumerate(perm) for y in perm[i + 1:])
    return (-1)**inv


def antisymmetry():
    # Compute signs by inversions, traces by cycles. Two independent computations.
    s4 = [(p, sign(p)) for p in permutations(range(4))]
    terms = 0
    for r in (1, 2, 3):
        identity = tuple(range(r))
        pairs = list(product(permutations(range(r)), repeat=2))
        if r == 3:
            pairs = [(identity, identity), ((1, 2, 0), (1, 0, 2))]
        for left, right in pairs:
            gamma = tuple(4*side[j]+h for j in range(r)
                          for h, side in enumerate((left, left, right, right)))
            coeff = [0]*(4*r+1)
            for terms4 in product(s4, repeat=r):
                p = tuple(gamma[4*j+i] for j, (perm, _) in enumerate(terms4)
                          for i in perm)
                c = cycles(p)
                sgn = prod(e for _, e in terms4)
                assert sgn*(-1)**c == 1
                coeff[c] += sgn
                terms += 1
            def evaluate(d):
                return F(sum(v*d**i for i, v in enumerate(coeff)), 24**r)
            assert evaluate(-1) == 1
            if left == right == identity:
                for d in range(4, 9):
                    assert evaluate(d) == comb(d, 4)**r
            if r == 2 and left == right:
                assert evaluate(6) == comb(6, 4)**cycles(left)
    print("Antisymmetrizer: %d signed trace terms, d=-1 and rank tests OK" % terms)


def interval_counts():
    count = 0
    for n in range(2, 37):
        for k in range(1, n//2 + 1):
            for i in range(1, n):
                occurrences = sum(p <= i < p + k for p in range(1, n-k+1))
                assert occurrences == min(i, n-i, k)
                count += 1
    print("Weyl dimension estimate: %d interval counts OK" % count)


def subsets(items, degree):
    return [frozenset(s) for j in range(degree+1) for s in combinations(items, j)]


def mobius():
    b, t = 8, 3
    small = subsets(range(b), t)
    # Test every delta function on the ball as a basis of possible data.
    for u in small:
        coeff = {s: (-1)**(len(s)-len(u)) for s in small if u <= s}
        for v in small:
            assert sum(c for s, c in coeff.items() if s <= v) == int(u == v)
    assert sum(2**j*comb(b, j) for j in range(t+1)) <= (1+2*b)**t
    print("Boolean inversion: %d basis functions on the radius-%d ball OK" % (len(small), t))


def scaled_restriction():
    # Extremal ball data saturate every individual coefficient bound.
    b = 6
    data = subsets(range(3), 3)
    aux = subsets(range(3, b), 3)
    count = 0
    for t in range(b + 1):
        ball = subsets(range(b), t)
        for scale in (F(0), F(1), F(1, 2**1000)):
            values = {s: (-1)**len(s) * scale for s in ball}
            coeff = {s: sum((-1)**(len(s)-len(u)) * values[u]
                            for u in ball if u <= s) for s in ball}
            assert all(c == (-2)**len(s) * scale for s, c in coeff.items())
            total = sum(map(abs, coeff.values()))
            assert total <= scale * (1 + 2*b)**t
            for a in aux:
                # Set the last three bits to the indicator of a, merging terms.
                reduced = {v: sum(coeff.get(v | w, 0) for w in aux if w <= a)
                           for v in data}
                assert sum(map(abs, reduced.values())) <= total
                for x in data:
                    actual = sum(reduced[v] for v in data if v <= x)
                    expected = scale * sum(comb(len(x | a), j)*(-2)**j
                                           for j in range(t + 1))
                    assert actual == expected
                    count += 1
    print("Scaled restriction: %d exact evaluations including 0 and 2^-1000 OK" % count)


def composition():
    # A concrete signed representation for moments of orders 0,1,2.
    nodes = (4, 128, 512)
    w = {x: prod(F(-1-y, x-y) for y in nodes if y != x) for x in nodes}
    assert sum(w.values()) == 1 and sum(map(abs, w.values())) <= F(13, 10)
    a = sum(max(0, v) for v in w.values())
    mu = {x: max(F(0), v)/a for x, v in w.items()}
    lam = {x: max(F(0), -v)+(2-a)*mu[x] for x, v in w.items()}
    assert min(lam.values()) >= 0 and sum(lam.values()) == 1
    def moment(p, r):
        return sum(weight*x**r for x, weight in p.items())
    # Test all supports of size <=2 on 5 positions, including repeated powers.
    k = 5
    odd = [z for z in product((0, 1), repeat=k) if sum(z)%2]
    count = 0
    for exps in product(range(3), repeat=k):
        if sum(exps)>2:
            continue
        no = prod(moment(mu, j) for j in exps)
        yes = sum(prod((-1)**j if bit else moment(lam, j)
                       for bit, j in zip(z, exps)) for z in odd)/F(len(odd))
        assert yes == no
        count += 1
    for s in subsets(range(k), k-1):
        for pattern in product((0, 1), repeat=len(s)):
            assert sum(tuple(z[i] for i in sorted(s)) == pattern for z in odd) == 2**(k-len(s)-1)
    print("OR composition: %d moments and every proper parity marginal OK" % count)


def finite_convolution():
    # Check factor order on the noncommutative group S3 using point masses.
    group = list(permutations(range(3)))
    def mult(a, b):
        return tuple(a[i] for i in b)
    def inv(a):
        return tuple(a.index(i) for i in range(3))
    for x, y, u in product(group, repeat=3):
        z = mult(inv(y), mult(inv(x), u))
        assert mult(mult(x, y), z) == u
    print("Factor order: all 216 triples in S3 OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active.")
    finite_convolution()
    interval_counts()
    mobius()
    scaled_restriction()
    antisymmetry()
    composition()
    assert F(3, 4)*(1-F(3, 64)) == F(183, 256) > F(2, 3)
    assert F(3, 4)*(F(1, 3)+F(3, 64)) == F(73, 256) < F(1, 3)
    assert F(11, 10)/(1-F(10, 256)) <= F(6, 5)
    print("Verifier probabilities and Markov bound OK")
