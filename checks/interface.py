"""Exact small checks of the interfaces in Sections 4, 5 and Appendix A."""
from fractions import Fraction as F
from itertools import product


def masks():
    # Work in units of 1/4. The response is the -1 eigenstate of XOR.
    # H^{tensor 2} diag((-1)^f) H^{tensor 2} on the two-bit mask.
    indices = range(4)
    parity = [[bin(i & y).count("1") % 2 for y in indices] for i in indices]
    counts = [0, 0, 0]
    for f in product((0, 1), repeat=4):
        a = [[sum((-1) ** (parity[i ^ j][y] + f[y]) for y in indices)
              for j in indices] for i in indices]
        assert all(sum(a[i][k] * a[k][j] for k in indices) == 16 * (i == j)
                   for i in indices for j in indices)
        if sum(f) % 2:
            # Nonlinear truth table. A basis input spreads over all four masks.
            assert all(abs(entry) == 2 for row in a for entry in row)
            counts[2] += 1
        else:
            word = parity.index([bit ^ f[0] for bit in f])
            assert all(a[i][j] == (-1)**f[0] * 4 * (i == j ^ word)
                       for i in indices for j in indices)
            counts[f[0]] += 1
    assert counts == [4, 4, 8]
    print("16 mask tables are unitary: 4 XOR, 4 negative XOR, 8 mixing.")


def phases():
    # On a single ray the maps +1 and -1 induce the very same channel.
    # Coherent control makes the sign observable in the minus probability.
    assert [F((1-z)**2, 4) for z in (1, -1)] == [0, 1]
    # A clean column may be fixed while its orthogonal complement changes sign.
    # Inject a rational leakage amplitude before applying the inverse.
    x, y = F(9999, 10001), F(200, 10001)
    assert x*x + y*y == 1
    assert (x-1)**2 + y*y == (x-1)**2 + (-y)**2 == F(4, 10001)
    assert (y - (-y))**2 == 4*y*y
    print("Controlled sign and clean-column inverse checks OK.")


def bounds():
    # A deliberately small address width replaces the theorem's actual width.
    for n, s in product(range(1, 5), range(1, 6)):
        k = 2**n
        length = 3 * 2**s + k
        width = (k*length-1).bit_length()
        offsets = {j * length + tag * 2**s + i
                   for j in range(k) for tag in range(3) for i in range(2**s)}
        assert len(offsets) == 3*k*2**s
        check = {j*length + 3*2**s + i for j in range(k) for i in range(k)}
        assert offsets.isdisjoint(check)
        assert offsets | check == set(range(k*length))
        assert 2**(width-1) < k*length <= 2**width
    error = 3 * 2 * F(1, 128)
    assert F(3, 4) * (1 - error) == F(183, 256) > F(2, 3)
    assert F(3, 4) * (F(1, 3) + error) == F(73, 256) < F(1, 3)
    print("20 toy layouts and both acceptance margins OK.")
    for b in range(1, 101):
        j = 32 * (b + 1)
        denominator = 8192 * (j + 1)
        a = (denominator - 1).bit_length()
        delta = F(1, 2**a)
        length = 2*a
        assert 2**(a-1) < denominator <= 2**a
        assert F(1, 2)**(length // 2) == delta
        # 1/sqrt(2) < 71/100, so bound the geometric tails rationally.
        assert F(1, 2) < F(71, 100)**2
        assert 2*delta**2 + 34*delta + 2*delta/F(29, 100) <= 43*delta
        assert (43*j + 1)*delta < F(1, 128)
    print("100 dyadic precision and recursion budgets OK.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    masks()
    phases()
    bounds()
