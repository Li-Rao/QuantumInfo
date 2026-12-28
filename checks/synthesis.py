"""Tiny regression checks for the synthesis supplement. Python 3 and NumPy."""
import os
for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS"):
    os.environ[name] = "1"

from fractions import Fraction as F
from itertools import product
from math import pi, sqrt
import numpy as np


def norm(a):
    return np.linalg.norm(a, 2)


def adj(a):
    return a.conj().T


def scalar_checks():
    # The worst case in the determinant argument, with s=1.
    assert F(5, 8)*F(9, 8)**15 > 2
    assert 2*F(1, 128) == F(1, 64)
    for b in range(1, 101):
        J = 32*(b+1)
        denominator = 8192*(J+1)
        L = 2*(denominator-1).bit_length()
        assert 2**(L//2) >= denominator
        assert F(43*J+1, denominator) < F(1, 128)
        d = 2**b
        steps = 0
        while d > 1:
            s = max(1, d//16)
            assert 32*s >= d and s <= d-s
            d -= s
            steps += 1
        assert steps < J
    print("Exact rational/integer bounds and 100 schedules OK.")


def reflect(psi, gamma):
    # Apply both reflections explicitly to the input image.
    y = psi - 2*gamma@(adj(gamma)@psi)
    return 2*psi@(adj(psi)@y)-y


def preparation_checks():
    # A single random selector and two sign thresholds on eight-bit integers.
    p = 8
    q = 2**p
    h = np.ones(2*q)/sqrt(2*q)
    worst = 0.
    for j in range(73):
        phase = np.exp(2j*pi*j/73)
        signs = [np.where(np.arange(q) < round(q*(1+x)/2), 1., -1.)
                 for x in (phase.real, phase.imag)]
        # Work in the Hadamard basis, where the clean state is h.
        psi = (h*np.r_[signs[0], 1j*signs[1]])[:, None]
        worst = max(worst, norm(reflect(psi, h[:, None])-phase*h[:, None]))
    assert worst <= 24/q
    for d in range(1, 65):
        size = 1 << (d-1).bit_length()
        a = sqrt(size/(4*d))
        psi = np.r_[np.full(size, sqrt(1-a*a)), np.full(size, a)][:, None]/sqrt(size)
        # Good subspace projects onto the first d positions with flag one.
        y = psi.copy()
        y[size:size+d] *= -1
        out = 2*psi@(adj(psi)@y)-y
        ideal = np.zeros_like(psi)
        ideal[size:size+d] = 1/sqrt(d)
        assert norm(out-ideal) < 1e-13
    print(f"73 phase records, worst error {worst:.6g}. All 64 interval states OK.")


def fields(codes=(1, 4), L=3, g=64):
    # Nonnormal contracting block. The test cycle is intentionally small.
    a = np.diag([3/5, 5/13])
    s = np.diag([4/5, 12/13])
    p = np.array([[3/5, 4/5], [4j/5, -3j/5]])
    h = np.array([[1., 1.], [1., -1.]])/sqrt(2)
    A, B, C, D = h@a@h, -h@s, p@s@h, p@a
    v = np.block([[A, B], [C, D]])
    eye = np.eye(2)
    assert norm(adj(v)@v-np.eye(4)) < 1e-13
    assert norm(adj(D)@D-D@adj(D)) > .1
    e, r, f = [], [], []
    def series(W, H):
        block = H.copy()
        for _ in range(L-1):
            block = H + W@block
        return adj(np.vstack([eye, block]))
    for z in range(g):
        Z = np.diag(np.exp(2j*pi*z*np.array(codes)/g))
        X = np.linalg.solve(eye-D@Z, C)
        Fz = A+B@Z@X
        Y = np.linalg.solve(eye-adj(Z)@adj(D), adj(Z)@adj(B))
        assert norm(adj(Fz)@Fz-eye) < 1e-13
        assert norm(Fz@adj(np.vstack([eye, Z@X]))-adj(np.vstack([eye, Y]))@v) < 1e-13
        e.append(series(Z@D, Z@C))
        r.append(series(adj(Z)@adj(D), adj(Z)@adj(B)))
        f.append(Fz)
    e, r = np.array(e)/sqrt(g), np.array(r)/sqrt(g)
    diff = (np.array(f)@e-r@v).reshape(-1, 4)
    assert norm(diff) <= 2*norm(D)**L/(1-norm(D))
    return e, r


def weighted_checks():
    # Multisets of size <=3 use base-4 digits. Distinct from the empty sum.
    pairs = [(i, j) for i, j in product(range(4), repeat=2) if i+j <= 3]
    assert len({(i+4*j) % 64 for i, j in pairs}) == len(pairs)
    for T in fields():
        gram = adj(T.reshape(-1, 4))@T.reshape(-1, 4)
        spectrum = np.linalg.eigvalsh(gram)
        assert 1-.6**6-1e-12 <= spectrum.min() <= spectrum.max() <= 1+1e-12
        W = np.fft.fft(T, axis=0, norm="ortho").reshape(-1, 4)
        W[np.abs(W) < 1e-12] = 0
        count = np.count_nonzero(W, axis=1)
        assert 0 in count and 2 in count
        weights = (np.abs(W)**2).T@count/4
        assert .25 < max(weights) <= 1+1e-12
        P = np.zeros((W.size+4, 4), complex)
        Q = np.zeros((W.size+4, len(W)), complex)
        for i in range(4):
            P[i:W.size:4, i] = W[:, i]*np.sqrt(count)/2
            P[W.size+i, i] = sqrt(max(0, 1-weights[i]))
        for u in range(len(W)):
            support = np.flatnonzero(W[u]) if count[u] else np.array([0])
            Q[4*u+support, u] = 1/sqrt(len(support))
        assert norm(2*adj(Q)@P-W) < 1e-12
        actual = reflect(P, Q)
        assert norm(actual-Q@W) <= .6**6+1e-12
        assert norm(actual-Q@W-P@(np.eye(4)-adj(W)@W)) < 1e-12
        print("Gram eigenvalues", spectrum, "max weighted column squared norm", max(weights))
    # With all phases equal to 1, there is no separation even from frequency zero.
    bad = fields((0, 0))[0].reshape(-1, 4)
    assert np.linalg.matrix_rank(bad, tol=1e-12) == 2
    print("The collapsed frequency control has rank 2.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    scalar_checks()
    preparation_checks()
    weighted_checks()
    print("Synthesis examples passed.")
