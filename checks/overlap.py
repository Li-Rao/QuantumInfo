"""Independent exact checks of hypotheses and boundary failures, Python 3."""
from fractions import Fraction as Q
from itertools import product, permutations, combinations
from math import comb, prod


def signed_or_example():
    # A Boolean block has 32 bits. YES=all ones, NO has weight 0,16,31.
    # Uniform layers integrate a squarefree monomial of order i as (w)_i/(32)_i.
    n = 32
    support = (0, 16, 31)
    w = {j: prod(Q(n-h, j-h) for h in support if j != h) for j in support}
    assert w == {0: Q(1,31), 16: Q(-2,15), 31: Q(512,465)}
    assert sum(map(abs, w.values())) == Q(19,15) < Q(13,10)
    a = sum(max(c, 0) for c in w.values())
    mu = {j: max(Q(0), c)/a for j,c in w.items()}
    lam = {j: max(Q(0), -c)+(2-a)*mu[j] for j,c in w.items()}
    for m in (mu,lam):
        assert min(m.values()) >= 0 and sum(m.values()) == 1
    def moment(m, order):
        return sum(c*Q(comb(j, order),comb(n, order)) for j,c in m.items())
    # Counting by symmetry covers all monomials of degree <= 2 on the full cubes.
    for i in range(3):
        assert moment(w,i) == 1
        assert (1+moment(lam,i))/2 == moment(mu,i)
    assert moment(w,3) != 1
    for blocks in (2,3,4):
        odd = [z for z in product((0,1), repeat=blocks) if sum(z)%2]
        tested = 0
        for powers in product(range(3), repeat=blocks):
            if sum(powers)>2:
                continue
            no = prod(moment(mu,i) for i in powers)
            yes = sum(prod(Q(1) if b else moment(lam,i)
                           for i,b in zip(powers,z)) for z in odd)/Q(len(odd))
            if blocks == 2 and powers == (1,1):
                assert yes-no == Q(-1,289)
                print("K=t=2: cross-moment discrepancy", yes-no)
            else:
                assert yes == no
            tested += prod(comb(n,i) for i in powers)
        assert tested == sum(comb(n*blocks,i) for i in range(3))
        if blocks>2:
            print("K=%d: %d Boolean monomials matched by layer symmetry" % (blocks,tested))
    # K=2 even has a sign separator of degree two on the full promise.
    for a,b in product(support+(n,), repeat=2):
        assert (Q(1,2)-(n-a)*(n-b)>0) == (a==n or b==n)


def antisymmetric_square():
    # Direct d=4,5 pure states with Gaussian integer coefficients.
    # Computes the 24-term antisymmetrizer and the reduced density formula separately.
    def conj(z):
        return (z[0],-z[1])
    def add(x,y):
        return x[0]+y[0], x[1]+y[1]
    def mul(x,y):
        return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]
    def total(terms):
        return tuple(map(sum,zip(*terms)))
    def sq(z):
        return z[0]**2+z[1]**2
    perms = [(p, (-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2)))
             for p in permutations(range(4))]
    def amp(m,i,j,k,l):
        return mul(m[0][i,j],m[1][k,l])
    for d in (4,5):
        labels = list(product(range(d),repeat=2))
        def twoform(t):
            return {(i,j):((i-j)*(i+j+t+1), (i-j)*(i*j+2*t+1)) for i,j in labels}
        def reduced(m):
            return {(i,j):total(mul(m[i,k],conj(m[j,k])) for k in range(d))
                    for i,j in labels}
        for seed in range(3):
            a=twoform(seed)
            b=twoform(seed+3)
            # Add independent coefficients so that decomposable cases do not dominate.
            for vec,i,j in ((a,0,1),(b,2,3)):
                vec[i,j]=add(vec[i,j],(7,3))
                vec[j,i]=add(vec[j,i],(-7,-3))
            ar,br=reduced(a),reduced(b)
            norm=prod(sum(sq(v) for v in m.values()) for m in (a,b))
            inner=total(mul(conj(a[x]),b[x]) for x in labels)
            trace=total(mul(ar[i,j],br[j,i]) for i,j in labels)
            assert trace[1]==0
            formula=Q(norm+sq(inner)-4*trace[0],6*norm)
            num=0
            for row in product(range(d),repeat=4):
                z=total(mul((sgn,0),amp((a,b),*(row[i] for i in p))) for p,sgn in perms)
                num+=sq(z)
            assert 0 < formula == Q(num,24**2*norm) <= Q(1,3)
    print("Complex two-forms: all 6 exact overlap calculations agree")


def central_characters():
    # SU(N) two-factor example. Centers have discrete frequencies modulo N.
    for n in (16,20,64,100):
        ell=n//2-1
        # The center character (-1)^j has frequency N/2.
        assert n//2 not in {i % n for i in range(-ell,ell+1)}
        # On U(N), determinant on the scalar circle has frequency n.
        assert n > ell
    print("Center frequency obstructions checked for 4 sample sizes")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions (do not use -O).")
    signed_or_example()
    antisymmetric_square()
    central_characters()
