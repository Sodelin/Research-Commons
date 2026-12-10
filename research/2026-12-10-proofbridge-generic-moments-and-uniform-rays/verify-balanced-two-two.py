#!/usr/bin/env python3
"""Exact closure of the balanced two-2:2 rows of a convex-separated 6:6 switch."""
from collections import Counter
from itertools import combinations
from math import gcd
from sympy import Matrix, Poly, QQ, factor_list, symbols, cancel, fraction, sympify
from sympy.polys.matrices import DomainMatrix

T, S = symbols("t s")
BASE_ROWS = (0, 1, 2, 3, 0, 1, 2, 3)
BASE_SIGN = (1, -1, 1, -1, -1, 1, -1, 1)
EDGE = (((0, 1), (6, 7)), ((1, 2), (5, 6)), ((2, 3), (4, 5)))
REM = [tuple(i for i in range(12) if all(i not in e for e in E)) for E in EDGE]


def partitions(labels, row, signed_mass, groups=None):
    if groups is None:
        groups = []
    if not labels:
        if 2 <= len(groups) <= 4 and all(
            len(g) >= 2 and sum(signed_mass[i] for i in g) == 0 for g in groups
        ):
            yield tuple(map(tuple, groups))
        return
    i, *tail = labels
    for g in groups:
        if all(row[j] != row[i] for j in g):
            g.append(i)
            yield from partitions(tail, row, signed_mass, groups)
            g.pop()
    if len(groups) < 4:
        groups.append([i])
        yield from partitions(tail, row, signed_mass, groups)
        groups.pop()


def systems():
    result = {}
    marginal = pairs = triples = configs = 0
    for p, q in combinations(range(4), 2):
        row = BASE_ROWS + (p, p, q, q)
        for h in (1, 2):
            for u in range(1, 7):
                for v in range(1, 7):
                    if gcd(h, gcd(u, v)) != 1:
                        continue
                    configs += 1
                    weight = tuple(h * s for s in BASE_SIGN) + (u, -u, v, -v)
                    options = []
                    for E, R in zip(EDGE, REM):
                        O = []
                        for g in partitions(R, row, weight):
                            pairset = set(E)
                            pairset.update(pair for b in g for pair in combinations(b, 2))
                            O.append((g, pairset))
                        marginal += len(O)
                        options.append(O)
                    for A, pA in options[0]:
                        for B, pB in options[1]:
                            if pA & pB:
                                continue
                            pairs += 1
                            for C, pC in options[2]:
                                if (pA | pB) & pC:
                                    continue
                                triples += 1
                                result.setdefault((row, A, B, C), []).append(weight)
    assert (configs, marginal, pairs, triples, len(result)) == (378, 912, 153, 78, 78)
    print("mass configs, marginal partitions, compatible pairs, compatible triples:", configs, marginal, pairs, triples)
    return result


def geom(z, t):
    a, b, c, h, *I = z
    x = (0, a, a+b, a+b+c)
    U = (h, h, h-b, h-b-t*c)
    L = (0, -t*a, -t*a-b, -t*a-b)
    return x, U, L, tuple(I)


def geometric_matrix(row, groups):
    V = symbols("a b c H z0 z1 z2 z3")
    x, U, L, I = geom(V, T)
    y = U + L + I
    E = []
    for s, gg in zip((0, 1, T), groups):
        proj = [y[i] + s*x[row[i]] for i in range(12)]
        for g in gg:
            for j in g[1:]:
                d = (proj[j]-proj[g[0]]).expand()
                E.append([d.coeff(v) for v in V])
    return Matrix(E)


def margins(z, row, t):
    x, U, L, I = geom(z, t)
    out = list(z[:3]) + [u-l for u, l in zip(U, L)]
    for r, y in zip(row[8:], I):
        out.extend((y-L[r], U[r]-y))
    return out


def orientation(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def in_hull(p, sign_set):
    for a, b in combinations(sign_set, 2):
        if orientation(a,b,p) == 0 and all(
            min(a[i],b[i]) <= p[i] <= max(a[i],b[i]) for i in range(2)
        ):
            return True
    for a,b,c in combinations(sign_set, 3):
        if orientation(a,b,c):
            signed = (orientation(a,b,p), orientation(b,c,p), orientation(c,a,p))
            if min(signed) >= 0 or max(signed) <= 0:
                return True
    return False


def verify_rational_line(K, row, alpha):
    k=K[0]
    if k[0] == 0:
        return False
    z = tuple(k/k[0])
    if min(margins(z, row, alpha)) <= 0 or z[4] == z[5] or z[6] == z[7]:
        return False
    x,U,L,I = geom(z, alpha)
    pts = [(x[r],y) for r,y in zip(row,U+L+I)]
    pos = [p for p,s in zip(pts,BASE_SIGN+(1,-1,1,-1)) if s>0]
    neg = [p for p,s in zip(pts,BASE_SIGN+(1,-1,1,-1)) if s<0]
    assert any(in_hull(p,pos) for p in neg) and any(in_hull(p,neg) for p in pos)
    return True


def strict_after(expr, var, lower):
    # A polynomial with nonnegative coefficients, not all zero, is positive at every u>0.
    u=symbols("u")
    a,b=fraction(cancel(sympify(expr).subs(var,u+lower)))
    aa,bb=Poly(a,u).all_coeffs(),Poly(b,u).all_coeffs()
    if bb[0]<0: aa,bb=[-z for z in aa],[-z for z in bb]
    assert min(aa)>=0 and max(aa)>0 and min(bb)>=0 and max(bb)>0


def chord(x0,x1,y0,y1,u):
    return sympify(y0*(x1-u)+y1*(u-x0))/sympify(x1-x0)


def middle_witness(z, t, var, lower):
    # G inner at row 1 between F lower vertex and the F chord U0--U2.
    # F inner at row 2 between G lower vertex and the G chord U1--U3.
    x,U,L,I = geom(z,t)
    for delta in (I[1]-L[1], chord(x[0],x[2],U[0],U[2],x[1])-I[1],
                  I[2]-L[2], chord(x[1],x[3],U[1],U[3],x[2])-I[2]):
        strict_after(delta,var,lower)


GENERIC = (
    (1,1,1,1,-1,1-T,1-T,-1),
    (1,1,1,T,-1,T-1,0,-T),
    (1,1,1,T-1,0,T-2,-2,-T),
)
SPECIAL_PLANES = (
    ((0,0,3,3), (1,S-2,1,2*S-2,S-2,S,0,-2), "outer"),
    ((0,0,3,3), (1,-4,1,S-4,S-2,-2,0,S), "impossible"),
    ((1,1,2,2), (1,S,1,2*S,S-2,S,0,-2), "middle1"),
    ((1,1,2,2), (1,2,1,S+4,0,S+2,S,-2), "middle2"),
)


def kernel_at(M, alpha):
    if alpha.is_Rational:
        return M.subs(T,alpha).nullspace()
    # Exact algebraic field arithmetic; no floating evaluation or sign approximations.
    F=QQ.algebraic_field(alpha)
    b=F.from_sympy(alpha)
    A=Matrix(M.rows,M.cols,lambda i,j: M[i,j].subs(T,0))
    B=Matrix(M.rows,M.cols,lambda i,j: M[i,j].coeff(T))
    D=[[F(int(A[i,j])) + F(int(B[i,j]))*b for j in range(M.cols)] for i in range(M.rows)]
    return [Matrix(v) for v in DomainMatrix(D,M.shape,F).nullspace().to_Matrix().tolist()]


def check():
    special_counts, guarded = Counter(), Counter()
    gen_counts, plane_counts = Counter(), Counter()
    for (row,*groups) in systems():
        M=geometric_matrix(row,groups)
        M5=M.subs(T,5)
        Rp=M5.T.rref()[1]
        generic_rank=len(Rp)
        if generic_rank < 8:
            assert generic_rank==7
            K=M.nullspace()
            assert len(K)==1
            if all(v==0 for v in K[0][:3]):
                gen_counts["collapsed x"]+=1
            else:
                assert row[8:] == (1,1,2,2)
                p=tuple(cancel(k/K[0][0]) for k in K[0])
                assert p in GENERIC
                assert all(cancel(z)==0 for z in M*Matrix(p))
                middle_witness(p,T,T,1)
                gen_counts[f"middle {1+GENERIC.index(p)}"]+=1
        else:
            gen_counts["full rank"]+=1
        Cp=M5[list(Rp),:].rref()[1]
        q=Poly(M.extract(Rp,Cp).det(method="domain-ge"),T)
        assert not q.is_zero
        for f,_ in factor_list(q)[1]:
            for alpha in f.real_roots(radicals=False):
                if not alpha>1:
                    continue
                K=kernel_at(M,alpha)
                d=len(K)
                special_counts[str(alpha),d]+=1
                if d==0:
                    continue
                assert alpha.is_Rational
                if d==1:
                    if verify_rational_line(K,row,alpha):
                        guarded[str(alpha)]+=1
                    continue
                assert alpha==2 and d==2
                N=M.subs(T,alpha)
                matched=[]
                for r,z,name in SPECIAL_PLANES:
                    if row[8:] == r and all(v==0 for v in N*Matrix(z)):
                        assert z[0]==1 and any(v.diff(S)!=0 for v in map(lambda a: Poly(a,S).as_expr(),z))
                        matched.append(name)
                        if name=="middle1":
                            # b=S>0.
                            middle_witness(z,alpha,S,0)
                        elif name=="middle2":
                            # At row 1, the interior F height 0 < U1=S+4.
                            middle_witness(z,alpha,S,-4)
                        elif name=="outer":
                            # b=S-2>0. Opposite interior heights are trapped by same-row segments.
                            x,U,L,I=geom(z,alpha)
                            for delta in (I[3]-L[3],I[2]-I[3],I[0]-L[0],I[1]-I[0]):
                                strict_after(Poly(delta,S).as_expr(),S,2)
                        else:
                            assert name=="impossible" and z[1]==-4
                assert len(matched)==1
                plane_counts[matched[0]]+=1
    assert gen_counts == {"full rank":71,"collapsed x":4,"middle 1":1,"middle 2":1,"middle 3":1}
    assert plane_counts == {"outer":1,"impossible":1,"middle1":1,"middle2":1}
    assert guarded == {"2":24,"3":2,"3/2":2}
    print("generic matrices:", dict(gen_counts))
    print("exceptional exact field checks by root and nullity:", sorted(special_counts.items()))
    print("strict rational one-dimensional geometry checks by root:", dict(guarded))
    print("two-dimensional charts:", dict(plane_counts))
    print("All balanced two-2:2 row geometries fail convex separation, both orientations.")


if __name__ == "__main__":
    check()
