"""Exact characteristic-0 certificates for the v24 rational, Hecke, and
polynomial-curve obstructions in Paper 1:

1. Complete classification of all real-defined (in particular Q-defined)
   genus-0 curves of Gaussian degree d <= 4 on the signed four-distance surface
   (across all h_inf <= 4):
   - d = 3: pole configurations (1,2,0)-(1,0,2) and (1,1,1)-(1,1,1);
   - d = 4, Q_z = Q_w: universal (X,Y) theorem for M=(2,2,2,2), M=(2,2,2,0),
     and cross-ratio disjointness for M=(2,2,0,0);
   - d = 4, Q_z != Q_w: (2,2,0)-(2,0,2) Laurent ODE, Type I in Q(d),
     Type II(b) via invariant I(p) and minimal polynomial, Type II(a)
     Cases A, B, C (exact Q(sqrt(2)) bidegree-(2,2) classification and
     deg X = 1 audit).
2. Universal Hecke (2,4,inf) rigidity in Gamma_0(2)^+ mod p^2 (p = 3, 5, 7)
   and complete exclusion of all real (g = 0, h_inf = 3) curves of Gaussian
   degree d <= 6 across all pole configurations.
3. Complete exclusion of all real polynomial parabolas (m = 2) and polynomial
   cubics (m = 3, smooth, cuspidal, or nodal) lifting to g(C) <= 1.

All computations execute in exact characteristic 0 (SymPy and PARI/GP).
"""

import subprocess
import sympy as sp


def run_gp(script: str, label: str) -> str:
    out = subprocess.check_output(
        ['gp', '-q', '-f'],
        input=script,
        text=True,
        stderr=subprocess.STDOUT,
    )
    bad = [ln for ln in out.splitlines() if '***' in ln and 'Warning:' not in ln]
    assert not bad, f'PARI/GP error in {label}:\n' + '\n'.join(bad) + '\n' + out
    return out


def verify_real_g0_deg_le_4():
    print('=== [1] Real g = 0 curves of Gaussian degree d <= 4 (all h_inf) ===')
    t, a, b, c, d, s = sp.symbols('t a b c d s', real=True)

    # d = 3, p = q = (1, 1, 1) via Weierstrass (X, Y): X = t, Y = t/(c*t + 1)
    X3, Y3 = t, t / (c * t + 1)
    A3 = sp.expand(sp.cancel((X3 * Y3 - 1) * (X3 + Y3) * (c * t + 1)**2 / t))
    B3 = sp.expand(sp.cancel(4 * X3 * Y3 * (c * t + 1)**2 / t))
    Q3 = sp.expand(sp.cancel((Y3 - X3) * (X3 * Y3 + 1) * (c * t + 1)**2 / t))
    d2_3 = sp.discriminant(sp.Poly(sp.expand(A3 + sp.I * (B3 - Q3)), t))
    d3_3 = sp.discriminant(sp.Poly(sp.expand(A3 + sp.I * (B3 + Q3)), t))
    assert sp.factor(d2_3) == 4 * c**2 * (c**4 + 8 * c**3 + 20 * c**2 - 24 * c - 8)
    assert sp.factor(d3_3) == 4 * c**2 * (c**4 - 8 * c**3 + 20 * c**2 + 24 * c - 8)
    assert sp.gcd(c**4 + 8 * c**3 + 20 * c**2 - 24 * c - 8, c**4 - 8 * c**3 + 20 * c**2 + 24 * c - 8) == 1

    # d = 4, Q_z = Q_w: universal (X, Y) parametrization
    N, D = a * t + b, c * t + d
    A = sp.expand((t * N - D) * (t * D + N))
    B = sp.expand(4 * t * N * D)
    Q = sp.expand((N - t * D) * (t * N + D))
    assert sp.expand((A - Q)**2 + B**2 - 4 * (t**2 + 1)**2 * N**2 * D**2) == 0
    assert sp.expand((A + Q)**2 + B**2 - 4 * t**2 * (N**2 + D**2)**2) == 0

    # M = (2,2,2,2): 6 real root pairings of (t^2 + 2t - 1)(t^2 - 2t - 1)
    pairings = [
        (t**2 + 2 * t - 1, t**2 - 2 * t - 1, True),
        (t**2 - 2 * t - 1, t**2 + 2 * t - 1, True),
        (t**2 - 2 * sp.sqrt(2) * t + 1, t**2 + 2 * sp.sqrt(2) * t + 1, False),
        (t**2 + 2 * sp.sqrt(2) * t + 1, t**2 - 2 * sp.sqrt(2) * t + 1, False),
        (t**2 - (3 - 2 * sp.sqrt(2)), t**2 - (3 + 2 * sp.sqrt(2)), False),
        (t**2 - (3 + 2 * sp.sqrt(2)), t**2 - (3 - 2 * sp.sqrt(2)), False),
    ]
    for f1, f2, expect_circ in pairings:
        p1, p2 = sp.Poly(f1, t), sp.Poly(f2, t)
        eqs = [b - c - a * p1.nth(1), -d - a * p1.nth(0), a + d - c * p2.nth(1), b - c * p2.nth(0)]
        M = sp.Matrix([[sp.diff(eq, v) for v in (a, b, c, d)] for eq in eqs])
        if expect_circ:
            assert sp.simplify(M.det()) == 0
            for vec in M.nullspace():
                sub = {v: sp.simplify(val) for v, val in zip((a, b, c, d), vec)}
                assert sp.expand((A**2 + B**2 - Q**2).subs(sub)) == 0
        else:
            assert sp.simplify(M.det()) in (8, -8)

    # M = (2,2,2,0): Ways 1-2 (gcd(E1, E2) = 1) and Ways 3-4 (ad - bc = 0)
    F3 = sp.expand(A + sp.I * (B + Q))
    for sub_w in [{a: 1, d: 1, c: s, b: s + 2}, {c: 1, b: -1, a: s, d: 2 - s}]:
        P = sp.Poly(sp.expand(F3.subs(sub_w)), t)
        c4, c3, c2, c1, c0 = [P.nth(k) for k in range(4, -1, -1)]
        E1 = sp.expand(8 * c4**2 * c1 - 4 * c4 * c3 * c2 + c3**3)
        E2 = sp.expand(64 * c4**3 * c0 - (4 * c4 * c2 - c3**2)**2)
        assert sp.gcd(sp.Poly(E1, s, domain='ZZ[I]'), sp.Poly(E2, s, domain='ZZ[I]')).degree() == 0
    assert sp.simplify((c * (1 + sp.sqrt(2))) * (b * (-1 + sp.sqrt(2))) - b * c) == 0

    # M = (2,2,0,0): cross-ratio disjointness over C
    lam = sp.symbols('lam')
    p_opp = (2 * lam - 1) * (4 * lam**2 - 4 * lam - 1)
    p_adj = 16 * lam**4 - 32 * lam**3 + 40 * lam**2 - 24 * lam + 1
    for p_cur in (p_opp, p_adj):
        for expr in (1 / lam, (lam - 1) / lam, 1 / (1 - lam), lam / (lam - 1)):
            num = sp.numer(sp.together(p_cur.subs(lam, expr)))
            assert sp.Poly(sp.gcd(p_cur, num), lam).degree() == 0

    # d = 4, Type II(a): Case A [M=(4,2,2,0)], deg X = 1 audit, and Case B [M=(2,2,4,0)]
    a1, a2, b1, b2, c1, c2 = sp.symbols('a1 a2 b1 b2 c1 c2', real=True)
    N2 = a1 * t**2 + (b1 + a2) * t + b2
    D2 = -a2 * t**2 + (a1 - b2) * t + b1
    Aa = sp.expand((t * N2 - D2) * (t * D2 + N2))
    Ba = sp.expand(4 * t * N2 * D2)
    Qa = sp.expand((N2 - t * D2) * (t * N2 + D2))
    F3a = sp.expand(sp.cancel((Aa + sp.I * (Ba + Qa)) / (t + sp.I)**2))
    for sub_a, dom in [
        ({a1: 1, a2: 1, b1: s, b2: s}, 'QQ'),
        ({a1: 1, a2: -1, b1: s, b2: -s}, 'QQ'),
        ({a1: 1, b1: s, a2: sp.sqrt(2) * (s - 1) / 2, b2: sp.sqrt(2) * (s + 1) / 2}, 'QQ<sqrt(2)>'),
    ]:
        P = sp.Poly(sp.expand(F3a.subs(sub_a)), t)
        k4, k3, k2, k1, k0 = [sp.expand(P.nth(k)) for k in range(4, -1, -1)]
        E1 = sp.expand(8 * k4**2 * k1 - 4 * k4 * k3 * k2 + k3**3)
        E2 = sp.expand(64 * k4**3 * k0 - (4 * k4 * k2 - k3**2)**2)
        g1 = sp.gcd(sp.Poly(sp.expand(sp.re(E1)), s, domain=dom), sp.Poly(sp.expand(sp.im(E1)), s, domain=dom))
        g2 = sp.gcd(sp.Poly(sp.expand(sp.re(E2)), s, domain=dom), sp.Poly(sp.expand(sp.im(E2)), s, domain=dom))
        assert sp.gcd(g1, g2).degree() == 0

    r_list = [-1 + sp.sqrt(2), -1 - sp.sqrt(2), 1 + sp.sqrt(2), 1 - sp.sqrt(2)]
    Qp_a, Qm_a = sp.expand(t * N2 - D2), sp.expand(t * D2 + N2)
    for mask in range(16):
        rows = [[sp.diff(sp.expand((Qp_a if ((mask >> k) & 1) else Qm_a).subs(t, r_list[k])), v) for v in (a1, a2, b1, b2)] for k in range(4)]
        M = sp.Matrix(rows)
        if sp.simplify(M.det()) == 0:
            for vec in M.nullspace():
                sub = {v: sp.simplify(val) for v, val in zip((a1, a2, b1, b2), vec)}
                assert sp.expand((Aa**2 + Ba**2 - Qa**2).subs(sub)) == 0

    expr_b = sp.expand((t - sp.I) * ((a1 + sp.I * a2) * t**2 + (b1 + sp.I * b2) * t + (c1 + sp.I * c2)))
    M1b, M2b = sp.expand(sp.re(expr_b)), sp.expand(-sp.im(expr_b))
    Qpb, Qmb = sp.expand(t * M1b - M2b), sp.expand(t * M2b + M1b)
    for zero_subs, fvars in [({a1: 0, c1: 0}, [a2, b1, b2, c2]), ({a1: 0, c2: 0}, [a2, b1, b2, c1])]:
        Qpo, Qmo = Qpb.subs(zero_subs), Qmb.subs(zero_subs)
        for mask in range(16):
            rows = [[sp.diff(sp.expand((Qpo if ((mask >> k) & 1) else Qmo).subs(t, r_list[k])), v) for v in fvars] for k in range(4)]
            M = sp.Matrix(rows)
            if sp.simplify(M.det()) == 0:
                for vec in M.nullspace():
                    sub = {**zero_subs, **{v: sp.simplify(val) for v, val in zip(fvars, vec)}}
                    Av = sp.expand((-2 * M1b * M2b).subs(sub))
                    Bv = sp.expand(sp.cancel((Qpb * Qmb / (2 * t)).subs(sub)))
                    Qv = sp.expand(sp.cancel(((M1b - t * M2b) * (t * M1b + M2b) / (2 * t)).subs(sub)))
                    if sp.expand(Av**2 + Bv**2 - Qv**2) == 0:
                        continue
                    g_abq = sp.gcd(sp.gcd(sp.Poly(Av, t, domain='QQ<sqrt(2)>'), sp.Poly(Bv, t, domain='QQ<sqrt(2)>')), sp.Poly(Qv, t, domain='QQ<sqrt(2)>'))
                    if g_abq.degree() > 0:
                        continue
                    F0 = sp.expand(sp.cancel(((Av - Qv) + sp.I * Bv) / (t + sp.I)**2))
                    assert sp.simplify(sp.discriminant(sp.Poly(F0, t))) != 0

    # PARI/GP exact char-0 certificates for ODEs, Type I, Type II(b), Type II(a) Case C
    gp_u4 = r'''
default(parisize, 250000000);
t; eps; qv; y; s2; A; s1; p; d; X; Y; s; q; K; Lz; Lw; j0;

{
\\ d=4 (2,2,0)-(2,0,2) Laurent ODE:
N=7; qp=q+O(q^N); rz=(1-qp)^(-2); rw=1+O(q^N); U=vector(N); V=vector(N);
for(k=1, N-1,
  my(Zt=1+sum(j=1,k-1,U[j]*q^j)+O(q^(k+1)), Wt=1+sum(j=1,k-1,V[j]*q^j)+O(q^(k+1)));
  my(ez=polcoef((Zt*Wt-K*q^4)*(Zt-q*deriv(Zt,q)/2)^2-Zt^4*rz,k,q));
  my(ew=polcoef((Zt*Wt-K*q^4)*(Wt-q*deriv(Wt,q)/2)^2-Wt^4*rw,k,q));
  my(al=1+k, dt=al^2-1); U[k]=(al*ez+ew)/dt; V[k]=(ez+al*ew)/dt;
);
if(poldegree(gcd(U[5], U[6]), K) != 0, error("d=4 (2,2,0)-(2,0,2) fail"));

\\ d=3 (1,2,0)-(1,0,2) Laurent ODE:
N=7; qp=q+O(q^N); rz=(1-qp)^(-2); rw=1+O(q^N); U=vector(N); V=vector(N);
for(k=1, N-1,
  my(Zt=1+sum(j=1,k-1,U[j]*q^j)+O(q^(k+1)), Wt=1+sum(j=1,k-1,V[j]*q^j)+O(q^(k+1)));
  my(ez=polcoef((Zt*Wt-K*q^2)*(Zt-q*deriv(Zt,q))^2-(Zt^4-Lz*q^4)*rz,k,q));
  my(ew=polcoef((Zt*Wt-K*q^2)*(Wt-q*deriv(Wt,q))^2-(Wt^4-Lw*q^4)*rw,k,q));
  my(al=1+2*k, dt=al^2-1); U[k]=(al*ez+ew)/dt; V[k]=(ez+al*ew)/dt;
);
e1=U[4]; e2=U[5]; e3=U[6]; v1=V[4]-2*V[3]+V[2]; v2=V[5]-2*V[4]+V[3];
a11=polcoef(e1,1,Lz); a12=polcoef(e1,1,Lw); b1=-polcoef(polcoef(e1,0,Lz),0,Lw);
a21=polcoef(v1,1,Lz); a22=polcoef(v1,1,Lw); b2=-polcoef(polcoef(v1,0,Lz),0,Lw);
dtL=a11*a22-a12*a21; Lz_s=(b1*a22-b2*a12)/dtL; Lw_s=(a11*b2-a21*b1)/dtL;
g3=gcd(gcd(numerator(subst(subst(e2,Lz,Lz_s),Lw,Lw_s)), numerator(subst(subst(v2,Lz,Lz_s),Lw,Lw_s))), numerator(subst(subst(e3,Lz,Lz_s),Lw,Lw_s)));
if(poldegree(g3, K) != 0, error("d=3 (1,2,0)-(1,0,2) fail"));
print("PASS_ODE_3_4");
}

check_typeI(P4_poly) = {
  my(dP4=deriv(P4_poly, t), Q2=t^2+s1*t+s2, rem_p=(Q2^2*dP4^2 - A*t^4) % P4_poly);
  my(e=vector(4, k, polcoef(rem_p, k-1, t)));
  my(A_sub=-polcoef(e[1], 0, A)/polcoef(e[1], 1, A));
  my(F=vector(3, k, subst(e[k+1], A, A_sub)));
  [gcd(polresultant(F[1], F[2], s2), polresultant(F[1], F[3], s2)), F]
};
eval_omw_at(t0, zv, dzv, Q2v, Av) = {
  my(te = t0 + eps + O(eps^2));
  my(z0 = subst(zv, t, te), dz0 = subst(dzv, t, te), q0 = subst(Q2v, t, te));
  my(w0 = (1 + Av*(z0^4 - 1)/(q0^2 * dz0^2)) / z0);
  my(dw0 = polcoef(w0, 1, eps), zc = polcoef(z0, 0, eps), wc = polcoef(w0, 0, eps));
  (zc*wc - 1) * dw0^2 / (wc^4 - 1) * t0^2
};
{
pB = d^4 + 16*d^3 + 416*d^2 + 2816*d + 3328; dB = Mod(d, pB); bB = dB + 8; cB = (bB^2+dB^2)/16;
if(poldegree(check_typeI(t^4 + bB*t^3 + cB*t^2 + dB*t + 1)[1], s1) != 0, error("TypeI OrbB"));
pA = d^8 + 6656*d^4 + 16384; dA = Mod(d, pA); iA = -(dA^4+128)/(80*dA^2);
if(iA^2 != -1 || poldegree(check_typeI(t^4 + iA*dA*t^3 + dA*t + 1)[1], s1) != 0, error("TypeI OrbA"));

pO2 = d^4 + 1; r2 = Mod(d, pO2); i2 = -r2^2; pz2 = 2*(r2+1)/(r2-1); az2 = (-1+i2)/(pz2+2)^2;
P4_O2 = (az2*(t^2+pz2*t+1)^2 + t^2)/az2;
res2 = check_typeI(P4_O2); fac2 = factor(res2[1]);
for(k=1, matsize(fac2)[1],
  my(lin=fac2[k,1], s1v=-polcoef(lin,0,s1)/polcoef(lin,1,s1));
  my(gs2=gcd(subst(res2[2][1],s1,s1v), subst(res2[2][2],s1,s1v)));
  my(s2v=-polcoef(gs2,0,s2)/polcoef(gs2,1,s2), Q2v=t^2+s1v*t+s2v);
  my(zv=1+az2*(t^2+pz2*t+1)^2/t^2, dzv=deriv(zv,t));
  my(Av=lift((Q2v^2*(az2*deriv(P4_O2,t))^2*Mod(1,P4_O2))/(t^4*Mod(1,P4_O2))));
  my(wv=(1+Av*(zv^4-1)/(Q2v^2*dzv^2))/zv, omw=(zv*wv-1)*deriv(wv,t)^2/(wv^4-1)*t^2);
  if(deriv(omw, t) == 0, error("TypeI Orb2 hit"));
);

pO1 = d^4 - 2*d^2 + 2; r1 = Mod(d, pO1); i1 = r1^2 - 1; pz1 = 2*(r1+1)/(r1-1); az1 = -2/(pz1+2)^2;
P4_O1 = (az1*(t^2+pz1*t+1)^2 + t^2)/az1;
res1 = check_typeI(P4_O1); G1 = res1[1]/polcoef(res1[1], poldegree(res1[1], s1), s1);
if(poldegree(G1, s1) != 2 || !polisirreducible(G1), error("TypeI Orb1 G1"));
s1v = Mod(s1, G1); gs2 = gcd(subst(res1[2][1],s1,s1v), subst(res1[2][2],s1,s1v));
s2v = -polcoef(gs2,0,s2)/polcoef(gs2,1,s2); Q2v = t^2 + s1v*t + s2v;
zv = 1 + az1*(t^2+pz1*t+1)^2/t^2; dzv = deriv(zv, t);
inv_t4 = lift(Mod(t^4, P4_O1)^(-1));
dP4_sq = lift(Mod((az1*deriv(P4_O1, t))^2, P4_O1));
Av = ((Q2v^2 % P4_O1) * ((dP4_sq * inv_t4) % P4_O1)) % P4_O1;
if(poldegree(Av, t) != 0, error("TypeI Orb1 Av not scalar"));
Av = polcoef(Av, 0, t);
if(eval_omw_at(2, zv, dzv, Q2v, Av) == eval_omw_at(3, zv, dzv, Q2v, Av), error("TypeI Orb1 hit"));
print("PASS_TYPE_I");
}

{
C = 2*t^3 - 3*t^2 - (p + 2*qv)*t + qv;
R0 = polresultant(C, y*t*(t-1) - (t^2+p*t+qv)^2, t) / (-qv*(p+qv+1));
c3=polcoef(R0,3,y); c2=polcoef(R0,2,y)/c3; c1=polcoef(R0,1,y)/c3; c0=polcoef(R0,0,y)/c3;
E1 = numerator(8*c1 - 3*c2^2); E2 = numerator(16*c0 - c2^3);
Rp = polresultant(E1, E2, qv); Rp = Rp / content(Rp);
if(poldegree(Rp, p) != 24 || !polisirreducible(Rp) || subst(Rp, p, -2-p) != Rp, error("Rp"));
P = Mod(p, Rp); g_q = gcd(subst(E1,p,P), subst(E2,p,P));
qK = -polcoef(g_q,0,qv)/polcoef(g_q,1,qv); aK = 4/subst(subst(c2,p,P),qv,qK);
CK = subst(subst(C,p,P),qv,qK);
g_r = gcd(CK, (t^2+P*t+qK)^2 + (2/aK)*t*(t-1)); rK = -polcoef(g_r,0,t)/polcoef(g_r,1,t);
BK = 2*P + 2*rK; C0K = qK^2/rK^2;
IK = (BK^2 - 2*C0K + 2*BK*C0K + 2*C0K^2) / (C0K*(C0K + BK + 1));
mpI = minpoly(IK, 'x);
if(poldegree(mpI) != 12 || poldegree(gcd(mpI, deriv(mpI))) != 0 || subst(lift(IK), p, -2-P) != IK, error("mpI"));
if(2*C0K + BK == 0, error("2C0+B==0"));
lamK = C0K / (-BK - 1); C2K = CK / (t - rK);
Q_pmi = ((aK*(t^2+P*t+qK)^2 + t*(t-1))^2 + (t*(t-1))^2) / C2K^2;
Q_pull = sum(k=0, 4, polcoef(Q_pmi, k, t) * (lamK*(t-1))^k * (t-lamK)^(4-k));
if(Q_pull/polcoef(Q_pull,4,t) == Q_pmi/polcoef(Q_pmi,4,t), error("TypeIIb 2220 hit"));

u = 'u; del = 'del; ii = Mod(j0, j0^2+1);
P_all = 1; cases = [[1,-1,ii],[1,ii,-1],[1,ii,-ii]];
for(idx=1, 3,
  my(eq=(cases[idx][2]-cases[idx][1])*(-1+8*del-16*del^2)-16*del*(cases[idx][3]-cases[idx][1]));
  my(rn=polresultant(lift(polresultant(eq, u+4*del^2, del)), j0^2+1, j0));
  P_all = lcm(P_all, rn/content(rn));
);
da = poldegree(P_all, u);
P_map = sum(k=0, da, polcoef(P_all,k,u)*(-u)^k*(4*u+1)^(da-k));
if(poldegree(gcd(P_all, P_map), u) != 0, error("TypeIIb 4200 hit"));
print("PASS_TYPE_IIB");
}

r2 = Mod(s, s^2 - 2);
mons = [1, Y, Y^2, X, X*Y, X*Y^2, X^2, X^2*Y, X^2*Y^2];
pt_row(x0, y0) = [1, y0, y0^2, x0, x0*y0, x0*y0^2, x0^2, x0^2*y0, x0^2*y0^2];
node_rows(x0, y0) = [pt_row(x0, y0), [0,0,0,1,y0,y0^2,2*x0,2*x0*y0,2*x0*y0^2], [0,1,2*y0,0,x0,2*x0*y0,0,x0^2,2*x0^2*y0]];
make_ch(S) = {
  my(L=List());
  for(i=1,4,for(j=i+1,4,listput(L,[pt_row(S[i][1],S[i][2]),pt_row(S[j][1],S[j][2])])));
  for(i=1,4,listput(L,node_rows(S[i][1],S[i][2])));
  L
};
is_sq_C(P, v) = {
  if(P==0, return(1)); my(dg=poldegree(P,v)); if(dg%2!=0, return(0)); if(dg==0, return(1));
  my(rad=P/gcd(P, deriv(P,v)));
  if(dg==2, return(poldegree(rad,v)==1));
  if(dg==4, return(poldegree(rad,v)==1 || (poldegree(rad,v)==2 && (P%rad^2)==0)));
  0
};
is_irred_g0(F) = {
  my(A2=polcoef(F,2,Y), A1=polcoef(F,1,Y), A0=polcoef(F,0,Y));
  if(A2==0 || poldegree(gcd(A2,gcd(A1,A0)),X)>0, return(0));
  my(B2=polcoef(F,2,X), B1=polcoef(F,1,X), B0=polcoef(F,0,X));
  if(B2==0 || poldegree(gcd(B2,gcd(B1,B0)),Y)>0, return(0));
  my(D=A1^2-4*A2*A0);
  if(is_sq_C(D, X), return(0));
  poldegree(D, X) <= 2 || poldisc(D, X) == 0
};
{
row_ii_re = [1,0,-1, 0,-1,0, -1,0,1]; row_ii_im = [0,1,0, 1,0,-1, 0,-1,0];
a0 = -1 + r2; b0 = -1 - r2;
C2 = make_ch([[a0,-a0],[b0,-b0],[a0,-b0],[b0,-a0]]);
C3 = make_ch([[-a0,a0],[-b0,b0],[-a0,b0],[-b0,a0]]);
g_sets = [
  [[1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0]],
  [[1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1]],
  [[1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0]]
];
counts = [0, 0, 0];
for(gi=1, 3,
  for(i=1, #C2, for(j=1, #C3,
    my(rows=concat([row_ii_re,row_ii_im], concat(g_sets[gi], concat(C2[i], C3[j]))));
    my(K=matker(matconcat(vector(#rows, k, rows[k])~)), nc=matsize(K)[2]);
    if(nc==0, next);
    if(nc==1,
      my(F=sum(k=1,9,K[k,1]*mons[k]));
      if(is_irred_g0(F), counts[gi]++);
    ,
      my(F1=sum(k=1,9,K[k,1]*mons[k]), F2=sum(k=1,9,K[k,2]*mons[k]));
      if(poldegree(gcd(F1, F2), X) == 0 && poldegree(gcd(F1, F2), Y) == 0, error("irred pencil!"));
    );
  ));
);
if(counts != [5, 0, 0], error("unexpected G1/G2a/G2b counts"));
p3b = s^4 - 2*s^2 + 1/2;
a1v = Mod(s, p3b); b2v = -a1v; ii = Mod(j0, j0^2 + 1);
for(a2v=0, 1,
  my(M1=a1v*t^2+b2v, M2=-a2v*t^2+(a1v-b2v)*t-a2v, N2=M2+t^2+1);
  my(Av=((M1^2-M2^2)*N2+(M1^2-N2^2)*M2)/2, Qv=((M1^2-N2^2)*M2-(M1^2-M2^2)*N2)/2, Bv=2*M1*M2*N2);
  my(F2=(Av+ii*(Bv-Qv))/((t+ii)^2));
  if(poldisc(F2, t) == 0, error("Case 3b disc=0!"));
);
print("PASS_TYPE_IIA_CASE_C");
}
quit;
'''
    out_u4 = run_gp(gp_u4, 'real_g0_deg_le_4')
    for tok in ('PASS_ODE_3_4', 'PASS_TYPE_I', 'PASS_TYPE_IIB', 'PASS_TYPE_IIA_CASE_C'):
        assert tok in out_u4
    print('  PASS [1]: All real g = 0 curves of degree d <= 4 classified in exact characteristic 0.')


def verify_hecke_rigidity_and_h3_deg_le_6():
    print('=== [2] Universal Hecke (2,4,inf) rigidity + all real (g=0, h_inf=3, d <= 6) ===')
    for p in (3, 5, 7):
        tot_J = in_K = 0
        p2 = p * p
        for a in range(p2):
            for b in range(p2):
                for c in range(p2):
                    if (-a * a - b * c) % p2 == 2:
                        tot_J += 1
                        if c % p == 0 and ((-2 * a - (c // p)) % p == 0):
                            in_K += 1
        expected = sp.Rational(2, p * (p + 1)) if p % 8 in (1, 3) else 0
        assert sp.Rational(in_K, tot_J) == expected

    gp_h3 = r'''
default(parisize, 200000000);
q; j0; s; K; Lr; Li; Lz; Lw;

check_h2(m1, m2) = {
  my(d=m1+m2, N=d+5, qp=q+O(q^N), rz=(1-qp)^(-m2), rw=(1-qp)^(m2-2), U=vector(N), V=vector(N));
  for(k=1, N-1,
    my(Zt=1+sum(j=1,k-1,U[j]*q^j)+O(q^(k+1)), Wt=1+sum(j=1,k-1,V[j]*q^j)+O(q^(k+1)));
    my(ez=polcoef((Zt*Wt-K*q^(2*m1))*(Zt-q*deriv(Zt,q)/m1)^2-(Zt^4-Lz*q^(4*m1))*rz,k,q));
    my(ew=polcoef((Zt*Wt-K*q^(2*m1))*(Wt-q*deriv(Wt,q)/m1)^2-(Wt^4-Lw*q^(4*m1))*rw,k,q));
    my(al=1+2*k/m1, dt=al^2-1); U[k]=(al*ez+ew)/dt; V[k]=(ez+al*ew)/dt;
  );
  my(e1=U[d+1], e2=U[d+2], e3=U[d+3]);
  if(poldegree(e1, Lz)==0 && poldegree(e1, Lw)==0,
    if(poldegree(e2, Lz)==0 && poldegree(e2, Lw)==0,
      my(g=gcd(e1, e2));
      if(poldegree(g, K)>0 && subst(g, K, 0)!=0, error("h2 survivor"));
      return;
    );
    if(poldegree(e1, K)==1 && subst(e1, K, 0)==0, return);
    error("h2 unhandled");
  );
  my(v1=sum(j=0,m2,(-1)^j*binomial(m2,j)*V[m1+1+j]), v2=sum(j=0,m2,(-1)^j*binomial(m2,j)*V[m1+2+j]));
  my(a11=polcoef(e1,1,Lz), a12=polcoef(e1,1,Lw), b1=-polcoef(polcoef(e1,0,Lz),0,Lw));
  my(a21=polcoef(v1,1,Lz), a22=polcoef(v1,1,Lw), b2=-polcoef(polcoef(v1,0,Lz),0,Lw));
  my(dtL=a11*a22-a12*a21, Lzs=(b1*a22-b2*a12)/dtL, Lws=(a11*b2-a21*b1)/dtL);
  my(g=gcd(gcd(numerator(subst(subst(e2,Lz,Lzs),Lw,Lws)), numerator(subst(subst(v2,Lz,Lzs),Lw,Lws))), numerator(subst(subst(e3,Lz,Lzs),Lw,Lws))));
  if(poldegree(g, K) != 0, error("h2 full survivor"));
};

check_tri(p0, p1, pinf) = {
  my(d=p0+p1+pinf, re_num=pinf^2+p0^2-p1^2, D=4*p0^2*pinf^2-re_num^2);
  my(ii=Mod(s, s^2+D), rz=(re_num+ii)/(2*pinf^2), rw=(re_num-ii)/(2*pinf^2));
  my(N=d+3, qp=q+O(q^N), rzs=(1-rz*qp)^2/(1-qp)^2, rws=(1-rw*qp)^2/(1-qp)^2, U=vector(N), V=vector(N));
  for(k=1, N-1,
    my(Zt=1+sum(j=1,k-1,U[j]*q^j)+O(q^(k+1)), Wt=1+sum(j=1,k-1,V[j]*q^j)+O(q^(k+1)));
    my(ez=polcoef((Zt*Wt-K*q^(2*pinf))*(Zt-q*deriv(Zt,q)/pinf)^2-(Zt^4-Lz*q^(4*pinf))*rzs,k,q));
    my(ew=polcoef((Zt*Wt-K*q^(2*pinf))*(Wt-q*deriv(Wt,q)/pinf)^2-(Wt^4-Lw*q^(4*pinf))*rws,k,q));
    my(al=1+2*k/pinf, dt=al^2-1); U[k]=(al*ez+ew)/dt; V[k]=(ez+al*ew)/dt;
  );
  my(k0=pinf+p0+1, rec1=lift(sum(j=0,p1,(-1)^j*binomial(p1,j)*U[k0+j])), rec2=lift(sum(j=0,p1,(-1)^j*binomial(p1,j)*U[k0+1+j])));
  my(g=gcd(polcoef(rec1,0,s), polcoef(rec1,1,s)));
  if(d+2 < 4*pinf, g=gcd(g, gcd(polcoef(rec2,0,s), polcoef(rec2,1,s))));
  if(poldegree(g, K)==0, return);
  if(poldegree(g, K)==1 && -polcoef(g,0,K)/polcoef(g,1,K) <= 0, return);
  error("tri survivor");
};

check_conj_eq(pinf, p1) = {
  my(d=pinf+2*p1);
  for(si=1, 2,
    my(sgn=if(si==1,1,-1), val_num=pinf^2+sgn*4*p1^2);
    if(val_num <= 0, next);
    if(pinf >= p1,
      my(w=Mod(s, s^2+val_num), N=d+3, qp=q+O(q^N));
      my(rzs=(1-(w/pinf)*qp)^2/(1+qp^2)^2, rws=(1+(w/pinf)*qp)^2/(1+qp^2)^2, U=vector(N), V=vector(N));
      for(k=1, N-1,
        my(Zt=1+sum(j=1,k-1,U[j]*q^j)+O(q^(k+1)), Wt=1+sum(j=1,k-1,V[j]*q^j)+O(q^(k+1)));
        my(ez=polcoef((Zt*Wt-K*q^(2*pinf))*(Zt-q*deriv(Zt,q)/pinf)^2-(Zt^4-Lz*q^(4*pinf))*rzs,k,q));
        my(ew=polcoef((Zt*Wt-K*q^(2*pinf))*(Wt-q*deriv(Wt,q)/pinf)^2-(Wt^4-Lw*q^(4*pinf))*rws,k,q));
        my(al=1+2*k/pinf, dt=al^2-1); U[k]=(al*ez+ew)/dt; V[k]=(ez+al*ew)/dt;
      );
      my(r1=lift(sum(j=0,p1,binomial(p1,j)*U[pinf+1+2*j])), r2=lift(sum(j=0,p1,binomial(p1,j)*U[pinf+2+2*j])));
      my(g=gcd(polcoef(r1,0,s), polcoef(r1,1,s)));
      if(d+2 < 4*pinf, g=gcd(g, gcd(polcoef(r2,0,s), polcoef(r2,1,s))));
      if(poldegree(g, K)==0, next);
      if(poldegree(g, K)==1 && -polcoef(g,0,K)/polcoef(g,1,K) <= 0, next);
      error("conj_eq@inf survivor");
    ,
      my(sr=Mod(s, s^2-val_num), y0=sr/pinf, qz=(1-y0)/2, qw=(1+y0)/2, N=d+3, qp=q+O(q^N));
      my(rzs=(1-qp/qz)^2/(1-qp)^2, rws=(1-qp/qw)^2/(1-qp)^2, U=vector(N), V=vector(N));
      for(k=1, N-1,
        my(Zt=1+sum(j=1,k-1,U[j]*q^j)+O(q^(k+1)), Wt=1+sum(j=1,k-1,V[j]*q^j)+O(q^(k+1)));
        my(ez=polcoef((Zt*Wt-K*q^(2*p1))*(Zt-q*deriv(Zt,q)/p1)^2-(Zt^4-Lz*q^(4*p1))*rzs,k,q));
        my(ew=polcoef((Zt*Wt-K*q^(2*p1))*(Wt-q*deriv(Wt,q)/p1)^2-(Wt^4-Lw*q^(4*p1))*rws,k,q));
        my(al=1+2*k/p1, dt=al^2-1); U[k]=(al*ez+ew)/dt; V[k]=(ez+al*ew)/dt;
      );
      my(k0=p1+pinf+1, r1=sum(j=0,p1,(-1)^j*binomial(p1,j)*U[k0+j]), r2=sum(j=0,p1,(-1)^j*binomial(p1,j)*U[k0+1+j]));
      my(r1v=sum(j=0,p1,(-1)^j*binomial(p1,j)*V[k0+j]), r2v=sum(j=0,p1,(-1)^j*binomial(p1,j)*V[k0+1+j]));
      my(g=gcd(gcd(r1, r2), gcd(r1v, r2v)));
      if(poldegree(g, K) != 0, error("conj_eq@i survivor"));
    );
  );
};

{
check_h2(3, 2); check_h2(1, 4); check_h2(4, 2); check_h2(2, 4);
check_tri(1, 2, 2); check_tri(2, 2, 2);
check_conj_eq(3, 1); check_conj_eq(1, 2); check_conj_eq(4, 1); check_conj_eq(2, 2);
for(ci=1, 2,
  my(pinf=if(ci==1,1,2), p1=3, p2=1, d=pinf+4, val_num=pinf^2+12);
  my(ii=Mod(j0,j0^2+1), sr=if(issquare(val_num),sqrtint(val_num),Mod(s,s^2-val_num)));
  my(rz=ii*sr/pinf, rw=-ii*sr/pinf, N=d+3, qp=q+O(q^N));
  my(rzs=(1-ii*qp)^(p1-p2-2)*(1+ii*qp)^(p2-p1-2)*(1-rz*qp)^2);
  my(rws=(1-ii*qp)^(p2-p1-2)*(1+ii*qp)^(p1-p2-2)*(1-rw*qp)^2);
  my(U=vector(N), V=vector(N));
  for(k=1, N-1,
    my(Zt=1+sum(j=1,k-1,U[j]*q^j)+O(q^(k+1)), Wt=1+sum(j=1,k-1,V[j]*q^j)+O(q^(k+1)));
    my(ez=polcoef((Zt*Wt-K*q^(2*pinf))*(Zt-q*deriv(Zt,q)/pinf)^2-(Zt^4-Lz*q^(4*pinf))*rzs,k,q));
    my(ew=polcoef((Zt*Wt-K*q^(2*pinf))*(Wt-q*deriv(Wt,q)/pinf)^2-(Wt^4-Lw*q^(4*pinf))*rws,k,q));
    my(al=1+2*k/pinf, dt=al^2-1); U[k]=(al*ez+ew)/dt; V[k]=(ez+al*ew)/dt;
  );
  my(ch=(x-ii)^3*(x+ii));
  my(rec1=lift(lift(sum(j=0,4,polcoef(ch,j,x)*U[pinf+1+j]))), rec2=lift(lift(sum(j=0,4,polcoef(ch,j,x)*U[pinf+2+j]))));
  if(ci==2,
    my(g=0); for(a=0,1,for(b=0,1,g=gcd(g,polcoef(polcoef(rec1,a,j0),b,s))));
    if(poldegree(g,K)!=1 || -polcoef(g,0,K)/polcoef(g,1,K) >= 0, error("[2,3,1] fail"));
  ,
    my(r1s=lift(lift(subst(subst(rec1,Lz,Lr+ii*Li),Lw,Lr-ii*Li))));
    my(r2s=lift(lift(subst(subst(rec2,Lz,Lr+ii*Li),Lw,Lr-ii*Li))));
    my(eqs=concat(vector(4,i,polcoef(polcoef(r1s,(i-1)\2,j0),(i-1)%2,s)), vector(4,i,polcoef(polcoef(r2s,(i-1)\2,j0),(i-1)%2,s))));
    my(M8=matrix(8,3,r,c,if(c==1,polcoef(eqs[r],1,Lr),if(c==2,polcoef(eqs[r],1,Li),polcoef(polcoef(eqs[r],0,Lr),0,Li)))));
    my(gm=0);
    for(a=1,6,for(b=a+1,7,for(c=b+1,8,gm=gcd(gm,matdet(matrix(3,3,r,col,M8[[a,b,c][r],col]))))));
    if(poldegree(gm, K) != 0, error("[1,3,1] fail"));
  );
);
print("PASS_H3_D_LE_6");
}
quit;
'''
    out_h3 = run_gp(gp_h3, 'hecke_h3_deg_le_6')
    assert 'PASS_H3_D_LE_6' in out_h3
    print('  PASS [2]: Universal Hecke (2,4,inf) rigidity and real (g=0, h_inf=3, d <= 6) exclusion certified.')


def verify_polynomial_parabolas_and_cubics():
    print('=== [3] Real polynomial parabolas (m=2) and cubics (m=3) lifting to g <= 1 ===')
    gp_poly = r'''
default(parisize, 150000000);
t; q; p_v; a1; a0; rx; bx; by; lam; r; s; K; j0;

{
ii = Mod(j0, j0^2 + 1);
\\ Possibility 2 for m = 2:
N=7; qp=q+O(q^N);
rz_s = 1/(1 - ii*lam*qp + (r - ii*s)*qp^2); rw_s = 1/(1 + ii*lam*qp + (r + ii*s)*qp^2);
U=vector(N); V=vector(N);
for(k=1, N-1,
  my(Zt=1+sum(j=1,k-1,U[j]*q^j)+O(q^(k+1)), Wt=1+sum(j=1,k-1,V[j]*q^j)+O(q^(k+1)));
  my(ez=polcoef((Zt*Wt-K*q^4)*(Zt-q*deriv(Zt,q)/2)^2-Zt^4*rz_s,k,q));
  my(ew=polcoef((Zt*Wt-K*q^4)*(Wt-q*deriv(Wt,q)/2)^2-Wt^4*rw_s,k,q));
  my(al=1+k, dt=al^2-1); U[k]=(al*ez+ew)/dt; V[k]=(ez+al*ew)/dt;
);
u3_m2 = lift(U[3]);
re3_m2 = polcoef(u3_m2, 0, j0); im3_m2 = polcoef(u3_m2, 1, j0);
if(re3_m2 / (lam*s) != polcoef(polcoef(re3_m2, 1, lam), 1, s), error("m2 Re(u3)"));
if(subst(im3_m2, s, 0) / (lam*(lam^2 + 36*r)) != polcoef(polcoef(subst(im3_m2, s, 0), 3, lam), 0, r), error("m2 Im(u3)"));
if(substvec(lift(U[6]), [lam, r, s, K], [0, 0, 1, 7/16]) != 5/128*j0, error("m2a U[6]"));
if(substvec(lift(U[5]), [lam, s, r, K], [6, 0, -1, -176]) == 0, error("m2b U[5]"));

\\ Possibility 2 for m = 3 and m = 4:
for(m=3, 4,
  my(Nm=2*m, qpm=q+O(q^Nm), rzm=1/(1-ii*lam*qpm+(r-ii*s)*qpm^2), rwm=1/(1+ii*lam*qpm+(r+ii*s)*qpm^2));
  my(Um=vector(Nm), Vm=vector(Nm));
  for(k=1, Nm-1,
    my(Zt=1+sum(j=1,k-1,Um[j]*q^j)+O(q^(k+1)), Wt=1+sum(j=1,k-1,Vm[j]*q^j)+O(q^(k+1)));
    my(ez=polcoef(Zt*Wt*(Zt-q*deriv(Zt,q)/m)^2-Zt^4*rzm,k,q));
    my(ew=polcoef(Zt*Wt*(Wt-q*deriv(Wt,q)/m)^2-Wt^4*rwm,k,q));
    my(al=1+2*k/m, dt=al^2-1); Um[k]=(al*ez+ew)/dt; Vm[k]=(ez+al*ew)/dt;
  );
  my(ua=lift(substvec(Um[m+1],[lam,s],[0,1])), ub=lift(substvec(Um[m+2],[lam,s],[0,1])));
  if(poldegree(gcd(gcd(polcoef(ua,0,j0),polcoef(ua,1,j0)),gcd(polcoef(ub,0,j0),polcoef(ub,1,j0))), r) != 0, error("Poss2 lam=0"));
  my(va=lift(subst(Um[m+1],lam,1)), vb=lift(subst(Um[m+2],lam,1)));
  my(g_s=gcd(polresultant(polcoef(va,0,j0),polcoef(va,1,j0),r), polresultant(polcoef(va,0,j0),polcoef(vb,0,j0),r)));
  if(g_s / s^valuation(g_s, s) != polcoef(g_s, poldegree(g_s, s), s), error("Poss2 s!=0"));
  my(gs0=0);
  for(k=m+1, 2*m-1, my(uk=lift(substvec(Um[k],[lam,s],[1,0]))); gs0=gcd(gs0, gcd(polcoef(uk,0,j0), polcoef(uk,1,j0))));
  if(poldegree(gs0, r) != 0, error("Poss2 s=0"));
);
print("PASS_POLY_POSS2");
}

{
ii = Mod(j0, j0^2 + 1);
\\ Possibility 3 for m = 2:
N=6; qp=q+O(q^N);
rz_s = 1/((1-(p_v-ii)*qp)*(1+a1*qp+a0*qp^2)); rw_s = 1/((1-(p_v+ii)*qp)*(1+a1*qp+a0*qp^2));
U=vector(N); V=vector(N);
for(k=1, N-1,
  my(Zt=1+sum(j=1,k-1,U[j]*q^j)+O(q^(k+1)), Wt=1+sum(j=1,k-1,V[j]*q^j)+O(q^(k+1)));
  my(ez=polcoef((Zt*Wt-K*q^4)*(Zt-q*deriv(Zt,q)/2)^2-Zt^4*rz_s,k,q));
  my(ew=polcoef((Zt*Wt-K*q^4)*(Wt-q*deriv(Wt,q)/2)^2-Wt^4*rw_s,k,q));
  my(al=1+k, dt=al^2-1); U[k]=(al*ez+ew)/dt; V[k]=(ez+al*ew)/dt;
);
re3 = numerator(polcoef(lift(U[3]),0,j0));
a1_sub = -polcoef(re3, 0, a1) / polcoef(re3, 1, a1);
if(a1_sub != p_v*(12*a0 - 5)/5, error("m=2 a1_sub"));
im3 = numerator(subst(polcoef(lift(U[3]),1,j0), a1, a1_sub));
re4 = numerator(subst(polcoef(lift(U[4]),0,j0), a1, a1_sub));
im4 = numerator(subst(polcoef(lift(U[4]),1,j0), a1, a1_sub));
re5 = numerator(subst(polcoef(lift(U[5]),0,j0), a1, a1_sub));
im5 = numerator(subst(polcoef(lift(U[5]),1,j0), a1, a1_sub));
K_sub = -polcoef(re4,0,K)/polcoef(re4,1,K);
g2 = gcd(gcd(polresultant(im3, im4, p_v), polresultant(im3, numerator(subst(re5,K,K_sub)), p_v)), polresultant(im3, numerator(subst(im5,K,K_sub)), p_v));
if(g2 / a0^valuation(g2, a0) != polcoef(g2, poldegree(g2, a0), a0), error("Poss3 m=2"));

\\ Possibility 3 for m = 3:
N=6; qp=q+O(q^N); U=vector(N); V=vector(N);
for(k=1, N-1,
  my(Zt=1+sum(j=1,k-1,U[j]*q^j)+O(q^(k+1)), Wt=1+sum(j=1,k-1,V[j]*q^j)+O(q^(k+1)));
  my(ez=polcoef(Zt*Wt*(Zt-q*deriv(Zt,q)/3)^2-Zt^4*rz_s,k,q));
  my(ew=polcoef(Zt*Wt*(Wt-q*deriv(Wt,q)/3)^2-Wt^4*rw_s,k,q));
  my(al=1+2*k/3, dt=al^2-1); U[k]=(al*ez+ew)/dt; V[k]=(ez+al*ew)/dt;
);
re4 = numerator(polcoef(lift(U[4]),0,j0)); im4 = numerator(polcoef(lift(U[4]),1,j0));
re5 = numerator(polcoef(lift(U[5]),0,j0)); im5 = numerator(polcoef(lift(U[5]),1,j0));
c1 = polcoef(re4,1,a0); c0 = polcoef(re4,0,a0); a0_sub = -c0/c1;
E1 = numerator(subst(im4, a0, a0_sub)); E2 = numerator(subst(re5, a0, a0_sub)); E3 = numerator(subst(im5, a0, a0_sub));
g3 = gcd(polresultant(E1, E2, p_v), polresultant(E1, E3, p_v));
g3 = g3 / content(g3);
if(polsturm(g3 / gcd(g3, deriv(g3))) != 0, error("Poss3 m=3 real root"));
rc10 = polresultant(c1, c0, p_v);
if(polsturm(rc10 / gcd(rc10, deriv(rc10))) != 0, error("Poss3 m=3 c1=c0 real root"));
print("PASS_POLY_POSS3");
}

{
\\ Possibility 1 for m = 3: P10(t)/alpha^3 real forces ry=-3/2, rx=0, by=-135/64, bx=0, contradicting Im(t^5)=729/128!=0
ii = Mod(j0, j0^2 + 1);
r1 = rx - 3/2*ii; s1 = (3*ii - r1)/2; Q = (t - r1)^2*(t - s1); beta = bx + ii*by;
P10 = (t - s1)*(Q + 2*beta)*(Q^2 + 2*beta*Q + 2*beta^2);
im9 = polcoef(lift(polcoef(P10, 9, t)), 1, j0);
im8 = polcoef(lift(polcoef(P10, 8, t)), 1, j0);
im7 = polcoef(lift(polcoef(P10, 7, t)), 1, j0);
im6 = polcoef(lift(polcoef(P10, 6, t)), 1, j0);
im5 = polcoef(lift(polcoef(P10, 5, t)), 1, j0);
if(im9 != 0, error("im9"));
if(im8 / rx != polcoef(im8, 1, rx), error("im8"));
if(substvec(im7, [rx, by], [0, -135/64]) != 0 || substvec(im6, [rx, bx], [0, 0]) != 0, error("im7/im6"));
if(substvec(im5, [rx, bx, by], [0, 0, -135/64]) != 729/128, error("im5"));
print("PASS_POLY_POSS1_M3");
}
quit;
'''
    out_poly = run_gp(gp_poly, 'polynomial_parabolas_cubics')
    for tok in ('PASS_POLY_POSS2', 'PASS_POLY_POSS3', 'PASS_POLY_POSS1_M3'):
        assert tok in out_poly
    print('  PASS [3]: All real polynomial parabolas (m=2) and cubics (m=3) certified in exact characteristic 0.')


if __name__ == '__main__':
    verify_real_g0_deg_le_4()
    verify_hecke_rigidity_and_h3_deg_le_6()
    verify_polynomial_parabolas_and_cubics()
    print('ALL PAPER 1 v24 OBSTRUCTION CERTIFICATES PASSED 100%.')
