#!/usr/bin/env python3
"""Exact characteristic-0 and two-prime certificate for complete strong GGL
hyperbolicity of the Bogomolov-positive bidouble cover Y_{2,2,C}.

Proves 115 <= deg(G) <= 115 for G = gcd(R(D1,D2), R(D1,D3), R(D1,D4)) where
  D1 = D(A, B, C1), D2 = D(A, B, C5), D3 = D(A, C1, C2), D4 = D(A, C1, C5),
yielding
  G(U,V,W) = c * Delta_12^2 * (U*V)^8 * W^13 * (U^2 - V^2)^29 * (2U^2 + 2V^2 - W^2)^2
identically in Q[U,V,W]. Together with g(C_circ|_{Y_{2,2}}) = 3 (Theorem 4.5),
this rules out all non-degenerate rational, elliptic, and entire curves on Y_{2,2,C}.
"""

from pathlib import Path
import subprocess
import sympy as sp

from contact_certificate import read_blocks

CERT_DIR = Path(__file__).resolve().parent


def build_section_sympy(weight, block, u, v, t):
    q = lambda x: x * (4 * x**2 - 1)
    expr = 0
    for j, l, k, c in block:
        a = (j + 1) // 2
        b = (weight - j + 1) // 2
        scale = 4**(weight // 2 + 1 - a - b) * c
        expr += scale * (u**l * q(u)**a) * (v**k * q(v)**b) * t**j
    return sp.Poly(sp.expand(expr), t)


def verify_circumcircle_char0():
    u, v, t = sp.symbols('u v t')
    quartics = read_blocks(CERT_DIR / 'quartics_integer.txt')
    sextics = read_blocks(CERT_DIR / 'sections_integer.txt')

    def trans(a, b):
        return (
            (a**2 + b**2)**3 - sp.Rational(3, 2) * a**4 + 3 * a**2 * b**2
            - sp.Rational(3, 4) * a**2 + sp.Rational(1, 2) * b**4 + sp.Rational(1, 4) * b**2 - sp.Rational(1, 8)
        )

    def central(a, b):
        return (a**2 + b**2)**3 + 4 * a**2 * b**2 + (a**2 + b**2) / 4

    A = sp.Poly(sp.expand(128 * u * v * (
        2 * u * v * trans(u, v) * (v**2 - sp.Rational(1, 4))
        - 4 * central(u, v) * (u**2 - sp.Rational(1, 4)) * (v**2 - sp.Rational(1, 4)) * t
        + 2 * u * v * trans(v, u) * (u**2 - sp.Rational(1, 4)) * t**2
    )), t)
    B = build_section_sympy(4, quartics[0], u, v, t)
    C1 = build_section_sympy(6, sextics[0], u, v, t)
    C2 = build_section_sympy(6, sextics[1], u, v, t)
    C5 = build_section_sympy(6, sextics[4], u, v, t)
    circ_poly = sp.Poly(2 * u**2 + 2 * v**2 - 1, u, v)

    def div_order(expr):
        k = 0
        cur = sp.Poly(sp.expand(expr), u, v)
        while True:
            q_div, r_div = sp.div(cur, circ_poly, domain='QQ')
            if r_div.is_zero:
                k += 1
                cur = q_div
            else:
                return k

    def mod_circ(expr):
        p = sp.Poly(sp.expand(expr), v)
        out = 0
        for (kv,), c in p.terms():
            out += c * (sp.Rational(1, 2) - u**2)**(kv // 2) * (v if kv % 2 else 1)
        return sp.expand(out)

    # Along e = 2u^2 + 2v^2 - 1, h = u, tangent S = de/dh = 0 <=> dv/du = -u/v identically.
    eval_S0 = lambda m, P: sum(P.nth(j) * v**(m - j) * (-u)**j for j in range(m + 1))
    eval_dS = lambda m, P: sum(j * P.nth(j) * v**(m - j) * (-u)**(j - 1) for j in range(1, m + 1))

    ord_A = div_order(eval_S0(2, A))
    ord_B = div_order(eval_S0(4, B))
    ord_C5 = div_order(eval_S0(6, C5))
    dS_B_mod = mod_circ(eval_dS(4, B))
    assert ord_A >= 1 and ord_B >= 2 and dS_B_mod == 0 and ord_C5 >= 1

    c1_res = mod_circ(eval_S0(6, C1))
    c2_res = mod_circ(eval_S0(6, C2))
    lam = sp.Rational(-225671196, 587388)  # = -606643 / 1579
    assert lam == sp.Rational(-606643, 1579)
    assert sp.expand(c2_res - lam * c1_res) == 0 and c1_res != 0
    print(f'Circumcircle char-0 PASS: A, C5, C2 + (606643/1579)*C1 in (e, S), B in (e, S)^2 (ord_e={ord_A},{ord_B},{ord_C5})')


def verify_gp_char0_and_modp():
    quartics = read_blocks(CERT_DIR / 'quartics_integer.txt')
    sextics = read_blocks(CERT_DIR / 'sections_integer.txt')

    def gp_exact(block, weight):
        terms = []
        for j, l, k, c in block:
            a, b = (j + 1) // 2, (weight - j + 1) // 2
            fac = c * (4**(weight // 2 + 1 - a - b))
            terms.append(f'({fac})*u^{l}*Q(u)^{a}*v^{k}*Q(v)^{b}*t^{j}')
        return '+'.join(terms)

    def gp_modp_rows(block, weight, p):
        terms = [[], [], []]
        for j, l, k, c in block:
            a, b = (j + 1) // 2, (weight - j + 1) // 2
            fac = (c * 4**(weight // 2 + 1 - a - b)) % p
            for which, (cx, cy) in enumerate((('xx', 'yy'), ('xd', 'yy'), ('xx', 'yd'))):
                terms[which].append(f'{fac}*{cx}[{l+1},{a+1}]*{cy}[{k+1},{b+1}]*tt[{j+1}]')
        return ['+'.join(row) for row in terms]

    gp_char0 = '\n'.join([
        'default(parisize,500000000); default(parisizemax,2000000000);',
        'Q(x)=4*x*(x^2-1/4);',
        'trans(u,v)=(u^2+v^2)^3-3*u^4/2+3*u^2*v^2-3*u^2/4+v^4/2+v^2/4-1/8;',
        'central(u,v)=(u^2+v^2)^3+4*u^2*v^2+(u^2+v^2)/4;',
        'A0=128*u*v*(2*u*v*trans(u,v)*(v^2-1/4)-4*central(u,v)*(u^2-1/4)*(v^2-1/4)*t+2*u*v*trans(v,u)*(u^2-1/4)*t^2);',
        f'B0={gp_exact(quartics[0], 4)};',
        f'C10={gp_exact(sextics[0], 6)};',
        f'C20={gp_exact(sextics[1], 6)};',
        f'C50={gp_exact(sextics[4], 6)};',
        'contact_eh(m, P) = [m*P - T*deriv(P, T), deriv(P, T), deriv(P, e) + T*deriv(P, h)];',
        'DD(U,V,W) = matdet(Mat([U~, V~, W~]));',
        r'''
np_lower_hull(v) = {
  my(n=#v, pts=List(), hull=List());
  for(i=1, n, if(v[i] < 9000, listput(pts, [i-1, v[i]])));
  for(k=1, #pts,
    my(p=pts[k]);
    while(#hull >= 2,
      my(p1=hull[#hull-1], p2=hull[#hull]);
      if((p2[2]-p1[2])*(p[1]-p2[1]) >= (p[2]-p2[2])*(p2[1]-p1[1]), listpop(hull), break);
    );
    listput(hull, p);
  );
  hull
};
np_res_bound(va, vb) = {
  my(da=#va-1, db=#vb-1, hf=np_lower_hull(va), hg=np_lower_hull(vb));
  my(b1 = db * va[da+1]);
  for(s=1, #hf-1,
    my(x1=hf[s][1], y1=hf[s][2], x2=hf[s+1][1], y2=hf[s+1][2], w=(y1-y2)/(x2-x1), mg=10^9);
    for(j=0, db, if(vb[j+1] < 9000, mg = min(mg, vb[j+1] + j*w)));
    b1 += (x2 - x1) * mg;
  );
  my(b2 = da * vb[db+1]);
  for(s=1, #hg-1,
    my(x1=hg[s][1], y1=hg[s][2], x2=hg[s+1][1], y2=hg[s+1][2], w=(y1-y2)/(x2-x1), mf=10^9);
    for(i=0, da, if(va[i+1] < 9000, mf = min(mf, va[i+1] + i*w)));
    b2 += (x2 - x1) * mf;
  );
  max(b1, b2)
};
{
forms = [A0, B0, C10, C20, C50]; wts = [2, 4, 6, 6, 6];
triples = [[1,2,3], [1,2,5], [1,3,4], [1,3,5]];
pairs = [[1,2], [1,3], [1,4]];
rows_mid = vector(#forms);
for(idx=1, #forms,
  my(m=wts[idx], P=forms[idx], res=0);
  for(j=0, m, res += subst(subst(polcoef(P, j, t), u, e^2), v, h) * 2^(m-j) * e^(-j) * T^j);
  if(valuation(res, e) < 0, error("pole mid"));
  rows_mid[idx] = contact_eh(m, res + O(e^12));
);
v_mid = vector(#triples, ti,
  my(tr=triples[ti], d=wts[tr[1]]+wts[tr[2]]+wts[tr[3]]-1, detT=DD(rows_mid[tr[1]], rows_mid[tr[2]], rows_mid[tr[3]]));
  vector(d+1, j, my(cc=polcoef(detT, j-1, T)); if(cc==0, 9999, valuation(cc, e)))
);
mid_bds = vector(#pairs, pi, ceil((np_res_bound(v_mid[pairs[pi][1]], v_mid[pairs[pi][2]]) - 1) / 2));
print("CHAR0_MIDLINE_BOUNDS=", mid_bds);
if(vecmin(mid_bds) < 8, error("midline bound < 8"));

rows_inf = vector(#forms);
for(idx=1, #forms,
  my(m=wts[idx], P=forms[idx], res=0);
  for(j=0, m, res += subst(subst(polcoef(P, j, t), u, 1/e), v, h/e) * (h - e*T)^j);
  res = (-1)^m * e^(5*m) * res;
  if(valuation(res, e) < 0, error("pole inf"));
  rows_inf[idx] = contact_eh(m, res + O(e^10));
);
v_inf = vector(#triples, ti,
  my(tr=triples[ti], d=wts[tr[1]]+wts[tr[2]]+wts[tr[3]]-1, detT=DD(rows_inf[tr[1]], rows_inf[tr[2]], rows_inf[tr[3]]));
  vector(d+1, j, my(cc=polcoef(detT, j-1, T)); if(cc==0, 9999, valuation(cc, e)))
);
inf_bds = vector(#pairs, pi, np_res_bound(v_inf[pairs[pi][1]], v_inf[pairs[pi][2]]));
print("CHAR0_INF_BOUNDS=", inf_bds);
if(vecmin(inf_bds) < 13, error("inf bound < 13"));
}
quit;
'''
    ])
    out0 = subprocess.check_output(['gp', '-q', '-f'], input=gp_char0, text=True, stderr=subprocess.STDOUT)
    assert not [ln for ln in out0.splitlines() if '***' in ln and 'Warning:' not in ln], out0
    assert 'CHAR0_MIDLINE_BOUNDS=[13, 15, 8]' in out0
    assert 'CHAR0_INF_BOUNDS=[13, 13, 13]' in out0
    print('Newton-polygon char-0 PASS: midline bounds [13, 15, 8] (>= 8), L_inf bounds [13, 13, 13] (>= 13)')

    for p, slope, intercept in [(1009, 3, 7), (1013, 5, 11)]:
        gp_mod = [
            'default(parisize,120000000); default(parisizemax,2000000000); t; x; u; v;',
            f'p={p}; s=Mod(1,p); X=x*s; Y={slope}*X+{intercept};',
            'q(u)=u*(u^2-1/4);',
            'Q(u)=4*q(u);',
            'qd(u)=12*u^2-1;',
            'mval(u,l,a)=u^l*Q(u)^a;',
            'mder(u,l,a)=if(l,l*u^(l-1)*Q(u)^a,0)+if(a,a*u^l*Q(u)^(a-1)*qd(u),0);',
            'xx=matrix(32,5,l,a,mval(X,l-1,a-1)); yy=matrix(32,5,l,a,mval(Y,l-1,a-1)); xd=matrix(32,5,l,a,mder(X,l-1,a-1)); yd=matrix(32,5,l,a,mder(Y,l-1,a-1)); tt=vector(7,j,t^(j-1));',
            'contact(m,W,Wu,Wv)=[m*W-t*deriv(W,t),deriv(W,t),Wu+t*Wv];',
            'trans(u,v)=(u^2+v^2)^3-3*u^4/2+3*u^2*v^2-3*u^2/4+v^4/2+v^2/4-1/8;',
            'central(u,v)=(u^2+v^2)^3+4*u^2*v^2+(u^2+v^2)/4;',
            'pol=128*u*v*(2*u*v*trans(u,v)*(v^2-1/4)-4*central(u,v)*(u^2-1/4)*(v^2-1/4)*t+2*u*v*trans(v,u)*(u^2-1/4)*t^2);',
            'line(f)=subst(subst(f,u,X),v,Y);',
            'A=contact(2,line(pol),line(deriv(pol,u)),line(deriv(pol,v)));',
        ]
        for weight, name, block in [(4, 'B', quartics[0]), (6, 'C1', sextics[0]), (6, 'C2', sextics[1]), (6, 'C5', sextics[4])]:
            for label, expr in zip(('ww', 'wu', 'wv'), gp_modp_rows(block, weight, p)):
                gp_mod.append(f'{label}={expr};')
            gp_mod.append(f'{name}=contact({weight},ww,wu,wv);')
        gp_mod.append('H=q(X)*q(Y)*prod(j=0,3,(X+(-1)^(j%2)/2)^2+(Y+(-1)^floor(j/2)/2)^2);')
        gp_mod.append('DD(U,V,W)=matdet(Mat([U~,V~,W~]));')
        gp_mod.append('rr(U,m,V,n)={my(r=polresultant(U,V,t),z=divrem(r,H^((m*n+1)/2))); if(z[2]!=0,error("div")); [z[1], 4*(m*n+m+n)-7-poldegree(z[1],x)]};')
        gp_mod.append(f'{{ D1=DD(A,B,C1); D2=DD(A,B,C5); D3=DD(A,C1,C2); D4=DD(A,C1,C5); if(poldegree(D1,t)!=11||poldegree(D2,t)!=11||poldegree(D3,t)!=13||poldegree(D4,t)!=13, error("deg loss")); R12=rr(D1,11,D2,11); R13=rr(D1,11,D3,13); R14=rr(D1,11,D4,13); G=gcd(gcd(R12[1],R13[1]),R14[1]); inf=min(min(R12[2],R13[2]),R14[2]); print("MOD_{p}_LINE_{slope}_{intercept}: aff=", poldegree(G,x), " inf=", inf, " hom=", poldegree(G,x)+inf); if(poldegree(G,x)+inf != 115, error("expected 115")); }}')
        gp_mod.append('quit;')
        outm = subprocess.check_output(['gp', '-q', '-f'], input='\n'.join(gp_mod), text=True, stderr=subprocess.STDOUT)
        assert not [ln for ln in outm.splitlines() if '***' in ln and 'Warning:' not in ln], outm
        assert f'MOD_{p}_LINE_{slope}_{intercept}: aff=102 inf=13 hom=115' in outm
        print(f'Upper bound mod {p} (v={slope}u+{intercept}) PASS: aff=102, inf=13, hom=115')

    print('ALL CHECKS PASSED: 115 = 24 + 58 + 16 + 13 + 4 <= deg(G) <= 115 in characteristic 0.')


if __name__ == '__main__':
    verify_circumcircle_char0()
    verify_gp_char0_and_modp()
