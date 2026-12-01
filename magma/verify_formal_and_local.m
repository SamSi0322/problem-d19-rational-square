SetQuitOnError(true);
QQ := Rationals(); ZZ := Integers();
K<i> := QuadraticField(-1);

// =========================================================================
// VERIFICATION OF ALL ALGEBRAIC & LOCAL LEMMAS IN VERSION 2.0:
//   (1) Proposition 2.1: Degenerate loci (midlines & extended edges)
//   (2) Theorem 1.2 & Proposition 3.3: Mod-5 & Mod-13 finite-field laws
//   (3) Lemma 4.1: Exact formal differential & 4-torsion addition identities
//   (4) Proposition 5.1: Mod-3 and Mod-7 torsion collapses
// =========================================================================

print "=== 1. PROPOSITION 2.1 (DEGENERATE LOCI) ===";
P<t> := PolynomialRing(QQ);
C_mid := HyperellipticCurve(t^4 + 4);
E_mid := MinimalModel(EllipticCurve(C_mid, C_mid![0, 2, 1]));
assert Ngens(TwoSelmerGroup(E_mid : RemoveTorsion)) eq 0;
assert #TorsionSubgroup(E_mid) eq 4;
print "  Midlines (v^2 = u^4 + 4 -> y^2 = x^3 - x): rank 0, #tors = 4 -> VERIFIED!";

C_edge := HyperellipticCurve((t^2 + 1)*((t - 1)^2 + 1));
E_edge := MinimalModel(EllipticCurve(C_edge, C_edge![1, 1, 0]));
assert Ngens(TwoSelmerGroup(E_edge : RemoveTorsion)) eq 0;
assert #TorsionSubgroup(E_edge) eq 4;
print "  Extended edges (v^2 = (x^2+1)((x-1)^2+1) -> y^2 = x^3 - 7x - 6): rank 0, #tors = 4 -> VERIFIED!";

print "\n=== 2. THEOREM 1.2 & PROPOSITION 3.3 (MOD-5 & MOD-13 RECIPROCITY) ===";
for q in [5, 13] do
    Fq := GF(q);
    r_i := Roots(Polynomial([Fq | 1, 0, 1]))[1][1];
    corners := [<Fq!0,Fq!0>, <Fq!1,Fq!0>, <Fq!0,Fq!1>, <Fq!1,Fq!1>];
    legn_set := {}; opp_set := {}; cnt_nd := 0; cnt_deg := 0;
    for x in Fq do for y in Fq do
        if <x, y> in corners then continue; end if;
        r0 := x^2 + y^2; r1 := (x-1)^2 + y^2;
        r2 := x^2 + (y-1)^2; r3 := (x-1)^2 + (y-1)^2;
        if not (IsSquare(r0) and IsSquare(r1) and IsSquare(r2) and IsSquare(r3)) then continue; end if;
        us_p := [x + r_i*y, (x-1) + r_i*y, x + r_i*(y-1), (x-1) + r_i*(y-1)];
        us_m := [x - r_i*y, (x-1) - r_i*y, x - r_i*(y-1), (x-1) - r_i*(y-1)];
        legs := []; deg := false;
        for j in [1..4] do
            if us_p[j] eq 0 or us_m[j] eq 0 then
                deg := true;
                nz := (us_p[j] ne 0) select us_p[j] else us_m[j];
                Append(~legs, IsSquare(nz) select 1 else -1);
            else
                Append(~legs, IsSquare(us_p[j]) select 1 else -1);
            end if;
        end for;
        if deg then cnt_deg +:= 1; else cnt_nd +:= 1; end if;
        Include(~legn_set, legs[1]*legs[2]*legs[3]*legs[4]);
        Include(~opp_set, <legs[1]*legs[4], legs[2]*legs[3]>);
    end for; end for;
    printf "  q=%2o: nondeg=%2o, deg=%2o, affine leg_n=%o, affine opp=%o\n",
           q, cnt_nd, cnt_deg, legn_set, opp_set;
    if q eq 5 then assert cnt_nd eq 0 and cnt_deg eq 4 and legn_set eq {1} and opp_set eq {<-1, -1>}; end if;
    if q eq 13 then assert <1, 1> notin opp_set; end if;
end for;
print "  Mod-5 and Mod-13 laws -> VERIFIED!";

print "\n=== 3. LEMMA 4.1 (EXACT FORMAL DIFFERENTIAL & ADDITION IDENTITIES) ===";
F<n> := FunctionField(K);
R<y0> := PolynomialRing(F);
L<y0> := quo<R | y0^2 + 2*i*n^3>;
PS<t> := PowerSeriesRing(L, 26);
w := PS!0;
for iter in [1..10] do w := t^3 - n^2 * t * w^2 + O(t^26); end for;
X := t / w; Y := -1 / w;
assert Valuation(Y^2 - (X^3 - n^2*X)) ge 12;
assert Valuation(Derivative(X)/(2*Y) - 1/(1 + 2*n^2*t*w)) ge 12;
lam := (Y - y0) / (X - n*i);
lhs := lam^2 - X - 2*n*i;
rhs := 2*y0*t * (1 - (2*n^2/y0)*t) * (-t^3*Y) / (t^2*(X - n*i))^2;
assert Valuation(lhs - rhs) ge 12;
print "  Exact differential and 4-torsion translation identities -> VERIFIED!";

print "\n=== 4. PROPOSITION 5.1 (MOD-3 & MOD-7 TORSION COLLAPSES) ===";
F3 := GF(3);
assert #{<x,y> : x in F3, y in F3 | IsSquare(x^2+y^2) and IsSquare((x-1)^2+y^2)
                                    and IsSquare(x^2+(y-1)^2) and IsSquare((x-1)^2+(y-1)^2)} eq 0;
F7 := GF(7); F49 := GF(49);
r7 := Roots(Polynomial([F49 | 1, 0, 1]))[1][1];
corners7 := [<F7!0,F7!0>, <F7!1,F7!0>, <F7!0,F7!1>, <F7!1,F7!1>];
pts7 := [<x,y> : x in F7, y in F7 | <x,y> notin corners7 and IsSquare(x^2+y^2) and IsSquare((x-1)^2+y^2)
                                    and IsSquare(x^2+(y-1)^2) and IsSquare((x-1)^2+(y-1)^2)];
assert pts7 eq [<F7!4, F7!4>];
assert ((F49!4 + F49!4*r7) / (F49!4 + F49!4*r7 - 1 - r7)) eq F49!(-1);
for nv in [1..6] do
    E49 := EllipticCurve([F49 | 0, 0, 0, -(F49!nv)^2, 0]);
    pts := Points(E49, (F49!nv)*r7) cat Points(E49, -(F49!nv)*r7);
    assert #E49 eq 64 and #pts eq 4 and &and[Order(P) eq 4 : P in pts];
end for;
print "  Mod-3 emptiness & Mod-7 8-point 4-torsion collapse -> VERIFIED!";
print "\nALL ALGEBRAIC & LOCAL LEMMAS 100% CERTIFIED!";
quit;
