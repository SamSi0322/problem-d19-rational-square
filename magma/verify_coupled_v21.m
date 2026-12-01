// =============================================================================
// verify_coupled_v21.m
// Unconditional (GRH-FREE) Magma verification for Version 2.1.0 additions:
//   1. Mod-11 universal 10-point / 12-torsion collapse on E_n(F_121) (all n)
//   2. Five-curve coupling: E_tri: y^2 = u(u-1)(u-i) (j=128, N=512) identities,
//      universal torsion classification E_tri^(d)(Q(i))_tors = Z/2 x Z/2,
//      2-Selmer parity law for all squarefree d <= 200,
//      and complete GRH-free list of provably rank-0 twists d <= 200
//      (each unconditionally excluding ALL 1-colour / prime kernels n < infinity
//      with sf(L) = d, including d = 15, 30 i.e. L = 120*k^2, 240*k^2).
//   3. Quartic reciprocity filter (1+i) in F_pi^{*2} on primes p = 1 (mod 80).
// =============================================================================

print "=== [1] MOD-11 UNIVERSAL 10-POINT / 12-TORSION COLLAPSE (ALL n) ===";
F11 := GF(11);
sq11 := { x^2 : x in F11 };
non_corner_pts := [ <x, y> : x in F11, y in F11 |
    not (x in {F11!0, 1} and y in {F11!0, 1}) and
    (x^2 + y^2) in sq11 and ((x-1)^2 + y^2) in sq11 and
    (x^2 + (y-1)^2) in sq11 and ((x-1)^2 + (y-1)^2) in sq11 ];
assert #non_corner_pts eq 4;
assert Set(non_corner_pts) eq { <F11!0, 6>, <F11!1, 6>, <F11!6, 0>, <F11!6, 1> };
print "Verified: ONLY 4 non-corner affine points in F_11^2:", non_corner_pts;

P11<t> := PolynomialRing(F11);
F121<ii> := ext<F11 | t^2 + 1>;
for n in [1..10] do
    E11 := EllipticCurve([F121!0, 0, 0, -F121!(n^2), 0]);
    G, mp := AbelianGroup(E11);
    assert #E11 eq 144 and Invariants(G) eq [12, 12];
    // 4 edge midpoints map to x(Q) = n*i*u/(u-(1+i)):
    xs := [ F121!n*ii*(F121!pt[1] + ii*F121!pt[2]) / ((F121!pt[1] - 1) + ii*(F121!pt[2] - 1))
            : pt in non_corner_pts ];
    assert #Set(xs) eq 4;
    for x in xs do
        ok, y := IsSquare(x^3 - (F121!n)^2 * x);
        assert ok;
        assert Order(E11![x, y]) eq 12;
        assert Order(E11![x, -y]) eq 12;
    end for;
    // 11 | L gives S_i = (n*i, y0) of order 4:
    ok4, y4 := IsSquare((F121!n*ii)^3 - (F121!n)^2 * (F121!n*ii));
    assert ok4;
    assert Order(E11![F121!n*ii, y4]) eq 4;
end for;
print "PASSED: For ALL n mod 11 in {1..10}, E_n(F_121) ~ (Z/12)^2, 4 midpoints -> 8 pts of order 12, 11|L -> 2 pts of order 4 (never order | 6).";

print "\n=== [2] FIVE-CURVE COUPLING & E_tri UNIVERSAL TORSION ===";
K<i> := QuadraticField(-1);
E := EllipticCurve([K!0, -(1+i), K!0, i, K!0]);
Ec := EllipticCurve([K!0, -(1-i), K!0, -i, K!0]);
assert jInvariant(E) eq 128;
assert Norm(Conductor(E)) eq 512;
assert not IsIsomorphic(E, Ec);
assert IsIsomorphic(QuadraticTwist(E, i), Ec);

// Check F_5 counts at both primes above 5:
F5 := GF(5);
E5_a := EllipticCurve([F5!0, -(1+2), 0, 2, 0]);
E5_b := EllipticCurve([F5!0, -(1+3), 0, 3, 0]);
assert #E5_a eq 8 and #E5_b eq 4;

// Check exact 5-division polynomial:
P<x> := PolynomialRing(K);
psi5 := DivisionPolynomial(E, 5);
assert Degree(psi5) eq 12;
assert #Roots(psi5) eq 0;
assert #Factorisation(psi5) eq 1;
expected_psi5 := 5*x^12 + (-20*i - 20)*x^11 + 94*i*x^10 + (-80*i + 80)*x^9 + 105*x^8
    + (-360*i - 360)*x^7 + 780*i*x^6 + (-496*i + 496)*x^5 - 445*x^4
    + (140*i + 140)*x^3 - 50*i*x^2 - 1;
assert psi5 eq expected_psi5;
print "PASSED: j(E_tri)=128, N(cond)=512, conj(E_tri)~E_tri^(i), #E_tri(F_5) in {4,8}, psi_5 irreducible deg 12 with 0 roots in Q(i).";

// Symbolic verification of the 4 three-corner maps:
R<u> := FunctionField(K);
assert (1+i-u)*(i-u)*(1-u) eq -1 * (u-1)*(u-i)*(u-1-i);
assert (i*(1-u))*(i*(1-u)-1)*(i*(1-u)-i) eq i * u*(u-1)*(u-1-i);
assert (1+i*u)*(i*u)*(1+i*u-i) eq -i * u*(u-i)*(u-1-i);
print "PASSED: All four 3-corner algebraic identities verified symbolically.";

print "\n=== [3] UNCONDITIONAL (GRH-FREE) RANK-0 TWISTS & 2-SELMER PARITY OF E_tri^(d) FOR d <= 200 ===";
rank0_exact := [];
sel2_zero := [];
parity_mismatches := 0;
sqfree_cnt := 0;
for d in [1..200] do
    if not IsSquarefree(d) then continue; end if;
    sqfree_cnt +:= 1;
    d_odd := d;
    while d_odd mod 2 eq 0 do d_odd := d_odd div 2; end while;
    Ed := QuadraticTwist(E, K!d);
    S2 := TwoSelmerGroup(Ed);
    s2rk := #Generators(S2) - 2;
    expected_par := (d_odd mod 8 in {1, 7}) select 0 else 1;
    if (s2rk mod 2) ne expected_par then
        parity_mismatches +:= 1;
    end if;
    if s2rk eq 0 then
        Append(~sel2_zero, d);
    end if;
    r1, r2 := RankBounds(Ed);
    if r2 eq 0 then
        Append(~rank0_exact, d);
    end if;
end for;
assert parity_mismatches eq 0;
print "Squarefree d <= 200 checked (GRH-free):", sqfree_cnt;
print "2-Selmer parity mismatches (d_odd mod 8 in {1,7} <-> even):", parity_mismatches;
print "Provably 2-Selmer rank 0 count =", #sel2_zero, "list =", sel2_zero;
print "Provably rank 0 (via RankBounds, GRH-free) count =", #rank0_exact;
print "Complete rank-0 list (d <= 200):", rank0_exact;
assert 1 in rank0_exact and 2 in rank0_exact and 15 in rank0_exact and 30 in rank0_exact;

print "\n=== [4] QUARTIC RECIPROCITY FILTER ON PRIMES p = 1 (mod 80) <= 25000 ===";
p80_total := 0;
p80_pass := 0;
p80_kill := 0;
for p in [81..25000 by 80] do
    if not IsPrime(p) then continue; end if;
    p80_total +:= 1;
    Fp := GF(p);
    ok, ip := IsSquare(Fp!(-1));
    assert ok;
    leg := LegendreSymbol(Integers()!(1 + ip), p);
    assert leg eq LegendreSymbol(Integers()!(1 - ip), p);
    // Also verify equivalence with p = a^2 + 64*b^2:
    fac := Factorisation(p * MaximalOrder(K));
    assert IsPrincipal(fac[1][1]);
    _, g := IsPrincipal(fac[1][1]);
    re := Integers()!Eltseq(K!g)[1];
    im := Integers()!Eltseq(K!g)[2];
    even_part := (re mod 2 eq 0) select re else im;
    assert (leg eq 1) eq (even_part mod 8 eq 0);
    if leg eq 1 then p80_pass +:= 1; else p80_kill +:= 1; end if;
end for;
printf "Primes p = 1 (mod 80) <= 25000: total=%o, pass (p=a^2+64b^2)=%o, killed by (1+i) non-sq=%o\n",
    p80_total, p80_pass, p80_kill;
assert p80_total eq 82 and p80_pass eq 41 and p80_kill eq 41;
print "\nALL V2.1.0 VERIFICATIONS PASSED 100% UNCONDITIONALLY!";
quit;
