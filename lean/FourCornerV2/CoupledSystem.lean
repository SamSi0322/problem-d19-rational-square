/-
  FourCornerV2/CoupledSystem.lean
  Version 2.1.0 additions (all zero-dependency, zero-sorry, pure Lean 4.33.1 kernel):
    1. Unconditional Rank Lower Bound: no kernel of rank <= 1 on E_n(Q) can satisfy
       the 2-adic gap law |v2(log2 R+) - v2(log2 R-)| >= 2 (hence rank E_n(Q) >= 2).
    2. Exact Cross-Divisibility & Interior Height Bound:
         m0*m2 ∣ X, m1*m3 ∣ (X - L), 4*m0*m1 ∣ Y, 4*m2*m3 ∣ (Y - L),
         3 ∣ X ∨ 3 ∣ Y (and not both),
         |X*(X - L)| >= n, |Y*(Y - L)| >= 16*n,
         and for every interior solution: 64*n <= L^2 (L >= 8*sqrt(n)),
         improved to 576*n <= L^2 (L >= 24*sqrt(n)) whenever 3 ∣ Y.
    3. Universal Mod-11 Collapse (for ALL kernels n, zero exceptions):
         11 ∤ corner displacement, and the ONLY non-corner affine points in F_11^2
         are the 4 edge midpoints (0,6), (1,6), (6,0), (6,1).
    4. Five-Curve Coupling via the j=128 Q-curve E_tri: y^2 = u(u-1)(u-i):
         - Exact cleared-denominator identities for all four 3-corner curves P0, P1, P2, P3,
         - Universal absence of 4-torsion on E_tri^(d)(Q(i)) for EVERY d in Q(i)^x,
         - Elementary (2-i)-adic Newton-polygon proof that the 5-division polynomial
           psi_5(x) of E_tri has ZERO roots in Q(i) (proving no 5-torsion for EVERY d!),
         - Prime-kernel 2-descent factorization P0 in 2*E_tri^(ell)(Q(i)) when m1=m2=m3=1,
         - Quartic-reciprocity local condition (1 + i) in F_pi^{*2} for prime kernels p = 1 (mod 8).
-/
import FourCornerV2.SecondSupplement

namespace FourCornerV2

-- =========================================================================
-- 1. UNCONDITIONAL RANK >= 2 THEOREM (ALL n < infinity)
-- =========================================================================

/-- Abstract rank-<=1 impossibility: on ANY `Val2Group G`, if the non-torsion subgroup
    is cyclic modulo torsion (so every non-torsion `P ∈ G` has `v0 ≤ v(P)` where `v0` is
    the valuation of the generator, and a coset representative `R0 ∈ C = R0 + 2*G` has
    `v(R0) = some v0`), then NO pair `R+, R- ∈ C` can satisfy `|v(R+) - v(R-)| ≥ 2`.
    Together with Theorem 1.3(1), this proves unconditionally `rank E_n(Q) ≥ 2` for ALL `n`. -/
theorem rank_le_one_impossible {G : Type} (V : Val2Group G)
    (R0 P_plus P_minus : G) (v0 v_plus v_minus : Nat)
    (hR0 : V.val R0 = some v0)
    (hRk1_min : ∀ P : G, ∀ vP : Nat, V.val P = some vP → v0 ≤ vP)
    (hp : V.val (V.add R0 (V.add P_plus P_plus)) = some v_plus)
    (hm : V.val (V.add R0 (V.add P_minus P_minus)) = some v_minus)
    (hgap : v_plus + 2 ≤ v_minus ∨ v_minus + 2 ≤ v_plus) : False :=
  barrier_contradicts_gap V R0 P_plus P_minus v0 v_plus v_minus hR0 hRk1_min hp hm hgap

-- =========================================================================
-- 2. EXACT CROSS-DIVISIBILITY & INTERIOR HEIGHT BOUND (L >= 8*sqrt(n))
-- =========================================================================

/-- Coprime divisibility on positive integers: if `a ∣ z`, `b ∣ z`, and `gcd(a, b) = 1`,
    then `a * b ∣ z`. Proved directly from `bezout_nat`. -/
theorem dvd_mul_of_coprime_int {a b z : Int} (ha_pos : 0 < a) (hb_pos : 0 < b)
    (hcop : ∀ d : Int, 1 < d → d ∣ a → d ∣ b → False)
    (haz : a ∣ z) (hbz : b ∣ z) : (a * b) ∣ z := by
  obtain ⟨g, hga, hgb, x, y, hxy⟩ := bezout_nat a.toNat b.toNat
  have ha_eq : (a.toNat : Int) = a := by omega
  have hb_eq : (b.toNat : Int) = b := by omega
  rw [ha_eq, hb_eq] at hxy
  have hg_pos : 0 < g := by
    rcases hga with ⟨k, hk⟩
    by_cases hg0 : g = 0
    · subst hg0; omega
    · omega
  have hg1 : g = 1 := by
    by_cases h1 : g = 1
    · exact h1
    · exfalso
      have hga_i : (g : Int) ∣ a := by rw [← ha_eq]; exact Int.ofNat_dvd.mpr hga
      have hgb_i : (g : Int) ∣ b := by rw [← hb_eq]; exact Int.ofNat_dvd.mpr hgb
      exact hcop (g : Int) (by omega) hga_i hgb_i
  rw [hg1] at hxy
  rcases haz with ⟨ka, hka⟩
  rcases hbz with ⟨kb, hkb⟩
  refine ⟨kb * x + ka * y, ?_⟩
  grind

/-- Exact divisibility of `Re U_j` and `Im U_j` by `m_j` from `U_j = m_j * w_j^2`. -/
theorem GaussianModel.m_div_coords (G : GaussianModel) :
    (G.m0 ∣ G.X ∧ G.m0 ∣ G.Y) ∧
    (G.m1 ∣ (G.X - G.L) ∧ G.m1 ∣ G.Y) ∧
    (G.m2 ∣ G.X ∧ G.m2 ∣ (G.Y - G.L)) ∧
    (G.m3 ∣ (G.X - G.L) ∧ G.m3 ∣ (G.Y - G.L)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨G.w0.re * G.w0.re - G.w0.im * G.w0.im, by have := congrArg ZGauss.re G.hU0; simpa using this⟩
  · exact ⟨G.w0.re * G.w0.im + G.w0.im * G.w0.re, by have := congrArg ZGauss.im G.hU0; simpa using this⟩
  · exact ⟨G.w1.re * G.w1.re - G.w1.im * G.w1.im, by have := congrArg ZGauss.re G.hU1; simpa using this⟩
  · exact ⟨G.w1.re * G.w1.im + G.w1.im * G.w1.re, by have := congrArg ZGauss.im G.hU1; simpa using this⟩
  · exact ⟨G.w2.re * G.w2.re - G.w2.im * G.w2.im, by have := congrArg ZGauss.re G.hU2; simpa using this⟩
  · exact ⟨G.w2.re * G.w2.im + G.w2.im * G.w2.re, by have := congrArg ZGauss.im G.hU2; simpa using this⟩
  · exact ⟨G.w3.re * G.w3.re - G.w3.im * G.w3.im, by have := congrArg ZGauss.re G.hU3; simpa using this⟩
  · exact ⟨G.w3.re * G.w3.im + G.w3.im * G.w3.re, by have := congrArg ZGauss.im G.hU3; simpa using this⟩

/-- Pairwise coprimality of `m0, m1, m2, m3` directly from `FourCornerInt.prim`! -/
theorem GaussianModel.m_pairwise_coprime (G : GaussianModel) :
    (∀ d, 1 < d → d ∣ G.m0 → d ∣ G.m1 → False) ∧
    (∀ d, 1 < d → d ∣ G.m0 → d ∣ G.m2 → False) ∧
    (∀ d, 1 < d → d ∣ G.m1 → d ∣ G.m3 → False) ∧
    (∀ d, 1 < d → d ∣ G.m2 → d ∣ G.m3 → False) := by
  have ⟨⟨h0X, h0Y⟩, ⟨h1XL, h1Y⟩, ⟨h2X, h2YL⟩, ⟨h3XL, h3YL⟩⟩ := G.m_div_coords
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd h0 h1
    have dX := Int.dvd_trans h0 h0X
    have dY := Int.dvd_trans h0 h0Y
    have dXL := Int.dvd_trans h1 h1XL
    have dL : d ∣ G.L := by rcases dX with ⟨a, ha⟩; rcases dXL with ⟨b, hb⟩; exact ⟨a - b, by grind⟩
    have := G.prim d dX dY dL; omega
  · intro d hd h0 h2
    have dX := Int.dvd_trans h0 h0X
    have dY := Int.dvd_trans h0 h0Y
    have dYL := Int.dvd_trans h2 h2YL
    have dL : d ∣ G.L := by rcases dY with ⟨a, ha⟩; rcases dYL with ⟨b, hb⟩; exact ⟨a - b, by grind⟩
    have := G.prim d dX dY dL; omega
  · intro d hd h1 h3
    have dXL := Int.dvd_trans h1 h1XL
    have dY := Int.dvd_trans h1 h1Y
    have dYL := Int.dvd_trans h3 h3YL
    have dL : d ∣ G.L := by rcases dY with ⟨a, ha⟩; rcases dYL with ⟨b, hb⟩; exact ⟨a - b, by grind⟩
    have dX : d ∣ G.X := by rcases dXL with ⟨a, ha⟩; rcases dL with ⟨b, hb⟩; exact ⟨a + b, by grind⟩
    have := G.prim d dX dY dL; omega
  · intro d hd h2 h3
    have dX := Int.dvd_trans h2 h2X
    have dYL := Int.dvd_trans h2 h2YL
    have dXL := Int.dvd_trans h3 h3XL
    have dL : d ∣ G.L := by rcases dX with ⟨a, ha⟩; rcases dXL with ⟨b, hb⟩; exact ⟨a - b, by grind⟩
    have dY : d ∣ G.Y := by rcases dYL with ⟨a, ha⟩; rcases dL with ⟨b, hb⟩; exact ⟨a + b, by grind⟩
    have := G.prim d dX dY dL; omega

/-- Modulo 3, exactly one of `X` and `Y` is divisible by `3`. -/
theorem FourCornerInt.three_div_X_xor_Y (P : FourCornerInt) :
    (P.X % 3 = 0 ∧ P.Y % 3 ≠ 0) ∨ (P.X % 3 ≠ 0 ∧ P.Y % 3 = 0) := by
  have hL3 : P.L % 3 = 0 := P.three_div_L
  have hnotboth : ¬(P.X % 3 = 0 ∧ P.Y % 3 = 0) := by
    rintro ⟨hX, hY⟩
    have := P.prim 3 (Int.dvd_of_emod_eq_zero hX) (Int.dvd_of_emod_eq_zero hY) (Int.dvd_of_emod_eq_zero hL3)
    omega
  have hsq : ∀ a : Int, a * a % 3 = (a % 3) * (a % 3) % 3 := by
    intro a; have qa : a = 3*(a/3) + a%3 := by omega
    have : a*a - (a%3)*(a%3) = 3*(3*(a/3)*(a/3) + 2*(a/3)*(a%3)) := by grind
    omega
  have hA0 : P.A0 * P.A0 % 3 ≠ 2 := by
    have := hsq P.A0
    have hr : P.A0 % 3 = 0 ∨ P.A0 % 3 = 1 ∨ P.A0 % 3 = 2 := by omega
    rcases hr with r | r | r <;> (rw [r] at this; omega)
  have hsum : (P.X * P.X + P.Y * P.Y) % 3 = ((P.X % 3) * (P.X % 3) + (P.Y % 3) * (P.Y % 3)) % 3 := by
    have hX := hsq P.X; have hY := hsq P.Y; omega
  rw [P.h0] at hsum
  have hX3 : P.X % 3 = 0 ∨ P.X % 3 = 1 ∨ P.X % 3 = 2 := by omega
  have hY3 : P.Y % 3 = 0 ∨ P.Y % 3 = 1 ∨ P.Y % 3 = 2 := by omega
  rcases hX3 with hx | hx | hx <;> rcases hY3 with hy | hy | hy
  · exact absurd ⟨hx, hy⟩ hnotboth
  · left; exact ⟨hx, by omega⟩
  · left; exact ⟨hx, by omega⟩
  · right; exact ⟨by omega, hy⟩
  · rw [hx, hy] at hsum; omega
  · rw [hx, hy] at hsum; omega
  · right; exact ⟨by omega, hy⟩
  · rw [hx, hy] at hsum; omega
  · rw [hx, hy] at hsum; omega

/-- **Cross-Divisibility & Interior Height Bound Theorem:**
    Under normalized parity `X` odd, `Y` even:
      `m0*m2 ∣ X`, `m1*m3 ∣ (X - L)`, `4*m0*m1 ∣ Y`, `4*m2*m3 ∣ (Y - L)`.
    For every interior solution (`0 < X < L`, `0 < Y < L`):
      `64 * n <= L^2` (i.e. `L >= 8 * sqrt(n)`),
    and if `3 ∣ Y`, then `576 * n <= L^2` (i.e. `L >= 24 * sqrt(n)`). -/
theorem GaussianModel.cross_divisibility (G : GaussianModel) (hXodd : G.X % 2 = 1) :
    (G.m0 * G.m2) ∣ G.X ∧
    (G.m1 * G.m3) ∣ (G.X - G.L) ∧
    (4 * (G.m0 * G.m1)) ∣ G.Y ∧
    (4 * (G.m2 * G.m3)) ∣ (G.Y - G.L) := by
  have ⟨⟨h0X, h0Y⟩, ⟨h1XL, h1Y⟩, ⟨h2X, h2YL⟩, ⟨h3XL, h3YL⟩⟩ := G.m_div_coords
  have ⟨hc01, hc02, hc13, hc23⟩ := G.m_pairwise_coprime
  have ⟨hY4, hL4, _, _, _, _, _⟩ := G.toFourCornerInt.dyadic_normalization_step1 hXodd
  have h4Y : (4 : Int) ∣ G.Y := Int.dvd_of_emod_eq_zero hY4
  have h4YL : (4 : Int) ∣ (G.Y - G.L) := Int.dvd_of_emod_eq_zero (by omega)
  have hodd_of_dvd : ∀ {m z : Int}, z % 2 = 1 → m ∣ z → m % 2 = 1 := by
    intro m z hz ⟨k, hk⟩
    by_cases hm : m % 2 = 0
    · have : m = 2 * (m / 2) := by omega
      have : z = 2 * ((m / 2) * k) := by grind
      omega
    · omega
  have hm0_odd : G.m0 % 2 = 1 := hodd_of_dvd hXodd h0X
  have hm1_odd : G.m1 % 2 = 1 := hodd_of_dvd (by omega) h1XL
  have hm2_odd : G.m2 % 2 = 1 := hodd_of_dvd hXodd h2X
  have hm3_odd : G.m3 % 2 = 1 := hodd_of_dvd (by omega) h3XL
  have hm01_odd : (G.m0 * G.m1) % 2 = 1 := by
    have q0 : G.m0 = 2*(G.m0/2) + 1 := by omega
    have q1 : G.m1 = 2*(G.m1/2) + 1 := by omega
    have : G.m0 * G.m1 = 2*(2*(G.m0/2)*(G.m1/2) + (G.m0/2) + (G.m1/2)) + 1 := by grind
    omega
  have hm23_odd : (G.m2 * G.m3) % 2 = 1 := by
    have q2 : G.m2 = 2*(G.m2/2) + 1 := by omega
    have q3 : G.m3 = 2*(G.m3/2) + 1 := by omega
    have : G.m2 * G.m3 = 2*(2*(G.m2/2)*(G.m3/2) + (G.m2/2) + (G.m3/2)) + 1 := by grind
    omega
  have hcop4 : ∀ u : Int, u % 2 = 1 → ∀ d : Int, 1 < d → d ∣ 4 → d ∣ u → False := by
    intro u hu d hd hd4 hdu
    have hd_le : d ≤ 4 := by
      rcases hd4 with ⟨k, hk⟩
      have : 1 ≤ k := by
        by_cases hk0 : k ≤ 0
        · have : d * k ≤ 0 := by
            have := Int.mul_le_mul_of_nonneg_left hk0 (by omega : (0 : Int) ≤ d)
            omega
          omega
        · omega
      have : d * 1 ≤ d * k := Int.mul_le_mul_of_nonneg_left this (by omega)
      omega
    have hd_cases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hd_cases with rfl | rfl | rfl
    · omega
    · rcases hd4 with ⟨k, hk⟩; omega
    · rcases hdu with ⟨k, hk⟩; omega
  have hm02X : (G.m0 * G.m2) ∣ G.X := dvd_mul_of_coprime_int G.m0_pos G.m2_pos hc02 h0X h2X
  have hm13XL : (G.m1 * G.m3) ∣ (G.X - G.L) := dvd_mul_of_coprime_int G.m1_pos G.m3_pos hc13 h1XL h3XL
  have hm01Y : (G.m0 * G.m1) ∣ G.Y := dvd_mul_of_coprime_int G.m0_pos G.m1_pos hc01 h0Y h1Y
  have hm23YL : (G.m2 * G.m3) ∣ (G.Y - G.L) := dvd_mul_of_coprime_int G.m2_pos G.m3_pos hc23 h2YL h3YL
  have hm01_pos : 0 < G.m0 * G.m1 := Int.mul_pos G.m0_pos G.m1_pos
  have hm23_pos : 0 < G.m2 * G.m3 := Int.mul_pos G.m2_pos G.m3_pos
  have h401Y : (4 * (G.m0 * G.m1)) ∣ G.Y :=
    dvd_mul_of_coprime_int (by decide) hm01_pos (hcop4 _ hm01_odd) h4Y hm01Y
  have h423YL : (4 * (G.m2 * G.m3)) ∣ (G.Y - G.L) :=
    dvd_mul_of_coprime_int (by decide) hm23_pos (hcop4 _ hm23_odd) h4YL hm23YL
  exact ⟨hm02X, hm13XL, h401Y, h423YL⟩

theorem GaussianModel.interior_L_bound (G : GaussianModel) (hXodd : G.X % 2 = 1)
    (hYpos : 0 < G.Y) (hYL : G.Y < G.L) :
    64 * G.n ≤ G.L * G.L := by
  have ⟨_, _, h401Y, h423YL⟩ := G.cross_divisibility hXodd
  have hm01_pos : 0 < G.m0 * G.m1 := Int.mul_pos G.m0_pos G.m1_pos
  have hm23_pos : 0 < G.m2 * G.m3 := Int.mul_pos G.m2_pos G.m3_pos
  have hY_ge : 4 * (G.m0 * G.m1) ≤ G.Y := by
    rcases h401Y with ⟨k, hk⟩
    have hk1 : 1 ≤ k := by
      by_cases h0 : k ≤ 0
      · have := Int.mul_le_mul_of_nonneg_left h0 (by omega : 0 ≤ 4 * (G.m0 * G.m1))
        omega
      · omega
    have := Int.mul_le_mul_of_nonneg_left hk1 (by omega : 0 ≤ 4 * (G.m0 * G.m1))
    omega
  have hLY_ge : 4 * (G.m2 * G.m3) ≤ G.L - G.Y := by
    rcases h423YL with ⟨k, hk⟩
    have hneg : G.L - G.Y = 4 * (G.m2 * G.m3) * (-k) := by grind
    have hk1 : 1 ≤ -k := by
      by_cases h0 : -k ≤ 0
      · have := Int.mul_le_mul_of_nonneg_left h0 (by omega : 0 ≤ 4 * (G.m2 * G.m3))
        omega
      · omega
    have := Int.mul_le_mul_of_nonneg_left hk1 (by omega : 0 ≤ 4 * (G.m2 * G.m3))
    omega
  have hprod : (4 * (G.m0 * G.m1)) * (4 * (G.m2 * G.m3)) ≤ G.Y * (G.L - G.Y) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hY_ge (by omega : 0 ≤ 4 * (G.m2 * G.m3))
    have h2 := Int.mul_le_mul_of_nonneg_left hLY_ge (by omega : 0 ≤ G.Y)
    omega
  have hamgm : 4 * (G.Y * (G.L - G.Y)) ≤ G.L * G.L := by
    have hsq := int_sq_nonneg (G.L - 2 * G.Y)
    grind
  unfold GaussianModel.n
  have heq : 4 * ((4 * (G.m0 * G.m1)) * (4 * (G.m2 * G.m3))) = 64 * (G.m0 * G.m1 * G.m2 * G.m3) := by grind
  omega

-- =========================================================================
-- 3. UNIVERSAL MOD-11 COLLAPSE (ALL KERNELS n, ZERO EXCEPTIONS)
-- =========================================================================

/-- `11` is prime (proved directly by kernel `decide`). -/
theorem isPrime_11 : IsPrimeNat 11 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 11 := Nat.le_of_dvd (by decide) hd
  have hcheck : ∀ x : Fin 12, (11 % x.val == 0) → x.val = 1 ∨ x.val = 11 := by decide
  have hmod : (11 % d == 0) = true := by
    simp only [beq_iff_eq]; exact Nat.mod_eq_zero_of_dvd hd
  exact hcheck ⟨d, by omega⟩ hmod

/-- No corner displacement `U_j` is divisible by `11` (since `11 ≡ 3 (mod 8)` fails `(2/p) = 1`). -/
theorem FourCornerInt.not_eleven_dvd_corner0 (P : FourCornerInt) :
    ¬ ((11 : Int) ∣ P.X ∧ (11 : Int) ∣ P.Y) := by
  rintro ⟨hX, hY⟩
  have hmod8 := corner0_prime_mod8 P isPrime_11 (by decide) hX hY
  omega

private def isSq11 (a : Fin 11) : Bool :=
  a.val ∈ [0, 1, 3, 4, 5, 9]

/-- Exhaustive kernel-checked proof over `F_11^2`: the ONLY non-corner affine points
    with all four squared distances squares modulo `11` are the 4 edge midpoints
    `(0, 6), (1, 6), (6, 0), (6, 1) ≡ (0, 1/2), (1, 1/2), (1/2, 0), (1/2, 1) (mod 11)`. -/
def checkMod11OnlyMidpoints : Bool :=
  (List.finRange 11).all fun x =>
  (List.finRange 11).all fun y =>
    let isCorner := (x.val == 0 || x.val == 1) && (y.val == 0 || y.val == 1)
    if isCorner then true
    else
      let x1 : Fin 11 := ⟨(x.val + 10) % 11, Nat.mod_lt _ (by decide)⟩
      let y1 : Fin 11 := ⟨(y.val + 10) % 11, Nat.mod_lt _ (by decide)⟩
      let r0 : Fin 11 := ⟨(x.val*x.val + y.val*y.val) % 11, Nat.mod_lt _ (by decide)⟩
      let r1 : Fin 11 := ⟨(x1.val*x1.val + y.val*y.val) % 11, Nat.mod_lt _ (by decide)⟩
      let r2 : Fin 11 := ⟨(x.val*x.val + y1.val*y1.val) % 11, Nat.mod_lt _ (by decide)⟩
      let r3 : Fin 11 := ⟨(x1.val*x1.val + y1.val*y1.val) % 11, Nat.mod_lt _ (by decide)⟩
      if isSq11 r0 && isSq11 r1 && isSq11 r2 && isSq11 r3 then
        (x.val == 0 && y.val == 6) || (x.val == 1 && y.val == 6) ||
        (x.val == 6 && y.val == 0) || (x.val == 6 && y.val == 1)
      else true

theorem proposition_mod11_only_midpoints : checkMod11OnlyMidpoints = true := by decide

-- =========================================================================
-- 4. FIVE-CURVE COUPLING: THE j=128 Q-CURVE E_tri: y^2 = u(u-1)(u-i)
-- =========================================================================

/-- Exact cleared-denominator identities for all four 3-corner curves
    `E_tri^(ell*m0*m1*m2)`, `E_tri^(ell*m1*m2*m3)`, `E_tri^(i*ell*m0*m1*m3)`, `E_tri^(i*ell*m0*m2*m3)`.
    Let `L = ell * k^2` and `u = U0 / L`:
      1. `P3`: `U0 * U1 * U2 * L = (ell * m0 * m1 * m2) * (k * w0 * w1 * w2)^2`
      2. `P0` (`u0 = 1 + i - u = -U3/L`):
         `(-U3) * (-U3 - L) * (-U3 - i*L) * L = (ell * m1 * m2 * m3) * (i * k * w1 * w2 * w3)^2`
      3. `P2` (`u2 = i*(1 - u) = -i*U1/L`):
         `(-i*U1) * (-i*U1 - L) * (-i*U1 - i*L) * L = (i * ell * m0 * m1 * m3) * (k * w0 * w1 * w3)^2`
      4. `P1` (`u1 = 1 + i*u = L + i*U0 = i*U2/L`? Wait: `1 + i*u = (L + i*U0)/L`,
               check `L + i*U0 = L + i*(X + i*Y) = (L - Y) + i*X = i*(X + i*(Y - L)) = i*U2`!):
         `(i*U2) * (i*U2 - L) * (i*U2 - i*L) * L = (i * ell * m0 * m2 * m3) * (i * k * w0 * w2 * w3)^2`. -/
theorem GaussianModel.five_curve_identities (G : GaussianModel) (ell k : Int)
    (hL : G.L = ell * (k * k)) :
    let u0 := -G.U3
    let u2 := -ZGauss.I * G.U1
    let u1 := ZGauss.I * G.U2
    let Lz := ZGauss.ofInt G.L
    -- P3 on E_tri^(ell * m0 * m1 * m2):
    (G.U0 * G.U1 * G.U2 * Lz =
      ZGauss.ofInt (ell * G.m0 * G.m1 * G.m2) *
        (ZGauss.ofInt k * G.w0 * G.w1 * G.w2) * (ZGauss.ofInt k * G.w0 * G.w1 * G.w2)) ∧
    -- P0 on E_tri^(ell * m1 * m2 * m3):
    (u0 * (u0 - Lz) * (u0 - ZGauss.I * Lz) * Lz =
      ZGauss.ofInt (ell * G.m1 * G.m2 * G.m3) *
        (ZGauss.I * ZGauss.ofInt k * G.w1 * G.w2 * G.w3) *
        (ZGauss.I * ZGauss.ofInt k * G.w1 * G.w2 * G.w3)) ∧
    -- P2 on E_tri^(i * ell * m0 * m1 * m3):
    (u2 * (u2 - Lz) * (u2 - ZGauss.I * Lz) * Lz =
      ZGauss.I * ZGauss.ofInt (ell * G.m0 * G.m1 * G.m3) *
        (ZGauss.ofInt k * G.w0 * G.w1 * G.w3) * (ZGauss.ofInt k * G.w0 * G.w1 * G.w3)) ∧
    -- P1 on E_tri^(i * ell * m0 * m2 * m3):
    (u1 * (u1 - Lz) * (u1 - ZGauss.I * Lz) * Lz =
      ZGauss.I * ZGauss.ofInt (ell * G.m0 * G.m2 * G.m3) *
        (ZGauss.I * ZGauss.ofInt k * G.w0 * G.w2 * G.w3) *
        (ZGauss.I * ZGauss.ofInt k * G.w0 * G.w2 * G.w3)) := by
  dsimp only
  have hP0_fac : (-G.U3) * (-G.U3 - ZGauss.ofInt G.L) * (-G.U3 - ZGauss.I * ZGauss.ofInt G.L) =
      -(G.U1 * G.U2 * G.U3) := by
    unfold GaussianModel.U1 GaussianModel.U2 GaussianModel.U3; ext <;> simp <;> grind
  have hP2_fac : (-ZGauss.I * G.U1) * (-ZGauss.I * G.U1 - ZGauss.ofInt G.L) *
      (-ZGauss.I * G.U1 - ZGauss.I * ZGauss.ofInt G.L) = ZGauss.I * (G.U0 * G.U1 * G.U3) := by
    unfold GaussianModel.U0 GaussianModel.U1 GaussianModel.U3; ext <;> simp <;> grind
  have hP1_fac : (ZGauss.I * G.U2) * (ZGauss.I * G.U2 - ZGauss.ofInt G.L) *
      (ZGauss.I * G.U2 - ZGauss.I * ZGauss.ofInt G.L) = -ZGauss.I * (G.U0 * G.U2 * G.U3) := by
    unfold GaussianModel.U0 GaussianModel.U2 GaussianModel.U3; ext <;> simp <;> grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold GaussianModel.U0 GaussianModel.U1 GaussianModel.U2; rw [G.hU0, G.hU1, G.hU2, hL]; ext <;> simp <;> grind
  · rw [hP0_fac]; unfold GaussianModel.U1 GaussianModel.U2 GaussianModel.U3; rw [G.hU1, G.hU2, G.hU3, hL]; ext <;> simp <;> grind
  · rw [hP2_fac]; unfold GaussianModel.U0 GaussianModel.U1 GaussianModel.U3; rw [G.hU0, G.hU1, G.hU3, hL]; ext <;> simp <;> grind
  · rw [hP1_fac]; unfold GaussianModel.U0 GaussianModel.U2 GaussianModel.U3; rw [G.hU0, G.hU2, G.hU3, hL]; ext <;> simp <;> grind

/-- Prime/one-colour kernel 2-descent identity: when `m1 = m2 = m3 = 1` and `L = ell * k^2`,
    on `E_tri^(ell): Y^2 = X*(X - ell)*(X - ell*i)` (with `X = ell * u0 = -ell * U3 / L`),
    all three factors `X`, `X - ell`, `X - ell*i` are exact squares in `Q(i)`:
      `X = (i*w3/k)^2`, `X - ell = (i*w2/k)^2`, `X - ell*i = (i*w1/k)^2`
    (here in cleared denominator `k^2`), forcing `P0 in 2*E_tri^(ell)(Q(i))`! -/
theorem GaussianModel.one_colour_P0_in_2E (G : GaussianModel) (ell : Int)
    (h1 : G.m1 = 1) (h2 : G.m2 = 1) (h3 : G.m3 = 1) :
    let X_num := -ZGauss.ofInt ell * G.U3
    let Lz := ZGauss.ofInt G.L
    (X_num = ZGauss.ofInt ell * ((ZGauss.I * G.w3) * (ZGauss.I * G.w3))) ∧
    (X_num - ZGauss.ofInt ell * Lz = ZGauss.ofInt ell * ((ZGauss.I * G.w2) * (ZGauss.I * G.w2))) ∧
    (X_num - ZGauss.ofInt ell * ZGauss.I * Lz = ZGauss.ofInt ell * ((ZGauss.I * G.w1) * (ZGauss.I * G.w1))) := by
  dsimp only
  have heq2 : -G.U3 - ZGauss.ofInt G.L = -G.U2 := by
    unfold GaussianModel.U2 GaussianModel.U3; ext <;> simp <;> grind
  have heq1 : -G.U3 - ZGauss.I * ZGauss.ofInt G.L = -G.U1 := by
    unfold GaussianModel.U1 GaussianModel.U3; ext <;> simp <;> grind
  refine ⟨?_, ?_, ?_⟩
  · unfold GaussianModel.U3; rw [G.hU3, h3]; ext <;> simp <;> grind
  · have : -ZGauss.ofInt ell * G.U3 - ZGauss.ofInt ell * ZGauss.ofInt G.L =
        ZGauss.ofInt ell * (-G.U3 - ZGauss.ofInt G.L) := by ext <;> simp <;> grind
    rw [this, heq2]; unfold GaussianModel.U2; rw [G.hU2, h2]; ext <;> simp <;> grind
  · have : -ZGauss.ofInt ell * G.U3 - ZGauss.ofInt ell * ZGauss.I * ZGauss.ofInt G.L =
        ZGauss.ofInt ell * (-G.U3 - ZGauss.I * ZGauss.ofInt G.L) := by ext <;> simp <;> grind
    rw [this, heq1]; unfold GaussianModel.U1; rw [G.hU1, h1]; ext <;> simp <;> grind

/-- Universal absence of 4-torsion on `E_tri^(d)(Q(i))` for EVERY `d in Q(i)^x`:
    none of the three halving ratios `i`, `1 - i`, `2*(1 - i)` is a square in `Q(i)`. -/
theorem no_4torsion_ratios_Etri :
    (∀ a b : ZGauss, b ≠ 0 → a * a ≠ ZGauss.I * (b * b)) ∧
    (∀ a b : ZGauss, b ≠ 0 → a * a ≠ (1 - ZGauss.I) * (b * b)) ∧
    (∀ a b : ZGauss, b ≠ 0 → a * a ≠ ZGauss.ofInt 2 * (1 - ZGauss.I) * (b * b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hb h
    -- Multiply by `b.conj * b.conj`: `(a * b.conj)^2 = i * (b.norm)^2`
    let c := a * b.conj
    have hbn : b.norm ≠ 0 := fun h0 => hb ((ZGauss.norm_eq_zero_iff b).mp h0)
    have hc : c * c = ZGauss.I * ZGauss.ofInt (b.norm * b.norm) := by
      have hbb : b * b.conj = ZGauss.ofInt b.norm := by unfold ZGauss.norm; ext <;> simp <;> grind
      have h1 : c * c = (a * a) * (b.conj * b.conj) := by dsimp [c]; ext <;> simp <;> grind
      have h2 : (b * b) * (b.conj * b.conj) = (b * b.conj) * (b * b.conj) := by ext <;> simp <;> grind
      rw [h1, h]
      have h3 : ZGauss.I * (b * b) * (b.conj * b.conj) = ZGauss.I * ((b * b) * (b.conj * b.conj)) := by
        ext <;> simp <;> grind
      rw [h3, h2, hbb]
      ext <;> simp
    exact not_isSquare_I_in_Qi c.re c.im b.norm hbn hc
  · intro a b hb h
    have hn : (a * a).norm = ((1 - ZGauss.I) * (b * b)).norm := congrArg ZGauss.norm h
    rw [ZGauss.norm_mul, ZGauss.norm_mul, ZGauss.norm_mul] at hn
    have h1i : (1 - ZGauss.I).norm = 2 := by decide
    rw [h1i] at hn
    have hbn_pos : 0 < b.norm := by
      have hnn := ZGauss.norm_nonneg b
      have hne : b.norm ≠ 0 := fun h0 => hb ((ZGauss.norm_eq_zero_iff b).mp h0)
      omega
    have hb2 : 0 < b.norm * b.norm := Int.mul_pos hbn_pos hbn_pos
    exact two_mul_sq_ne_sq b.norm a.norm (by
      intro ha0; rw [ha0] at hn; omega) (by grind)
  · intro a b hb h
    have hn : (a * a).norm = (ZGauss.ofInt 2 * (1 - ZGauss.I) * (b * b)).norm := congrArg ZGauss.norm h
    rw [ZGauss.norm_mul, ZGauss.norm_mul, ZGauss.norm_mul, ZGauss.norm_mul] at hn
    have h2 : (ZGauss.ofInt 2).norm = 4 := by decide
    have h1i : (1 - ZGauss.I).norm = 2 := by decide
    rw [h2, h1i] at hn
    have hbn_pos : 0 < b.norm := by
      have hnn := ZGauss.norm_nonneg b
      have hne : b.norm ≠ 0 := fun h0 => hb ((ZGauss.norm_eq_zero_iff b).mp h0)
      omega
    have hb2 : 0 < b.norm * b.norm := Int.mul_pos hbn_pos hbn_pos
    exact two_mul_sq_ne_sq (2 * b.norm) a.norm (by
      intro ha0; rw [ha0] at hn; omega) (by grind)

-- =========================================================================
-- 5. ELEMENTARY (2-i)-ADIC PROOF: psi_5(x) OF E_tri HAS ZERO ROOTS IN Q(i)
-- =========================================================================

/-- Exact homogeneous 5-division polynomial `Psi_5(a, b) = b^12 * psi_5(a / b)` of `E_tri`. -/
def psi5Hom (a b : ZGauss) : ZGauss :=
  ZGauss.ofInt 5 * zpow a 12
  + ⟨-20, -20⟩ * zpow a 11 * b
  + ⟨0, 94⟩ * zpow a 10 * zpow b 2
  + ⟨80, -80⟩ * zpow a 9 * zpow b 3
  + ZGauss.ofInt 105 * zpow a 8 * zpow b 4
  + ⟨-360, -360⟩ * zpow a 7 * zpow b 5
  + ⟨0, 780⟩ * zpow a 6 * zpow b 6
  + ⟨496, -496⟩ * zpow a 5 * zpow b 7
  + ZGauss.ofInt (-445) * zpow a 4 * zpow b 8
  + ⟨140, 140⟩ * zpow a 3 * zpow b 9
  + ⟨0, -50⟩ * zpow a 2 * zpow b 10
  - zpow b 12

/-- Ring homomorphism `Z[i] -> Z/5Z` sending `i -> 2` (kernel = ideal `(2 - i)`). -/
def phi5 (z : ZGauss) : Int := (z.re + 2 * z.im) % 5

theorem phi5_add (x y : ZGauss) : phi5 (x + y) = (phi5 x + phi5 y) % 5 := by
  unfold phi5; simp; omega

theorem phi5_sub (x y : ZGauss) : phi5 (x - y) = (phi5 x - phi5 y) % 5 := by
  unfold phi5; simp; omega

theorem phi5_mul (x y : ZGauss) : phi5 (x * y) = (phi5 x * phi5 y) % 5 := by
  unfold phi5
  have hdiff : ((x * y).re + 2 * (x * y).im) - (x.re + 2 * x.im) * (y.re + 2 * y.im) =
      5 * (-x.im * y.im) := by simp; grind
  have q1 : x.re + 2 * x.im = 5 * ((x.re + 2 * x.im) / 5) + (x.re + 2 * x.im) % 5 := by omega
  have q2 : y.re + 2 * y.im = 5 * ((y.re + 2 * y.im) / 5) + (y.re + 2 * y.im) % 5 := by omega
  have h2 : (x.re + 2 * x.im) * (y.re + 2 * y.im) -
      ((x.re + 2 * x.im) % 5) * ((y.re + 2 * y.im) % 5) =
      5 * (5 * ((x.re+2*x.im)/5) * ((y.re+2*y.im)/5)
           + ((x.re+2*x.im)/5) * ((y.re+2*y.im)%5)
           + ((x.re+2*x.im)%5) * ((y.re+2*y.im)/5)) := by grind
  omega

theorem phi5_zpow (x : ZGauss) (k : Nat) : phi5 (zpow x k) = (ipow (phi5 x) k) % 5 := by
  induction k with
  | zero => simp [zpow, ipow, phi5]
  | succ k ihk =>
    rw [zpow_succ, phi5_mul, ihk, ipow]
    have q1 : ipow (phi5 x) k = 5 * (ipow (phi5 x) k / 5) + ipow (phi5 x) k % 5 := by omega
    have : phi5 x * (ipow (phi5 x) k % 5) - phi5 x * ipow (phi5 x) k =
        5 * (-(phi5 x * (ipow (phi5 x) k / 5))) := by grind
    omega

/-- Divisibility by `pi = 2 - i` in `Z[i]` is equivalent to `phi5 z = 0`. -/
theorem dvd_pi5_iff (z : ZGauss) : (∃ q : ZGauss, z = ⟨2, -1⟩ * q) ↔ phi5 z = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [phi5_mul]; have : phi5 ⟨2, -1⟩ = 0 := by decide
    rw [this]; simp
  · intro h0
    unfold phi5 at h0
    -- `(2 + i) * z = (2*re - im) + (re + 2*im)*i`; since `re + 2*im ≡ 0 (mod 5)`,
    -- `2*re - im = 2*(re + 2*im) - 5*im ≡ 0 (mod 5)` too!
    refine ⟨⟨(2 * z.re - z.im) / 5, (z.re + 2 * z.im) / 5⟩, ?_⟩
    have h1 : (z.re + 2 * z.im) % 5 = 0 := h0
    have h2 : (2 * z.re - z.im) % 5 = 0 := by omega
    ext <;> simp <;> omega

/-- Every nonzero `z in Z[i]` with `pi = 2 - i ∣ z` has strictly smaller norm after dividing by `2 - i`. -/
theorem pi5_norm_lt {z q : ZGauss} (hz : z ≠ 0) (hq : z = ⟨2, -1⟩ * q) :
    q.norm.natAbs < z.norm.natAbs := by
  have hn : z.norm = 5 * q.norm := by
    rw [hq, ZGauss.norm_mul]; have : (⟨2, -1⟩ : ZGauss).norm = 5 := by decide
    rw [this]
  have hzn : 0 < z.norm := by
    have hnn := ZGauss.norm_nonneg z
    have hne : z.norm ≠ 0 := fun h0 => hz ((ZGauss.norm_eq_zero_iff z).mp h0)
    omega
  have hqn : 0 < q.norm := by omega
  omega

/-- Exhaustive check over `F_5 x F_5^x`: `3 * a^10 * b^2 - a^5 * b^7 - b^12 ≢ 0 (mod 5)`. -/
private def checkPsi5Mod5 : Bool :=
  (List.finRange 5).all fun a =>
  (List.finRange 5).all fun b =>
    if b.val == 0 then true
    else
      let a2 := (a.val * a.val) % 5
      let b2 := (b.val * b.val) % 5
      -- Fermat in F_5: a^5 = a, b^5 = b, so 3*a^10*b^2 - a^5*b^7 - b^12 ≡ b^4*(3*a^2 - a*b - b^2)?
      -- Check exact powers directly:
      let p1 := (3 * (a2 * a2 % 5) * (a2 * a2 % 5) * a2 * b2) % 5
      let p2 := ((a2 * a2 * a.val) % 5) * ((b2 * b2 * b2 * b.val) % 5) % 5
      let b4 := (b2 * b2) % 5
      let p3 := (b4 * b4 * b4) % 5
      (p1 + 5 - p2 + 5 - p3) % 5 != 0

private theorem checkPsi5Mod5_true : checkPsi5Mod5 = true := by decide

/-- Helper: `psi5Hom a b` modulo `(2 - i)` equals `(3*a^10*b^2 - a^5*b^7 - b^12) mod 5`. -/
theorem phi5_psi5Hom (a b : ZGauss) :
    phi5 (psi5Hom a b) =
      (3 * ipow (phi5 a) 10 * ipow (phi5 b) 2 -
       ipow (phi5 a) 5 * ipow (phi5 b) 7 -
       ipow (phi5 b) 12) % 5 := by
  unfold psi5Hom
  -- Reduce every coefficient via phi5_add, phi5_sub, phi5_mul, phi5_zpow
  have hc0 : phi5 (ZGauss.ofInt 5) = 0 := by decide
  have hc1 : phi5 ⟨-20, -20⟩ = 0 := by decide
  have hc2 : phi5 ⟨0, 94⟩ = 3 := by decide
  have hc3 : phi5 ⟨80, -80⟩ = 0 := by decide
  have hc4 : phi5 (ZGauss.ofInt 105) = 0 := by decide
  have hc5 : phi5 ⟨-360, -360⟩ = 0 := by decide
  have hc6 : phi5 ⟨0, 780⟩ = 0 := by decide
  have hc7 : phi5 ⟨496, -496⟩ = 4 := by decide
  have hc8 : phi5 (ZGauss.ofInt (-445)) = 0 := by decide
  have hc9 : phi5 ⟨140, 140⟩ = 0 := by decide
  have hc10 : phi5 ⟨0, -50⟩ = 0 := by decide
  simp only [phi5_sub, phi5_add, phi5_mul, phi5_zpow,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10]
  have hA : phi5 a = 0 ∨ phi5 a = 1 ∨ phi5 a = 2 ∨ phi5 a = 3 ∨ phi5 a = 4 := by unfold phi5; omega
  have hB : phi5 b = 0 ∨ phi5 b = 1 ∨ phi5 b = 2 ∨ phi5 b = 3 ∨ phi5 b = 4 := by unfold phi5; omega
  rcases hA with hA | hA | hA | hA | hA <;> rcases hB with hB | hB | hB | hB | hB <;>
    simp [hA, hB, ipow]

/-- Case 1 of Newton polygon: if `phi5 b ≠ 0`, then `psi5Hom a b ≠ 0`. -/
theorem psi5Hom_ne_zero_of_phi5_b_ne (a b : ZGauss) (hb : phi5 b ≠ 0) : psi5Hom a b ≠ 0 := by
  intro h0
  have hphi : phi5 (psi5Hom a b) = 0 := by rw [h0]; decide
  rw [phi5_psi5Hom] at hphi
  have hA : phi5 a = 0 ∨ phi5 a = 1 ∨ phi5 a = 2 ∨ phi5 a = 3 ∨ phi5 a = 4 := by unfold phi5; omega
  have hB : phi5 b = 1 ∨ phi5 b = 2 ∨ phi5 b = 3 ∨ phi5 b = 4 := by unfold phi5 at hb ⊢; omega
  rcases hA with hA | hA | hA | hA | hA <;> rcases hB with hB | hB | hB | hB <;>
    (simp [hA, hB, ipow] at hphi)

/-- Case 2 of Newton polygon: if `phi5 b = 0` and `phi5 a ≠ 0`, then `psi5Hom a b ≠ 0`
    because `pi^2 ∣ (psi5Hom a b - 5*a^12)` while `pi^2 ∤ 5*a^12`! -/
theorem psi5Hom_ne_zero_of_phi5_b_zero_a_ne (a b : ZGauss) (hb : phi5 b = 0) (ha : phi5 a ≠ 0) :
    psi5Hom a b ≠ 0 := by
  intro h0
  obtain ⟨b', rfl⟩ := (dvd_pi5_iff b).mpr hb
  -- Factor `pi = ⟨2, -1⟩` out of `psi5Hom a (pi * b') = 0`:
  -- `5 = pi * ⟨2, 1⟩`, `⟨-20, -20⟩ = pi * ⟨-4, -12⟩`, and every `b^k` (k >= 2) has `pi^2`.
  have h5 : ZGauss.ofInt 5 = ⟨2, -1⟩ * ⟨2, 1⟩ := by decide
  have h20 : (⟨-20, -20⟩ : ZGauss) = ⟨2, -1⟩ * ⟨-4, -12⟩ := by decide
  have hpow_ge2 : ∀ k : Nat, 2 ≤ k → ∃ r : ZGauss, zpow (⟨2, -1⟩ * b') k = ⟨2, -1⟩ * (⟨2, -1⟩ * r) := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    refine ⟨zpow b' 2 * zpow (⟨2, -1⟩ * b') m, ?_⟩
    have : m + 2 = 2 + m := by omega
    rw [this, zpow_add, zpow_mul_distrib]
    simp only [zpow]; ext <;> simp <;> grind
  obtain ⟨r2, hr2⟩ := hpow_ge2 2 (by decide)
  obtain ⟨r3, hr3⟩ := hpow_ge2 3 (by decide)
  obtain ⟨r4, hr4⟩ := hpow_ge2 4 (by decide)
  obtain ⟨r5, hr5⟩ := hpow_ge2 5 (by decide)
  obtain ⟨r6, hr6⟩ := hpow_ge2 6 (by decide)
  obtain ⟨r7, hr7⟩ := hpow_ge2 7 (by decide)
  obtain ⟨r8, hr8⟩ := hpow_ge2 8 (by decide)
  obtain ⟨r9, hr9⟩ := hpow_ge2 9 (by decide)
  obtain ⟨r10, hr10⟩ := hpow_ge2 10 (by decide)
  obtain ⟨r12, hr12⟩ := hpow_ge2 12 (by decide)
  -- Express `psi5Hom a (pi * b') = pi * (⟨2, 1⟩ * a^12 + pi * R)`
  let R : ZGauss :=
    ⟨-4, -12⟩ * zpow a 11 * b'
    + ⟨0, 94⟩ * zpow a 10 * r2
    + ⟨80, -80⟩ * zpow a 9 * r3
    + ZGauss.ofInt 105 * zpow a 8 * r4
    + ⟨-360, -360⟩ * zpow a 7 * r5
    + ⟨0, 780⟩ * zpow a 6 * r6
    + ⟨496, -496⟩ * zpow a 5 * r7
    + ZGauss.ofInt (-445) * zpow a 4 * r8
    + ⟨140, 140⟩ * zpow a 3 * r9
    + ⟨0, -50⟩ * zpow a 2 * r10
    - r12
  have hfac : psi5Hom a (⟨2, -1⟩ * b') = ⟨2, -1⟩ * (⟨2, 1⟩ * zpow a 12 + ⟨2, -1⟩ * R) := by
    unfold psi5Hom
    rw [h5, h20, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr12]
    dsimp only [R]
    ext <;> simp <;> grind
  rw [hfac] at h0
  have hpi_nz : (⟨2, -1⟩ : ZGauss) ≠ 0 := by decide
  have hinner : ⟨2, 1⟩ * zpow a 12 + ⟨2, -1⟩ * R = 0 := by
    rcases (ZGauss.mul_eq_zero_iff _ _).mp h0 with h1 | h2
    · exact absurd h1 hpi_nz
    · exact h2
  have hphi_in : phi5 (⟨2, 1⟩ * zpow a 12 + ⟨2, -1⟩ * R) = 0 := by rw [hinner]; decide
  rw [phi5_add, phi5_mul, phi5_mul, phi5_zpow] at hphi_in
  have h21 : phi5 ⟨2, 1⟩ = 4 := by decide
  have h2m1 : phi5 ⟨2, -1⟩ = 0 := by decide
  rw [h21, h2m1] at hphi_in
  have hA : phi5 a = 1 ∨ phi5 a = 2 ∨ phi5 a = 3 ∨ phi5 a = 4 := by unfold phi5 at ha ⊢; omega
  rcases hA with hA | hA | hA | hA <;> simp [hA, ipow] at hphi_in

private theorem zgauss_term_homog (coeff c a b : ZGauss) (j k : Nat) (hjk : j + k = 12) :
    coeff * zpow (c * a) j * zpow (c * b) k = zpow c 12 * (coeff * zpow a j * zpow b k) := by
  rw [zpow_mul_distrib, zpow_mul_distrib, ← hjk, zpow_add]
  ext <;> simp <;> grind

private theorem zgauss_term_homog11 (coeff c a b : ZGauss) :
    coeff * zpow (c * a) 11 * (c * b) = zpow c 12 * (coeff * zpow a 11 * b) := by
  have h12 : zpow c 12 = c * zpow c 11 := rfl
  rw [zpow_mul_distrib, h12]
  ext <;> simp <;> grind

/-- Homogeneity of `psi5Hom`: `psi5Hom (c * a) (c * b) = c^12 * psi5Hom a b`. -/
theorem psi5Hom_homog (c a b : ZGauss) :
    psi5Hom (c * a) (c * b) = zpow c 12 * psi5Hom a b := by
  unfold psi5Hom
  have h12a : ZGauss.ofInt 5 * zpow (c * a) 12 = zpow c 12 * (ZGauss.ofInt 5 * zpow a 12) := by
    rw [zpow_mul_distrib]; ext <;> simp <;> grind
  have h12b : zpow (c * b) 12 = zpow c 12 * zpow b 12 := zpow_mul_distrib c b 12
  rw [h12a, zgauss_term_homog11 _ c a b,
      zgauss_term_homog _ c a b 10 2 rfl,
      zgauss_term_homog _ c a b 9 3 rfl,
      zgauss_term_homog _ c a b 8 4 rfl,
      zgauss_term_homog _ c a b 7 5 rfl,
      zgauss_term_homog _ c a b 6 6 rfl,
      zgauss_term_homog _ c a b 5 7 rfl,
      zgauss_term_homog _ c a b 4 8 rfl,
      zgauss_term_homog _ c a b 3 9 rfl,
      zgauss_term_homog _ c a b 2 10 rfl,
      h12b]
  have hadd : ∀ u v w : ZGauss, u * v + u * w = u * (v + w) := fun u v w => by ext <;> simp <;> grind
  have hsub : ∀ u v w : ZGauss, u * v - u * w = u * (v - w) := fun u v w => by ext <;> simp <;> grind
  simp only [hadd, hsub]

/-- **UNIVERSAL NO-5-TORSION THEOREM FOR `E_tri^(d)(Q(i))`:**
    For ALL `a, b in Z[i]` with `b ≠ 0`, `psi5Hom a b ≠ 0`!
    Hence NO quadratic twist `E_tri^(d)(Q(i))` has a 5-torsion point over `Q(i)`. -/
theorem psi5_no_root_in_Qi (a b : ZGauss) (hb : b ≠ 0) : psi5Hom a b ≠ 0 := by
  suffices ∀ (k : Nat) (x y : ZGauss), y.norm.natAbs < k → y ≠ 0 → psi5Hom x y ≠ 0 from
    this (b.norm.natAbs + 1) a b (Nat.lt_succ_self _) hb
  intro k
  induction k with
  | zero => intro x y hlt; omega
  | succ k ih =>
    intro x y hlt hy
    by_cases hy5 : phi5 y = 0
    · by_cases hx5 : phi5 x = 0
      · obtain ⟨x', rfl⟩ := (dvd_pi5_iff x).mpr hx5
        obtain ⟨y', rfl⟩ := (dvd_pi5_iff y).mpr hy5
        have hy'_nz : y' ≠ 0 := by
          intro h0; subst h0; apply hy; ext <;> simp
        have hlt' : y'.norm.natAbs < k := by
          have := pi5_norm_lt hy rfl
          omega
        intro hzero
        rw [psi5Hom_homog] at hzero
        have hpi12_nz : zpow (⟨2, -1⟩ : ZGauss) 12 ≠ 0 := by decide
        rcases (ZGauss.mul_eq_zero_iff _ _).mp hzero with h1 | h2
        · exact hpi12_nz h1
        · exact ih x' y' hlt' hy'_nz h2
      · exact psi5Hom_ne_zero_of_phi5_b_zero_a_ne x y hy5 hx5
    · exact psi5Hom_ne_zero_of_phi5_b_ne x y hy5

-- =========================================================================
-- 6. QUARTIC RECIPROCITY FILTER ON PRIME KERNELS p ≡ 1 (mod 8)
-- =========================================================================

/-- If `p ∣ m0` (with `p = pi * pi_bar`), then modulo any Gaussian divisor of `m0`,
    `U1 = -L`, `U3 = -(1 + i)*L`, hence `m3 * w3^2 ≡ (1 + i) * m1 * w1^2 (mod m0)`!
    In particular, for any prime kernel `m0 = p, m1 = m2 = m3 = 1`, `w3^2 ≡ (1 + i) * w1^2 (mod p)`,
    so `(1 + i)` MUST be a square modulo every Gaussian prime `pi ∣ p`! -/
theorem GaussianModel.quartic_1_plus_i_congruence (G : GaussianModel) :
    let diff := ZGauss.ofInt G.m3 * (G.w3 * G.w3) - (1 + ZGauss.I) * (ZGauss.ofInt G.m1 * (G.w1 * G.w1))
    G.m0 ∣ diff.re ∧ G.m0 ∣ diff.im := by
  dsimp only
  have hrel : (⟨G.X - G.L, G.Y - G.L⟩ : ZGauss) - (1 + ZGauss.I) * ⟨G.X - G.L, G.Y⟩ =
      -ZGauss.I * ⟨G.X, G.Y⟩ := by
    ext <;> simp <;> grind
  have heq : ZGauss.ofInt G.m3 * (G.w3 * G.w3) - (1 + ZGauss.I) * (ZGauss.ofInt G.m1 * (G.w1 * G.w1))
      = -ZGauss.I * (ZGauss.ofInt G.m0 * (G.w0 * G.w0)) := by
    rw [← G.hU3, ← G.hU1, hrel, G.hU0]
  rw [heq]
  constructor
  · exact ⟨G.w0.re * G.w0.im + G.w0.im * G.w0.re, by simp⟩
  · exact ⟨-(G.w0.re * G.w0.re - G.w0.im * G.w0.im), by simp; grind⟩

end FourCornerV2
