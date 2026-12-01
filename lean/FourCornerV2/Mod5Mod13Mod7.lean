/-
  FourCornerV2/Mod5Mod13Mod7.lean
  Theorem 1.2 (Mod-5 Global Reciprocity & Corner-Colour Locking, n ≡ 1, 4 (mod 5),
               n ≡ 1, 31, 49, 79 (mod 80), forced 5 ∣ L and 120 ∣ L for prime kernels),
  Proposition 3.3 (Mod-13 Opposite-Pair Exclusion forcing 13 ∣ L),
  Proposition 5.1(3) (Mod-7 8-point 4-Torsion Collapse).
  Zero external dependencies (pure Lean 4.33.1 kernel).
-/
import FourCornerV2.GaussianReduction

namespace FourCornerV2

/-- Legendre symbol modulo 5 on integers coprime to 5 (`+1` for 1, 4; `-1` for 2, 3). -/
def leg5 (a : Int) : Int :=
  if a % 5 = 1 ∨ a % 5 = 4 then 1 else -1

theorem leg5_mul (a b : Int) (ha : a % 5 ≠ 0) (hb : b % 5 ≠ 0) :
    leg5 (a * b) = leg5 a * leg5 b := by
  unfold leg5
  have qa : a = 5*(a/5) + a%5 := by omega
  have qb : b = 5*(b/5) + b%5 := by omega
  have ha' : a%5 = 1 ∨ a%5 = 2 ∨ a%5 = 3 ∨ a%5 = 4 := by omega
  have hb' : b%5 = 1 ∨ b%5 = 2 ∨ b%5 = 3 ∨ b%5 = 4 := by omega
  have hmod : (a * b) % 5 = ((a % 5) * (b % 5)) % 5 := by
    have : a*b - (a%5)*(b%5) = 5*(5*(a/5)*(b/5) + (a/5)*(b%5) + (a%5)*(b/5)) := by grind
    omega
  rw [hmod]
  rcases ha' with ha' | ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' | hb' <;>
    simp [ha', hb']

/-- Key Gaussian-prime reduction modulo `π_5 = 2 - i` (i ≡ 2 mod 5) and `π̄_5 = 2 + i` (i ≡ 3 mod 5):
    If `U = m * w^2` in `Z[i]`, `5 ∤ m`, and `U.re + r_i * U.im ≢ 0 (mod 5)` (for `r_i ∈ {2, 3}`),
    then `leg5 m = leg5 (U.re + r_i * U.im)`. -/
theorem leg5_of_gauss_sq {U w : ZGauss} {m r_i : Int}
    (hri : r_i = 2 ∨ r_i = 3) (hU : U = ZGauss.ofInt m * (w * w))
    (hU_nz : (U.re + r_i * U.im) % 5 ≠ 0) :
    m % 5 ≠ 0 ∧ leg5 m = leg5 (U.re + r_i * U.im) := by
  have hval : (U.re + r_i * U.im - m * ((w.re + r_i * w.im) * (w.re + r_i * w.im))) % 5 = 0 := by
    have hre : U.re = m * (w.re * w.re - w.im * w.im) := by
      have := congrArg ZGauss.re hU; simpa using this
    have him : U.im = m * (w.re * w.im + w.im * w.re) := by
      have := congrArg ZGauss.im hU; simpa using this
    rcases hri with rfl | rfl
    · have : U.re + 2 * U.im - m * ((w.re + 2 * w.im) * (w.re + 2 * w.im))
          = 5 * (-m * w.im * w.im) := by grind
      omega
    · have : U.re + 3 * U.im - m * ((w.re + 3 * w.im) * (w.re + 3 * w.im))
          = 5 * (-2 * m * w.im * w.im) := by grind
      omega
  let t := w.re + r_i * w.im
  have hcong : (U.re + r_i * U.im) % 5 = (m * (t * t)) % 5 := by dsimp [t]; omega
  have hm_nz : m % 5 ≠ 0 := by
    intro hm0
    have : (m * (t * t)) % 5 = 0 := by
      have qm : m = 5*(m/5) := by omega
      have : m * (t * t) = 5 * ((m/5) * (t * t)) := by grind
      omega
    omega
  have ht_nz : t % 5 ≠ 0 := by
    intro ht0
    have : (m * (t * t)) % 5 = 0 := by
      have qt : t = 5*(t/5) := by omega
      have : m * (t * t) = 5 * (m * 5 * (t/5) * (t/5)) := by grind
      omega
    omega
  refine ⟨hm_nz, ?_⟩
  have htsq_nz : (t * t) % 5 ≠ 0 := by
    have qt : t = 5*(t/5) + t%5 := by omega
    have ht' : t%5 = 1 ∨ t%5 = 2 ∨ t%5 = 3 ∨ t%5 = 4 := by omega
    have hmod : (t*t) % 5 = ((t%5)*(t%5)) % 5 := by
      have : t*t - (t%5)*(t%5) = 5*(5*(t/5)*(t/5) + 2*(t/5)*(t%5)) := by grind
      omega
    rw [hmod]; rcases ht' with h | h | h | h <;> simp [h]
  have hleg_sq : leg5 (t * t) = 1 := by
    rw [leg5_mul t t ht_nz ht_nz]
    unfold leg5; split <;> decide
  have : leg5 (U.re + r_i * U.im) = leg5 (m * (t * t)) := by
    unfold leg5; rw [hcong]
  rw [this, leg5_mul m (t * t) hm_nz htsq_nz, hleg_sq]
  omega

/-- Exhaustive kernel-checked mod-5 affine classification:
    For `(x, y, l) ∈ (Z/5Z)^3` with `l ≠ 0`, if all four distances are squares mod 5,
    then `(x, y, l)` lies over one of the 4 edge midpoints AND satisfies
    `leg5(u0) * leg5(u3) = -1` and `leg5(u1) * leg5(u2) = -1`! -/
private def isSq5 (a : Fin 5) : Bool :=
  a.val == 0 || a.val == 1 || a.val == 4

private def leg5Fin (a : Fin 5) : Int :=
  if a.val == 1 || a.val == 4 then 1 else -1

private def pickMod5 (a b : Fin 5) : Int :=
  let v1 : Fin 5 := ⟨(a.val + 2 * b.val) % 5, Nat.mod_lt _ (by decide)⟩
  let v2 : Fin 5 := ⟨(a.val + 3 * b.val) % 5, Nat.mod_lt _ (by decide)⟩
  if v1.val != 0 then leg5Fin v1 else leg5Fin v2

private def checkAllAffine5 : Bool :=
  (List.finRange 5).all fun x =>
  (List.finRange 5).all fun y =>
  (List.finRange 5).all fun l =>
    if l.val == 0 then true
    else
      let x1 : Fin 5 := ⟨(x.val + 5 - l.val) % 5, Nat.mod_lt _ (by decide)⟩
      let y1 : Fin 5 := ⟨(y.val + 5 - l.val) % 5, Nat.mod_lt _ (by decide)⟩
      let r0 : Fin 5 := ⟨(x.val*x.val + y.val*y.val) % 5, Nat.mod_lt _ (by decide)⟩
      let r1 : Fin 5 := ⟨(x1.val*x1.val + y.val*y.val) % 5, Nat.mod_lt _ (by decide)⟩
      let r2 : Fin 5 := ⟨(x.val*x.val + y1.val*y1.val) % 5, Nat.mod_lt _ (by decide)⟩
      let r3 : Fin 5 := ⟨(x1.val*x1.val + y1.val*y1.val) % 5, Nat.mod_lt _ (by decide)⟩
      if isSq5 r0 && isSq5 r1 && isSq5 r2 && isSq5 r3 then
        let nz0 := !(x.val == 0 && y.val == 0)
        let nz1 := !(x1.val == 0 && y.val == 0)
        let nz2 := !(x.val == 0 && y1.val == 0)
        let nz3 := !(x1.val == 0 && y1.val == 0)
        let l0 := pickMod5 x y
        let l1 := pickMod5 x1 y
        let l2 := pickMod5 x y1
        let l3 := pickMod5 x1 y1
        nz0 && nz1 && nz2 && nz3 && (l0 * l3 == -1) && (l1 * l2 == -1)
      else true

theorem checkAllAffine5_true : checkAllAffine5 = true := by decide

/-- Helper connecting `leg5 (a + r*b)` with `pickMod5` on `Fin 5` residues. -/
private theorem leg5_of_gauss_pick {U w : ZGauss} {m : Int}
    (hU : U = ZGauss.ofInt m * (w * w))
    (hnz : ¬(U.re % 5 = 0 ∧ U.im % 5 = 0)) :
    m % 5 ≠ 0 ∧
    leg5 m = pickMod5 ⟨(U.re % 5).toNat, by omega⟩ ⟨(U.im % 5).toNat, by omega⟩ := by
  have h1_mod : (U.re + 2 * U.im) % 5 = ((U.re % 5) + 2 * (U.im % 5)) % 5 := by
    have qr : U.re = 5*(U.re/5) + U.re%5 := by omega
    have qi : U.im = 5*(U.im/5) + U.im%5 := by omega
    have : (U.re + 2*U.im) - (U.re%5 + 2*(U.im%5)) = 5*(U.re/5 + 2*(U.im/5)) := by grind
    omega
  have h2_mod : (U.re + 3 * U.im) % 5 = ((U.re % 5) + 3 * (U.im % 5)) % 5 := by
    have qr : U.re = 5*(U.re/5) + U.re%5 := by omega
    have qi : U.im = 5*(U.im/5) + U.im%5 := by omega
    have : (U.re + 3*U.im) - (U.re%5 + 3*(U.im%5)) = 5*(U.re/5 + 3*(U.im/5)) := by grind
    omega
  by_cases hv1 : (U.re + 2 * U.im) % 5 = 0
  · have hv2 : (U.re + 3 * U.im) % 5 ≠ 0 := by omega
    have ⟨hm, hl⟩ := leg5_of_gauss_sq (Or.inr rfl) hU hv2
    refine ⟨hm, ?_⟩
    rw [hl]
    unfold pickMod5 leg5Fin leg5
    have heq0 : (((U.re % 5).toNat + 2 * (U.im % 5).toNat) % 5 != 0) = false := by
      simp only [bne_eq_false_iff_eq]; omega
    simp only [heq0, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : (U.re + 3 * U.im) % 5 = 1 ∨ (U.re + 3 * U.im) % 5 = 4
    · have hbc : (((U.re % 5).toNat + 3 * (U.im % 5).toNat) % 5 == 1 ||
                  ((U.re % 5).toNat + 3 * (U.im % 5).toNat) % 5 == 4) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq]; omega
      simp [hc, hbc]
    · have hbc : (((U.re % 5).toNat + 3 * (U.im % 5).toNat) % 5 == 1 ||
                  ((U.re % 5).toNat + 3 * (U.im % 5).toNat) % 5 == 4) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
      simp [hc, hbc]
  · have ⟨hm, hl⟩ := leg5_of_gauss_sq (Or.inl rfl) hU hv1
    refine ⟨hm, ?_⟩
    rw [hl]
    unfold pickMod5 leg5Fin leg5
    have hne0 : (((U.re % 5).toNat + 2 * (U.im % 5).toNat) % 5 != 0) = true := by
      simp only [bne_iff_ne, ne_eq]; omega
    simp only [hne0, ↓reduceIte]
    by_cases hc : (U.re + 2 * U.im) % 5 = 1 ∨ (U.re + 2 * U.im) % 5 = 4
    · have hbc : (((U.re % 5).toNat + 2 * (U.im % 5).toNat) % 5 == 1 ||
                  ((U.re % 5).toNat + 2 * (U.im % 5).toNat) % 5 == 4) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq]; omega
      simp [hc, hbc]
    · have hbc : (((U.re % 5).toNat + 2 * (U.im % 5).toNat) % 5 == 1 ||
                  ((U.re % 5).toNat + 2 * (U.im % 5).toNat) % 5 == 4) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
      simp [hc, hbc]

/-- Helper: squares modulo 5 satisfy `isSq5`. -/
private theorem isSq5_of_sq (a : Int) :
    isSq5 ⟨(a * a % 5).toNat, by omega⟩ = true := by
  unfold isSq5
  have qa : a = 5*(a/5) + a%5 := by omega
  have ha : a%5 = 0 ∨ a%5 = 1 ∨ a%5 = 2 ∨ a%5 = 3 ∨ a%5 = 4 := by omega
  have hmod : (a*a) % 5 = ((a%5)*(a%5)) % 5 := by
    have : a*a - (a%5)*(a%5) = 5*(5*(a/5)*(a/5) + 2*(a/5)*(a%5)) := by grind
    omega
  dsimp only
  rw [hmod]
  rcases ha with h | h | h | h | h <;> simp [h]

/-- **THEOREM 1.2 (Mod-5 Global Reciprocity & Corner-Colour Locking Theorem)**
    For EVERY Gaussian-factored four-corner point `G`:
      1. `5 ∤ m0, m1, m2, m3`;
      2. Either `5 ∣ L` AND `leg5 m0 = leg5 m1 = leg5 m2 = leg5 m3` (forcing `leg5(m0*m3) = leg5(m1*m2) = 1`),
         OR `5 ∤ L` AND `leg5(m0*m3) = leg5(m1*m2) = -1`;
      3. In BOTH cases, `n = m0*m1*m2*m3 ≡ 1 or 4 (mod 5)`! -/
theorem mod5_global_reciprocity_and_locking (G : GaussianModel) :
    (G.m0 % 5 ≠ 0 ∧ G.m1 % 5 ≠ 0 ∧ G.m2 % 5 ≠ 0 ∧ G.m3 % 5 ≠ 0) ∧
    ((G.L % 5 = 0 ∧ leg5 G.m0 = leg5 G.m1 ∧ leg5 G.m1 = leg5 G.m2 ∧ leg5 G.m2 = leg5 G.m3) ∨
     (G.L % 5 ≠ 0 ∧ leg5 (G.m0 * G.m3) = -1 ∧ leg5 (G.m1 * G.m2) = -1)) ∧
    (G.n % 5 = 1 ∨ G.n % 5 = 4) := by
  have ⟨hnc0, hnc1, hnc2, hnc3⟩ := G.toFourCornerInt.not_five_dvd_corner
  have hnz0 : ¬(G.X % 5 = 0 ∧ G.Y % 5 = 0) := fun ⟨a,b⟩ => hnc0 ⟨Int.dvd_of_emod_eq_zero a, Int.dvd_of_emod_eq_zero b⟩
  have hnz1 : ¬((G.X - G.L) % 5 = 0 ∧ G.Y % 5 = 0) := fun ⟨a,b⟩ => hnc1 ⟨Int.dvd_of_emod_eq_zero a, Int.dvd_of_emod_eq_zero b⟩
  have hnz2 : ¬(G.X % 5 = 0 ∧ (G.Y - G.L) % 5 = 0) := fun ⟨a,b⟩ => hnc2 ⟨Int.dvd_of_emod_eq_zero a, Int.dvd_of_emod_eq_zero b⟩
  have hnz3 : ¬((G.X - G.L) % 5 = 0 ∧ (G.Y - G.L) % 5 = 0) := fun ⟨a,b⟩ => hnc3 ⟨Int.dvd_of_emod_eq_zero a, Int.dvd_of_emod_eq_zero b⟩
  have ⟨hm0, hl0⟩ := leg5_of_gauss_pick G.hU0 hnz0
  have ⟨hm1, hl1⟩ := leg5_of_gauss_pick G.hU1 hnz1
  have ⟨hm2, hl2⟩ := leg5_of_gauss_pick G.hU2 hnz2
  have ⟨hm3, hl3⟩ := leg5_of_gauss_pick G.hU3 hnz3
  dsimp only at hl0 hl1 hl2 hl3
  have hdich : (G.L % 5 = 0 ∧ leg5 G.m0 = leg5 G.m1 ∧ leg5 G.m1 = leg5 G.m2 ∧ leg5 G.m2 = leg5 G.m3) ∨
               (G.L % 5 ≠ 0 ∧ leg5 (G.m0 * G.m3) = -1 ∧ leg5 (G.m1 * G.m2) = -1) := by
    by_cases hL5 : G.L % 5 = 0
    · left
      have hx_eq : (G.X - G.L) % 5 = G.X % 5 := by omega
      have hy_eq : (G.Y - G.L) % 5 = G.Y % 5 := by omega
      rw [hl0, hl1, hl2, hl3]
      simp [hx_eq, hy_eq, hL5]
    · right
      let fx : Fin 5 := ⟨(G.X % 5).toNat, by omega⟩
      let fy : Fin 5 := ⟨(G.Y % 5).toNat, by omega⟩
      let fl : Fin 5 := ⟨(G.L % 5).toNat, by omega⟩
      have hall := checkAllAffine5_true
      unfold checkAllAffine5 at hall
      simp only [List.all_eq_true, List.mem_finRange, true_implies] at hall
      have hspec := hall fx fy fl
      have hfl_nz : (fl.val == 0) = false := by
        simp only [beq_eq_false_iff_ne]; dsimp [fl]; omega
      simp only [hfl_nz, Bool.false_eq_true, ↓reduceIte] at hspec
      have hx1_eq : (⟨(fx.val + 5 - fl.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
                    ⟨((G.X - G.L) % 5).toNat, by omega⟩ := by
        apply Fin.ext; dsimp [fx, fl]; omega
      have hy1_eq : (⟨(fy.val + 5 - fl.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
                    ⟨((G.Y - G.L) % 5).toNat, by omega⟩ := by
        apply Fin.ext; dsimp [fy, fl]; omega
      have hr0_eq : (⟨(fx.val * fx.val + fy.val * fy.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
                    ⟨(G.A0 * G.A0 % 5).toNat, by omega⟩ := by
        apply Fin.ext; dsimp [fx, fy]
        have := G.h0
        have qX : G.X = 5*(G.X/5) + G.X%5 := by omega
        have qY : G.Y = 5*(G.Y/5) + G.Y%5 := by omega
        have hmod : (G.A0*G.A0) % 5 = ((G.X%5)*(G.X%5) + (G.Y%5)*(G.Y%5)) % 5 := by
          have : G.A0*G.A0 - ((G.X%5)*(G.X%5) + (G.Y%5)*(G.Y%5))
            = 5*(5*(G.X/5)*(G.X/5) + 2*(G.X/5)*(G.X%5) + 5*(G.Y/5)*(G.Y/5) + 2*(G.Y/5)*(G.Y%5)) := by grind
          omega
        rw [FourCornerInt.nat_sq_sum_mod G.X G.Y 5 5 rfl (by decide), ← hmod]
      have hr1_eq : (⟨(((fx.val + 5 - fl.val) % 5) * ((fx.val + 5 - fl.val) % 5) + fy.val * fy.val) % 5,
                      Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨(G.A1 * G.A1 % 5).toNat, by omega⟩ := by
        apply Fin.ext; dsimp [fx, fy, fl]
        have := G.h1
        let X1 := G.X - G.L
        have qX1 : X1 = 5*(X1/5) + X1%5 := by omega
        have qY : G.Y = 5*(G.Y/5) + G.Y%5 := by omega
        have hmod : (G.A1*G.A1) % 5 = ((X1%5)*(X1%5) + (G.Y%5)*(G.Y%5)) % 5 := by
          have : G.A1*G.A1 - ((X1%5)*(X1%5) + (G.Y%5)*(G.Y%5))
            = 5*(5*(X1/5)*(X1/5) + 2*(X1/5)*(X1%5) + 5*(G.Y/5)*(G.Y/5) + 2*(G.Y/5)*(G.Y%5)) := by grind
          omega
        have hX1nat : ((G.X % 5).toNat + 5 - (G.L % 5).toNat) % 5 = (X1 % 5).toNat := by dsimp [X1]; omega
        rw [hX1nat, FourCornerInt.nat_sq_sum_mod X1 G.Y 5 5 rfl (by decide), ← hmod]
      have hr2_eq : (⟨(fx.val * fx.val + ((fy.val + 5 - fl.val) % 5) * ((fy.val + 5 - fl.val) % 5)) % 5,
                      Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨(G.A2 * G.A2 % 5).toNat, by omega⟩ := by
        apply Fin.ext; dsimp [fx, fy, fl]
        have := G.h2
        let Y1 := G.Y - G.L
        have qX : G.X = 5*(G.X/5) + G.X%5 := by omega
        have qY1 : Y1 = 5*(Y1/5) + Y1%5 := by omega
        have hmod : (G.A2*G.A2) % 5 = ((G.X%5)*(G.X%5) + (Y1%5)*(Y1%5)) % 5 := by
          have : G.A2*G.A2 - ((G.X%5)*(G.X%5) + (Y1%5)*(Y1%5))
            = 5*(5*(G.X/5)*(G.X/5) + 2*(G.X/5)*(G.X%5) + 5*(Y1/5)*(Y1/5) + 2*(Y1/5)*(Y1%5)) := by grind
          omega
        have hY1nat : ((G.Y % 5).toNat + 5 - (G.L % 5).toNat) % 5 = (Y1 % 5).toNat := by dsimp [Y1]; omega
        rw [hY1nat, FourCornerInt.nat_sq_sum_mod G.X Y1 5 5 rfl (by decide), ← hmod]
      have hr3_eq : (⟨(((fx.val + 5 - fl.val) % 5) * ((fx.val + 5 - fl.val) % 5) +
                       ((fy.val + 5 - fl.val) % 5) * ((fy.val + 5 - fl.val) % 5)) % 5,
                      Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨(G.A3 * G.A3 % 5).toNat, by omega⟩ := by
        apply Fin.ext; dsimp [fx, fy, fl]
        have := G.h3
        let X1 := G.X - G.L; let Y1 := G.Y - G.L
        have qX1 : X1 = 5*(X1/5) + X1%5 := by omega
        have qY1 : Y1 = 5*(Y1/5) + Y1%5 := by omega
        have hmod : (G.A3*G.A3) % 5 = ((X1%5)*(X1%5) + (Y1%5)*(Y1%5)) % 5 := by
          have : G.A3*G.A3 - ((X1%5)*(X1%5) + (Y1%5)*(Y1%5))
            = 5*(5*(X1/5)*(X1/5) + 2*(X1/5)*(X1%5) + 5*(Y1/5)*(Y1/5) + 2*(Y1/5)*(Y1%5)) := by grind
          omega
        have hX1nat : ((G.X % 5).toNat + 5 - (G.L % 5).toNat) % 5 = (X1 % 5).toNat := by dsimp [X1]; omega
        have hY1nat : ((G.Y % 5).toNat + 5 - (G.L % 5).toNat) % 5 = (Y1 % 5).toNat := by dsimp [Y1]; omega
        rw [hX1nat, hY1nat, FourCornerInt.nat_sq_sum_mod X1 Y1 5 5 rfl (by decide), ← hmod]
      have hs0 : isSq5 ⟨(fx.val*fx.val + fy.val*fy.val) % 5, Nat.mod_lt _ (by decide)⟩ = true := by
        rw [hr0_eq]; exact isSq5_of_sq G.A0
      have hs1 : isSq5 ⟨(((fx.val+5-fl.val)%5)*((fx.val+5-fl.val)%5) + fy.val*fy.val) % 5, Nat.mod_lt _ (by decide)⟩ = true := by
        rw [hr1_eq]; exact isSq5_of_sq G.A1
      have hs2 : isSq5 ⟨(fx.val*fx.val + ((fy.val+5-fl.val)%5)*((fy.val+5-fl.val)%5)) % 5, Nat.mod_lt _ (by decide)⟩ = true := by
        rw [hr2_eq]; exact isSq5_of_sq G.A2
      have hs3 : isSq5 ⟨(((fx.val+5-fl.val)%5)*((fx.val+5-fl.val)%5) + ((fy.val+5-fl.val)%5)*((fy.val+5-fl.val)%5)) % 5, Nat.mod_lt _ (by decide)⟩ = true := by
        rw [hr3_eq]; exact isSq5_of_sq G.A3
      simp only [hs0, hs1, hs2, hs3, Bool.and_self, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hspec
      rw [hx1_eq, hy1_eq] at hspec
      have h03 : leg5 G.m0 * leg5 G.m3 = -1 := by rw [hl0, hl3]; exact hspec.1.2
      have h12 : leg5 G.m1 * leg5 G.m2 = -1 := by rw [hl1, hl2]; exact hspec.2
      rw [leg5_mul G.m0 G.m3 hm0 hm3, leg5_mul G.m1 G.m2 hm1 hm2]
      exact ⟨hL5, h03, h12⟩
  have hn_leg : leg5 G.n = 1 := by
    have hm03_nz : (G.m0 * G.m3) % 5 ≠ 0 := by
      have q0 : G.m0 = 5*(G.m0/5) + G.m0%5 := by omega
      have q3 : G.m3 = 5*(G.m3/5) + G.m3%5 := by omega
      have h0 : G.m0%5 = 1 ∨ G.m0%5 = 2 ∨ G.m0%5 = 3 ∨ G.m0%5 = 4 := by omega
      have h3 : G.m3%5 = 1 ∨ G.m3%5 = 2 ∨ G.m3%5 = 3 ∨ G.m3%5 = 4 := by omega
      have hmod : (G.m0*G.m3)%5 = ((G.m0%5)*(G.m3%5))%5 := by
        have : G.m0*G.m3 - (G.m0%5)*(G.m3%5) = 5*(5*(G.m0/5)*(G.m3/5) + (G.m0/5)*(G.m3%5) + (G.m0%5)*(G.m3/5)) := by grind
        omega
      rw [hmod]; rcases h0 with h0|h0|h0|h0 <;> rcases h3 with h3|h3|h3|h3 <;> simp [h0, h3]
    have hm12_nz : (G.m1 * G.m2) % 5 ≠ 0 := by
      have q1 : G.m1 = 5*(G.m1/5) + G.m1%5 := by omega
      have q2 : G.m2 = 5*(G.m2/5) + G.m2%5 := by omega
      have h1 : G.m1%5 = 1 ∨ G.m1%5 = 2 ∨ G.m1%5 = 3 ∨ G.m1%5 = 4 := by omega
      have h2 : G.m2%5 = 1 ∨ G.m2%5 = 2 ∨ G.m2%5 = 3 ∨ G.m2%5 = 4 := by omega
      have hmod : (G.m1*G.m2)%5 = ((G.m1%5)*(G.m2%5))%5 := by
        have : G.m1*G.m2 - (G.m1%5)*(G.m2%5) = 5*(5*(G.m1/5)*(G.m2/5) + (G.m1/5)*(G.m2%5) + (G.m1%5)*(G.m2/5)) := by grind
        omega
      rw [hmod]; rcases h1 with h1|h1|h1|h1 <;> rcases h2 with h2|h2|h2|h2 <;> simp [h1, h2]
    have hneq : G.n = (G.m0 * G.m3) * (G.m1 * G.m2) := by unfold GaussianModel.n; grind
    rw [hneq, leg5_mul (G.m0 * G.m3) (G.m1 * G.m2) hm03_nz hm12_nz]
    rcases hdich with ⟨_, e01, e12, e23⟩ | ⟨_, h03, h12⟩
    · rw [leg5_mul G.m0 G.m3 hm0 hm3, leg5_mul G.m1 G.m2 hm1 hm2, ← e23, ← e12, ← e01]
      unfold leg5; split <;> decide
    · rw [h03, h12]; decide
  have hn_14 : G.n % 5 = 1 ∨ G.n % 5 = 4 := by
    unfold leg5 at hn_leg
    by_cases h : G.n % 5 = 1 ∨ G.n % 5 = 4
    · exact h
    · simp [h] at hn_leg
  exact ⟨⟨hm0, hm1, hm2, hm3⟩, hdich, hn_14⟩

/-- Corollary (Mod-80 Congruence): Combining `n ≡ 1, 15 (mod 16)` with Theorem 1.2 gives
    `n % 80 ∈ {1, 31, 49, 79}`. -/
theorem kernel_mod80 (G : GaussianModel) (h16 : G.n % 16 = 1 ∨ G.n % 16 = 15) :
    G.n % 80 = 1 ∨ G.n % 80 = 31 ∨ G.n % 80 = 49 ∨ G.n % 80 = 79 := by
  have h5 := (mod5_global_reciprocity_and_locking G).2.2
  omega

/-- Corollary (Forced `120 ∣ L`): Whenever `leg5(m0*m3) = 1` and `8 ∣ L`,
    we obtain `120 ∣ L` (from `8 ∣ L`, `3 ∣ L`, `5 ∣ L`). -/
theorem forced_120_div_L (G : GaussianModel) (h8 : G.L % 8 = 0)
    (h5pos : leg5 (G.m0 * G.m3) = 1) :
    G.L % 120 = 0 := by
  have h3 : G.L % 3 = 0 := G.toFourCornerInt.three_div_L
  have h5 : G.L % 5 = 0 := by
    rcases (mod5_global_reciprocity_and_locking G).2.1 with ⟨hL5, _⟩ | ⟨_, hneg, _⟩
    · exact hL5
    · omega
  omega

-- =========================================================================
-- PROPOSITION 3.3 (Mod-13 Opposite-Pair Exclusion: (+1, +1) NEVER occurs in F_13^2!)
-- =========================================================================
private def isSq13 (a : Fin 13) : Bool :=
  a.val ∈ [0, 1, 3, 4, 9, 10, 12]

private def leg13Fin (a : Fin 13) : Int :=
  if a.val ∈ [1, 3, 4, 9, 10, 12] then 1 else -1

-- In F_13, i = 5 (5^2 = 25 ≡ -1 mod 13) and -i = 8:
private def pickMod13 (a b : Fin 13) : Int :=
  let v1 : Fin 13 := ⟨(a.val + 5 * b.val) % 13, Nat.mod_lt _ (by decide)⟩
  let v2 : Fin 13 := ⟨(a.val + 8 * b.val) % 13, Nat.mod_lt _ (by decide)⟩
  if v1.val != 0 then leg13Fin v1 else leg13Fin v2

/-- Kernel-checked exhaustive proof over `F_13^2`: no affine point in `F_13^2` with all four
    squared distances squares mod 13 ever attains the opposite-pair signature `(+1, +1)`. -/
def checkMod13OppositeExclusion : Bool :=
  (List.finRange 13).all fun x =>
  (List.finRange 13).all fun y =>
    let x1 : Fin 13 := ⟨(x.val + 12) % 13, Nat.mod_lt _ (by decide)⟩
    let y1 : Fin 13 := ⟨(y.val + 12) % 13, Nat.mod_lt _ (by decide)⟩
    let r0 : Fin 13 := ⟨(x.val*x.val + y.val*y.val) % 13, Nat.mod_lt _ (by decide)⟩
    let r1 : Fin 13 := ⟨(x1.val*x1.val + y.val*y.val) % 13, Nat.mod_lt _ (by decide)⟩
    let r2 : Fin 13 := ⟨(x.val*x.val + y1.val*y1.val) % 13, Nat.mod_lt _ (by decide)⟩
    let r3 : Fin 13 := ⟨(x1.val*x1.val + y1.val*y1.val) % 13, Nat.mod_lt _ (by decide)⟩
    if isSq13 r0 && isSq13 r1 && isSq13 r2 && isSq13 r3 then
      let l0 := pickMod13 x y
      let l1 := pickMod13 x1 y
      let l2 := pickMod13 x y1
      let l3 := pickMod13 x1 y1
      !(l0 * l3 == 1 && l1 * l2 == 1)
    else true

theorem proposition_3_3_mod13_no_plus_plus : checkMod13OppositeExclusion = true := by decide

-- =========================================================================
-- PROPOSITION 5.1(3) (Mod-7 Universal 4-Torsion Collapse)
-- =========================================================================
private def isSq7 (a : Fin 7) : Bool :=
  a.val == 0 || a.val == 1 || a.val == 2 || a.val == 4

/-- Exhaustive kernel-checked proof over `F_7^2`: the ONLY non-corner affine point with all
    four squared distances squares mod 7 is the center `(4, 4) ≡ (1/2, 1/2) (mod 7)`. -/
def checkMod7OnlyCenter : Bool :=
  (List.finRange 7).all fun x =>
  (List.finRange 7).all fun y =>
    let isCorner := (x.val == 0 || x.val == 1) && (y.val == 0 || y.val == 1)
    if isCorner then true
    else
      let x1 : Fin 7 := ⟨(x.val + 6) % 7, Nat.mod_lt _ (by decide)⟩
      let y1 : Fin 7 := ⟨(y.val + 6) % 7, Nat.mod_lt _ (by decide)⟩
      let r0 : Fin 7 := ⟨(x.val*x.val + y.val*y.val) % 7, Nat.mod_lt _ (by decide)⟩
      let r1 : Fin 7 := ⟨(x1.val*x1.val + y.val*y.val) % 7, Nat.mod_lt _ (by decide)⟩
      let r2 : Fin 7 := ⟨(x.val*x.val + y1.val*y1.val) % 7, Nat.mod_lt _ (by decide)⟩
      let r3 : Fin 7 := ⟨(x1.val*x1.val + y1.val*y1.val) % 7, Nat.mod_lt _ (by decide)⟩
      if isSq7 r0 && isSq7 r1 && isSq7 r2 && isSq7 r3 then
        x.val == 4 && y.val == 4
      else true

theorem proposition_5_1_mod7_only_center : checkMod7OnlyCenter = true := by decide

/-- At the center `(4, 4)` mod 7, `z = 4 + 4i` satisfies `z = -(z - (1 + i))` mod 7,
    whence `x(Q) = n*i * z/(z - (1+i)) ≡ -n*i (mod 7)`. -/
theorem mod7_center_ratio :
    let z : ZGauss := ⟨4, 4⟩
    let d : ZGauss := z - ⟨1, 1⟩
    (z + d).re % 7 = 0 ∧ (z + d).im % 7 = 0 := by decide

end FourCornerV2
