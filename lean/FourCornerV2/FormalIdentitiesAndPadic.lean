/-
  FourCornerV2/FormalIdentitiesAndPadic.lean
  Lemma 4.1 (Exact formal differential and 4-torsion translation identities),
  Theorem 1.3 (Q_2 and Q_3 sum-of-two-squares squareclass characterizations),
  Theorem 1.4 (6-line Pythagorean Mod-16 Level-2 Locking & Arbitrary-Rank 2-Adic Valuation Barrier).
  Zero external dependencies (pure Lean 4.33.1 kernel).
-/
import FourCornerV2.Basic

namespace FourCornerV2

-- =========================================================================
-- LEMMA 4.1: EXACT FORMAL DIFFERENTIAL & 4-TORSION TRANSLATION IDENTITIES
-- =========================================================================

/-- Lemma 4.1(1) exact numerator cancellation:
    Given `w = t^3 - n^2 * t * w^2`, the invariant differential numerator satisfies
      `t * (3*t^2 - n^2*w^2) - w * (1 + 2*n^2*t*w) = 2 * w`,
    whence `dX / (2*Y) = dt / (1 + 2*n^2*t*w)`. -/
theorem lemma_4_1_differential_identity (n t w : Int) (hw : w = t * t * t - n * n * t * w * w) :
    t * (3 * t * t - n * n * w * w) - w * (1 + 2 * n * n * t * w) = 2 * w := by
  grind

/-- Lemma 4.1(2) exact 4-torsion addition numerator cancellation over `Z[i]`:
    For `Y^2 = X^3 - n^2*X` and `y0^2 = -2*i*n^3`,
      `(Y - y0)^2 - (X + 2*n*i) * (X - n*i)^2 = -2 * (2*n^2*X + y0*Y)`,
    and substituting `X = -t * Y` yields the exact factorization
      `-2 * (2*n^2*X + y0*Y) = 2 * (y0 - 2*n^2*t) * (-Y)`. -/
theorem lemma_4_1_addition_identity (n : Int) (X Y y0 : ZGauss)
    (hE  : Y * Y = X * X * X - ZGauss.ofInt (n * n) * X)
    (hy0 : y0 * y0 = ZGauss.ofInt (-2 * n * n * n) * ZGauss.I) :
    (Y - y0) * (Y - y0) -
      (X + ZGauss.ofInt (2 * n) * ZGauss.I) *
      (X - ZGauss.ofInt n * ZGauss.I) *
      (X - ZGauss.ofInt n * ZGauss.I) =
    ZGauss.ofInt (-2) * (ZGauss.ofInt (2 * n * n) * X + y0 * Y) := by
  have hE_re := congrArg ZGauss.re hE
  have hE_im := congrArg ZGauss.im hE
  have hy0_re := congrArg ZGauss.re hy0
  have hy0_im := congrArg ZGauss.im hy0
  simp only [ZGauss.mul_re, ZGauss.mul_im, ZGauss.sub_re, ZGauss.sub_im,
             ZGauss.ofInt_re, ZGauss.ofInt_im, ZGauss.I_re, ZGauss.I_im] at hE_re hE_im hy0_re hy0_im
  ext <;> simp <;> grind

theorem lemma_4_1_exact_factorization (n : Int) (X Y y0 t : ZGauss) (hXt : X = -t * Y) :
    ZGauss.ofInt (-2) * (ZGauss.ofInt (2 * n * n) * X + y0 * Y) =
    ZGauss.ofInt 2 * (y0 - ZGauss.ofInt (2 * n * n) * t) * (-Y) := by
  rw [hXt]
  ext <;> simp <;> grind

-- =========================================================================
-- THEOREM 1.3: EXACT Q_2 AND Q_3 SUM-OF-TWO-SQUARES SQUARECLASS LAWS
-- =========================================================================

/-- Helper: integer power `p^k` as `Int`. -/
def ipow (p : Int) : Nat → Int
  | 0     => 1
  | k + 1 => p * ipow p k

theorem ipow_add (p : Int) (a b : Nat) : ipow p (a + b) = ipow p a * ipow p b := by
  induction a with
  | zero => simp [ipow]
  | succ a ih =>
    have h1 : (a + 1) + b = (a + b) + 1 := by omega
    rw [h1, ipow, ipow, ih]; grind

theorem odd_mul_sq_mod8 (u : Int) (hu : u % 2 = 1) : u * u % 8 = 1 :=
  FourCornerInt.odd_sq_mod8 u hu

/-- Theorem 1.3(1) local criterion in `Q_2`:
    For `A = 2^vA * uA`, `B = 2^vB * uB` with `uA, uB` odd:
    - If `vA = vB`, `A^2 + B^2 = 2^(2*vA + 1) * (odd)` has ODD 2-adic valuation (not a square in `Q_2`);
    - If `|vA - vB| = 1`, `A^2 + B^2 = 2^(2*min) * (w)` with `w ≡ 5 (mod 8)` (not a square in `Q_2`);
    - If `|vA - vB| ≥ 2`, `A^2 + B^2 = 2^(2*min) * (w)` with `w ≡ 1 (mod 8)` (square in `Q_2`). -/
theorem q2_sum_of_two_squares_law (vA vB : Nat) (uA uB : Int)
    (hA : uA % 2 = 1) (hB : uB % 2 = 1) :
    (vA = vB → ∃ w : Int, w % 2 = 1 ∧
      (ipow 2 vA * uA) * (ipow 2 vA * uA) + (ipow 2 vB * uB) * (ipow 2 vB * uB) =
        2 * (ipow 2 vA * ipow 2 vA) * w) ∧
    (vB = vA + 1 → ∃ w : Int, w % 8 = 5 ∧
      (ipow 2 vA * uA) * (ipow 2 vA * uA) + (ipow 2 vB * uB) * (ipow 2 vB * uB) =
        (ipow 2 vA * ipow 2 vA) * w) ∧
    (vA + 2 ≤ vB → ∃ w : Int, w % 8 = 1 ∧
      (ipow 2 vA * uA) * (ipow 2 vA * uA) + (ipow 2 vB * uB) * (ipow 2 vB * uB) =
        (ipow 2 vA * ipow 2 vA) * w) := by
  have huA8 : uA * uA % 8 = 1 := odd_mul_sq_mod8 uA hA
  have huB8 : uB * uB % 8 = 1 := odd_mul_sq_mod8 uB hB
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    refine ⟨(uA * uA + uB * uB) / 2, ?_, ?_⟩
    · omega
    · have h2 : 2 * ((uA * uA + uB * uB) / 2) = uA * uA + uB * uB := by omega
      grind
  · rintro rfl
    refine ⟨uA * uA + 4 * (uB * uB), by omega, ?_⟩
    simp only [ipow]
    grind
  · intro hge
    obtain ⟨d, rfl⟩ : ∃ d, vB = vA + 2 + d := ⟨vB - (vA + 2), by omega⟩
    have hpow : ipow 2 (vA + 2 + d) = ipow 2 vA * (4 * ipow 2 d) := by
      have : vA + 2 + d = vA + (2 + d) := by omega
      rw [this, ipow_add]
      have h2d : 2 + d = d + 2 := by omega
      rw [h2d, ipow, ipow]; grind
    refine ⟨uA * uA + 16 * (ipow 2 d * ipow 2 d * (uB * uB)), ?_, ?_⟩
    · have : (16 * (ipow 2 d * ipow 2 d * (uB * uB))) % 8 = 0 := by omega
      omega
    · rw [hpow]; grind

/-- Theorem 1.3(2) local criterion in `Q_3`:
    For `A = 3^vA * uA`, `B = 3^vB * uB` with `3 ∤ uA, uB`:
    - If `vA = vB`, `A^2 + B^2 = 3^(2*vA) * w` with `w ≡ 2 (mod 3)` (not a square in `Q_3`);
    - If `vA < vB`, `A^2 + B^2 = 3^(2*vA) * w` with `w ≡ 1 (mod 3)` (square in `Q_3`). -/
theorem q3_sum_of_two_squares_law (vA vB : Nat) (uA uB : Int)
    (hA : uA % 3 ≠ 0) (hB : uB % 3 ≠ 0) :
    (vA = vB → ∃ w : Int, w % 3 = 2 ∧
      (ipow 3 vA * uA) * (ipow 3 vA * uA) + (ipow 3 vB * uB) * (ipow 3 vB * uB) =
        (ipow 3 vA * ipow 3 vA) * w) ∧
    (vA + 1 ≤ vB → ∃ w : Int, w % 3 = 1 ∧
      (ipow 3 vA * uA) * (ipow 3 vA * uA) + (ipow 3 vB * uB) * (ipow 3 vB * uB) =
        (ipow 3 vA * ipow 3 vA) * w) := by
  have sq3_nz : ∀ u : Int, u % 3 ≠ 0 → u * u % 3 = 1 := by
    intro u hu
    have qu : u = 3*(u/3) + u%3 := by omega
    have hr : u%3 = 1 ∨ u%3 = 2 := by omega
    rcases hr with r | r
    · have : u*u = 3*(3*(u/3)*(u/3) + 2*(u/3)) + 1 := by grind
      omega
    · have : u*u = 3*(3*(u/3)*(u/3) + 4*(u/3) + 1) + 1 := by grind
      omega
  have huA3 := sq3_nz uA hA
  have huB3 := sq3_nz uB hB
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨uA * uA + uB * uB, by omega, by grind⟩
  · intro hlt
    obtain ⟨d, rfl⟩ : ∃ d, vB = vA + 1 + d := ⟨vB - (vA + 1), by omega⟩
    have hpow : ipow 3 (vA + 1 + d) = ipow 3 vA * (3 * ipow 3 d) := by
      have : vA + 1 + d = vA + (1 + d) := by omega
      rw [this, ipow_add]
      have h1d : 1 + d = d + 1 := by omega
      rw [h1d, ipow]
    refine ⟨uA * uA + 9 * (ipow 3 d * ipow 3 d * (uB * uB)), by omega, ?_⟩
    rw [hpow]; grind

-- =========================================================================
-- THEOREM 1.4(1): 6-LINE PYTHAGOREAN MOD-16 LEVEL-2 LOCKING LEMMA
-- =========================================================================

/-- Helper: fourth power of any odd integer is `1 (mod 16)`. -/
theorem odd_pow4_mod16 (u : Int) (hu : u % 2 = 1) : (u * u * u * u) % 16 = 1 := by
  have h8 : u * u % 8 = 1 := odd_mul_sq_mod8 u hu
  have hq : u * u = 8 * ((u * u) / 8) + 1 := by omega
  have : u * u * u * u = 16 * (4 * ((u*u)/8) * ((u*u)/8) + ((u*u)/8)) + 1 := by grind
  omega

/-- **Theorem 1.4(1) (Pythagorean Mod-16 Level-2 Locking Lemma):**
    Let `(b_odd, b_even, a) = (u^2 - v^2, 2*u*v, u^2 + v^2)` with `u` odd and `v` even
    satisfy `n * c^2 = ± (b_odd^2 - b_even^2) = ± (u^4 - 6*u^2*v^2 + v^4)` with `c^2 ≡ 1 (mod 16)`.
    Then:
      - If `v ≡ 2 (mod 4)` (i.e. `v_2(log_2 R) = v_2(2uv) = 2`), then `n ≡ 7 or 9 (mod 16)`;
      - If `v ≡ 0 (mod 4)` (i.e. `v_2(log_2 R) = v_2(2uv) ≥ 3`), then `n ≡ 1 or 15 (mod 16)`. -/
theorem theorem_1_4_pythagorean_mod16_locking (n c u v : Int)
    (hu : u % 2 = 1) (hc16 : (c * c) % 16 = 1)
    (hpm : n * (c * c) = (u*u - v*v)*(u*u - v*v) - (2*u*v)*(2*u*v) ∨
           n * (c * c) = (2*u*v)*(2*u*v) - (u*u - v*v)*(u*u - v*v)) :
    (v % 4 = 2 → n % 16 = 7 ∨ n % 16 = 9) ∧
    (v % 4 = 0 → n % 16 = 1 ∨ n % 16 = 15) := by
  have hnc : (n * (c * c)) % 16 = n % 16 := by
    have qcc : c * c = 16 * ((c * c) / 16) + 1 := by omega
    have : n * (c * c) - n = 16 * (n * ((c * c) / 16)) := by grind
    omega
  have hu4 : (u * u * u * u) % 16 = 1 := odd_pow4_mod16 u hu
  have hu2 : (u * u) % 8 = 1 := odd_mul_sq_mod8 u hu
  have hpoly : (u*u - v*v)*(u*u - v*v) - (2*u*v)*(2*u*v) = u*u*u*u - 6*(u*u)*(v*v) + v*v*v*v := by
    grind
  constructor
  · intro hv2
    have qv : v = 4 * (v / 4) + 2 := by omega
    have hvsq : (v * v) % 16 = 4 := by
      have : v * v = 16 * ((v/4)*(v/4) + (v/4)) + 4 := by grind
      omega
    have hv4 : (v * v * v * v) % 16 = 0 := by
      have qvs : v * v = 16 * ((v*v)/16) + 4 := by omega
      have : v * v * v * v = 16 * (16*((v*v)/16)*((v*v)/16) + 8*((v*v)/16) + 1) := by grind
      omega
    have h6uv : (6 * (u * u) * (v * v)) % 16 = 8 := by
      have qu2 : u * u = 8 * ((u*u)/8) + 1 := by omega
      have qvs : v * v = 16 * ((v*v)/16) + 4 := by grind
      have : 6 * (u*u) * (v*v) =
        16 * (48*((u*u)/8)*((v*v)/16) + 12*((u*u)/8) + 6*((v*v)/16) + 1) + 8 := by grind
      omega
    rcases hpm with hpos | hneg
    · right; rw [hpoly] at hpos; omega
    · left;  rw [show (2*u*v)*(2*u*v) - (u*u - v*v)*(u*u - v*v)
                      = -(u*u*u*u - 6*(u*u)*(v*v) + v*v*v*v) by grind] at hneg
      omega
  · intro hv0
    have qv : v = 4 * (v / 4) := by omega
    have hvsq : (v * v) % 16 = 0 := by
      have : v * v = 16 * ((v/4)*(v/4)) := by grind
      omega
    have hv4 : (v * v * v * v) % 16 = 0 := by
      have : v * v * v * v = 16 * (16 * (v/4)*(v/4)*(v/4)*(v/4)) := by grind
      omega
    have h6uv : (6 * (u * u) * (v * v)) % 16 = 0 := by
      have : 6 * (u*u) * (v*v) = 16 * (6 * (u*u) * (v/4) * (v/4)) := by grind
      omega
    rcases hpm with hpos | hneg
    · left;  rw [hpoly] at hpos; omega
    · right; rw [show (2*u*v)*(2*u*v) - (u*u - v*v)*(u*u - v*v)
                      = -(u*u*u*u - 6*(u*u)*(v*v) + v*v*v*v) by grind] at hneg
      omega

-- =========================================================================
-- THEOREM 1.4(2): UNIVERSAL ARBITRARY-RANK 2-ADIC VALUATION BARRIER
-- =========================================================================

/-- Abstract valuation on an additive group modeling `v_2 ∘ log_2 : E_n(Q) → Nat ∪ {∞}`,
    represented as `Option Nat` where `none` stands for `∞` (torsion). -/
structure Val2Group (G : Type) where
  add : G → G → G
  val : G → Option Nat
  /-- Doubling strictly increases finite valuations by +1: `v_2(2 * x) = v_2(x) + 1`. -/
  val_double : ∀ x : G, val (add x x) = (val x).map (· + 1)
  /-- Strict ultrametric law: if `v(a) < v(b)` (including `b` torsion), then `v(a + b) = v(a)`. -/
  ultrametric_lt : ∀ (a b : G) (va : Nat),
    val a = some va → (∀ vb, val b = some vb → va < vb) → val (add a b) = some va

/-- **Theorem 1.4(2) (Universal Arbitrary-Rank 2-Adic Valuation Barrier):**
    For ANY group `G` (of arbitrary rank!) and any coset `C = R0 + 2*G`:
    if `v(R0) = some v_half` satisfies `v_half ≤ v(P)` for every non-torsion `P ∈ G`,
    then `v(R) = some v_half` is CONSTANT on the entire coset `C`.
    Consequently, NO pair `R+, R- ∈ C` can satisfy `|v(R+) - v(R-)| ≥ 2`! -/
theorem theorem_1_4_arbitrary_rank_2adic_barrier {G : Type} (V : Val2Group G)
    (R0 : G) (v_half : Nat)
    (hR0 : V.val R0 = some v_half)
    (hmin : ∀ P : G, ∀ vP : Nat, V.val P = some vP → v_half ≤ vP) :
    ∀ P : G, V.val (V.add R0 (V.add P P)) = some v_half := by
  intro P
  apply V.ultrametric_lt R0 (V.add P P) v_half hR0
  intro vb hvb
  rw [V.val_double] at hvb
  cases hP : V.val P with
  | none => simp [hP] at hvb
  | some vP =>
    simp only [hP, Option.map_some, Option.some.injEq] at hvb
    have := hmin P vP hP
    omega

/-- Immediate contradiction with the 2-adic gap condition `|v(R+) - v(R-)| ≥ 2`: -/
theorem barrier_contradicts_gap {G : Type} (V : Val2Group G)
    (R0 P_plus P_minus : G) (v_half v_plus v_minus : Nat)
    (hR0 : V.val R0 = some v_half)
    (hmin : ∀ P : G, ∀ vP : Nat, V.val P = some vP → v_half ≤ vP)
    (hp : V.val (V.add R0 (V.add P_plus P_plus)) = some v_plus)
    (hm : V.val (V.add R0 (V.add P_minus P_minus)) = some v_minus)
    (hgap : v_plus + 2 ≤ v_minus ∨ v_minus + 2 ≤ v_plus) : False := by
  have h1 := theorem_1_4_arbitrary_rank_2adic_barrier V R0 v_half hR0 hmin P_plus
  have h2 := theorem_1_4_arbitrary_rank_2adic_barrier V R0 v_half hR0 hmin P_minus
  rw [h1] at hp; rw [h2] at hm
  injection hp with ep; injection hm with em
  omega

end FourCornerV2
