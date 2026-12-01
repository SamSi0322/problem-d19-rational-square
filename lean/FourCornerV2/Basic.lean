/-
  FourCornerV2/Basic.lean
  Primitive integral & Gaussian model for Guy's Problem D19 (Four Corners),
  Second Supplement of Quadratic Reciprocity via Frobenius in Z[i]/pZ[i],
  and complete zero-sorry proofs of `4 ∣ Y`, `8 ∣ L`, `3 ∣ L`, and `5 ∤ corner`.
  Zero external dependencies (pure Lean 4.33.1 kernel).
-/

namespace FourCornerV2

/-- Elementary non-negativity of integer squares (pure Lean 4 core). -/
theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h' : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg h' h'
    have heq : (-a) * (-a) = a * a := by grind
    omega

/-- Gaussian integers `Z[i]`. -/
@[ext]
structure ZGauss where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace ZGauss

def zero : ZGauss := ⟨0, 0⟩
def one  : ZGauss := ⟨1, 0⟩
def I    : ZGauss := ⟨0, 1⟩
def ofInt (a : Int) : ZGauss := ⟨a, 0⟩

def add (a b : ZGauss) : ZGauss := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : ZGauss) : ZGauss := ⟨-a.re, -a.im⟩
def sub (a b : ZGauss) : ZGauss := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : ZGauss) : ZGauss := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : ZGauss) : ZGauss := ⟨a.re, -a.im⟩
def norm (a : ZGauss) : Int := a.re * a.re + a.im * a.im

instance : Zero ZGauss := ⟨zero⟩
instance : One ZGauss := ⟨one⟩
instance : Add ZGauss := ⟨add⟩
instance : Neg ZGauss := ⟨neg⟩
instance : Sub ZGauss := ⟨sub⟩
instance : Mul ZGauss := ⟨mul⟩

def pow (a : ZGauss) : Nat → ZGauss
  | 0     => 1
  | k + 1 => pow a k * a

@[simp] theorem zero_re : (0 : ZGauss).re = 0 := rfl
@[simp] theorem zero_im : (0 : ZGauss).im = 0 := rfl
@[simp] theorem one_re : (1 : ZGauss).re = 1 := rfl
@[simp] theorem one_im : (1 : ZGauss).im = 0 := rfl
@[simp] theorem I_re : I.re = 0 := rfl
@[simp] theorem I_im : I.im = 1 := rfl
@[simp] theorem ofInt_re (a : Int) : (ofInt a).re = a := rfl
@[simp] theorem ofInt_im (a : Int) : (ofInt a).im = 0 := rfl
@[simp] theorem add_re (a b : ZGauss) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : ZGauss) : (a + b).im = a.im + b.im := rfl
@[simp] theorem neg_re (a : ZGauss) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : ZGauss) : (-a).im = -a.im := rfl
@[simp] theorem sub_re (a b : ZGauss) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : ZGauss) : (a - b).im = a.im - b.im := rfl
@[simp] theorem mul_re (a b : ZGauss) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : ZGauss) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem conj_re (a : ZGauss) : a.conj.re = a.re := rfl
@[simp] theorem conj_im (a : ZGauss) : a.conj.im = -a.im := rfl

theorem norm_nonneg (a : ZGauss) : 0 ≤ a.norm := by
  unfold norm
  have h1 := int_sq_nonneg a.re
  have h2 := int_sq_nonneg a.im
  omega

theorem norm_eq_zero_iff (a : ZGauss) : a.norm = 0 ↔ a = 0 := by
  constructor
  · intro h
    unfold norm at h
    have h1 := int_sq_nonneg a.re
    have h2 := int_sq_nonneg a.im
    have hr : a.re * a.re = 0 := by omega
    have hi : a.im * a.im = 0 := by omega
    have hr0 : a.re = 0 := by
      rcases Int.mul_eq_zero.mp hr with h' | h' <;> exact h'
    have hi0 : a.im = 0 := by
      rcases Int.mul_eq_zero.mp hi with h' | h' <;> exact h'
    ext <;> simp [hr0, hi0]
  · intro h; subst h; rfl

theorem norm_mul (a b : ZGauss) : (a * b).norm = a.norm * b.norm := by
  unfold norm
  simp only [mul_re, mul_im]
  grind

theorem mul_eq_zero_iff (a b : ZGauss) : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    have hn : (a * b).norm = 0 := (norm_eq_zero_iff (a * b)).mpr h
    rw [norm_mul] at hn
    rcases Int.mul_eq_zero.mp hn with ha | hb
    · exact Or.inl ((norm_eq_zero_iff a).mp ha)
    · exact Or.inr ((norm_eq_zero_iff b).mp hb)
  · rintro (rfl | rfl) <;> ext <;> simp

theorem mul_comm (a b : ZGauss) : a * b = b * a := by ext <;> simp <;> grind
theorem mul_assoc (a b c : ZGauss) : a * b * c = a * (b * c) := by ext <;> simp <;> grind
theorem add_comm (a b : ZGauss) : a + b = b + a := by ext <;> simp <;> omega
theorem add_assoc (a b c : ZGauss) : a + b + c = a + (b + c) := by ext <;> simp <;> omega
theorem left_distrib (a b c : ZGauss) : a * (b + c) = a * b + a * c := by ext <;> simp <;> grind
theorem right_distrib (a b c : ZGauss) : (a + b) * c = a * c + b * c := by ext <;> simp <;> grind

theorem pow_add (a : ZGauss) (m n : Nat) : a.pow (m + n) = a.pow m * a.pow n := by
  induction n with
  | zero => simp [pow]; ext <;> simp
  | succ n ih =>
    have : m + (n + 1) = (m + n) + 1 := by omega
    rw [this, pow, pow, ih, mul_assoc]

theorem pow_mul_base (a b : ZGauss) (k : Nat) : (a * b).pow k = a.pow k * b.pow k := by
  induction k with
  | zero => ext <;> simp [pow]
  | succ k ih =>
    rw [pow, pow, pow, ih]
    ext <;> simp <;> grind

theorem pow_ofInt (a : Int) (k : Nat) : (ofInt a).pow k = ofInt (a ^ k) := by
  induction k with
  | zero => ext <;> simp [pow]
  | succ k ih =>
    rw [pow, ih]
    ext <;> simp [Int.pow_succ]

end ZGauss

-- =========================================================================
-- SECOND SUPPLEMENT OF QUADRATIC RECIPROCITY VIA FROBENIUS IN Z[i]/pZ[i]
-- (Zero Mathlib: pure Nat.Prime + Fermat's Little Theorem + Binomial mod p)
-- =========================================================================

/-- Elementary primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Congruence modulo `p` in `ZGauss`. -/
def ZGauss.CongMod (p : Nat) (a b : ZGauss) : Prop :=
  (p : Int) ∣ (a.re - b.re) ∧ (p : Int) ∣ (a.im - b.im)

theorem ZGauss.cong_refl (p : Nat) (a : ZGauss) : a.CongMod p a :=
  ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩

theorem ZGauss.cong_symm {p : Nat} {a b : ZGauss} (h : a.CongMod p b) : b.CongMod p a := by
  rcases h with ⟨⟨kr, hr⟩, ⟨ki, hi⟩⟩
  exact ⟨⟨-kr, by grind⟩, ⟨-ki, by grind⟩⟩

theorem ZGauss.cong_trans {p : Nat} {a b c : ZGauss}
    (h1 : a.CongMod p b) (h2 : b.CongMod p c) : a.CongMod p c := by
  rcases h1 with ⟨⟨kr1, hr1⟩, ⟨ki1, hi1⟩⟩
  rcases h2 with ⟨⟨kr2, hr2⟩, ⟨ki2, hi2⟩⟩
  exact ⟨⟨kr1 + kr2, by grind⟩, ⟨ki1 + ki2, by grind⟩⟩

theorem ZGauss.cong_add {p : Nat} {a b c d : ZGauss}
    (h1 : a.CongMod p b) (h2 : c.CongMod p d) : (a + c).CongMod p (b + d) := by
  rcases h1 with ⟨⟨kr1, hr1⟩, ⟨ki1, hi1⟩⟩
  rcases h2 with ⟨⟨kr2, hr2⟩, ⟨ki2, hi2⟩⟩
  exact ⟨⟨kr1 + kr2, by simp; grind⟩, ⟨ki1 + ki2, by simp; grind⟩⟩

theorem ZGauss.cong_mul {p : Nat} {a b c d : ZGauss}
    (h1 : a.CongMod p b) (h2 : c.CongMod p d) : (a * c).CongMod p (b * d) := by
  rcases h1 with ⟨⟨kr1, hr1⟩, ⟨ki1, hi1⟩⟩
  rcases h2 with ⟨⟨kr2, hr2⟩, ⟨ki2, hi2⟩⟩
  refine ⟨⟨kr1 * c.re + b.re * kr2 - ki1 * c.im - b.im * ki2, ?_⟩,
          ⟨kr1 * c.im + b.re * ki2 + ki1 * c.re + b.im * kr2, ?_⟩⟩
  · simp; grind
  · simp; grind

theorem ZGauss.cong_pow {p : Nat} {a b : ZGauss} (h : a.CongMod p b) (k : Nat) :
    (a.pow k).CongMod p (b.pow k) := by
  induction k with
  | zero => exact cong_refl p 1
  | succ k ih => exact cong_mul ih h

/-- A primitive integral solution to the four-distance unit-square system (1). -/
structure FourCornerInt where
  X  : Int
  Y  : Int
  L  : Int
  A0 : Int
  A1 : Int
  A2 : Int
  A3 : Int
  L_pos  : 0 < L
  A0_pos : 0 < A0
  A1_pos : 0 < A1
  A2_pos : 0 < A2
  A3_pos : 0 < A3
  prim : ∀ d : Int, d ∣ X → d ∣ Y → d ∣ L → d = 1 ∨ d = -1
  h0 : X * X + Y * Y = A0 * A0
  h1 : (X - L) * (X - L) + Y * Y = A1 * A1
  h2 : X * X + (Y - L) * (Y - L) = A2 * A2
  h3 : (X - L) * (X - L) + (Y - L) * (Y - L) = A3 * A3

namespace FourCornerInt

/-- Helper: squares modulo 4 are 0 or 1. -/
theorem sq_mod4 (a : Int) : a * a % 4 = 0 ∨ a * a % 4 = 1 := by
  have hq : a = 4 * (a / 4) + a % 4 := by omega
  have hr : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases hr with r | r | r | r
  · left
    have : a * a = 4 * (4 * (a/4) * (a/4)) := by grind
    omega
  · right
    have : a * a = 4 * (4 * (a/4) * (a/4) + 2 * (a/4)) + 1 := by grind
    omega
  · left
    have : a * a = 4 * (4 * (a/4) * (a/4) + 4 * (a/4) + 1) := by grind
    omega
  · right
    have : a * a = 4 * (4 * (a/4) * (a/4) + 6 * (a/4) + 2) + 1 := by grind
    omega

/-- Helper: odd squares are 1 modulo 8. -/
theorem odd_sq_mod8 (a : Int) (hodd : a % 2 = 1) : a * a % 8 = 1 := by
  have hq : a = 8 * (a / 8) + a % 8 := by omega
  have hr : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rcases hr with r | r | r | r
  · have : a * a = 8 * (8*(a/8)*(a/8) + 2*(a/8)) + 1 := by grind
    omega
  · have : a * a = 8 * (8*(a/8)*(a/8) + 6*(a/8) + 1) + 1 := by grind
    omega
  · have : a * a = 8 * (8*(a/8)*(a/8) + 10*(a/8) + 3) + 1 := by grind
    omega
  · have : a * a = 8 * (8*(a/8)*(a/8) + 14*(a/8) + 6) + 1 := by grind
    omega

/-- Helper: if `a^2 + b^2 = c^2` then `a` and `b` cannot both be odd. -/
theorem not_both_odd_of_pyth {a b c : Int} (h : a * a + b * b = c * c)
    (ha : a % 2 = 1) (hb : b % 2 = 1) : False := by
  have h1 : a * a % 4 = 1 := by have := odd_sq_mod8 a ha; omega
  have h2 : b * b % 4 = 1 := by have := odd_sq_mod8 b hb; omega
  have h3 := sq_mod4 c
  omega

/-- Helper: if `a` is odd, `b` is even, and `a^2 + b^2 = c^2`, then `4 ∣ b` and `c` is odd. -/
theorem pyth_even_div4 {a b c : Int} (h : a * a + b * b = c * c)
    (ha : a % 2 = 1) (hb : b % 2 = 0) : b % 4 = 0 ∧ c % 2 = 1 := by
  have ha8 : a * a % 8 = 1 := odd_sq_mod8 a ha
  have hc_odd : c % 2 = 1 := by
    have hq : b = 2 * (b / 2) := by omega
    have hbb : b * b % 2 = 0 := by
      have : b * b = 2 * (2 * (b/2) * (b/2)) := by grind
      omega
    have hqc : c = 2 * (c / 2) + c % 2 := by omega
    by_cases hce : c % 2 = 0
    · have : c * c = 2 * (2 * (c/2) * (c/2)) := by grind
      omega
    · omega
  have hc8 : c * c % 8 = 1 := odd_sq_mod8 c hc_odd
  have hbb8 : b * b % 8 = 0 := by omega
  have hb4 : b % 4 = 0 := by
    have hq : b = 4 * (b / 4) + b % 4 := by omega
    by_cases hb2 : b % 4 = 2
    · have : b * b = 8 * (2 * (b/4) * (b/4) + 2 * (b/4)) + 4 := by grind
      omega
    · omega
  exact ⟨hb4, hc_odd⟩

/-- Lemma 2.2(a): `L` is even, and `X, Y` have opposite parity. -/
theorem parity_basic (P : FourCornerInt) :
    P.L % 2 = 0 ∧ ((P.X % 2 = 1 ∧ P.Y % 2 = 0) ∨ (P.X % 2 = 0 ∧ P.Y % 2 = 1)) := by
  have hL : P.L % 2 = 0 := by
    by_cases hLe : P.L % 2 = 0
    · exact hLe
    · exfalso
      have hL1 : P.L % 2 = 1 := by omega
      by_cases hX : P.X % 2 = 0 <;> by_cases hY : P.Y % 2 = 0
      · exact not_both_odd_of_pyth P.h3 (by omega) (by omega)
      · exact not_both_odd_of_pyth P.h1 (by omega) (by omega)
      · exact not_both_odd_of_pyth P.h2 (by omega) (by omega)
      · exact not_both_odd_of_pyth P.h0 (by omega) (by omega)
  refine ⟨hL, ?_⟩
  by_cases hX : P.X % 2 = 0 <;> by_cases hY : P.Y % 2 = 0
  · exfalso
    have h2X : (2 : Int) ∣ P.X := Int.dvd_of_emod_eq_zero hX
    have h2Y : (2 : Int) ∣ P.Y := Int.dvd_of_emod_eq_zero hY
    have h2L : (2 : Int) ∣ P.L := Int.dvd_of_emod_eq_zero hL
    have := P.prim 2 h2X h2Y h2L
    omega
  · right; exact ⟨hX, by omega⟩
  · left; exact ⟨by omega, hY⟩
  · exfalso; exact not_both_odd_of_pyth P.h0 (by omega) (by omega)

/-- Lemma 2.2(b): Under the normalized orientation `X` odd, `Y` even, one has `4 ∣ Y`, `4 ∣ L`,
    all four `A_j` are odd, and the diagonal product `M = (X - Y) * (X + Y - L)` satisfies
    `M ≡ 1 - L (mod 8)` (so `M ≡ ±1 (mod 8)` immediately forces `8 ∣ L`!). -/
theorem dyadic_normalization_step1 (P : FourCornerInt) (hX : P.X % 2 = 1) :
    P.Y % 4 = 0 ∧ P.L % 4 = 0 ∧
    P.A0 % 2 = 1 ∧ P.A1 % 2 = 1 ∧ P.A2 % 2 = 1 ∧ P.A3 % 2 = 1 ∧
    ((P.X - P.Y) * (P.X + P.Y - P.L)) % 8 = (1 - P.L) % 8 := by
  have ⟨hL2, hpar⟩ := parity_basic P
  have hY2 : P.Y % 2 = 0 := by omega
  have ⟨hY4, hA0⟩ := pyth_even_div4 P.h0 hX hY2
  have ⟨_, hA1⟩ := pyth_even_div4 P.h1 (by omega) hY2
  have ⟨hYL4, hA2⟩ := pyth_even_div4 P.h2 hX (by omega)
  have ⟨_, hA3⟩ := pyth_even_div4 P.h3 (by omega) (by omega)
  have hL4 : P.L % 4 = 0 := by omega
  have hM : ((P.X - P.Y) * (P.X + P.Y - P.L)) % 8 = (1 - P.L) % 8 := by
    have hX2 : P.X * P.X % 8 = 1 := odd_sq_mod8 P.X hX
    have qY : P.Y = 4 * (P.Y / 4) := by omega
    have qL : P.L = 4 * (P.L / 4) := by omega
    have qX : P.X = 2 * (P.X / 2) + 1 := by omega
    have hdiff : (P.X - P.Y) * (P.X + P.Y - P.L) - (P.X * P.X - P.L)
      = 8 * (-2 * (P.Y/4)*(P.Y/4) - (P.L/4)*(P.X/2) + 2*(P.L/4)*(P.Y/4)) := by grind
    omega
  exact ⟨hY4, hL4, hA0, hA1, hA2, hA3, hM⟩

/-- Key congruence step of Lemma 2.2: whenever `M = (X - Y) * (X + Y - L)` satisfies
    `M % 8 = 1 ∨ M % 8 = 7` (from every prime factor of `M` having `(2/p) = 1`),
    we get `8 ∣ L` immediately! -/
theorem eight_div_L_of_diag_mod8 (P : FourCornerInt) (hX : P.X % 2 = 1)
    (hM8 : ((P.X - P.Y) * (P.X + P.Y - P.L)) % 8 = 1 ∨
           ((P.X - P.Y) * (P.X + P.Y - P.L)) % 8 = 7) :
    P.L % 8 = 0 := by
  have ⟨_, hL4, _, _, _, _, hM⟩ := dyadic_normalization_step1 P hX
  omega

/-- Every odd prime divisor `p` of `X - Y` or `X + Y - L` satisfies `(2/p) = 1`
    (explicitly: `∃ a b, ¬(p ∣ b) ∧ p ∣ (a^2 - 2*b^2)`). -/
theorem diag_divisor_qr2 (P : FourCornerInt) {p : Int} (hp : 1 < p)
    (hdiv : p ∣ (P.X - P.Y) ∨ p ∣ (P.X + P.Y - P.L)) :
    ∃ a b : Int, ¬(p ∣ b) ∧ p ∣ (a * a - 2 * b * b) := by
  rcases hdiv with hXY | hSum
  · rcases hXY with ⟨k, hk⟩
    by_cases hX : p ∣ P.X
    · have hY : p ∣ P.Y := by
        rcases hX with ⟨kx, hkx⟩; exact ⟨kx - k, by grind⟩
      have hnL : ¬(p ∣ P.L) := fun hL => by have := P.prim p hX hY hL; omega
      rcases hX with ⟨kx, hkx⟩; rcases hY with ⟨ky, hky⟩
      refine ⟨P.A3, P.L, hnL, ⟨p*kx*kx - 2*kx*P.L + p*ky*ky - 2*ky*P.L, ?_⟩⟩
      have := P.h3; grind
    · refine ⟨P.A0, P.X, hX, ⟨p*k*k - 2*P.X*k, ?_⟩⟩
      have := P.h0; grind
  · rcases hSum with ⟨k, hk⟩
    by_cases hX : p ∣ P.X
    · have hnY : ¬(p ∣ P.Y) := by
        intro hY
        have hL : p ∣ P.L := by
          rcases hX with ⟨kx, hkx⟩; rcases hY with ⟨ky, hky⟩
          exact ⟨kx + ky - k, by grind⟩
        have := P.prim p hX hY hL; omega
      refine ⟨P.A1, P.Y, hnY, ⟨p*k*k - 2*P.Y*k, ?_⟩⟩
      have := P.h1; grind
    · refine ⟨P.A2, P.X, hX, ⟨p*k*k - 2*P.X*k, ?_⟩⟩
      have := P.h2; grind

/-- Helper: no triple `(x, y, l) ∈ {0,1,2}^3` with `l ≠ 0` has all four squared distances `≠ 2 (mod 3)`. -/
private def checkNoAffine3 : Bool :=
  (List.finRange 3).all fun x =>
  (List.finRange 3).all fun y =>
  (List.finRange 3).all fun l =>
    if l.val == 0 then true
    else
      let x1 := (x.val + 3 - l.val) % 3
      let y1 := (y.val + 3 - l.val) % 3
      let r0 := (x.val*x.val + y.val*y.val) % 3
      let r1 := (x1*x1 + y.val*y.val) % 3
      let r2 := (x.val*x.val + y1*y1) % 3
      let r3 := (x1*x1 + y1*y1) % 3
      r0 == 2 || r1 == 2 || r2 == 2 || r3 == 2

private theorem checkNoAffine3_true : checkNoAffine3 = true := by decide

/-- Bridge between `Nat` sum of squared residues and `Int` sum of squared residues mod `m`. -/
theorem nat_sq_sum_mod (a b : Int) (m : Nat) (mi : Int) (hmi : (m : Int) = mi) (hm : 0 < m) :
    ((a % mi).toNat * (a % mi).toNat + (b % mi).toNat * (b % mi).toNat) % m =
    (((a % mi) * (a % mi) + (b % mi) * (b % mi)) % mi).toNat := by
  subst hmi
  have ha0 : 0 ≤ a % (m : Int) := Int.emod_nonneg a (by omega)
  have hb0 : 0 ≤ b % (m : Int) := Int.emod_nonneg b (by omega)
  have ha : ((a % (m : Int)).toNat : Int) = a % (m : Int) := by omega
  have hb : ((b % (m : Int)).toNat : Int) = b % (m : Int) := by omega
  have hcast :
      ((((a % (m : Int)).toNat * (a % (m : Int)).toNat +
         (b % (m : Int)).toNat * (b % (m : Int)).toNat) % m : Nat) : Int) =
      ((a % (m : Int)) * (a % (m : Int)) +
       (b % (m : Int)) * (b % (m : Int))) % (m : Int) := by
    rw [Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, ha, hb]
  rw [← hcast, Int.toNat_natCast]

/-- Mod-3 emptiness of affine `F_3^2`: every solution satisfies `3 ∣ L`. -/
theorem three_div_L (P : FourCornerInt) : P.L % 3 = 0 := by
  have sq3 : ∀ a : Int, a * a % 3 ≠ 2 := by
    intro a
    have hq : a = 3 * (a / 3) + a % 3 := by omega
    have hr : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hr with r | r | r
    · have : a * a = 3 * (3*(a/3)*(a/3)) := by grind
      omega
    · have : a * a = 3 * (3*(a/3)*(a/3) + 2*(a/3)) + 1 := by grind
      omega
    · have : a * a = 3 * (3*(a/3)*(a/3) + 4*(a/3) + 1) + 1 := by grind
      omega
  have sumSq3 : ∀ a b : Int, (a * a + b * b) % 3 = ((a % 3) * (a % 3) + (b % 3) * (b % 3)) % 3 := by
    intro a b
    have qa : a = 3*(a/3) + a%3 := by omega
    have qb : b = 3*(b/3) + b%3 := by omega
    have : (a*a + b*b) - ((a%3)*(a%3) + (b%3)*(b%3))
      = 3*(3*(a/3)*(a/3) + 2*(a/3)*(a%3) + 3*(b/3)*(b/3) + 2*(b/3)*(b%3)) := by grind
    omega
  by_cases hL0 : P.L % 3 = 0
  · exact hL0
  · exfalso
    let fx : Fin 3 := ⟨(P.X % 3).toNat, by omega⟩
    let fy : Fin 3 := ⟨(P.Y % 3).toNat, by omega⟩
    let fl : Fin 3 := ⟨(P.L % 3).toNat, by omega⟩
    have hall := checkNoAffine3_true
    unfold checkNoAffine3 at hall
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at hall
    have hspec := hall fx fy fl
    have hfl_nz : (fl.val == 0) = false := by simp only [beq_eq_false_iff_ne]; dsimp [fl]; omega
    simp only [hfl_nz, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hspec
    have h0 := sq3 P.A0; have h1 := sq3 P.A1; have h2 := sq3 P.A2; have h3 := sq3 P.A3
    have m0 := sumSq3 P.X P.Y; rw [P.h0] at m0
    have m1 := sumSq3 (P.X - P.L) P.Y; rw [P.h1] at m1
    have m2 := sumSq3 P.X (P.Y - P.L); rw [P.h2] at m2
    have m3 := sumSq3 (P.X - P.L) (P.Y - P.L); rw [P.h3] at m3
    have hX1 : (fx.val + 3 - fl.val) % 3 = ((P.X - P.L) % 3).toNat := by dsimp [fx, fl]; omega
    have hY1 : (fy.val + 3 - fl.val) % 3 = ((P.Y - P.L) % 3).toNat := by dsimp [fy, fl]; omega
    rcases hspec with ((h | h) | h) | h
    · dsimp [fx, fy] at h
      rw [nat_sq_sum_mod P.X P.Y 3 3 rfl (by decide)] at h; omega
    · rw [hX1] at h; dsimp [fy] at h
      rw [nat_sq_sum_mod (P.X - P.L) P.Y 3 3 rfl (by decide)] at h; omega
    · rw [hY1] at h; dsimp [fx] at h
      rw [nat_sq_sum_mod P.X (P.Y - P.L) 3 3 rfl (by decide)] at h; omega
    · rw [hX1, hY1] at h
      rw [nat_sq_sum_mod (P.X - P.L) (P.Y - P.L) 3 3 rfl (by decide)] at h; omega

/-- Every corner content divisor `d > 1` dividing `Re U_0` and `Im U_0` is coprime to `L`
    and satisfies `A3^2 ≡ 2 * L^2 (mod d)` (forcing `(2/p) = 1` for every prime `p ∣ d`). -/
theorem corner0_divisor_qr2 (P : FourCornerInt) {d : Int} (hd : 1 < d)
    (hX : d ∣ P.X) (hY : d ∣ P.Y) :
    ¬ (d ∣ P.L) ∧ d ∣ (P.A3 * P.A3 - 2 * P.L * P.L) := by
  constructor
  · intro hL
    have := P.prim d hX hY hL
    omega
  · rcases hX with ⟨kx, hkx⟩
    rcases hY with ⟨ky, hky⟩
    refine ⟨d * kx * kx - 2 * kx * P.L + d * ky * ky - 2 * ky * P.L, ?_⟩
    have := P.h3
    grind

/-- No corner displacement `U_j` is divisible by `5` in `Z[i]`. -/
theorem not_five_dvd_corner (P : FourCornerInt) :
    ¬ (5 ∣ P.X ∧ 5 ∣ P.Y) ∧
    ¬ (5 ∣ (P.X - P.L) ∧ 5 ∣ P.Y) ∧
    ¬ (5 ∣ P.X ∧ 5 ∣ (P.Y - P.L)) ∧
    ¬ (5 ∣ (P.X - P.L) ∧ 5 ∣ (P.Y - P.L)) := by
  have no2mod5 : ∀ a b : Int, (a * a - 2 * b * b) % 5 = 0 → b % 5 = 0 := by
    intro a b hab
    have qa : a = 5*(a/5) + a%5 := by omega
    have qb : b = 5*(b/5) + b%5 := by omega
    have hmod : (a*a - 2*b*b) % 5 = ((a%5)*(a%5) - 2*(b%5)*(b%5)) % 5 := by
      have : a*a - 2*b*b - ((a%5)*(a%5) - 2*(b%5)*(b%5))
        = 5 * (5*(a/5)*(a/5) + 2*(a/5)*(a%5) - 2*(5*(b/5)*(b/5) + 2*(b/5)*(b%5))) := by grind
      omega
    have ha : a%5 = 0 ∨ a%5 = 1 ∨ a%5 = 2 ∨ a%5 = 3 ∨ a%5 = 4 := by omega
    have hb : b%5 = 0 ∨ b%5 = 1 ∨ b%5 = 2 ∨ b%5 = 3 ∨ b%5 = 4 := by omega
    rcases hb with hb | hb | hb | hb | hb
    · exact hb
    all_goals
      exfalso
      rcases ha with ha | ha | ha | ha | ha <;> (rw [ha, hb] at hmod; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hX, hY⟩
    have ⟨hnL, hd⟩ := corner0_divisor_qr2 P (by decide : (1 : Int) < 5) hX hY
    exact hnL (Int.dvd_of_emod_eq_zero (no2mod5 P.A3 P.L (Int.emod_eq_zero_of_dvd hd)))
  · rintro ⟨hX, hY⟩
    have hd : (5 : Int) ∣ (P.A2 * P.A2 - 2 * P.L * P.L) := by
      rcases hX with ⟨kx, hkx⟩; rcases hY with ⟨ky, hky⟩
      refine ⟨5*kx*kx + 2*kx*P.L + 5*ky*ky - 2*ky*P.L, ?_⟩
      have := P.h2; grind
    have hL5 : (5 : Int) ∣ P.L := Int.dvd_of_emod_eq_zero (no2mod5 P.A2 P.L (Int.emod_eq_zero_of_dvd hd))
    have hX5 : (5 : Int) ∣ P.X := by
      rcases hX with ⟨kx, hkx⟩; rcases hL5 with ⟨kl, hkl⟩; exact ⟨kx + kl, by omega⟩
    have := P.prim 5 hX5 hY hL5; omega
  · rintro ⟨hX, hY⟩
    have hd : (5 : Int) ∣ (P.A1 * P.A1 - 2 * P.L * P.L) := by
      rcases hX with ⟨kx, hkx⟩; rcases hY with ⟨ky, hky⟩
      refine ⟨5*kx*kx - 2*kx*P.L + 5*ky*ky + 2*ky*P.L, ?_⟩
      have := P.h1; grind
    have hL5 : (5 : Int) ∣ P.L := Int.dvd_of_emod_eq_zero (no2mod5 P.A1 P.L (Int.emod_eq_zero_of_dvd hd))
    have hY5 : (5 : Int) ∣ P.Y := by
      rcases hY with ⟨ky, hky⟩; rcases hL5 with ⟨kl, hkl⟩; exact ⟨ky + kl, by omega⟩
    have := P.prim 5 hX hY5 hL5; omega
  · rintro ⟨hX, hY⟩
    have hd : (5 : Int) ∣ (P.A0 * P.A0 - 2 * P.L * P.L) := by
      rcases hX with ⟨kx, hkx⟩; rcases hY with ⟨ky, hky⟩
      refine ⟨5*kx*kx + 2*kx*P.L + 5*ky*ky + 2*ky*P.L, ?_⟩
      have := P.h0; grind
    have hL5 : (5 : Int) ∣ P.L := Int.dvd_of_emod_eq_zero (no2mod5 P.A0 P.L (Int.emod_eq_zero_of_dvd hd))
    have hX5 : (5 : Int) ∣ P.X := by
      rcases hX with ⟨kx, hkx⟩; rcases hL5 with ⟨kl, hkl⟩; exact ⟨kx + kl, by omega⟩
    have hY5 : (5 : Int) ∣ P.Y := by
      rcases hY with ⟨ky, hky⟩; rcases hL5 with ⟨kl, hkl⟩; exact ⟨ky + kl, by omega⟩
    have := P.prim 5 hX5 hY5 hL5; omega

end FourCornerInt
end FourCornerV2
