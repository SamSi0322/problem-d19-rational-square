/-
  FourCornerV2/GaussianReduction.lean
  Theorem 1.1: Single-equation reduction on the congruent-number curve E_n(Q(i)),
  exact Q(i)-Kummer classes, norm-square identity N(x(Q) - n*i) = 2 * square,
  and orientation locking (Remark 2.3: sqrt(i) ∉ Q(i)).
-/
import FourCornerV2.Basic

namespace FourCornerV2

/-- A Gaussian-factored four-corner point: `U_j = m_j * w_j^2` with `N(w_j) = A_j / m_j`. -/
structure GaussianModel extends FourCornerInt where
  m0 : Int
  m1 : Int
  m2 : Int
  m3 : Int
  w0 : ZGauss
  w1 : ZGauss
  w2 : ZGauss
  w3 : ZGauss
  m0_pos : 0 < m0
  m1_pos : 0 < m1
  m2_pos : 0 < m2
  m3_pos : 0 < m3
  hU0 : (⟨X, Y⟩ : ZGauss) = ZGauss.ofInt m0 * (w0 * w0)
  hU1 : (⟨X - L, Y⟩ : ZGauss) = ZGauss.ofInt m1 * (w1 * w1)
  hU2 : (⟨X, Y - L⟩ : ZGauss) = ZGauss.ofInt m2 * (w2 * w2)
  hU3 : (⟨X - L, Y - L⟩ : ZGauss) = ZGauss.ofInt m3 * (w3 * w3)

namespace GaussianModel

def U0 (G : GaussianModel) : ZGauss := ⟨G.X, G.Y⟩
def U1 (G : GaussianModel) : ZGauss := ⟨G.X - G.L, G.Y⟩
def U2 (G : GaussianModel) : ZGauss := ⟨G.X, G.Y - G.L⟩
def U3 (G : GaussianModel) : ZGauss := ⟨G.X - G.L, G.Y - G.L⟩

/-- Canonical kernel `n = m0 * m1 * m2 * m3`. -/
def n (G : GaussianModel) : Int := G.m0 * G.m1 * G.m2 * G.m3

theorem n_pos (G : GaussianModel) : 0 < G.n := by
  unfold n
  have := G.m0_pos; have := G.m1_pos; have := G.m2_pos; have := G.m3_pos
  have h01 : 0 < G.m0 * G.m1 := Int.mul_pos G.m0_pos G.m1_pos
  have h012 : 0 < G.m0 * G.m1 * G.m2 := Int.mul_pos h01 G.m2_pos
  exact Int.mul_pos h012 G.m3_pos

theorem U3_ne_zero (G : GaussianModel) : G.U3 ≠ 0 := by
  intro h
  have hn : G.U3.norm = 0 := (ZGauss.norm_eq_zero_iff G.U3).mpr h
  have hA3 : G.U3.norm = G.A3 * G.A3 := G.h3
  have hpos : 0 < G.A3 * G.A3 := Int.mul_pos G.A3_pos G.A3_pos
  omega

theorem w3_ne_zero (G : GaussianModel) : G.w3 ≠ 0 := by
  intro h
  apply G.U3_ne_zero
  change (⟨G.X - G.L, G.Y - G.L⟩ : ZGauss) = 0
  rw [G.hU3, h]
  ext <;> simp

/-- Exact cleared-denominator coordinates of `Q = (x_Q, y_Q) ∈ E_n(Q(i))`:
    `x_Q = xNum / U3`, `y_Q = yNum / w3^3`, where `U3 = m3 * w3^2`. -/
def xNum (G : GaussianModel) : ZGauss := ZGauss.ofInt G.n * ZGauss.I * G.U0
def xDen (G : GaussianModel) : ZGauss := G.U3

/-- Theorem 1.1(1a): `x_Q = i * m1 * m2 * (m0 * w0 / w3)^2` (cleared denominators). -/
theorem kummer_x (G : GaussianModel) :
    G.xNum * (G.w3 * G.w3) =
      ZGauss.I * ZGauss.ofInt (G.m1 * G.m2) *
        (ZGauss.ofInt G.m0 * G.w0) * (ZGauss.ofInt G.m0 * G.w0) * G.xDen := by
  unfold xNum xDen n U0 U3
  rw [G.hU0, G.hU3]
  ext <;> simp <;> grind

/-- Exact linear identity `i * U0 - U3 = (i - 1) * U2`. -/
theorem linear_minus (G : GaussianModel) :
    ZGauss.I * G.U0 - G.U3 = (ZGauss.I - 1) * G.U2 := by
  unfold U0 U2 U3
  ext <;> simp <;> grind

/-- Exact linear identity `i * U0 + U3 = (1 + i) * U1`. -/
theorem linear_plus (G : GaussianModel) :
    ZGauss.I * G.U0 + G.U3 = (1 + ZGauss.I) * G.U1 := by
  unfold U0 U1 U3
  ext <;> simp <;> grind

/-- Theorem 1.1(1b): `x_Q - n = (i - 1) * m0 * m1 * (m2 * w2 / w3)^2` (cleared denominators). -/
theorem kummer_x_minus_n (G : GaussianModel) :
    (G.xNum - ZGauss.ofInt G.n * G.xDen) * (G.w3 * G.w3) =
      (ZGauss.I - 1) * ZGauss.ofInt (G.m0 * G.m1) *
        (ZGauss.ofInt G.m2 * G.w2) * (ZGauss.ofInt G.m2 * G.w2) * G.xDen := by
  have hlin := G.linear_minus
  unfold xNum xDen n U0 U2 U3 at *
  have hsub : ZGauss.ofInt (G.m0 * G.m1 * G.m2 * G.m3) * ZGauss.I * ⟨G.X, G.Y⟩ -
              ZGauss.ofInt (G.m0 * G.m1 * G.m2 * G.m3) * ⟨G.X - G.L, G.Y - G.L⟩
            = ZGauss.ofInt (G.m0 * G.m1 * G.m2 * G.m3) * ((ZGauss.I - 1) * ⟨G.X, G.Y - G.L⟩) := by
    ext <;> simp <;> grind
  rw [hsub, G.hU2, G.hU3]
  ext <;> simp <;> grind

/-- Theorem 1.1(1c): `x_Q + n = (1 + i) * m0 * m2 * (m1 * w1 / w3)^2` (cleared denominators). -/
theorem kummer_x_plus_n (G : GaussianModel) :
    (G.xNum + ZGauss.ofInt G.n * G.xDen) * (G.w3 * G.w3) =
      (1 + ZGauss.I) * ZGauss.ofInt (G.m0 * G.m2) *
        (ZGauss.ofInt G.m1 * G.w1) * (ZGauss.ofInt G.m1 * G.w1) * G.xDen := by
  unfold xNum xDen n U0 U3
  have hadd : ZGauss.ofInt (G.m0 * G.m1 * G.m2 * G.m3) * ZGauss.I * ⟨G.X, G.Y⟩ +
              ZGauss.ofInt (G.m0 * G.m1 * G.m2 * G.m3) * ⟨G.X - G.L, G.Y - G.L⟩
            = ZGauss.ofInt (G.m0 * G.m1 * G.m2 * G.m3) * ((1 + ZGauss.I) * ⟨G.X - G.L, G.Y⟩) := by
    ext <;> simp <;> grind
  rw [hadd, G.hU1, G.hU3]
  ext <;> simp <;> grind

/-- Theorem 1.1 (Point on `E_n`): `Q = (x_Q, y_Q)` lies on `Y^2 = X^3 - n^2 X` over `Q(i)`.
    With `x_Q = xNum / xDen = n*i*U0 / U3` and `y_Q = (1 - i) * (m0*m1*m2)^2 * w0*w1*w2 / w3^3`,
    multiplying `x_Q * (x_Q - n) * (x_Q + n) = y_Q^2` by `m3 * U3^3` gives the exact `Z[i]` identity:
      `xNum * (xNum - n*U3) * (xNum + n*U3) * m3 = ((1 - i) * n * m0 * m1 * m2 * m3 * w0 * w1 * w2)^2`. -/
theorem Q_on_En (G : GaussianModel) :
    G.xNum * (G.xNum - ZGauss.ofInt G.n * G.xDen) * (G.xNum + ZGauss.ofInt G.n * G.xDen) *
      ZGauss.ofInt G.m3 =
      ((1 - ZGauss.I) * ZGauss.ofInt (G.n * G.m0 * G.m1 * G.m2 * G.m3) * G.w0 * G.w1 * G.w2) *
      ((1 - ZGauss.I) * ZGauss.ofInt (G.n * G.m0 * G.m1 * G.m2 * G.m3) * G.w0 * G.w1 * G.w2) := by
  unfold xNum xDen n U0 U3
  have h1 : ZGauss.ofInt (G.m0 * G.m1 * G.m2 * G.m3) * ZGauss.I * ⟨G.X, G.Y⟩ -
            ZGauss.ofInt (G.m0 * G.m1 * G.m2 * G.m3) * ⟨G.X - G.L, G.Y - G.L⟩
          = ZGauss.ofInt (G.m0 * G.m1 * G.m2 * G.m3) * ((ZGauss.I - 1) * ⟨G.X, G.Y - G.L⟩) := by
    ext <;> simp <;> grind
  have h2 : ZGauss.ofInt (G.m0 * G.m1 * G.m2 * G.m3) * ZGauss.I * ⟨G.X, G.Y⟩ +
            ZGauss.ofInt (G.m0 * G.m1 * G.m2 * G.m3) * ⟨G.X - G.L, G.Y - G.L⟩
          = ZGauss.ofInt (G.m0 * G.m1 * G.m2 * G.m3) * ((1 + ZGauss.I) * ⟨G.X - G.L, G.Y⟩) := by
    ext <;> simp <;> grind
  rw [h1, h2, G.hU0, G.hU1, G.hU2]
  ext <;> simp <;> grind

/-- Exact `x_Q - n*i` formula: `xNum - n*i*xDen = n*i*(1+i)*L`. -/
theorem x_minus_ni_exact (G : GaussianModel) :
    G.xNum - ZGauss.ofInt G.n * ZGauss.I * G.xDen =
      ZGauss.ofInt G.n * ZGauss.I * (1 + ZGauss.I) * ZGauss.ofInt G.L := by
  unfold xNum xDen U0 U3
  ext <;> simp <;> grind

/-- Theorem 1.1(2): The single norm-square equation `N(x(Q) - n*i) = 2 * (n*L / A3)^2`
    (in exact cleared-denominator form: `N(xNum - n*i*U3) = 2 * (n*L)^2` while `N(U3) = A3^2`). -/
theorem single_norm_square_equation (G : GaussianModel) :
    (G.xNum - ZGauss.ofInt G.n * ZGauss.I * G.xDen).norm = 2 * (G.n * G.L) * (G.n * G.L) ∧
    G.xDen.norm = G.A3 * G.A3 := by
  constructor
  · rw [G.x_minus_ni_exact]
    unfold ZGauss.norm
    simp
    grind
  · exact G.h3

end GaussianModel

/-- Remark 2.3 (Orientation locking): `i` is not a square in `Q(i)`.
    Cleared of denominator `d ≠ 0`: no integers `a, b, d` with `d ≠ 0` satisfy `(a + b*i)^2 = i * d^2`. -/
theorem not_isSquare_I_in_Qi (a b d : Int) (hd : d ≠ 0) :
    (⟨a, b⟩ : ZGauss) * ⟨a, b⟩ ≠ ZGauss.I * ZGauss.ofInt (d * d) := by
  intro h
  have hre : a * a - b * b = 0 := by
    have := congrArg ZGauss.re h; simpa using this
  have him : a * b + b * a = d * d := by
    have := congrArg ZGauss.im h; simpa using this
  -- From a^2 = b^2 and 2*a*b = d^2, we get 2*a^2 = ± d^2, hence 4*a^4 = d^4, so (2*a^2) = d^2 (impossible by 2-adic valuation!).
  have hsq : 2 * (a * a) * (2 * (a * a)) = (d * d) * (d * d) := by grind
  -- Better: 2 * (a*a) = d*d (since a^2 >= 0, d^2 >= 0 and (2*a^2)^2 = (d^2)^2)!
  have h2a2 : 2 * (a * a) = d * d := by
    have ha0 : 0 ≤ a * a := int_sq_nonneg a
    have hd0 : 0 ≤ d * d := int_sq_nonneg d
    have hdiff : (2 * (a * a) - d * d) * (2 * (a * a) + d * d) = 0 := by grind
    rcases Int.mul_eq_zero.mp hdiff with h1 | h2
    · omega
    · have : 0 < d * d := by
        have : d * d ≠ 0 := by intro hz; rcases Int.mul_eq_zero.mp hz with h' | h' <;> exact hd h'
        omega
      omega
  -- Infinite descent on `2 * a^2 = d^2` with `d ≠ 0`:
  suffices ∀ (k : Nat) (x y : Int), y.natAbs < k → y ≠ 0 → 2 * (x * x) ≠ y * y from
    this (d.natAbs + 1) a d (Nat.lt_succ_self _) hd h2a2
  intro k
  induction k with
  | zero => intro x y hlt; omega
  | succ k ih =>
    intro x y hlt hy hxy
    have hy_even : y % 2 = 0 := by
      have qy : y = 2*(y/2) + y%2 := by omega
      by_cases h1 : y % 2 = 1
      · have : y * y = 2*(2*(y/2)*(y/2) + 2*(y/2)) + 1 := by grind
        omega
      · omega
    have hy2 : y = 2 * (y / 2) := by omega
    have hx_sq : 2 * ((y / 2) * (y / 2)) = x * x := by grind
    have hx_even : x % 2 = 0 := by
      have qx : x = 2*(x/2) + x%2 := by omega
      by_cases h1 : x % 2 = 1
      · have : x * x = 2*(2*(x/2)*(x/2) + 2*(x/2)) + 1 := by grind
        omega
      · omega
    have hx2 : x = 2 * (x / 2) := by omega
    have hnext : 2 * ((x / 2) * (x / 2)) = (y / 2) * (y / 2) := by grind
    have hy2_ne : y / 2 ≠ 0 := by omega
    have hlt' : (y / 2).natAbs < k := by omega
    exact ih (x / 2) (y / 2) hlt' hy2_ne hnext

end FourCornerV2
