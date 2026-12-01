/-
  FourCornerV2/DegenerateLoci.lean
  Proposition 2.1: Complete exclusion of corners and diagonals (via irrationality of sqrt(2)),
  and exact algebraic reduction of midlines to v^2 = u^4 + 4 and extended edges to
  v^2 = (x^2 + 1) * ((x - 1)^2 + 1).
  Zero external dependencies (pure Lean 4.33.1 kernel).
-/
import FourCornerV2.Basic

namespace FourCornerV2

/-- Helper: `2 * a^2 ≠ b^2` for all integers `a, b` with `b ≠ 0` (irrationality of `sqrt(2)`). -/
theorem two_mul_sq_ne_sq (a b : Int) (hb : b ≠ 0) : 2 * (a * a) ≠ b * b := by
  suffices ∀ (k : Nat) (x y : Int), y.natAbs < k → y ≠ 0 → 2 * (x * x) ≠ y * y from
    this (b.natAbs + 1) a b (Nat.lt_succ_self _) hb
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
    exact ih (x / 2) (y / 2) (by omega) (by omega) hnext

/-- Proposition 2.1(a): No solution lies on the main diagonal `X = Y`. -/
theorem no_point_on_main_diagonal (P : FourCornerInt) : P.X ≠ P.Y := by
  intro hXY
  have h0 : 2 * (P.X * P.X) = P.A0 * P.A0 := by
    have := P.h0; rw [hXY] at this ⊢; grind
  exact two_mul_sq_ne_sq P.X P.A0 (by have := P.A0_pos; omega) h0

/-- Proposition 2.1(b): No solution lies on the anti-diagonal `X + Y = L`. -/
theorem no_point_on_anti_diagonal (P : FourCornerInt) : P.X + P.Y ≠ P.L := by
  intro hsum
  have h1 : 2 * (P.Y * P.Y) = P.A1 * P.A1 := by
    have := P.h1
    have hXL : P.X - P.L = -P.Y := by omega
    rw [hXL] at this; grind
  exact two_mul_sq_ne_sq P.Y P.A1 (by have := P.A1_pos; omega) h1

/-- Proposition 2.1(c): Along the midline `2 * X = L`, setting `U = 2*Y - L` and `V = 4*A0*A2`
    yields the exact genus-1 curve `V^2 = U^4 + 4*L^4` (homogenization of `v^2 = u^4 + 4`). -/
theorem midline_curve_identity (P : FourCornerInt) (hmid : 2 * P.X = P.L) :
    let U := 2 * P.Y - P.L
    let V := 4 * P.A0 * P.A2
    V * V = U * U * U * U + 4 * P.L * P.L * P.L * P.L := by
  have e0 := P.h0; have e2 := P.h2
  grind

/-- Proposition 2.1(d): Along the extended edge `Y = 0`, setting `V = A2 * A3` yields
    the exact genus-1 curve `V^2 = (X^2 + L^2) * ((X - L)^2 + L^2)`. -/
theorem edge_curve_identity (P : FourCornerInt) (hedge : P.Y = 0) :
    (P.A2 * P.A3) * (P.A2 * P.A3) =
      (P.X * P.X + P.L * P.L) * ((P.X - P.L) * (P.X - P.L) + P.L * P.L) := by
  have e2 := P.h2; have e3 := P.h3
  rw [hedge] at e2 e3
  grind

end FourCornerV2
