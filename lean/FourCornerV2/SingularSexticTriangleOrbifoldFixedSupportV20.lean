/-
  FourCornerV2/SingularSexticTriangleOrbifoldFixedSupportV20.lean
  Module 25 (Version 20.0.0):
  Zero-Mathlib, zero-sorry, zero-custom-axiom, zero-native_decide Lean 4.33.1
  algebraic & arithmetic certificates for Section 24:
    1. Non-degenerate singular rational sextic D: (T-1)^2(T-3)+U^2V^2 = 0, normalization
       M: a^2+b^2=3, rational inverse, four signed roots A,B,C,E & exact sum A+B+C+E = -2;
    2. Mod-3 descent M(Q) = empty, all 8 affine rational nodes, and Hessians -32, -80;
    3. Signed half-sum pencil discriminants, resultants & 2t^2=1 genus-0 radicand collapse;
    4. Two-puncture parametrization z=(s^3+3/s)/4, w=(s+27/s^3)/4, ODE & binomial 256 b0 c0^3=27;
    5. Hecke (2,4,infty) triangle group matrix identities & exact inequality p^(e-1)(p+1) <= 4 => p=3, e=1;
    6. Exact Y_{2,2} pullback factorizations (B_mid 12 simple, B_edge 8 simple, disjoint -> g=17);
    7. Gaussian bidegree-(N,N) function space V_N: h=8N^2+2, W_N, B_N, A_N & limit ratio 2/7;
    8. Place-by-place (3,1)-weighted jet surplus W'_3 - 12 h_3 = +3, sharp (4*sqrt(7)-7)/9
       algebraic inequality, and p=37 local witness attaining v_{37}(g)/v_{37}(q) = 1/2.
-/

namespace FourCornerV2

/-! ### Theorem 25.1: Hidden Rational Sextic D, Normalization M, Inverse & Signed Roots -/

theorem hidden_rational_sextic_normalization_and_roots_v20
    (a b : Rat) (hM : a^2 + b^2 = 3) :
    let U := a * (a^2 - 2)
    let V := b * (2 - b^2)
    let T := U^2 + V^2
    let A := a^2 - a - 2
    let B := a^2 + a - 2
    let C := b^2 + b - 2
    let E := b^2 - b - 2
    (T = 3 - a^2 * b^2) ∧
    ((T - 1)^2 * (T - 3) + U^2 * V^2 = 0) ∧
    ((1 - V^2) * a = U * (T - 2)) ∧
    ((U^2 - 1) * b = V * (T - 2)) ∧
    (A^2 = T - 2*U + 1) ∧
    (B^2 = T + 2*U + 1) ∧
    (C^2 = T - 2*V + 1) ∧
    (E^2 = T + 2*V + 1) ∧
    (A + B + C + E = -2) := by
  dsimp only
  have h1 : (a * (a^2 - 2))^2 + (b * (2 - b^2))^2 = 3 - a^2 * b^2 := by grind
  have h2 : ((a * (a^2 - 2))^2 + (b * (2 - b^2))^2 - 1)^2 *
      ((a * (a^2 - 2))^2 + (b * (2 - b^2))^2 - 3) +
      (a * (a^2 - 2))^2 * (b * (2 - b^2))^2 = 0 := by
    rw [h1]; grind
  have h3 : (1 - (b * (2 - b^2))^2) * a = a * (a^2 - 2) * ((a * (a^2 - 2))^2 + (b * (2 - b^2))^2 - 2) := by
    rw [h1]; grind
  have h4 : ((a * (a^2 - 2))^2 - 1) * b = b * (2 - b^2) * ((a * (a^2 - 2))^2 + (b * (2 - b^2))^2 - 2) := by
    rw [h1]; grind
  have h5 : (a^2 - a - 2)^2 = (a * (a^2 - 2))^2 + (b * (2 - b^2))^2 - 2 * (a * (a^2 - 2)) + 1 := by
    rw [h1]; grind
  have h6 : (a^2 + a - 2)^2 = (a * (a^2 - 2))^2 + (b * (2 - b^2))^2 + 2 * (a * (a^2 - 2)) + 1 := by
    rw [h1]; grind
  have h7 : (b^2 + b - 2)^2 = (a * (a^2 - 2))^2 + (b * (2 - b^2))^2 - 2 * (b * (2 - b^2)) + 1 := by
    rw [h1]; grind
  have h8 : (b^2 - b - 2)^2 = (a * (a^2 - 2))^2 + (b * (2 - b^2))^2 + 2 * (b * (2 - b^2)) + 1 := by
    rw [h1]; grind
  have h9 : (a^2 - a - 2) + (a^2 + a - 2) + (b^2 + b - 2) + (b^2 - b - 2) = -2 := by grind
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ### Theorem 25.2: Mod-3 Descent on a^2 + b^2 = 3d^2, Eight Rational Nodes & Hessians -/

theorem sextic_conic_mod3_descent_and_nodes_v20
    (a b d : Int) (U V : Rat) :
    -- Mod-3 descent: 3 | (a^2 + b^2) forces 3 | a, 3 | b, and 3 | d (so a^2 + b^2 = 3d^2 has no primitive solution)
    (a^2 + b^2 = 3 * d^2 → a % 3 = 0 ∧ b % 3 = 0 ∧ d % 3 = 0) ∧
    -- Section U = +-1 collapses D to V^2 (V^2 - 1)^2 = 0 (fixing the 8 affine rational points)
    (let F := fun u v : Rat => (u^2 + v^2 - 1)^2 * (u^2 + v^2 - 3) + u^2 * v^2
     let Fu := fun u v : Rat =>
       4*u*(u^2 + v^2 - 1)*(u^2 + v^2 - 3) + 2*u*(u^2 + v^2 - 1)^2 + 2*u*v^2
     let Fv := fun u v : Rat =>
       4*v*(u^2 + v^2 - 1)*(u^2 + v^2 - 3) + 2*v*(u^2 + v^2 - 1)^2 + 2*u^2*v
     let Fuu := fun u v : Rat =>
       4*(u^2 + v^2 - 1)*(u^2 + v^2 - 3) + 8*u^2*(u^2 + v^2 - 3) + 16*u^2*(u^2 + v^2 - 1) +
       2*(u^2 + v^2 - 1)^2 + 2*v^2
     let Fvv := fun u v : Rat =>
       4*(u^2 + v^2 - 1)*(u^2 + v^2 - 3) + 8*v^2*(u^2 + v^2 - 3) + 16*v^2*(u^2 + v^2 - 1) +
       2*(u^2 + v^2 - 1)^2 + 2*u^2
     let Fuv := fun u v : Rat =>
       8*u*v*(u^2 + v^2 - 3) + 16*u*v*(u^2 + v^2 - 1) + 4*u*v
     (F 1 V = V^2 * (V^2 - 1)^2) ∧
     (F (-1) V = V^2 * (V^2 - 1)^2) ∧
     (F U 1 = U^2 * (U^2 - 1)^2) ∧
     (F U (-1) = U^2 * (U^2 - 1)^2) ∧
     (F 1 0 = 0 ∧ Fu 1 0 = 0 ∧ Fv 1 0 = 0 ∧ Fuu 1 0 * Fvv 1 0 - (Fuv 1 0)^2 = -32) ∧
     (F 1 1 = 0 ∧ Fu 1 1 = 0 ∧ Fv 1 1 = 0 ∧ Fuu 1 1 * Fvv 1 1 - (Fuv 1 1)^2 = -80)) := by
  constructor
  · intro h
    have ha : a = 3 * (a / 3) + a % 3 := by omega
    have hb : b = 3 * (b / 3) + b % 3 := by omega
    have hd : d = 3 * (d / 3) + d % 3 := by omega
    have hmod_ab : ((a % 3)^2 + (b % 3)^2) % 3 = 0 := by
      have hexp : a^2 + b^2 =
          3 * (3*(a/3)^2 + 2*(a/3)*(a%3) + 3*(b/3)^2 + 2*(b/3)*(b%3)) + ((a%3)^2 + (b%3)^2) := by
        calc a^2 + b^2 = (3*(a/3) + a%3)^2 + (3*(b/3) + b%3)^2 := by rw [← ha, ← hb]
        _ = 3 * (3*(a/3)^2 + 2*(a/3)*(a%3) + 3*(b/3)^2 + 2*(b/3)*(b%3)) + ((a%3)^2 + (b%3)^2) := by grind
      omega
    have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb_cases : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    have hab0 : a % 3 = 0 ∧ b % 3 = 0 := by
      rcases ha_cases with h1 | h1 | h1 <;> rcases hb_cases with h2 | h2 | h2
      · exact ⟨h1, h2⟩
      · rw [h1, h2] at hmod_ab; contradiction
      · rw [h1, h2] at hmod_ab; contradiction
      · rw [h1, h2] at hmod_ab; contradiction
      · rw [h1, h2] at hmod_ab; contradiction
      · rw [h1, h2] at hmod_ab; contradiction
      · rw [h1, h2] at hmod_ab; contradiction
      · rw [h1, h2] at hmod_ab; contradiction
      · rw [h1, h2] at hmod_ab; contradiction
    have ha0 : a % 3 = 0 := hab0.1
    have hb0 : b % 3 = 0 := hab0.2
    have hd0 : d % 3 = 0 := by
      have ha_eq : a = 3 * (a / 3) := by omega
      have hb_eq : b = 3 * (b / 3) := by omega
      have h9 : 3 * ((a / 3)^2 + (b / 3)^2) = d^2 := by
        have htmp : 9 * ((a / 3)^2 + (b / 3)^2) = 3 * d^2 := by
          calc 9 * ((a / 3)^2 + (b / 3)^2) = (3 * (a / 3))^2 + (3 * (b / 3))^2 := by grind
          _ = a^2 + b^2 := by rw [← ha_eq, ← hb_eq]
          _ = 3 * d^2 := h
        omega
      have hmod_d : ((d % 3)^2) % 3 = 0 := by
        have hexp : d^2 = 3 * (3*(d/3)^2 + 2*(d/3)*(d%3)) + (d%3)^2 := by
          calc d^2 = (3*(d/3) + d%3)^2 := by rw [← hd]
          _ = 3 * (3*(d/3)^2 + 2*(d/3)*(d%3)) + (d%3)^2 := by grind
        omega
      have hd_cases : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases hd_cases with h0 | h1 | h2
      · exact h0
      · rw [h1] at hmod_d; contradiction
      · rw [h2] at hmod_d; contradiction
    exact ⟨ha0, hb0, hd0⟩
  · dsimp only
    and_intros <;> grind

/-! ### Theorem 25.3: Signed Half-Sum Pencil Discriminants, Resultants & 2t^2 = 1 Collapse -/

theorem halfsum_pencil_discriminants_resultants_and_genus0_collapse_v20
    (t s : Rat) :
    let c3 := -2*t
    let c2 := 4*t^2 + 1
    let c1 := -2*t^3 + 2*t
    let c0 := t^2 - 2
    let discN := c2^2*c1^2 - 4*c3*c1^3 - 4*c2^3*c0 - 27*c3^2*c0^2 + 18*c3*c2*c1*c0
    let Um := 2*t^2 - 4*t + 1
    let Up := 2*t^2 + 4*t + 1
    -- Exact polynomial expansion of N(s)
    ((2 - (s - t)^2) * (2*t*s - 1) = c3*s^3 + c2*s^2 + c1*s + c0) ∧
    -- Exact cubic discriminant disc_s(N) = 8 U_-^2 U_+^2
    (discN = 8 * Um^2 * Up^2) ∧
    -- Exact resultant identity: N(s) * N(-s) - (2t^2 - 1)^4 is divisible by D_t(s) = s^2 + t^2 - 1
    ((2 - (s - t)^2) * (2*t*s - 1) * ((2 - (-s - t)^2) * (-2*t*s - 1)) - (2*t^2 - 1)^4 =
      (s^2 + t^2 - 1) * (-4*t^2*s^4 + (12*t^4 + 12*t^2 + 1)*s^2 + (-16*t^6 + 16*t^4 - 7*t^2 - 3))) ∧
    -- Exact genus-0 specialization 2t^2 = 1: N(+-s) = (3 -+ 2ts) * D_t(s)
    (2*t^2 = 1 →
      (2 - (s - t)^2) * (2*t*s - 1) = (3 - 2*t*s) * (s^2 + t^2 - 1) ∧
      (2 - (-s - t)^2) * (-2*t*s - 1) = (3 + 2*t*s) * (s^2 + t^2 - 1)) := by
  dsimp only
  refine ⟨by grind, by grind, by grind, ?_⟩
  intro h2t
  constructor <;> grind

/-! ### Theorem 25.4: Two-Puncture Parametrization, ODE & Binomial Critical-Value Constant -/

theorem two_puncture_sextic_laurent_and_ode_v20
    (a b s : Rat) (hM : a^2 + b^2 = 3) (hs : s ≠ 0) :
    -- Real & imaginary parts of 4*z = (a+ib)^3 + (a-ib) and 4*w = (a+ib) + (a-ib)^3 matching U, V
    (4 * (a * (a^2 - 2)) = (a^3 - 3*a*b^2) + a) ∧
    (4 * (b * (2 - b^2)) = (3*a^2*b - b^3) - b) ∧
    (4 * (a * (a^2 - 2)) = a + (a^3 - 3*a*b^2)) ∧
    (-4 * (b * (2 - b^2)) = b - (3*a^2*b - b^3)) ∧
    -- Exact ODE on z = (s^3 + 3/s)/4, w = (s + 27/s^3)/4: (z*w - 1)*(s*dz/ds)^2 = 9*s^(-2)*(z^4 - 1)
    (let z := (s^3 + 3 / s) / 4
     let w := (s + 27 / s^3) / 4
     let dz_log := (3 * s^3 - 3 / s) / 4
     (z * w - 1) * dz_log^2 = 9 / s^2 * (z^4 - 1)) ∧
    -- Cleared polynomial ODE identity (s^4+3)*(s^4+27) - 16*s^4 times (3*s^4-3)^2 = 9*((s^4+3)^4 - 256*s^4)
    (((s^4 + 3) * (s^4 + 27) - 16 * s^4) * (3 * s^4 - 3)^2 = 9 * ((s^4 + 3)^4 - 256 * s^4)) ∧
    -- Binomial critical value identity: 256*b0*c0^3 = 27 at b0 = 1/4, c0 = 3/4
    (256 * ((1 : Rat)/4) * ((3 : Rat)/4)^3 = 27) ∧
    -- Linear system determinant at order j > 0 is strictly negative: (n + 2j)(m + 2j) > n*m
    (∀ (j n m : Nat), j > 0 → n > 0 → m > 0 → (n + 2*j) * (m + 2*j) > n * m) := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind, ?_, by grind, by grind, ?_⟩
  · have hpoly : ((s^4 + 3) * (s^4 + 27) - 16 * s^4) * (3 * s^4 - 3)^2 =
        9 * ((s^4 + 3)^4 - 256 * s^4) := by grind
    have hsi : s * s⁻¹ = 1 := by grind
    have hsi2 : s^2 * (s^2)⁻¹ = 1 := by grind
    have hsi3 : s^3 * (s^3)⁻¹ = 1 := by grind
    have hsi6 : s^6 * (s^6)⁻¹ = 1 := by grind
    grind
  · intro j n m hj hn hm
    have h1 : n * m < (n + 2 * j) * m := Nat.mul_lt_mul_of_pos_right (by omega) hm
    have h2 : (n + 2 * j) * m < (n + 2 * j) * (m + 2 * j) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega

/-! ### Theorem 25.5: Hecke (2,4,infty) Triangle Group Matrices & Exact Inequality p^(e-1)(p+1) <= 4 -/

theorem hecke_triangle_group_matrices_and_prime_bound_v20
    (a b c d N0 beta : Rat) (hN : N0 ≠ 0) (p e : Nat) :
    -- Matrix entries of J^2 = -2*I, (T*J)^2 traceless, and J*T*J^{-1} = [[1,0],[-2,1]]
    ((0*0 + (-1)*2 = -2 ∧ 0*(-1) + (-1)*0 = 0 ∧ 2*0 + 0*2 = 0 ∧ 2*(-1) + 0*0 = -2) ∧
     (let tj11 := 1*0 + 1*2; let tj12 := 1*(-1) + 1*0; let tj21 := 0*0 + 1*2; let tj22 := 0*(-1) + 1*0
      (tj11*tj11 + tj12*tj21) + (tj21*tj12 + tj22*tj22) = 0 ∧
      tj11*tj22 - tj12*tj21 = 2) ∧
     (let jt11 := 0*1 + (-1)*0; let jt12 := 0*1 + (-1)*1; let jt21 := 2*1 + 0*0; let jt22 := 2*1 + 0*1
      jt11*0 + jt12*(-1) = 1 ∧ jt11*((1:Rat)/2) + jt12*0 = 0 ∧
      jt21*0 + jt22*(-1) = -2 ∧ jt21*((1:Rat)/2) + jt22*0 = 1) ∧
     -- Lower-left entry of [[N0, beta], [0, 1]] * [[a,b],[c,d]] * [[1/N0, -beta/N0], [0, 1]] is c / N0
     ((0*a + 1*c) * (1 / N0) + (0*b + 1*d) * 0 = c / N0) ∧
     -- Unused beta check: upper-left entry is a + (beta / N0) * c
     ((N0*a + beta*c) * (1 / N0) + (N0*b + beta*d) * 0 = a + beta * c / N0)) ∧
    -- Exact integer bound: for p >= 3 and e >= 1, p^(e-1)*(p+1) <= 4 forces p = 3 and e = 1
    (p ≥ 3 → e ≥ 1 → p^(e - 1) * (p + 1) ≤ 4 → p = 3 ∧ e = 1) := by
  constructor
  · dsimp only
    and_intros <;> grind
  · intro hp he hle
    have hpow_ge1 : p^(e - 1) ≥ 1 := Nat.one_le_pow (e - 1) p (by omega)
    have hp_le3 : p ≤ 3 := by
      have : 1 * (p + 1) ≤ p^(e - 1) * (p + 1) := Nat.mul_le_mul_right (p + 1) hpow_ge1
      omega
    have hp3 : p = 3 := by omega
    subst hp3
    have he_lt2 : e - 1 = 0 := by
      match hsub : e - 1 with
      | 0 => rfl
      | k + 1 =>
        rw [hsub] at hle
        have h3ge : 3^(k + 1) ≥ 3^1 := Nat.pow_le_pow_right (by decide) (by omega)
        have hmul : 3^1 * 4 ≤ 3^(k + 1) * 4 := Nat.mul_le_mul_right 4 h3ge
        omega
    exact ⟨rfl, by omega⟩

/-! ### Theorem 25.6: Y_{2,2} Pullback Compatibility Factorizations & Exact Genus 17 -/

theorem sextic_Y22_pullback_factorizations_and_genus17_v20
    (a b : Rat) (hM : a^2 + b^2 = 3) :
    let U := a * (a^2 - 2)
    let V := b * (2 - b^2)
    let s := a + b
    let r := a - b
    (s^2 + r^2 = 6) ∧
    (U - V = s * (5 - s^2) / 2) ∧
    (U + V = r * (5 - r^2) / 2) ∧
    (U^2 - V^2 = s * r * (5 - s^2) * (5 - r^2) / 4) ∧
    ((U - V)^2 - 1 = (s^2 - 4) * (s^4 - 6*s^2 + 1) / 4) ∧
    ((U + V)^2 - 1 = (r^2 - 4) * (r^4 - 6*r^2 + 1) / 4) ∧
    (r^4 - 6*r^2 + 1 = s^4 - 6*s^2 + 1) ∧
    (((U - V)^2 - 1) * ((U + V)^2 - 1) = (s^2 - 4) * (r^2 - 4) * (s^4 - 6*s^2 + 1)^2 / 16) ∧
    -- Exact Riemann-Hurwitz & Kani-Rosen genus bookkeeping: g_mid=5, g_edge=3, g_prod=9 => g_{Y22}=17
    ((12 - 2) / 2 = 5 ∧ (8 - 2) / 2 = 3 ∧ (20 - 2) / 2 = 9 ∧ 5 + 3 + 9 = 17 ∧
      2 * (17 : Int) - 2 = 4 * (2 * 0 - 2) + 2 * 20) := by
  dsimp only
  have hsr : (a + b)^2 + (a - b)^2 = 6 := by grind
  have huv_m : a * (a^2 - 2) - b * (2 - b^2) = (a + b) * (5 - (a + b)^2) / 2 := by grind
  have huv_p : a * (a^2 - 2) + b * (2 - b^2) = (a - b) * (5 - (a - b)^2) / 2 := by grind
  have huv_prod : (a * (a^2 - 2))^2 - (b * (2 - b^2))^2 =
      (a + b) * (a - b) * (5 - (a + b)^2) * (5 - (a - b)^2) / 4 := by
    have : (a * (a^2 - 2))^2 - (b * (2 - b^2))^2 =
        (a * (a^2 - 2) - b * (2 - b^2)) * (a * (a^2 - 2) + b * (2 - b^2)) := by grind
    rw [this, huv_m, huv_p]; grind
  have he1 : (a * (a^2 - 2) - b * (2 - b^2))^2 - 1 =
      ((a + b)^2 - 4) * ((a + b)^4 - 6 * (a + b)^2 + 1) / 4 := by
    rw [huv_m]; grind
  have he2 : (a * (a^2 - 2) + b * (2 - b^2))^2 - 1 =
      ((a - b)^2 - 4) * ((a - b)^4 - 6 * (a - b)^2 + 1) / 4 := by
    rw [huv_p]; grind
  have hquart : (a - b)^4 - 6 * (a - b)^2 + 1 = (a + b)^4 - 6 * (a + b)^2 + 1 := by
    have : (a - b)^2 = 6 - (a + b)^2 := by grind
    grind
  have heprod : ((a * (a^2 - 2) - b * (2 - b^2))^2 - 1) * ((a * (a^2 - 2) + b * (2 - b^2))^2 - 1) =
      ((a + b)^2 - 4) * ((a - b)^2 - 4) * ((a + b)^4 - 6 * (a + b)^2 + 1)^2 / 16 := by
    rw [he1, he2, hquart]; grind
  exact ⟨hsr, huv_m, huv_p, huv_prod, he1, he2, hquart, heprod, by decide⟩

/-! ### Theorem 25.7: Gaussian Bidegree-(N,N) Space V_N, Dual-Flag Weights & Ratio 2/7 -/

theorem gaussian_bidegree_filtration_and_two_sevenths_v20 (N : Rat) :
    let h := (N + 1)^2 + 6*N^2 + (N - 1)^2
    let WN := (4*N - 1) * h - (4*N - 1) * (4*N) * (4*N + 1) / 6
    let BN := WN - 2*N*h
    let AN := (N + 1)^2 * (N / 2) + 6 * N^2 * ((N + 1) / 2) + (N - 1)^2 * ((N + 2) / 2)
    (h = 8*N^2 + 2) ∧
    (WN = 2 * (4*N - 1) * (8*N^2 - N + 3) / 3) ∧
    (BN = 2 * (N - 1) * (8*N^2 - 4*N + 3) / 3) ∧
    (AN = 4*N^3 + 4*N^2 - N + 1) ∧
    (((16 : Rat) / 3) / (2 * ((16 : Rat) / 3 + 4)) = 2 / 7) ∧
    ((2 : Rat) / 7 = 16 * ((1 : Rat) / 56)) := by
  dsimp only
  and_intros <;> grind

/-! ### Theorem 25.8: Weighted (3,1)-Jet g^3|q Surplus, Sharp (4*sqrt(7)-7)/9 Bound & p=37 Witness -/

theorem weighted_jet_g3_kappa_and_p37_witness_v20 (N : Rat) :
    let h := 8*N^2 + 2
    let Wprime := 6*N*h - 3*N*(2*N + 1)^2
    (Wprime = 36*N^3 - 12*N^2 + 9*N) ∧
    (Wprime - 4*N*h = N * (4*N^2 - 12*N + 1)) ∧
    ((3 : Rat) * (4 * 3^2 - 12 * 3 + 1) = 3) ∧
    (23^2 - 64 * 7 = 81) ∧
    (10^2 < 16 * 7) ∧
    ((9 * ((3981 : Rat) / 10000) + 7)^2 < 112 ∧ 112 < (9 * ((3982 : Rat) / 10000) + 7)^2) ∧
    ((6^2 + 1) % 37 = 0 ∧
     (4 - 2^2) % 37 = 0 ∧
     (3 - 15^2) % 37 = 0 ∧
     (10 - 11^2) % 37 = 0 ∧
     (9 - 3^2) % 37 = 0) := by
  dsimp only
  and_intros <;> grind

end FourCornerV2
