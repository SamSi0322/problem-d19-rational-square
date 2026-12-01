/-
  FourCornerV2/Counting712Topology24DivQOrbitsV21.lean
  Module 26 (Version 21.0.0):
  Zero-Mathlib, zero-sorry, zero-custom-axiom, zero-native_decide Lean 4.33.1
  algebraic & arithmetic certificates for Section 25 (see Module 27 `PostAuditUpgradesV22.lean`
  for the Version 22.0.0--22.0.1 audit updates: Q^{7/12+eps} withheld per Remark 25.3,
  sharpened N_opp >= 97, N_adj >= 12, radius-sqrt(17/2) disk, and exact 4+1 nodal double covers):
    1. Angular polarizations H + a sum F_i (H^2=16, H.F=32, F^2=48, D/B^2 > 175/54),
       7/12 large-corner cutoff f(7/10) < 7/12, degree-32 monomial count sum 2(2j+1) = 2n^2,
       and equal-content t_i = 1/4 counting barrier 2A >= 3*sqrt(3)/8;
    2. Universal 24 | q and a +- b in {1, 7} (mod 8) from 12 | q and Q(sqrt 2)-splitting,
       PLUS Version 21.0.0 Closing Extension: unrestricted integer opposite-sum elliptic
       quotient E_A(N) (16 r1^2 r2^2 = s^2 + 2(3N^2-4)s + (N^2-4)^2, 4-torsion, even-N
       impossibility), elementary 24 | q adjacent-sum exclusions N in {2..8} (N >= 9),
       and [-1, 2]^2 / radius-sqrt(23)/2 inequalities inside sum r_j <= 10;
    3. Unramified Brauer class alpha = (2, (x+y)/(x+y-1)) algebraic norm identities
       (L_j+Y_j)^2 - 2Y_j^2 = 2L_j(X_j+Y_j), (z-c_j+r_j)^2 = 2(z-c_j)L_j, opposite-pair
       Steinberg relation, and Q_2 / K_2 nonconstancy witness arithmetic;
    4. Signed half-sum British-flag quartet product prod(a+d +- b +- c) = -4(2x-1)(2y-1)
       and exact Nat pigeonhole for prod den(t_s) >= q^4 (at least 1 >= q^{1/2} and 3 >= q^{1/3});
    5. Distance model Y in P^4 (F_2, F_4 inverse), difference sextic (hT^2+X)^2+(hT^2+Y)^2=T^2P^2
       with seven-cubic inverse, five transverse boundary-cubic intersections & Jacobians,
       and difference denominator divisibility identities;
    6. Smooth-locus quadratic covers (r_i+r_j)^2 - d_{ij}^2 = (s_i t_j + s_j t_i)^2,
       2UV f_+ = (UV+d_{ij})^2, rational representatives, and sharp 24-, 32-, and 40-node
       Riemann-Hurwitz bounds;
    7. Elliptic-plane 2-isogeny E: Y^2=X^3+4X -> E': Y'^2=X'^3-16X', universal-splitness
       infinity chart T=1/t, and signed half-sum quintic discriminant factorization;
    8. Pythagorean circle |m|=1 genus-4 substitutions U(S), U(S+T), Ulmer-Urzua tangency
       cutoff n >= 12, exact 2-isogeny descent obstructions on E_2, E_*, E_pair, and
       Section 17 infinite rank-jump family B: Y^2=X^3-52X+144 + E_pair birational identities.
-/

namespace FourCornerV2

/-! ### Theorem 26.1: Angular Polarizations, Degree-32 Monomials & Counting Barrier -/

private def deg32Count : Nat → Nat
  | 0 => 0
  | n + 1 => deg32Count n + 2 * (2 * n + 1)

private theorem deg32Count_eq (n : Nat) : deg32Count n = 2 * n * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [deg32Count, ih]
    grind

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have hm : 0 ≤ (-x) * (-x) := Rat.mul_nonneg h' h'
    grind

private theorem rat_div_eq_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    a / b = c / d := by
  have hbi : b * b⁻¹ = 1 := by grind
  have hdi : d * d⁻¹ = 1 := by grind
  grind

private theorem rat_pow_ne_zero {x : Rat} (hx : x ≠ 0) : ∀ k : Nat, x^k ≠ 0
  | 0 => by grind
  | k + 1 => by
    have ih := rat_pow_ne_zero hx k
    intro h
    have hmul : x^k * x = 0 := by grind
    have hi1 : x * x⁻¹ = 1 := by grind
    have : x^k = 0 := by grind
    exact ih this

private theorem rat_inv_pow {x : Rat} (hx : x ≠ 0) : ∀ k : Nat, (x^k)⁻¹ = (x⁻¹)^k
  | 0 => by grind
  | k + 1 => by
    have ih := rat_inv_pow hx k
    have hpk := rat_pow_ne_zero hx k
    have hpk1 := rat_pow_ne_zero hx (k + 1)
    have h1 : x^(k + 1) * (x^(k + 1))⁻¹ = 1 := by grind
    have h2 : x * x⁻¹ = 1 := by grind
    have h3 : x^k * (x^k)⁻¹ = 1 := by grind
    have h4 : x^(k + 1) = x^k * x := by grind
    have h5 : (x⁻¹)^(k + 1) = (x⁻¹)^k * x⁻¹ := by grind
    grind

theorem angular_polarizations_degree32_and_counting_barrier_v21
    (s : Rat) (n : Nat) :
    let vol := fun (k : Rat) (a : Rat) => 16 + 16 * k * a + 4 * k * (k - 1) * a^2
    let B := fun (k : Rat) (a : Rat) => 2 + k * a
    (vol 1 (3/2) = 40 ∧ B 1 (3/2) = 7/2 ∧ 54 * vol 1 (3/2) > 175 * (B 1 (3/2))^2) ∧
    (vol 2 1 = 56 ∧ B 2 1 = 4 ∧ 54 * vol 2 1 > 175 * (B 2 1)^2) ∧
    (vol 3 (3/2) = 142 ∧ B 3 (3/2) = 13/2 ∧ 54 * vol 3 (3/2) > 175 * (B 3 (3/2))^2) ∧
    (vol 4 1 = 128 ∧ B 4 1 = 6 ∧ 54 * vol 4 1 > 175 * (B 4 1)^2) ∧
    ((147 : Int)^2 * 12^2 < 7^2 * 80^2 * 10) ∧
    ((147 : Int)^2 * 6^2 < 5^2 * 80^2 * 10) ∧
    (deg32Count n = 2 * n * n) ∧
    (64 * (9 * (1 + 3*s/8)^2) - 27 * (16 + 16*s + 3*s^2) = 144) := by
  dsimp only
  refine ⟨⟨by grind, by grind, by grind⟩,
          ⟨by grind, by grind, by grind⟩,
          ⟨by grind, by grind, by grind⟩,
          ⟨by grind, by grind, by grind⟩,
          by decide, by decide, deg32Count_eq n, by grind⟩

/-! ### Theorem 26.2: Universal 24 | q and Version 21.0.0 Integer Pair-Sum Exclusions -/

theorem universal_24_div_q_and_integer_pair_sum_exclusions_v21
    (a b q N : Int) (Nr U V : Rat) :
    -- Part A: Universal 24 | q and a +- b in {1, 7} (mod 8)
    ((q % 12 = 0 ∧
      ((a + b) % 8 = 1 ∨ (a + b) % 8 = 7) ∧
      ((a + b - q) % 8 = 1 ∨ (a + b - q) % 8 = 7) ∧
      ((a + b - 2 * q) % 8 = 1 ∨ (a + b - 2 * q) % 8 = 7) ∧
      ((a - b) % 8 = 1 ∨ (a - b) % 8 = 7)) →
     (q % 24 = 0 ∧ ((a + b) % 8 = 1 ∨ (a + b) % 8 = 7) ∧
      ((a - b) % 8 = 1 ∨ (a - b) % 8 = 7))) ∧
    -- Part B (Closing Extension): Opposite pair sum r0 + r3 = N
    (∀ M : Int, (a + b - q) % 2 = 1 →
      (2 * M^2 - 1) * (a + b - q)^2 + 2 * M^2 * (b - a)^2 ≠ 2 * M^2 * (2 * M^2 - 1) * q^2) ∧
    (Nr ≠ 0 →
      let s : Rat := 4 * U^2 / Nr^2
      2 * (Nr^2 - 2) * U^2 + 2 * Nr^2 * V^2 = Nr^2 * (Nr^2 - 2) →
      4 * ((U^2 + V^2 + 1)^2 - 4 * V^2) = s^2 + 2 * (3 * Nr^2 - 4) * s + (Nr^2 - 4)^2) ∧
    (let X4 : Int := -(N^2 - 4)
     let Y4 : Int := 2 * N * (N^2 - 4)
     Y4^2 = X4 * (X4^2 + 2 * (3 * N^2 - 4) * X4 + (N^2 - 4)^2)) ∧
    -- Part C (Closing Extension): Adjacent pair sum (N^2-1)(2a-q)^2 + N^2(2b)^2 = N^2(N^2-1)q^2
    ((q % 8 = 0 ∧ ((a % 2 = 1 ∧ b % 4 = 0) ∨ (b % 2 = 1 ∧ a % 4 = 0)) ∧
      (N^2 - 1) * (2 * a - q)^2 + N^2 * (2 * b)^2 = N^2 * (N^2 - 1) * q^2) →
     (N % 8 = 0 ∨ N % 8 = 1 ∨ N % 8 = 4 ∨ N % 8 = 7)) ∧
    ((q % 3 = 0 ∧ ((a % 3 = 0 ∧ b % 3 ≠ 0) ∨ (a % 3 ≠ 0 ∧ b % 3 = 0)) ∧
      (N^2 - 1) * (2 * a - q)^2 + N^2 * (2 * b)^2 = N^2 * (N^2 - 1) * q^2) →
     (N ≠ 4 ∧ N ≠ 7 ∧ N ≠ 8)) ∧
    -- Part D: [-1, 2]^2 corner bound 3*sqrt(2) + 2*sqrt(5) < 10 and disk radius sqrt(23)/2
    ((144 : Int) * 10 < 62^2 ∧ 16 * (23 : Rat) / 4 + 8 = 100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hq12, hab, habq, hab2q, hamb⟩
    exact ⟨by omega, hab, hamb⟩
  · intro M hodd heq
    have hsq : (a + b - q)^2 % 2 = 1 := by
      have hq2 : a + b - q = 2 * ((a + b - q) / 2) + 1 := by omega
      have hexp : (a + b - q)^2 = 2 * (2 * ((a + b - q) / 2)^2 + 2 * ((a + b - q) / 2)) + 1 := by
        calc (a + b - q)^2 = (2 * ((a + b - q) / 2) + 1)^2 := by rw [← hq2]
        _ = 2 * (2 * ((a + b - q) / 2)^2 + 2 * ((a + b - q) / 2)) + 1 := by grind
      omega
    have h1 : ((2 * M^2 - 1) * (a + b - q)^2) % 2 = 1 := by
      have h2 : (a + b - q)^2 = 2 * ((a + b - q)^2 / 2) + 1 := by omega
      have hprod : (2 * M^2 - 1) * (a + b - q)^2 =
          2 * (M^2 * (a + b - q)^2 - ((a + b - q)^2 / 2) - 1) + 1 := by
        calc (2 * M^2 - 1) * (a + b - q)^2 = (2 * M^2 - 1) * (2 * ((a + b - q)^2 / 2) + 1) := by rw [← h2]
        _ = 2 * (M^2 * (2 * ((a + b - q)^2 / 2) + 1) - ((a + b - q)^2 / 2) - 1) + 1 := by grind
        _ = 2 * (M^2 * (a + b - q)^2 - ((a + b - q)^2 / 2) - 1) + 1 := by rw [← h2]
      omega
    have h2 : (2 * M^2 * (b - a)^2) % 2 = 0 := by
      have : 2 * M^2 * (b - a)^2 = 2 * (M^2 * (b - a)^2) := by grind
      omega
    have h3 : (2 * M^2 * (2 * M^2 - 1) * q^2) % 2 = 0 := by
      have : 2 * M^2 * (2 * M^2 - 1) * q^2 = 2 * (M^2 * (2 * M^2 - 1) * q^2) := by grind
      omega
    omega
  · intro hNr
    dsimp only
    intro hconic
    have hNinv : Nr * Nr⁻¹ = 1 := by grind
    have hN2 : (Nr^2)⁻¹ = (Nr⁻¹)^2 := rat_inv_pow hNr 2
    have hV2 : 2 * Nr^2 * V^2 = (Nr^2 - 2) * (Nr^2 - 2 * U^2) := by grind
    have hpoly : 4 * ((U^2 + V^2 + 1)^2 - 4 * V^2) * Nr^4 =
        (4 * U^2)^2 + 2 * (3 * Nr^2 - 4) * (4 * U^2) * Nr^2 + (Nr^2 - 4)^2 * Nr^4 := by
      have hstep : 16 * Nr^4 * ((U^2 + V^2 + 1)^2 - 4 * V^2) =
          4 * ((2 * Nr^2 * (U^2 + 1) + 2 * Nr^2 * V^2)^2 - 8 * Nr^2 * (2 * Nr^2 * V^2)) := by grind
      rw [hV2] at hstep; grind
    have hmul : 4 * ((U^2 + V^2 + 1)^2 - 4 * V^2) =
        (4 * ((U^2 + V^2 + 1)^2 - 4 * V^2) * Nr^4) * (Nr⁻¹)^4 := by grind
    rw [hmul, hpoly, show (4 * U^2 / Nr^2) = 4 * U^2 * (Nr⁻¹)^2 by
      change 4 * U^2 * (Nr^2)⁻¹ = _; rw [hN2]]
    grind
  · dsimp only; grind
  · rintro ⟨hq8, hpar, heq⟩
    have hq_eq : q = 8 * (q / 8) := by omega
    have hq64 : q^2 % 64 = 0 := by
      have : q^2 = 64 * (q / 8)^2 := by
        calc q^2 = (8 * (q / 8))^2 := by rw [← hq_eq]
        _ = 64 * (q / 8)^2 := by grind
      omega
    rcases hpar with ⟨ha1, hb4⟩ | ⟨hb1, ha4⟩
    · have hb_eq : b = 4 * (b / 4) := by omega
      have hb64 : (2 * b)^2 % 64 = 0 := by
        have : (2 * b)^2 = 64 * (b / 4)^2 := by
          calc (2 * b)^2 = (2 * (4 * (b / 4)))^2 := by rw [← hb_eq]
          _ = 64 * (b / 4)^2 := by grind
        omega
      have h2aq : (2 * a - q)^2 % 32 = 4 := by
        let u := a - 4 * (q / 8)
        have hu : u = 2 * (u / 2) + 1 := by omega
        have hu2 : u^2 % 8 = 1 := by
          have : u^2 = 4 * (u / 2) * (u / 2 + 1) + 1 := by
            calc u^2 = (2 * (u / 2) + 1)^2 := by rw [← hu]
            _ = 4 * (u / 2) * (u / 2 + 1) + 1 := by grind
          have hev : ((u / 2) * (u / 2 + 1)) % 2 = 0 := by
            rcases (show u / 2 % 2 = 0 ∨ u / 2 % 2 = 1 by omega) with h | h
            · have h2 : u / 2 = 2 * ((u / 2) / 2) := by omega
              have : (u / 2) * (u / 2 + 1) = 2 * (((u / 2) / 2) * (u / 2 + 1)) := by grind
              omega
            · have h2 : u / 2 + 1 = 2 * ((u / 2 + 1) / 2) := by omega
              have : (u / 2) * (u / 2 + 1) = 2 * ((u / 2) * ((u / 2 + 1) / 2)) := by grind
              omega
          have h4u : 4 * (u / 2) * (u / 2 + 1) = 4 * ((u / 2) * (u / 2 + 1)) := by grind
          omega
        have hrel : (2 * a - q)^2 = 4 * u^2 := by
          have : 2 * a - q = 2 * u := by omega
          calc (2 * a - q)^2 = (2 * u)^2 := by rw [this]
          _ = 4 * u^2 := by grind
        omega
      have hdiv64 : ((N^2 - 1) * (2 * a - q)^2) % 64 = 0 := by
        have hrhs64 : (N^2 * (N^2 - 1) * q^2) % 64 = 0 := by
          have hq0 : q^2 = 64 * (q^2 / 64) := by omega
          have : N^2 * (N^2 - 1) * q^2 = 64 * (N^2 * (N^2 - 1) * (q^2 / 64)) := by
            calc N^2 * (N^2 - 1) * q^2 = N^2 * (N^2 - 1) * (64 * (q^2 / 64)) := by rw [← hq0]
            _ = 64 * (N^2 * (N^2 - 1) * (q^2 / 64)) := by grind
          omega
        have hb0 : (N^2 * (2 * b)^2) % 64 = 0 := by
          have ht : (2 * b)^2 = 64 * ((2 * b)^2 / 64) := by omega
          have : N^2 * (2 * b)^2 = 64 * (N^2 * ((2 * b)^2 / 64)) := by
            calc N^2 * (2 * b)^2 = N^2 * (64 * ((2 * b)^2 / 64)) := by rw [← ht]
            _ = 64 * (N^2 * ((2 * b)^2 / 64)) := by grind
          omega
        omega
      have h16 : (N^2 - 1) % 16 = 0 := by
        have h4 : (2 * a - q)^2 = 4 * (8 * ((2 * a - q)^2 / 32) + 1) := by omega
        let w := 8 * ((2 * a - q)^2 / 32) + 1
        have hmul16 : ((N^2 - 1) * w) % 16 = 0 := by
          have : (N^2 - 1) * (2 * a - q)^2 = 4 * ((N^2 - 1) * w) := by rw [h4]; grind
          omega
        have hw16 : (N^2 - 1) * w = (N^2 - 1) + 8 * ((N^2 - 1) * ((2 * a - q)^2 / 32)) := by grind
        have hev : (N^2 - 1) % 2 = 0 := by omega
        have h8 : (8 * ((N^2 - 1) * ((2 * a - q)^2 / 32))) % 16 = 0 := by
          have h2 : N^2 - 1 = 2 * ((N^2 - 1) / 2) := by omega
          have : 8 * ((N^2 - 1) * ((2 * a - q)^2 / 32)) =
              16 * (((N^2 - 1) / 2) * ((2 * a - q)^2 / 32)) := by grind
          omega
        omega
      have hNmod16 : N = 16 * (N / 16) + N % 16 := by omega
      have hr16 : (N % 16)^2 % 16 = 1 := by
        have : N^2 = 16 * (16 * (N / 16)^2 + 2 * (N / 16) * (N % 16)) + (N % 16)^2 := by
          calc N^2 = (16 * (N / 16) + N % 16)^2 := by rw [← hNmod16]
          _ = 16 * (16 * (N / 16)^2 + 2 * (N / 16) * (N % 16)) + (N % 16)^2 := by grind
        omega
      have hcases : N % 16 = 0 ∨ N % 16 = 1 ∨ N % 16 = 2 ∨ N % 16 = 3 ∨
          N % 16 = 4 ∨ N % 16 = 5 ∨ N % 16 = 6 ∨ N % 16 = 7 ∨
          N % 16 = 8 ∨ N % 16 = 9 ∨ N % 16 = 10 ∨ N % 16 = 11 ∨
          N % 16 = 12 ∨ N % 16 = 13 ∨ N % 16 = 14 ∨ N % 16 = 15 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        (try (rw [h] at hr16; contradiction)) <;> omega
    · have ha_eq : a = 4 * (a / 4) := by omega
      have h2aq64 : (2 * a - q)^2 % 64 = 0 := by
        have h1 : 2 * a - q = 8 * (a / 4 - q / 8) := by omega
        have : (2 * a - q)^2 = 64 * (a / 4 - q / 8)^2 := by rw [h1]; grind
        omega
      have hb_sq : (2 * b)^2 % 32 = 4 := by
        have hb_eq : b = 2 * (b / 2) + 1 := by omega
        have hb2 : b^2 % 8 = 1 := by
          have : b^2 = 4 * (b / 2) * (b / 2 + 1) + 1 := by
            calc b^2 = (2 * (b / 2) + 1)^2 := by rw [← hb_eq]
            _ = 4 * (b / 2) * (b / 2 + 1) + 1 := by grind
          have hev : ((b / 2) * (b / 2 + 1)) % 2 = 0 := by
            rcases (show b / 2 % 2 = 0 ∨ b / 2 % 2 = 1 by omega) with h | h
            · have h2 : b / 2 = 2 * ((b / 2) / 2) := by omega
              have : (b / 2) * (b / 2 + 1) = 2 * (((b / 2) / 2) * (b / 2 + 1)) := by grind
              omega
            · have h2 : b / 2 + 1 = 2 * ((b / 2 + 1) / 2) := by omega
              have : (b / 2) * (b / 2 + 1) = 2 * ((b / 2) * ((b / 2 + 1) / 2)) := by grind
              omega
          have h4b : 4 * (b / 2) * (b / 2 + 1) = 4 * ((b / 2) * (b / 2 + 1)) := by grind
          omega
        have : (2 * b)^2 = 4 * b^2 := by grind
        omega
      have hdiv64 : (N^2 * (2 * b)^2) % 64 = 0 := by
        have hrhs64 : (N^2 * (N^2 - 1) * q^2) % 64 = 0 := by
          have hq0 : q^2 = 64 * (q^2 / 64) := by omega
          have : N^2 * (N^2 - 1) * q^2 = 64 * (N^2 * (N^2 - 1) * (q^2 / 64)) := by
            calc N^2 * (N^2 - 1) * q^2 = N^2 * (N^2 - 1) * (64 * (q^2 / 64)) := by rw [← hq0]
            _ = 64 * (N^2 * (N^2 - 1) * (q^2 / 64)) := by grind
          omega
        have ha0 : ((N^2 - 1) * (2 * a - q)^2) % 64 = 0 := by
          have ht : (2 * a - q)^2 = 64 * ((2 * a - q)^2 / 64) := by omega
          have : (N^2 - 1) * (2 * a - q)^2 = 64 * ((N^2 - 1) * ((2 * a - q)^2 / 64)) := by
            calc (N^2 - 1) * (2 * a - q)^2 = (N^2 - 1) * (64 * ((2 * a - q)^2 / 64)) := by rw [← ht]
            _ = 64 * ((N^2 - 1) * ((2 * a - q)^2 / 64)) := by grind
          omega
        omega
      have h16 : N^2 % 16 = 0 := by
        have h4 : (2 * b)^2 = 4 * (8 * ((2 * b)^2 / 32) + 1) := by omega
        let w := 8 * ((2 * b)^2 / 32) + 1
        have hmul16 : (N^2 * w) % 16 = 0 := by
          have : N^2 * (2 * b)^2 = 4 * (N^2 * w) := by rw [h4]; grind
          omega
        have hw16 : N^2 * w = N^2 + 8 * (N^2 * ((2 * b)^2 / 32)) := by grind
        have hev : N^2 % 2 = 0 := by omega
        have h8 : (8 * (N^2 * ((2 * b)^2 / 32))) % 16 = 0 := by
          have h2 : N^2 = 2 * (N^2 / 2) := by omega
          have : 8 * (N^2 * ((2 * b)^2 / 32)) = 16 * ((N^2 / 2) * ((2 * b)^2 / 32)) := by grind
          omega
        omega
      have hN4eq : N = 4 * (N / 4) + N % 4 := by omega
      have hsq16 : ((N % 4)^2 + 8 * (N / 4) * (N % 4)) % 16 = 0 := by
        have : N^2 = 16 * (N / 4)^2 + 8 * (N / 4) * (N % 4) + (N % 4)^2 := by
          calc N^2 = (4 * (N / 4) + N % 4)^2 := by rw [← hN4eq]
          _ = 16 * (N / 4)^2 + 8 * (N / 4) * (N % 4) + (N % 4)^2 := by grind
        omega
      have hN4 : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
      rcases hN4 with h | h | h | h
      · omega
      · rw [h] at hsq16; omega
      · rw [h] at hsq16; omega
      · rw [h] at hsq16; omega
  · rintro ⟨hq3, h3par, heq⟩
    have hq_eq : q = 3 * (q / 3) := by omega
    have hq9 : q^2 = 9 * (q / 3)^2 := by
      calc q^2 = (3 * (q / 3))^2 := by rw [← hq_eq]
      _ = 9 * (q / 3)^2 := by grind
    refine ⟨?_, ?_, ?_⟩
    · intro hN4; rw [hN4] at heq
      rcases h3par with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
      · have hb1 : (2 * b)^2 % 3 = 1 := by
          have hb_eq : b = 3 * (b / 3) + b % 3 := by omega
          have : (2 * b)^2 = 3 * (12 * (b / 3)^2 + 8 * (b / 3) * (b % 3)) + 4 * (b % 3)^2 := by
            calc (2 * b)^2 = (2 * (3 * (b / 3) + b % 3))^2 := by rw [← hb_eq]
            _ = 3 * (12 * (b / 3)^2 + 8 * (b / 3) * (b % 3)) + 4 * (b % 3)^2 := by grind
          rcases (show b % 3 = 1 ∨ b % 3 = 2 by omega) with h | h <;> (rw [h] at this; omega)
        omega
      · have hb_eq : b = 3 * (b / 3) := by omega
        have hb9 : (2 * b)^2 = 9 * (4 * (b / 3)^2) := by
          calc (2 * b)^2 = (2 * (3 * (b / 3)))^2 := by rw [← hb_eq]
          _ = 9 * (4 * (b / 3)^2) := by grind
        have ha1 : (2 * a - q)^2 % 3 = 1 := by
          have ha_eq : a = 3 * (a / 3) + a % 3 := by omega
          have : (2 * a - q)^2 = 3 * (3 * (2 * (a / 3) - q / 3)^2 + 4 * (2 * (a / 3) - q / 3) * (a % 3)) + 4 * (a % 3)^2 := by
            calc (2 * a - q)^2 = (3 * (2 * (a / 3) - q / 3) + 2 * (a % 3))^2 := by
                  have : 2 * a - q = 3 * (2 * (a / 3) - q / 3) + 2 * (a % 3) := by omega
                  rw [this]
            _ = 3 * (3 * (2 * (a / 3) - q / 3)^2 + 4 * (2 * (a / 3) - q / 3) * (a % 3)) + 4 * (a % 3)^2 := by grind
          rcases (show a % 3 = 1 ∨ a % 3 = 2 by omega) with h | h <;> (rw [h] at this; omega)
        have h15 : (15 * (2 * a - q)^2) % 9 = 6 := by
          have h1 : (2 * a - q)^2 = 3 * ((2 * a - q)^2 / 3) + 1 := by omega
          have : 15 * (2 * a - q)^2 = 9 * (5 * ((2 * a - q)^2 / 3) + 1) + 6 := by grind
          omega
        omega
    · intro hN7; rw [hN7] at heq
      rcases h3par with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
      · have hb1 : (2 * b)^2 % 3 = 1 := by
          have hb_eq : b = 3 * (b / 3) + b % 3 := by omega
          have : (2 * b)^2 = 3 * (12 * (b / 3)^2 + 8 * (b / 3) * (b % 3)) + 4 * (b % 3)^2 := by
            calc (2 * b)^2 = (2 * (3 * (b / 3) + b % 3))^2 := by rw [← hb_eq]
            _ = 3 * (12 * (b / 3)^2 + 8 * (b / 3) * (b % 3)) + 4 * (b % 3)^2 := by grind
          rcases (show b % 3 = 1 ∨ b % 3 = 2 by omega) with h | h <;> (rw [h] at this; omega)
        omega
      · have hb_eq : b = 3 * (b / 3) := by omega
        have hb9 : (2 * b)^2 = 9 * (4 * (b / 3)^2) := by
          calc (2 * b)^2 = (2 * (3 * (b / 3)))^2 := by rw [← hb_eq]
          _ = 9 * (4 * (b / 3)^2) := by grind
        have ha1 : (2 * a - q)^2 % 3 = 1 := by
          have ha_eq : a = 3 * (a / 3) + a % 3 := by omega
          have : (2 * a - q)^2 = 3 * (3 * (2 * (a / 3) - q / 3)^2 + 4 * (2 * (a / 3) - q / 3) * (a % 3)) + 4 * (a % 3)^2 := by
            calc (2 * a - q)^2 = (3 * (2 * (a / 3) - q / 3) + 2 * (a % 3))^2 := by
                  have : 2 * a - q = 3 * (2 * (a / 3) - q / 3) + 2 * (a % 3) := by omega
                  rw [this]
            _ = 3 * (3 * (2 * (a / 3) - q / 3)^2 + 4 * (2 * (a / 3) - q / 3) * (a % 3)) + 4 * (a % 3)^2 := by grind
          rcases (show a % 3 = 1 ∨ a % 3 = 2 by omega) with h | h <;> (rw [h] at this; omega)
        have h48 : (48 * (2 * a - q)^2) % 9 = 3 := by
          have h1 : (2 * a - q)^2 = 3 * ((2 * a - q)^2 / 3) + 1 := by omega
          have : 48 * (2 * a - q)^2 = 9 * (16 * ((2 * a - q)^2 / 3) + 5) + 3 := by grind
          omega
        omega
    · intro hN8; rw [hN8] at heq
      rcases h3par with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
      · have hb1 : (2 * b)^2 % 3 = 1 := by
          have hb_eq : b = 3 * (b / 3) + b % 3 := by omega
          have : (2 * b)^2 = 3 * (12 * (b / 3)^2 + 8 * (b / 3) * (b % 3)) + 4 * (b % 3)^2 := by
            calc (2 * b)^2 = (2 * (3 * (b / 3) + b % 3))^2 := by rw [← hb_eq]
            _ = 3 * (12 * (b / 3)^2 + 8 * (b / 3) * (b % 3)) + 4 * (b % 3)^2 := by grind
          rcases (show b % 3 = 1 ∨ b % 3 = 2 by omega) with h | h <;> (rw [h] at this; omega)
        omega
      · have hb_eq : b = 3 * (b / 3) := by omega
        let b1 := b / 3
        let q1 := q / 3
        have hdiv9 : 7 * (2 * a - q)^2 + 64 * (2 * b1)^2 = 7 * 64 * 9 * q1^2 := by
          have h1 : (2 * b)^2 = 9 * (2 * b1)^2 := by
            calc (2 * b)^2 = (2 * (3 * b1))^2 := by rw [← hb_eq]
            _ = 9 * (2 * b1)^2 := by grind
          have heq' : 63 * (2 * a - q)^2 + 64 * (9 * (2 * b1)^2) = 64 * 63 * (9 * q1^2) := by
            rw [h1, hq9] at heq; grind
          omega
        have ha1 : (2 * a - q)^2 % 3 = 1 := by
          have ha_eq : a = 3 * (a / 3) + a % 3 := by omega
          have : (2 * a - q)^2 = 3 * (3 * (2 * (a / 3) - q1)^2 + 4 * (2 * (a / 3) - q1) * (a % 3)) + 4 * (a % 3)^2 := by
            calc (2 * a - q)^2 = (3 * (2 * (a / 3) - q1) + 2 * (a % 3))^2 := by
                  have : 2 * a - q = 3 * (2 * (a / 3) - q1) + 2 * (a % 3) := by omega
                  rw [this]
            _ = 3 * (3 * (2 * (a / 3) - q1)^2 + 4 * (2 * (a / 3) - q1) * (a % 3)) + 4 * (a % 3)^2 := by grind
          rcases (show a % 3 = 1 ∨ a % 3 = 2 by omega) with h | h <;> (rw [h] at this; omega)
        have hb1sq : (2 * b1)^2 % 3 = 0 ∨ (2 * b1)^2 % 3 = 1 := by
          have hbe : b1 = 3 * (b1 / 3) + b1 % 3 := by omega
          have : (2 * b1)^2 = 3 * (12 * (b1 / 3)^2 + 8 * (b1 / 3) * (b1 % 3)) + 4 * (b1 % 3)^2 := by
            calc (2 * b1)^2 = (2 * (3 * (b1 / 3) + b1 % 3))^2 := by rw [← hbe]
            _ = 3 * (12 * (b1 / 3)^2 + 8 * (b1 / 3) * (b1 % 3)) + 4 * (b1 % 3)^2 := by grind
          rcases (show b1 % 3 = 0 ∨ b1 % 3 = 1 ∨ b1 % 3 = 2 by omega) with h | h | h <;>
            (rw [h] at this; omega)
        omega
  · exact ⟨by decide, by grind⟩

/-! ### Theorem 26.3: Unramified Brauer Class Identities & Local Nonconstancy Witnesses -/

theorem brauer_class_identities_and_local_witnesses_v21
    (Xj Yj rj z w cj ck : Rat)
    (hr : rj^2 = Xj^2 + Yj^2) :
    (let Lj := rj + Xj
     (Lj + Yj)^2 - 2 * Yj^2 = 2 * Lj * (Xj + Yj)) ∧
    ((Xj + rj)^2 - Yj^2 = 2 * Xj * (rj + Xj) ∧
     2 * (Xj + rj) * Yj = 2 * Yj * (rj + Xj)) ∧
    ((z - cj - (z - ck)) * ((z - ck) * ((z - cj) * (w - cj)) - (z - cj) * ((z - ck) * (w - ck))) =
     (ck - cj) * (ck - cj) * (z - cj) * (z - ck)) ∧
    (((1/4 - 1 : Rat)^2 + 1 = 25/16) ∧ ((1/4 : Rat)^2 + 1 = 17/16) ∧
     ((1/4 : Rat) / (1/4 - 1) = -1/3) ∧ (17 % 8 = 1) ∧ (25 % 8 = 1) ∧ ((-3 : Int) % 8 = 5) ∧
     ((1/8 - 1 : Rat)^2 + 1 = 113/64) ∧ ((1/8 : Rat)^2 + 1 = 65/64) ∧
     ((1/8 : Rat) / (1/8 - 1) = -1/7) ∧ (65 % 8 = 1) ∧ (113 % 8 = 1) ∧ ((-7 : Int) % 8 = 1) ∧
     (((-1/4 : Rat)^2 + (-1/4)^2) / ((-1/4 - 1)^2 + (-1/4)^2) = 1/13) ∧
     ((-1/4 : Rat)^2 / (-1/4 - 1)^2 = 1/25) ∧
     (13 % 8 = 5) ∧ (25 % 8 = 1)) := by
  dsimp only
  and_intros <;> grind

/-! ### Theorem 26.4: British-Flag Quartet Product & Signed Half-Sum Pigeonhole -/

theorem british_flag_quartet_and_halfsum_denominator_pigeonhole_v21
    (x y a b c d : Rat)
    (ha : a^2 = x^2 + y^2) (hb : b^2 = (x - 1)^2 + y^2)
    (hc : c^2 = x^2 + (y - 1)^2) (hd : d^2 = (x - 1)^2 + (y - 1)^2)
    (q d0 d1 d2 d3 d4 d5 d6 d7 : Nat) :
    ((a + d + b + c) * (a + d + b - c) * (a + d - b + c) * (a + d - b - c) =
      4 * ((a * d)^2 - (b * c)^2) ∧
     4 * ((a * d)^2 - (b * c)^2) = -4 * (2 * x - 1) * (2 * y - 1)) ∧
    ((d0 * d1 * d2 * d3 * d4 * d5 * d6 * d7 ≥ q^4) →
      (d0^2 ≥ q ∨ d1^2 ≥ q ∨ d2^2 ≥ q ∨ d3^2 ≥ q ∨
       d4^2 ≥ q ∨ d5^2 ≥ q ∨ d6^2 ≥ q ∨ d7^2 ≥ q)) ∧
    ((q ≥ 1 ∧ d0 ≤ q ∧ d1 ≤ q ∧
      d2^3 < q ∧ d3^3 < q ∧ d4^3 < q ∧ d5^3 < q ∧ d6^3 < q ∧ d7^3 < q) →
      d0 * d1 * d2 * d3 * d4 * d5 * d6 * d7 < q^4) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have hbf : a^2 + d^2 = b^2 + c^2 := by grind
    grind
  · grind
  · intro hprod
    refine Classical.byContradiction fun hnone => ?_
    by_cases h0 : d0^2 ≥ q
    · exact hnone (Or.inl h0)
    by_cases h1 : d1^2 ≥ q
    · exact hnone (Or.inr (Or.inl h1))
    by_cases h2 : d2^2 ≥ q
    · exact hnone (Or.inr (Or.inr (Or.inl h2)))
    by_cases h3 : d3^2 ≥ q
    · exact hnone (Or.inr (Or.inr (Or.inr (Or.inl h3))))
    by_cases h4 : d4^2 ≥ q
    · exact hnone (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))
    by_cases h5 : d5^2 ≥ q
    · exact hnone (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))))
    by_cases h6 : d6^2 ≥ q
    · exact hnone (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))))
    by_cases h7 : d7^2 ≥ q
    · exact hnone (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))))
    have l0 : d0^2 < q := by omega
    have l1 : d1^2 < q := by omega
    have l2 : d2^2 < q := by omega
    have l3 : d3^2 < q := by omega
    have l4 : d4^2 < q := by omega
    have l5 : d5^2 < q := by omega
    have l6 : d6^2 < q := by omega
    have l7 : d7^2 < q := by omega
    have hsq : (d0 * d1 * d2 * d3 * d4 * d5 * d6 * d7)^2 =
        d0^2 * d1^2 * d2^2 * d3^2 * d4^2 * d5^2 * d6^2 * d7^2 := by grind
    have m01 : d0^2 * d1^2 < q * q := Nat.mul_lt_mul_of_lt_of_lt l0 l1
    have m23 : d2^2 * d3^2 < q * q := Nat.mul_lt_mul_of_lt_of_lt l2 l3
    have m45 : d4^2 * d5^2 < q * q := Nat.mul_lt_mul_of_lt_of_lt l4 l5
    have m67 : d6^2 * d7^2 < q * q := Nat.mul_lt_mul_of_lt_of_lt l6 l7
    have m03 : (d0^2 * d1^2) * (d2^2 * d3^2) < (q * q) * (q * q) :=
      Nat.mul_lt_mul_of_lt_of_lt m01 m23
    have m47 : (d4^2 * d5^2) * (d6^2 * d7^2) < (q * q) * (q * q) :=
      Nat.mul_lt_mul_of_lt_of_lt m45 m67
    have m07 : ((d0^2 * d1^2) * (d2^2 * d3^2)) * ((d4^2 * d5^2) * (d6^2 * d7^2)) <
        ((q * q) * (q * q)) * ((q * q) * (q * q)) :=
      Nat.mul_lt_mul_of_lt_of_lt m03 m47
    have hl : ((d0^2 * d1^2) * (d2^2 * d3^2)) * ((d4^2 * d5^2) * (d6^2 * d7^2)) =
        d0^2 * d1^2 * d2^2 * d3^2 * d4^2 * d5^2 * d6^2 * d7^2 := by grind
    have hr : ((q * q) * (q * q)) * ((q * q) * (q * q)) = q^8 := by grind
    have hge : (q^4)^2 ≤ (d0 * d1 * d2 * d3 * d4 * d5 * d6 * d7)^2 := by
      have hmul := Nat.mul_le_mul hprod hprod
      have h1 : (q^4)^2 = q^4 * q^4 := by grind
      have h2 : (d0 * d1 * d2 * d3 * d4 * d5 * d6 * d7)^2 =
          (d0 * d1 * d2 * d3 * d4 * d5 * d6 * d7) * (d0 * d1 * d2 * d3 * d4 * d5 * d6 * d7) := by grind
      omega
    have hq8 : (q^4)^2 = q^8 := by grind
    omega
  · rintro ⟨hq1, h0, h1, l2, l3, l4, l5, l6, l7⟩
    have h01 : d0^3 * d1^3 ≤ q^6 := by
      have c0 : d0^3 ≤ q^3 := Nat.pow_le_pow_left h0 3
      have c1 : d1^3 ≤ q^3 := Nat.pow_le_pow_left h1 3
      have hmul := Nat.mul_le_mul c0 c1
      have hq6 : q^3 * q^3 = q^6 := by grind
      omega
    have h23 : d2^3 * d3^3 < q * q := Nat.mul_lt_mul_of_lt_of_lt l2 l3
    have h45 : d4^3 * d5^3 < q * q := Nat.mul_lt_mul_of_lt_of_lt l4 l5
    have h67 : d6^3 * d7^3 < q * q := Nat.mul_lt_mul_of_lt_of_lt l6 l7
    have h25 : (d2^3 * d3^3) * (d4^3 * d5^3) < (q * q) * (q * q) :=
      Nat.mul_lt_mul_of_lt_of_lt h23 h45
    have h27 : ((d2^3 * d3^3) * (d4^3 * d5^3)) * (d6^3 * d7^3) < ((q * q) * (q * q)) * (q * q) :=
      Nat.mul_lt_mul_of_lt_of_lt h25 h67
    have hq6pos : 0 < q^6 := by
      have := Nat.one_le_pow 6 q (by omega)
      omega
    have hprod_lt : (d0^3 * d1^3) * (((d2^3 * d3^3) * (d4^3 * d5^3)) * (d6^3 * d7^3)) <
        q^6 * (((q * q) * (q * q)) * (q * q)) := by
      calc (d0^3 * d1^3) * (((d2^3 * d3^3) * (d4^3 * d5^3)) * (d6^3 * d7^3))
          ≤ q^6 * (((d2^3 * d3^3) * (d4^3 * d5^3)) * (d6^3 * d7^3)) := Nat.mul_le_mul_right _ h01
        _ < q^6 * (((q * q) * (q * q)) * (q * q)) := Nat.mul_lt_mul_of_pos_left h27 hq6pos
    have hl : (d0^3 * d1^3) * (((d2^3 * d3^3) * (d4^3 * d5^3)) * (d6^3 * d7^3)) =
        (d0 * d1 * d2 * d3 * d4 * d5 * d6 * d7)^3 := by grind
    have hr : q^6 * (((q * q) * (q * q)) * (q * q)) = (q^4)^3 := by grind
    rw [hl, hr] at hprod_lt
    refine Classical.byContradiction fun hge => ?_
    have hge' : q^4 ≤ d0 * d1 * d2 * d3 * d4 * d5 * d6 * d7 := by omega
    have hge3 : (q^4)^3 ≤ (d0 * d1 * d2 * d3 * d4 * d5 * d6 * d7)^3 := Nat.pow_le_pow_left hge' 3
    omega

/-! ### Theorem 26.5: Distance Surface Y in P^4, Difference Sextic & Boundary Cubics -/

theorem distance_model_difference_sextic_and_cubics_v21
    (b x y r0 r1 r2 r3 T u v h : Rat)
    (h0 : r0^2 = x^2 + y^2) (h1 : r1^2 = (x - 1)^2 + y^2)
    (h2 : r2^2 = x^2 + (y - 1)^2) (h3 : r3^2 = (x - 1)^2 + (y - 1)^2) :
    (let r := b * r0
     let k := b * (r1 - r0)
     let l := b * (r2 - r0)
     let n := b * (r3 - r1 - r2 + r0)
     2 * r * n + 2 * k * l + 2 * n * (k + l) + n^2 = 0 ∧
     (b^2 - 2 * r * k - k^2)^2 + (b^2 - 2 * r * l - l^2)^2 - 4 * b^2 * r^2 = 0 ∧
     2 * b^2 * x = b^2 - 2 * r * k - k^2 ∧
     2 * b^2 * y = b^2 - 2 * r * l - l^2) ∧
    (let P := 2 * u * v + 2 * h * (u + v) + h^2
     let X := u * (P - h * u)
     let Y := v * (P - h * v)
     let q7 := 2 * h * T^2
     let A7 := h * T^2 + X
     let B7 := h * T^2 + Y
     let a0 := -T * P
     let a1 := -T * P + 2 * T * h * u
     let a2 := -T * P + 2 * T * h * v
     let a3 := -T * P + 2 * T * h * (u + v + h)
     ((h * T^2 + X)^2 + (h * T^2 + Y)^2 = T^2 * P^2 →
       A7^2 + B7^2 = a0^2 ∧
       (A7 - q7)^2 + B7^2 = a1^2 ∧
       A7^2 + (B7 - q7)^2 = a2^2 ∧
       (A7 - q7)^2 + (B7 - q7)^2 = a3^2)) ∧
    (let X1 := fun (uu vv : Rat) => uu * (2 * uu * vv + 2 * (uu + vv) + 1 - uu)
     let Y1 := fun (uu vv : Rat) => vv * (2 * uu * vv + 2 * (uu + vv) + 1 - vv)
     let J1 := fun (uu vv : Rat) =>
       (4 * uu * vv + 2 * uu + 2 * vv + 1) * (4 * uu * vv + 2 * uu + 2 * vv + 1) -
       (2 * uu^2 + 2 * uu) * (2 * vv^2 + 2 * vv)
     (X1 0 0 = 0 ∧ Y1 0 0 = 0 ∧ J1 0 0 = 1) ∧
     (X1 (-1) 0 = 0 ∧ Y1 (-1) 0 = 0 ∧ J1 (-1) 0 = 1) ∧
     (X1 0 (-1) = 0 ∧ Y1 0 (-1) = 0 ∧ J1 0 (-1) = 1) ∧
     (X1 (-1) (-1) = 0 ∧ Y1 (-1) (-1) = 0 ∧ J1 (-1) (-1) = 1) ∧
     (X1 (-1/2) (-1/2) = 0 ∧ Y1 (-1/2) (-1/2) = 0 ∧ J1 (-1/2) (-1/2) = -1/4)) ∧
    (2 * x = 1 - (r1 - r0) * (r1 + r0) ∧ 2 * y = 1 - (r2 - r0) * (r2 + r0)) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨by grind, by grind⟩⟩
  · have hbf : r0^2 + r3^2 = r1^2 + r2^2 := by grind
    grind
  · grind
  · grind
  · grind
  · intro hsex
    and_intros <;> grind
  · and_intros <;> grind

/-! ### Theorem 26.6: Smooth-Locus Quadratic Covers & Sharp 24-, 32-, and 40-Node Bounds -/

theorem smooth_locus_quadratic_covers_and_24node_bound_v21
    (si sj ti tj dij : Rat) (d k : Nat) :
    ((si^2 - sj^2) * (ti^2 - tj^2) = dij^2 →
      let ri := si * ti
      let rj := sj * tj
      let fplus := ri + rj + dij
      let U := si + sj
      let V := ti + tj
      (ri + rj)^2 - dij^2 = (si * tj + sj * ti)^2 ∧
      2 * U * V * fplus = (U * V + dij)^2) ∧
    ((si + ti)^2 = 2 * (si * ti) + (si^2 + ti^2)) ∧
    (d ≥ 1 → 2 * (d / 2) + (d - 1) < 2 * d) ∧
    (d ≥ 1 → (k ≤ 3 → k * d < 4 * d) ∧ (k = 4 → k * d = 4 * d)) := by
  refine ⟨?_, by grind, ?_, ?_⟩
  · intro hdij; dsimp only; exact ⟨by grind, by grind⟩
  · intro hd; omega
  · intro hd
    constructor
    · intro hk
      have h1 : k * d ≤ 3 * d := Nat.mul_le_mul_right d hk
      omega
    · intro hk; rw [hk]

/-! ### Theorem 26.7: Elliptic-Image 2-Isogeny & Half-Sum Quintic Discriminant -/

theorem elliptic_plane_isogeny_and_halfsum_quintic_discriminant_v21
    (u v X Y t s : Rat) :
    (v^2 = u^4 - 1 →
      let X0 := 2 * (v + u^2)
      let Y0 := 2 * X0 * u
      Y0^2 = X0^3 + 4 * X0) ∧
    (X ≠ 0 → Y^2 = X^3 + 4 * X →
      let u0 := Y / (2 * X)
      let v0 := (X^2 - 4) / (4 * X)
      let Xp := X + 4 / X
      let Yp := Y * (1 - 4 / X^2)
      v0^2 = u0^4 - 1 ∧ Yp^2 = Xp^3 - 16 * Xp) ∧
    (t ≠ 0 →
      let T := 1 / t
      let h := s - t
      let Dp := 2 + 2 * h * T + (h^2 - 1) * T^2
      T^2 * (s^2 + t^2 - 1) = Dp ∧
      T^2 * (2 - (s - t)^2) * (2 * t * s - 1) = (2 - h^2) * (2 + 2 * h * T - T^2) ∧
      T^4 * (2 - (-s - t)^2) * (-2 * t * s - 1) = ((2 + h * T)^2 - 2 * T^2) * (2 + 2 * h * T + T^2)) ∧
    ((8 * t^2 - (2 * t^2 - 1)^2 = -(4 * t^4 - 12 * t^2 + 1)) ∧
     (4 * t^4 - 12 * t^2 + 1 = (2 * t^2 - 4 * t + 1) * (2 * t^2 + 4 * t + 1)) ∧
     (1 + 4 * t^2 * (t^2 - 1) = (2 * t^2 - 1)^2) ∧
     (8 * (-4 * (t^2 - 1)) * ((2 * t^2 - 4 * t + 1) * (2 * t^2 + 4 * t + 1))^2 *
      ((2 * t^2 - 1)^2)^2 * ((2 * t^2 - 1)^2)^2 =
      -32 * (t^2 - 1) * (2 * t^2 - 1)^8 * (2 * t^2 - 4 * t + 1)^2 * (2 * t^2 + 4 * t + 1)^2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hv; dsimp only; grind
  · intro hX hE; dsimp only
    have hi1 : X * X⁻¹ = 1 := by grind
    have hi2 : X^2 * (X^2)⁻¹ = 1 := by grind
    have hi3 : X^3 * (X^3)⁻¹ = 1 := by grind
    have hi4 : X^4 * (X^4)⁻¹ = 1 := by grind
    exact ⟨by grind, by grind⟩
  · intro ht; dsimp only
    have hi1 : t * t⁻¹ = 1 := by grind
    have hi2 : t^2 * (t^2)⁻¹ = 1 := by grind
    have hi3 : t^3 * (t^3)⁻¹ = 1 := by grind
    have hi4 : t^4 * (t^4)⁻¹ = 1 := by grind
    exact ⟨by grind, by grind, by grind⟩
  · and_intros <;> grind

/-! ### Theorem 26.8: Pythagorean Circle Orbits, 2-Saturation & Section 17 Rank-Jump Family -/

theorem pythagorean_circle_orbits_2saturation_and_rankjump_v21
    (s h : Rat) (n : Nat) (u w : Int) :
    -- Part A: |m|=1 genus-4 substitutions U(S) = s^2 H / (J K_0), U(S+T) = H / (J K_1)
    -- Written in cleared polynomial form with t_num = 1 - s^2, t_den = 1 + s^2:
    -- t = (1-s^2)/(1+s^2), so t+1 = 2/(1+s^2), t-1 = -2s^2/(1+s^2) => -(t+1)/(t-1) = 1/s^2!
    (s ≠ 0 →
      let t : Rat := (1 - s^2) / (1 + s^2)
      let q : Rat := (t^2 - 2)^2
      let B : Rat := q * ((2 : Rat) * t^2 - 1)^2 * ((2 : Rat) * t^2 - 4 * t + 1) * ((2 : Rat) * t^2 + 4 * t + 1)
      let XS : Rat := (1 / s^2) * (t^2 - 2) * ((2 : Rat) * t^2 - 1) * ((2 : Rat) * t^2 - 4 * t + 1)
      let H : Rat := s^4 + 6 * s^2 + 1
      let J : Rat := s^2 + 1
      let K0 : Rat := 4 * s^4 - 3 * s^2 + 1
      let K1 : Rat := s^4 - 3 * s^2 + 4
      (XS + 4 * t^2 * q) * (s^2 * H) = q * (J * K0) ∧
      (B + 4 * t^2 * q * XS) * H = q * XS * (J * K1)) ∧
    -- Part B: Ulmer-Urzua tangency threshold: n >= 12 => 2n^2 >= 5*57 (so 2n^2/5 - 52 >= 5.6 > 5)
    (n ≥ 12 → 2 * n^2 ≥ 5 * 57) ∧
    -- Part C: Exact 2-isogeny descent obstructions for E_2, E_*, and E_pair
    ((u % 2 = 1 → (2 * u^4 + 8 * w^4) % 8 = 2) ∧
     (u % 2 = 0 ∧ w % 2 = 1 → (2 * u^4 + 8 * w^4) % 16 = 8) ∧
     ((u % 2 ≠ w % 2) → (2 * u^4 - 12 * u^2 * w^2 + 2 * w^4) % 8 = 2) ∧
     ((u % 2 = 1 ∧ w % 2 = 1) → (2 * u^4 - 12 * u^2 * w^2 + 2 * w^4) % 16 = 8) ∧
     ((u % 2 ≠ w % 2) → (2 * u^4 - 16 * u^2 * w^2 + 34 * w^4) % 8 = 2) ∧
     ((u % 2 = 1 ∧ w % 2 = 1) → (2 * u^4 - 16 * u^2 * w^2 + 34 * w^4) % 32 = 20) ∧
     (u % 2 = 1 → (2 * u^4 + 32 * u^2 * w^2 - 8 * w^4) % 8 = 2) ∧
     (u % 2 = 0 ∧ w % 2 = 1 → (2 * u^4 + 32 * u^2 * w^2 - 8 * w^4) % 16 = 8)) ∧
    -- Part D: Section 17 infinite rank-jump family B: Y^2 = X^3 - 52X + 144 & E_pair: Y^2 = X(X^2-16X+68)
    (let t := (1 - s^2) / (1 + s^2)
     let r := 2 * s / (1 + s^2)
     let z := 2 * t + r
     let ft := fun zz : Rat => (2 * t * zz - 1) * (2 - (zz - t)^2) * (zz^2 + t^2 - 1)
     let bs := (s^2 - 1) * (3 * s^2 + 2 * s - 3)
     let js := (s^2 - 1) * (7 * s^2 + 2 * s - 7) * (5 * s^4 - 4 * s^3 - 6 * s^2 + 4 * s + 5)
     ft z = (2 * (s^2 - 2 * s - 1) * (s^2 + 2 * s - 1) / (s^2 + 1)^3)^2 * bs ∧
     ft (-z) = (2 * (s^2 - 2 * s - 1) / (1 + s^2)^3)^2 * js ∧
     (s ≠ 1 → (4 / (s - 1) + 6)^3 - 52 * (4 / (s - 1) + 6) + 144 = 16 * bs / (s - 1)^4) ∧
     ((12 : Rat)^2 = (0 : Rat)^3 - 52 * 0 + 144 ∧ ((-52 : Rat) / (2 * 12))^2 - 2 * 0 = 169 / 36) ∧
     (s ≠ 0 →
       let hs := s - 1 / s
       js / s^4 = hs * (7 * hs + 2) * (5 * hs^2 - 4 * hs + 4)) ∧
     (h ≠ 0 →
       let X2 := 2 / h + 7
       X2 * (X2^2 - 16 * X2 + 68) = h * (7 * h + 2) * (5 * h^2 - 4 * h + 4) / h^4)) := by
  have hds : 1 + s^2 ≠ 0 := by
    have hnn : 0 ≤ s * s := rat_sq_nonneg s
    grind
  have hpow4_odd : ∀ x : Int, x % 2 = 1 → x^4 % 16 = 1 := by
    intro x hx
    have hx8 : x = 8 * (x / 8) + x % 8 := by omega
    have h4 : (x % 8)^4 % 16 = 1 := by
      rcases (show x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 by omega) with hc | hc | hc | hc <;>
        (rw [hc]; decide)
    have hexp : x^4 = 16 * (256*(x/8)^4 + 128*(x/8)^3*(x%8) + 24*(x/8)^2*(x%8)^2 + 2*(x/8)*(x%8)^3) + (x%8)^4 := by
      calc x^4 = (8 * (x / 8) + x % 8)^4 := by rw [← hx8]
      _ = 16 * (256*(x/8)^4 + 128*(x/8)^3*(x%8) + 24*(x/8)^2*(x%8)^2 + 2*(x/8)*(x%8)^3) + (x%8)^4 := by grind
    omega
  have hpow4_even : ∀ x : Int, x % 2 = 0 → x^4 % 16 = 0 := by
    intro x hx
    have hx2 : x = 2 * (x / 2) := by omega
    have hexp : x^4 = 16 * (x / 2)^4 := by
      calc x^4 = (2 * (x / 2))^4 := by rw [← hx2]
      _ = 16 * (x / 2)^4 := by grind
    omega
  have hpow2_odd : ∀ x : Int, x % 2 = 1 → x^2 % 8 = 1 := by
    intro x hx
    have hx4 : x = 4 * (x / 4) + x % 4 := by omega
    have h2 : (x % 4)^2 % 8 = 1 := by
      rcases (show x % 4 = 1 ∨ x % 4 = 3 by omega) with hc | hc <;> (rw [hc]; decide)
    have hexp : x^2 = 8 * (2*(x/4)^2 + (x/4)*(x%4)) + (x%4)^2 := by
      calc x^2 = (4 * (x / 4) + x % 4)^2 := by rw [← hx4]
      _ = 8 * (2*(x/4)^2 + (x/4)*(x%4)) + (x%4)^2 := by grind
    omega
  have hpow2_even : ∀ x : Int, x % 2 = 0 → x^2 % 4 = 0 := by
    intro x hx
    have hx2 : x = 2 * (x / 2) := by omega
    have hexp : x^2 = 4 * (x / 2)^2 := by
      calc x^2 = (2 * (x / 2))^2 := by rw [← hx2]
      _ = 4 * (x / 2)^2 := by grind
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part A: cleared polynomial identities via d = 1 + s^2 != 0
    intro hs0; dsimp only
    let d : Rat := 1 + s^2
    have hd : d ≠ 0 := hds
    have hdi : d * d⁻¹ = 1 := by grind
    have hsi : s * s⁻¹ = 1 := by grind
    have hs2i : (s^2)⁻¹ = (s⁻¹)^2 := rat_inv_pow hs0 2
    have hq_eq : ((1 - s^2) / d)^2 - 2 = -(s^4 + 6*s^2 + 1) * (d⁻¹)^2 := by grind
    have h2t1 : (2 : Rat) * ((1 - s^2) / d)^2 - 1 = (s^4 - 6*s^2 + 1) * (d⁻¹)^2 := by grind
    have h2tm : (2 : Rat) * ((1 - s^2) / d)^2 - 4 * ((1 - s^2) / d) + 1 = (7*s^4 - 2*s^2 - 1) * (d⁻¹)^2 := by grind
    have h2tp : (2 : Rat) * ((1 - s^2) / d)^2 + 4 * ((1 - s^2) / d) + 1 = -(s^4 + 2*s^2 - 7) * (d⁻¹)^2 := by grind
    have hxs_eq : (1 / s^2) * (((1 - s^2) / d)^2 - 2) * ((2 : Rat) * ((1 - s^2) / d)^2 - 1) *
        ((2 : Rat) * ((1 - s^2) / d)^2 - 4 * ((1 - s^2) / d) + 1) =
        -(s^4 + 6*s^2 + 1) * (s^4 - 6*s^2 + 1) * (7*s^4 - 2*s^2 - 1) * (s⁻¹)^2 * (d⁻¹)^6 := by
      rw [hq_eq, h2t1, h2tm, show (1 / s^2 : Rat) = (s⁻¹)^2 by rw [show (1 / s^2 : Rat) = 1 * (s^2)⁻¹ from rfl, hs2i]; grind]
      grind
    have hp1 : 4 * s^2 * (1 - s^2)^2 * (s^4 + 6*s^2 + 1) - (s^4 - 6*s^2 + 1) * (7*s^4 - 2*s^2 - 1) =
        (1 + s^2)^3 * (4*s^4 - 3*s^2 + 1) := by grind
    have hp2 : s^2 * (s^4 - 6*s^2 + 1) * (s^4 + 2*s^2 - 7) + 4 * (1 - s^2)^2 * (s^4 + 6*s^2 + 1) =
        (1 + s^2)^3 * (s^4 - 3*s^2 + 4) := by grind
    have habs1 : ∀ (H V L0 T ss si dd di K0 : Rat), ss * si = 1 → dd * di = 1 →
        4 * ss^2 * T^2 * H - V * L0 = dd^3 * K0 →
        (-H * V * L0 * si^2 * di^6 + 4 * (T * di)^2 * (-H * di^2)^2) * (ss^2 * H) =
        (-H * di^2)^2 * (dd * K0) := by
      intro H V L0 T ss si dd di K0 hss hdd hrel
      have hL : (-H * V * L0 * si^2 * di^6 + 4 * (T * di)^2 * (-H * di^2)^2) * (ss^2 * H) =
          H^2 * di^6 * (4 * ss^2 * T^2 * H - V * L0) := by grind
      have hR : (-H * di^2)^2 * (dd * K0) = H^2 * di^6 * (dd^3 * K0) := by grind
      rw [hL, hR, hrel]
    have habs2 : ∀ (H V L0 L1 T ss si dd di K1 : Rat), ss * si = 1 → dd * di = 1 →
        ss^2 * V * L1 + 4 * T^2 * H = dd^3 * K1 →
        ((-H * di^2)^2 * (V * di^2)^2 * (L0 * di^2) * (-L1 * di^2) +
         4 * (T * di)^2 * (-H * di^2)^2 * (-H * V * L0 * si^2 * di^6)) * H =
        (-H * di^2)^2 * (-H * V * L0 * si^2 * di^6) * (dd * K1) := by
      intro H V L0 L1 T ss si dd di K1 hss hdd hrel
      have hL : ((-H * di^2)^2 * (V * di^2)^2 * (L0 * di^2) * (-L1 * di^2) +
          4 * (T * di)^2 * (-H * di^2)^2 * (-H * V * L0 * si^2 * di^6)) * H =
          -(H^3 * V * L0) * si^2 * di^12 * (ss^2 * V * L1 + 4 * T^2 * H) := by grind
      have hR : (-H * di^2)^2 * (-H * V * L0 * si^2 * di^6) * (dd * K1) =
          -(H^3 * V * L0) * si^2 * di^12 * (dd^3 * K1) := by grind
      rw [hL, hR, hrel]
    have hd_comm : s^2 + 1 = d := by grind
    have ht_div : (1 - s^2) / (1 + s^2) = (1 - s^2) * d⁻¹ := rfl
    constructor
    · rw [hxs_eq, hq_eq, hd_comm, ht_div]
      exact habs1 (s^4 + 6*s^2 + 1) (s^4 - 6*s^2 + 1) (7*s^4 - 2*s^2 - 1) (1 - s^2) s s⁻¹ d d⁻¹
        (4*s^4 - 3*s^2 + 1) hsi hdi hp1
    · rw [hxs_eq, hq_eq, h2t1, h2tm, h2tp, hd_comm, ht_div]
      exact habs2 (s^4 + 6*s^2 + 1) (s^4 - 6*s^2 + 1) (7*s^4 - 2*s^2 - 1) (s^4 + 2*s^2 - 7)
        (1 - s^2) s s⁻¹ d d⁻¹ (s^4 - 3*s^2 + 4) hsi hdi hp2
  · intro hn
    have : 12 * 12 ≤ n * n := Nat.mul_le_mul hn hn
    have : n^2 = n * n := by grind
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hu1; have := hpow4_odd u hu1; omega
    · rintro ⟨hu0, hw1⟩; have := hpow4_even u hu0; have := hpow4_odd w hw1; omega
    · intro hne
      rcases (show (u % 2 = 1 ∧ w % 2 = 0) ∨ (u % 2 = 0 ∧ w % 2 = 1) by omega) with
        ⟨hu1, hw0⟩ | ⟨hu0, hw1⟩
      · have h1 := hpow4_odd u hu1
        have h2 := hpow4_even w hw0
        have h3 := hpow2_even w hw0
        have h3' : (12 * u^2 * w^2) % 8 = 0 := by
          have hw4 : w^2 = 4 * (w^2 / 4) := by omega
          have : 12 * u^2 * w^2 = 8 * (6 * u^2 * (w^2 / 4)) := by grind
          omega
        omega
      · have h1 := hpow4_even u hu0
        have h2 := hpow4_odd w hw1
        have h3 := hpow2_even u hu0
        have h3' : (12 * u^2 * w^2) % 8 = 0 := by
          have hu4 : u^2 = 4 * (u^2 / 4) := by omega
          have : 12 * u^2 * w^2 = 8 * (6 * (u^2 / 4) * w^2) := by grind
          omega
        omega
    · rintro ⟨hu1, hw1⟩
      have h1 := hpow4_odd u hu1
      have h2 := hpow4_odd w hw1
      have hu2 := hpow2_odd u hu1
      have hw2 := hpow2_odd w hw1
      have h12 : (12 * u^2 * w^2) % 16 = 12 := by
        have hu' : u^2 = 4 * (u^2 / 4) + 1 := by omega
        have hw' : w^2 = 4 * (w^2 / 4) + 1 := by omega
        have : 12 * u^2 * w^2 = 16 * (12*(u^2/4)*(w^2/4) + 3*(u^2/4) + 3*(w^2/4)) + 12 := by
          calc 12 * u^2 * w^2 = 12 * (4*(u^2/4)+1) * (4*(w^2/4)+1) := by rw [← hu', ← hw']
          _ = 16 * (12*(u^2/4)*(w^2/4) + 3*(u^2/4) + 3*(w^2/4)) + 12 := by grind
        omega
      omega
    · intro hne
      have h16m : (16 * u^2 * w^2) % 8 = 0 := by
        have : 16 * u^2 * w^2 = 8 * (2 * u^2 * w^2) := by grind
        omega
      rcases (show (u % 2 = 1 ∧ w % 2 = 0) ∨ (u % 2 = 0 ∧ w % 2 = 1) by omega) with
        ⟨hu1, hw0⟩ | ⟨hu0, hw1⟩
      · have := hpow4_odd u hu1; have := hpow4_even w hw0; omega
      · have := hpow4_even u hu0; have := hpow4_odd w hw1; omega
    · rintro ⟨hu1, hw1⟩
      have h1 := hpow4_odd u hu1
      have h2 := hpow4_odd w hw1
      have hu2 := hpow2_odd u hu1
      have hw2 := hpow2_odd w hw1
      have h16 : (16 * u^2 * w^2) % 32 = 16 := by
        have hu' : u^2 = 2 * (u^2 / 2) + 1 := by omega
        have hw' : w^2 = 2 * (w^2 / 2) + 1 := by omega
        have : 16 * u^2 * w^2 = 32 * (2*(u^2/2)*(w^2/2) + (u^2/2) + (w^2/2)) + 16 := by
          calc 16 * u^2 * w^2 = 16 * (2*(u^2/2)+1) * (2*(w^2/2)+1) := by rw [← hu', ← hw']
          _ = 32 * (2*(u^2/2)*(w^2/2) + (u^2/2) + (w^2/2)) + 16 := by grind
        omega
      have h2u : (2 * u^4) % 32 = 2 := by
        have : u^4 = 16 * (u^4 / 16) + 1 := by omega
        omega
      have h34w : (34 * w^4) % 32 = 2 := by
        have : w^4 = 16 * (w^4 / 16) + 1 := by omega
        have : 34 * w^4 = 32 * (17 * (w^4 / 16) + 1) + 2 := by grind
        omega
      omega
    · intro hu1
      have h32m : (32 * u^2 * w^2) % 8 = 0 := by
        have : 32 * u^2 * w^2 = 8 * (4 * u^2 * w^2) := by grind
        omega
      have := hpow4_odd u hu1; omega
    · rintro ⟨hu0, hw1⟩
      have h32m : (32 * u^2 * w^2) % 16 = 0 := by
        have : 32 * u^2 * w^2 = 16 * (2 * u^2 * w^2) := by grind
        omega
      have := hpow4_even u hu0; have := hpow4_odd w hw1; omega
  · dsimp only
    let d : Rat := 1 + s^2
    have hd : d ≠ 0 := hds
    have hdi : d * d⁻¹ = 1 := by grind
    have hd3i : (d^3)⁻¹ = (d⁻¹)^3 := rat_inv_pow hd 3
    have hd' : s^2 + 1 = d := by grind
    refine ⟨?_, ?_, ?_, ⟨by grind, by grind⟩, ?_, ?_⟩
    · have h1 : 2 * ((1 - s^2) / d) * (2 * ((1 - s^2) / d) + 2 * s / d) - 1 =
          (s^2 - 2*s - 1) * (3*s^2 + 2*s - 3) * (d⁻¹)^2 := by grind
      have h2 : 2 - ((2 * ((1 - s^2) / d) + 2 * s / d) - (1 - s^2) / d)^2 =
          (s^2 + 2*s - 1)^2 * (d⁻¹)^2 := by grind
      have h3 : (2 * ((1 - s^2) / d) + 2 * s / d)^2 + ((1 - s^2) / d)^2 - 1 =
          4 * (s^2 - 1) * (s^2 - 2*s - 1) * (d⁻¹)^2 := by grind
      rw [h1, h2, h3, hd', show (2 * (s^2 - 2*s - 1) * (s^2 + 2*s - 1) / d^3) =
          2 * (s^2 - 2*s - 1) * (s^2 + 2*s - 1) * (d⁻¹)^3 by
        change 2 * (s^2 - 2*s - 1) * (s^2 + 2*s - 1) * (d^3)⁻¹ = _; rw [hd3i]]
      grind
    · have h1 : 2 * ((1 - s^2) / d) * (-(2 * ((1 - s^2) / d) + 2 * s / d)) - 1 =
          -(5*s^4 - 4*s^3 - 6*s^2 + 4*s + 5) * (d⁻¹)^2 := by grind
      have h2 : 2 - (-(2 * ((1 - s^2) / d) + 2 * s / d) - (1 - s^2) / d)^2 =
          -(7*s^2 + 2*s - 7) * (s^2 - 2*s - 1) * (d⁻¹)^2 := by grind
      have h3 : (-(2 * ((1 - s^2) / d) + 2 * s / d))^2 + ((1 - s^2) / d)^2 - 1 =
          4 * (s^2 - 1) * (s^2 - 2*s - 1) * (d⁻¹)^2 := by grind
      rw [h1, h2, h3, show (2 * (s^2 - 2*s - 1) / d^3) =
          2 * (s^2 - 2*s - 1) * (d⁻¹)^3 by
        change 2 * (s^2 - 2*s - 1) * (d^3)⁻¹ = _; rw [hd3i]]
      grind
    · intro hs1
      have hsm : s - 1 ≠ 0 := by intro he; exact hs1 (by grind)
      have hi1 : (s - 1) * (s - 1)⁻¹ = 1 := by grind
      have hi4 : ((s - 1)^4)⁻¹ = ((s - 1)⁻¹)^4 := rat_inv_pow hsm 4
      rw [show (16 * ((s^2 - 1) * (3 * s^2 + 2 * s - 3)) / (s - 1)^4) =
          16 * ((s^2 - 1) * (3 * s^2 + 2 * s - 3)) * ((s - 1)⁻¹)^4 by
        change 16 * ((s^2 - 1) * (3 * s^2 + 2 * s - 3)) * ((s - 1)^4)⁻¹ = _; rw [hi4]]
      grind
    · intro hs0
      have hi1 : s * s⁻¹ = 1 := by grind
      have hi4 : (s^4)⁻¹ = (s⁻¹)^4 := rat_inv_pow hs0 4
      rw [show ((s^2 - 1) * (7 * s^2 + 2 * s - 7) * (5 * s^4 - 4 * s^3 - 6 * s^2 + 4 * s + 5) / s^4) =
          (s^2 - 1) * (7 * s^2 + 2 * s - 7) * (5 * s^4 - 4 * s^3 - 6 * s^2 + 4 * s + 5) * (s⁻¹)^4 by
        change _ * (s^4)⁻¹ = _; rw [hi4]]
      grind
    · intro hh0
      have hi1 : h * h⁻¹ = 1 := by grind
      have hi4 : (h^4)⁻¹ = (h⁻¹)^4 := rat_inv_pow hh0 4
      rw [show (h * (7 * h + 2) * (5 * h^2 - 4 * h + 4) / h^4) =
          h * (7 * h + 2) * (5 * h^2 - 4 * h + 4) * (h⁻¹)^4 by
        change _ * (h^4)⁻¹ = _; rw [hi4]]
      grind

end FourCornerV2
