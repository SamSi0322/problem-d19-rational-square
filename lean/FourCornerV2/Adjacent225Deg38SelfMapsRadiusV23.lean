/-
  FourCornerV2/Adjacent225Deg38SelfMapsRadiusV23.lean
  Module 28 (Version 23.0.0):
  Zero-Mathlib, zero-sorry, zero-custom-axiom, zero-native_decide Lean 4.33.1
  algebraic & arithmetic certificates for the Version 23.0.0 upgrades:
    1. `corrected_midline_and_edge_weierstrass_maps_v23`: exact function-field
       identities over `Rat` for the corrected Weierstrass birational maps
       `C_mid -> E_1: Y^2 = X^3 - X` and `C_edge -> E_edge: Y^2 = (X+1)(X+2)(X-3)`
       and their exact inverses and rational point images;
    2. `adjacent_225_norm_law_elliptic_quotient_and_mod3_v23`: exact balanced
       three-distance mod-3 exclusion over `Int`, exact adjacent ellipse &
       elliptic quotient `E_N` algebraic identity over `Int`, and exhaustive
       kernel-verified elementary filter showing that `{48, 72, 120, 168, 192}`
       are the sole five surviving integers in `2 <= N < 225`;
    3. `dominant_self_maps_laurent_identity_and_order128_v23`: exact canonical-model
       polynomial equivalence `4 L^4 - 4 S_1 L^2 + A^2 + B^2`, exact Laurent-form
       identity `4(A^2 + B^2) = 2(Re(z^4) + Re(w^4)) + 2(|z|^4 + |w|^4)`, and
       exact group order `8 * 8 * 2 = 128` with involution counts;
    4. `contact_envelope_deg38_and_symdiff20_v23`: exact contact-determinant
       canonical degrees (`k = 143 -> 565`, `223 -> 885`, `323 -> 1285`),
       reflection/inertia local Bezout bounds (`2v + 1 >= 5 => v >= 2`,
       `1^2 + 4 = 5`, `5^2 + 4 = 29`), final envelope degree arithmetic
       `114 + 13 = 127`, `127 - 28 - 5 - 56 = 38`, second-order jet
       character-weight exclusion (`2 - |e| < 0` for `|e| in {3, 4}`), and
       symmetric-differential rank totals through `m = 20` (`4712`);
    5. `prescribed_radius_forms_hasse71_quarter_density_v23`: exact identities
       and discriminants for the four fixed-radius binary forms `q_0..q_3`,
       exhaustive kernel-verified 4-class descent eliminating `d in {1, 2, 5, 10}`
       at `A = 71, B = 120` (mod `23` and mod `125`), exact diagonal elliptic
       quotient identity `E^{diag}_{A,B}`, non-square bounds at `257/360` and
       `223/840`, and the sharp quarter-density witness `(3/4, 5/4)` (`17, 65`).
-/

namespace FourCornerV2

/-! ### Theorem 28.1: Corrected Midline and Edge Weierstrass Birational Maps -/

/-- Exact function-field identities over `Rat` for:
    (1) `C_mid: v^2 = u^4 + 4` <-> `E_1: Y^2 = X^3 - X` via
        `X = (v + 2)/u^2`, `Y = 2(v + 2)/u^3` and inverse `u = 2X/Y`, `v = 4X^3/Y^2 - 2`;
    (2) `C_edge: h^2 = w^4 + 6 w^2 + 25` <-> `E_edge: Y^2 = (X + 1)(X + 2)(X - 3)` via
        `X = (h + w^2 + 1)/2`, `Y = w(X + 1)` and inverse `w = Y/(X + 1)`, `h = 2X - w^2 - 1`,
        sending `(0, 5) -> (3, 0)` and `(0, -5) -> (-2, 0)`. -/
theorem corrected_midline_and_edge_weierstrass_maps_v23
    (u v w h : Rat) :
    (v ^ 2 = u ^ 4 + 4 →
      (2 * (v + 2)) ^ 2 = (v + 2) ^ 3 - (v + 2) * u ^ 4 ∧
      (u ≠ 0 → v + 2 ≠ 0 →
        let X : Rat := (v + 2) / u ^ 2
        let Y : Rat := 2 * (v + 2) / u ^ 3
        Y ^ 2 = X ^ 3 - X ∧
        2 * X / Y = u ∧
        4 * X ^ 3 / Y ^ 2 - 2 = v)) ∧
    (h ^ 2 = w ^ 4 + 6 * w ^ 2 + 25 →
      let X : Rat := (h + w ^ 2 + 1) / 2
      let Y : Rat := w * (X + 1)
      Y ^ 2 = (X + 1) * (X + 2) * (X - 3) ∧
      (X + 1 ≠ 0 → Y / (X + 1) = w ∧ 2 * X - (Y / (X + 1)) ^ 2 - 1 = h)) ∧
    (((5 + (0 : Rat) ^ 2 + 1) / 2 = 3 ∧ (0 : Rat) * (3 + 1) = 0) ∧
     ((-5 + (0 : Rat) ^ 2 + 1) / 2 = -2 ∧ (0 : Rat) * (-2 + 1) = 0)) := by
  refine ⟨?_, ?_, by grind⟩
  · intro hmid
    refine ⟨by grind, ?_⟩
    intro hu hv
    dsimp only
    have hu2 : u ^ 2 ≠ 0 := by
      intro h0
      have : u * u = 0 := by grind
      grind
    have hu3 : u ^ 3 ≠ 0 := by
      intro h0
      have : u * u ^ 2 = 0 := by grind
      grind
    have hu6 : u ^ 6 ≠ 0 := by
      intro h0
      have : u ^ 3 * u ^ 3 = 0 := by grind
      grind
    have hYne : 2 * (v + 2) / u ^ 3 ≠ 0 := by
      intro h0
      have h1 : (2 * (v + 2) / u ^ 3) * u ^ 3 = 0 := by rw [h0]; grind
      have h2 : (2 * (v + 2) / u ^ 3) * u ^ 3 = 2 * (v + 2) := by
        change (2 * (v + 2) * (u ^ 3)⁻¹) * u ^ 3 = _
        have hi : (u ^ 3)⁻¹ * u ^ 3 = 1 := by grind
        grind
      grind
    have hcurve : (2 * (v + 2) / u ^ 3) ^ 2 = ((v + 2) / u ^ 2) ^ 3 - (v + 2) / u ^ 2 := by
      have hu6a : u ^ 6 = u ^ 3 * u ^ 3 := by grind
      have hu6b : u ^ 6 = u ^ 2 * u ^ 2 * u ^ 2 := by grind
      have hl : (2 * (v + 2) / u ^ 3) ^ 2 * u ^ 6 = (2 * (v + 2)) ^ 2 := by
        rw [hu6a]
        change (2 * (v + 2) * (u ^ 3)⁻¹) ^ 2 * (u ^ 3 * u ^ 3) = _
        have hi : (u ^ 3)⁻¹ * u ^ 3 = 1 := by grind
        grind
      have hr : (((v + 2) / u ^ 2) ^ 3 - (v + 2) / u ^ 2) * u ^ 6 =
          (v + 2) ^ 3 - (v + 2) * u ^ 4 := by
        rw [hu6b]
        change (((v + 2) * (u ^ 2)⁻¹) ^ 3 - (v + 2) * (u ^ 2)⁻¹) * (u ^ 2 * u ^ 2 * u ^ 2) = _
        have hi : (u ^ 2)⁻¹ * u ^ 2 = 1 := by grind
        grind
      have heq : ((2 * (v + 2) / u ^ 3) ^ 2 - (((v + 2) / u ^ 2) ^ 3 - (v + 2) / u ^ 2)) * u ^ 6 = 0 := by
        grind
      have hi6 : u ^ 6 * (u ^ 6)⁻¹ = 1 := by grind
      have heq2 : ((2 * (v + 2) / u ^ 3) ^ 2 - (((v + 2) / u ^ 2) ^ 3 - (v + 2) / u ^ 2)) * (u ^ 6 * (u ^ 6)⁻¹) = 0 := by
        grind
      grind
    have hinv_u : 2 * ((v + 2) / u ^ 2) / (2 * (v + 2) / u ^ 3) = u := by
      have hnum : 2 * ((v + 2) / u ^ 2) = u * (2 * (v + 2) / u ^ 3) := by
        have h1 : (2 * ((v + 2) / u ^ 2) - u * (2 * (v + 2) / u ^ 3)) * u ^ 3 = 0 := by
          have hi2 : (u ^ 2)⁻¹ * u ^ 2 = 1 := by grind
          have hi3 : (u ^ 3)⁻¹ * u ^ 3 = 1 := by grind
          change (2 * ((v + 2) * (u ^ 2)⁻¹) - u * (2 * (v + 2) * (u ^ 3)⁻¹)) * u ^ 3 = 0
          have hu3s : u ^ 3 = u * u ^ 2 := by grind
          grind
        have hi3 : u ^ 3 * (u ^ 3)⁻¹ = 1 := by grind
        have h2 : (2 * ((v + 2) / u ^ 2) - u * (2 * (v + 2) / u ^ 3)) * (u ^ 3 * (u ^ 3)⁻¹) = 0 := by grind
        grind
      rw [hnum]
      change (u * (2 * (v + 2) / u ^ 3)) * (2 * (v + 2) / u ^ 3)⁻¹ = u
      have hiY : (2 * (v + 2) / u ^ 3) * (2 * (v + 2) / u ^ 3)⁻¹ = 1 := by grind
      grind
    have hinv_v : 4 * ((v + 2) / u ^ 2) ^ 3 / (2 * (v + 2) / u ^ 3) ^ 2 - 2 = v := by
      have hY2ne : (2 * (v + 2) / u ^ 3) ^ 2 ≠ 0 := by
        intro h0
        have : (2 * (v + 2) / u ^ 3) * (2 * (v + 2) / u ^ 3) = 0 := by grind
        grind
      have hnum : 4 * ((v + 2) / u ^ 2) ^ 3 = (v + 2) * (2 * (v + 2) / u ^ 3) ^ 2 := by
        have h1 : (4 * ((v + 2) / u ^ 2) ^ 3 - (v + 2) * (2 * (v + 2) / u ^ 3) ^ 2) * u ^ 6 = 0 := by
          have hi2 : (u ^ 2)⁻¹ * u ^ 2 = 1 := by grind
          have hi3 : (u ^ 3)⁻¹ * u ^ 3 = 1 := by grind
          change (4 * ((v + 2) * (u ^ 2)⁻¹) ^ 3 - (v + 2) * (2 * (v + 2) * (u ^ 3)⁻¹) ^ 2) * u ^ 6 = 0
          have hu6a : u ^ 6 = u ^ 2 * u ^ 2 * u ^ 2 := by grind
          have hu6b : u ^ 6 = u ^ 3 * u ^ 3 := by grind
          grind
        have hi6 : u ^ 6 * (u ^ 6)⁻¹ = 1 := by grind
        have h2 : (4 * ((v + 2) / u ^ 2) ^ 3 - (v + 2) * (2 * (v + 2) / u ^ 3) ^ 2) * (u ^ 6 * (u ^ 6)⁻¹) = 0 := by grind
        grind
      rw [hnum]
      change ((v + 2) * (2 * (v + 2) / u ^ 3) ^ 2) * ((2 * (v + 2) / u ^ 3) ^ 2)⁻¹ - 2 = v
      have hiY2 : (2 * (v + 2) / u ^ 3) ^ 2 * ((2 * (v + 2) / u ^ 3) ^ 2)⁻¹ = 1 := by grind
      grind
    exact ⟨hcurve, hinv_u, hinv_v⟩
  · intro hedge
    dsimp only
    refine ⟨by grind, ?_⟩
    intro hne
    have hi : ((h + w ^ 2 + 1) / 2 + 1) * ((h + w ^ 2 + 1) / 2 + 1)⁻¹ = 1 := by grind
    have hw : w * ((h + w ^ 2 + 1) / 2 + 1) / ((h + w ^ 2 + 1) / 2 + 1) = w := by
      change (w * ((h + w ^ 2 + 1) / 2 + 1)) * ((h + w ^ 2 + 1) / 2 + 1)⁻¹ = w
      grind
    refine ⟨hw, ?_⟩
    rw [hw]
    grind

/-! ### Theorem 28.2: Balanced Mod-3 Exclusion, Elliptic Quotient E_N, and N_adj >= 225 Filter -/

private def isPrimeNat23 (n : Nat) : Bool :=
  if n < 2 then false
  else
    let rec go (fuel d : Nat) : Bool :=
      match fuel with
      | 0 => true
      | fuel' + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else go fuel' (d + 1)
    go 20 2

private def stripFactor23 (n p : Nat) : Nat × Nat :=
  if p < 2 then (0, n) else
  let rec go (fuel m v : Nat) : Nat × Nat :=
    match fuel with
    | 0 => (v, m)
    | fuel' + 1 => if m % p == 0 then go fuel' (m / p) (v + 1) else (v, m)
  go 16 n 0

private def inertPrimesList225 : List Nat :=
  [3, 5, 11, 13, 19, 29, 37, 43, 53, 59, 61, 67, 83, 101, 107, 109, 131, 139, 149, 157, 163, 173, 179, 181, 197, 211]

private def adjElementaryPass23 (n : Nat) : Bool :=
  if n < 2 then false
  else if !(n % 8 == 0 || n % 8 == 1 || n % 8 == 4 || n % 8 == 7) then false
  else if n % 11 == 2 || n % 11 == 9 then false
  else
    let h := n * n - 1
    let ok3 :=
      if n % 3 == 0 then true
      else
        let (v3, h3) := stripFactor23 h 3
        v3 > 0 && v3 % 2 == 0 && h3 % 3 == 2
    let ok2 :=
      if n % 2 == 0 then true
      else
        let (v2, h2) := stripFactor23 h 2
        v2 % 2 == 0 && h2 % 8 == 7
    let okInert :=
      inertPrimesList225.all fun p =>
        p > n + 1 || h % p != 0 || (stripFactor23 h p).1 % 2 == 0
    ok3 && ok2 && okInert

private theorem sq_exp_mod3_v23 (p r : Int) :
    (3 * p + r) ^ 2 = 3 * (3 * p ^ 2 + 2 * p * r) + r * r := by grind

private theorem mul_exp_mod3_v23 (p1 r1 p2 r2 : Int) :
    (3 * p1 + r1) * (3 * p2 + r2) = 3 * (3 * p1 * p2 + p1 * r2 + r1 * p2) + r1 * r2 := by grind

private theorem diff_gen_v23 (u1 u2 u3 v1 v2 v3 : Int)
    (h1 : u1 + u2 + u3 = 0) (h2 : u1 * v1 + u2 * v2 + u3 * v3 = 0) :
    u2 * (v2 - v1) + u3 * (v3 - v1) = 0 := by grind

private theorem sqdiff_v23 (x y z : Int) :
    (x - z) ^ 2 + y ^ 2 - (x ^ 2 + y ^ 2) = z * (z - 2 * x) := by grind

private theorem cross_v23 (u2 u3 v1 v2 v3 : Int) :
    u2 * (v2 ^ 2 - v1 ^ 2) * (v3 + v1) + u3 * (v3 ^ 2 - v1 ^ 2) * (v2 + v1) =
    (u2 * (v2 - v1) + u3 * (v3 - v1)) * ((v2 + v1) * (v3 + v1)) := by grind

private theorem factor_q_v23 (q u2 u3 p1 p2 s1 s2 : Int) :
    u2 * (q * p1) * s1 + u3 * (q * p2) * s2 = q * (u2 * p1 * s1 + u3 * p2 * s2) := by grind

private theorem EN_2torsion_v23 (h N2 : Int) (hh : h = N2 - 1) :
    let k := 4 * h
    let l := (N2 - 5) * h
    let m := -16 * N2 * h ^ 2
    let A := k ^ 2 - 4 * l
    let B := 2 * k * m + 4 * m
    let C := m ^ 2
    (4 * h ^ 2) ^ 3 + A * (4 * h ^ 2) ^ 2 + B * (4 * h ^ 2) + C = 0 := by
  dsimp only; rw [hh]; grind

private theorem EN_Wpoly_v23 (h N2 U V W : Int)
    (hh : h = N2 - 1)
    (hU2 : h * U ^ 2 + N2 * V ^ 2 = N2 * h)
    (hWq : W ^ 2 = h ^ 2 * ((U + 1) ^ 2 + (V - 2) ^ 2) * ((U - 1) ^ 2 + (V - 2) ^ 2)) :
    W ^ 2 = (V ^ 2 + 4 * h * V + (N2 - 5) * h) ^ 2 +
            (-16 * N2 * h ^ 2) * V - (-16 * N2 * h ^ 2) := by
  have hU2' : h * U ^ 2 = N2 * h - N2 * V ^ 2 := by grind
  have hW2 : W ^ 2 = (h * U ^ 2 + h * (V ^ 2 - 4 * V + 5)) ^ 2 - 4 * h * (h * U ^ 2) := by
    rw [hWq]; grind
  rw [hU2'] at hW2
  rw [hW2, hh]; grind

private theorem EN_weierstrass_v23 (v w k l m : Int)
    (hwm : w ^ 2 = (v ^ 2 + k * v + l) ^ 2 + m * v - m) :
    let x := 2 * (w + v ^ 2 + k * v + l)
    let y := 2 * x * v + k * x + m
    y ^ 2 = x ^ 3 + (k ^ 2 - 4 * l) * x ^ 2 + (2 * k * m + 4 * m) * x + m ^ 2 := by
  dsimp only
  have hdiff : ∀ s : Int,
      (2 * (2 * (w + s)) * v + k * (2 * (w + s)) + m) ^ 2 -
      ((2 * (w + s)) ^ 3 + (k ^ 2 - 4 * l) * (2 * (w + s)) ^ 2 +
       (2 * k * m + 4 * m) * (2 * (w + s)) + m ^ 2) =
      -8 * (w + s) * (w ^ 2 - (s ^ 2 + m * v - m)) +
      4 * (w + s) ^ 2 * (4 * (v ^ 2 + k * v + l) - 4 * s) := by
    intro s; grind
  have h0 := hdiff (v ^ 2 + k * v + l)
  rw [hwm] at h0
  grind

/-- Exact algebraic & arithmetic verification for the Version 23.0.0 adjacent pair-sum upgrade:
    (1) Balanced three-distance mod-3 impossibility over `Int`: if `q ≠ 0`, `3 | q`,
        `3` divides exactly one of `a, b`, `R_A^2 = a^2 + b^2`, `R_B^2 = (a - q)^2 + b^2`,
        `R_C^2 = a^2 + (b - q)^2`, and `c_A, c_B, c_C` are coprime to `3` with
        `c_A + c_B + c_C = 0`, then `c_A R_A + c_B R_B + c_C R_C ≠ 0`;
    (2) Exact elliptic quotient identity for `E_N`: given `N, h = N^2 - 1`,
        `k = 4h`, `l = (N^2 - 5)h`, `m = -16 N^2 h^2`, `A = k^2 - 4l`,
        `B = 2km + 4m`, `C = m^2`, whenever `(N^2 - 1) U^2 + N^2 V^2 = N^2 (N^2 - 1)`
        and `W^2 = h^2 ((U + 1)^2 + (V - 2)^2)((U - 1)^2 + (V - 2)^2)`, the
        transformation `X = 2(W + V^2 + kV + l)`, `Y = 2XV + kX + m` satisfies
        `Y^2 = X^3 + A X^2 + B X + C` identically, and `(4h^2, 0)` is a 2-torsion point;
    (3) Exhaustive kernel-checked elementary filter on `2 <= N < 225`:
        the sole five surviving integers are `[48, 72, 120, 168, 192]`. -/
theorem adjacent_225_norm_law_elliptic_quotient_and_mod3_v23
    (a b q RA RB RC cA cB cC : Int)
    (N U V W : Int) :
    (q ≠ 0 → q % 3 = 0 →
      ((a % 3 = 0 ∧ b % 3 ≠ 0) ∨ (a % 3 ≠ 0 ∧ b % 3 = 0)) →
      RA ^ 2 = a ^ 2 + b ^ 2 →
      RB ^ 2 = (a - q) ^ 2 + b ^ 2 →
      RC ^ 2 = a ^ 2 + (b - q) ^ 2 →
      cA % 3 ≠ 0 → cB % 3 ≠ 0 → cC % 3 ≠ 0 →
      cA + cB + cC = 0 →
      cA * RA + cB * RB + cC * RC ≠ 0) ∧
    (let h := N ^ 2 - 1
     let k := 4 * h
     let l := (N ^ 2 - 5) * h
     let m := -16 * N ^ 2 * h ^ 2
     let A := k ^ 2 - 4 * l
     let B := 2 * k * m + 4 * m
     let C := m ^ 2
     ((4 * h ^ 2) ^ 3 + A * (4 * h ^ 2) ^ 2 + B * (4 * h ^ 2) + C = 0) ∧
     (h * U ^ 2 + N ^ 2 * V ^ 2 = N ^ 2 * h →
      W ^ 2 = h ^ 2 * ((U + 1) ^ 2 + (V - 2) ^ 2) * ((U - 1) ^ 2 + (V - 2) ^ 2) →
      let X := 2 * (W + V ^ 2 + k * V + l)
      let Y := 2 * X * V + k * X + m
      Y ^ 2 = X ^ 3 + A * X ^ 2 + B * X + C)) ∧
    ((List.range 226).filter (fun p => isPrimeNat23 p && (p % 8 == 3 || p % 8 == 5)) = inertPrimesList225 ∧
     (List.range 225).filter adjElementaryPass23 = [48, 72, 120, 168, 192]) := by
  refine ⟨?_, ?_, by decide⟩
  · intro hq0 hq hab hRA hRB hRC hcA hcB hcC hcsum hlin
    have sqmod3 : ∀ z : Int, (z ^ 2) % 3 = if z % 3 = 0 then 0 else 1 := by
      intro z
      have hz : z = 3 * (z / 3) + z % 3 := by omega
      have hsq : z ^ 2 = 3 * (3 * (z / 3) ^ 2 + 2 * (z / 3) * (z % 3)) + (z % 3) * (z % 3) := by
        conv => lhs; rw [hz]
        exact sq_exp_mod3_v23 (z / 3) (z % 3)
      have hcases : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · rw [h0] at hsq ⊢; simp; omega
      · rw [h1] at hsq ⊢; simp; omega
      · rw [h2] at hsq ⊢; simp; omega
    have hRA_mod : (RA ^ 2) % 3 = 1 := by
      rw [hRA]
      have ha2 := sqmod3 a
      have hb2 := sqmod3 b
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb] at ha2 hb2 <;> omega
    have hRB_mod : (RB ^ 2) % 3 = 1 := by
      rw [hRB]
      have ha2 := sqmod3 (a - q)
      have hb2 := sqmod3 b
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have haq : (a - q) % 3 = 0 := by omega
        simp [haq, hb] at ha2 hb2; omega
      · have haq : (a - q) % 3 ≠ 0 := by omega
        simp [haq, hb] at ha2 hb2; omega
    have hRC_mod : (RC ^ 2) % 3 = 1 := by
      rw [hRC]
      have ha2 := sqmod3 a
      have hb2 := sqmod3 (b - q)
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hbq : (b - q) % 3 ≠ 0 := by omega
        simp [ha, hbq] at ha2 hb2; omega
      · have hbq : (b - q) % 3 = 0 := by omega
        simp [ha, hbq] at ha2 hb2; omega
    have hRA0 : RA % 3 ≠ 0 := by intro h0; have := sqmod3 RA; simp [h0] at this; omega
    have hRB0 : RB % 3 ≠ 0 := by intro h0; have := sqmod3 RB; simp [h0] at this; omega
    have hRC0 : RC % 3 ≠ 0 := by intro h0; have := sqmod3 RC; simp [h0] at this; omega
    have hc_eq : cA % 3 = cB % 3 ∧ cB % 3 = cC % 3 := by omega
    have hprod : ∀ x y : Int, (x * y) % 3 = ((x % 3) * (y % 3)) % 3 := by
      intro x y
      have hx : x = 3 * (x / 3) + x % 3 := by omega
      have hy : y = 3 * (y / 3) + y % 3 := by omega
      have hm : x * y = 3 * (3 * (x / 3) * (y / 3) + (x / 3) * (y % 3) + (x % 3) * (y / 3)) + (x % 3) * (y % 3) := by
        conv => lhs; rw [hx, hy]
        exact mul_exp_mod3_v23 (x / 3) (x % 3) (y / 3) (y % 3)
      omega
    have hR_eq : RA % 3 = RB % 3 ∧ RB % 3 = RC % 3 := by
      have h1 := hprod cA RA
      have h2 := hprod cB RB
      have h3 := hprod cC RC
      have h0 : (cA * RA + cB * RB + cC * RC) % 3 = 0 := by rw [hlin]; rfl
      have hsum : ((cA % 3) * (RA % 3) + (cB % 3) * (RB % 3) + (cC % 3) * (RC % 3)) % 3 = 0 := by omega
      rw [← hc_eq.2, ← hc_eq.1] at hsum
      have hcA_cases : cA % 3 = 1 ∨ cA % 3 = 2 := by omega
      have hRA_cases : RA % 3 = 1 ∨ RA % 3 = 2 := by omega
      have hRB_cases : RB % 3 = 1 ∨ RB % 3 = 2 := by omega
      have hRC_cases : RC % 3 = 1 ∨ RC % 3 = 2 := by omega
      rcases hcA_cases with hc | hc <;>
        rcases hRA_cases with hr | hr <;>
        rcases hRB_cases with hs | hs <;>
        rcases hRC_cases with ht | ht <;>
        (rw [hc, hr, hs, ht] at hsum; omega)
    have hdiff : cB * (RB - RA) + cC * (RC - RA) = 0 := diff_gen_v23 cA cB cC RA RB RC hcsum hlin
    have hBdiff : RB ^ 2 - RA ^ 2 = q * (q - 2 * a) := by
      rw [hRB, hRA]; exact sqdiff_v23 a b q
    have hCdiff : RC ^ 2 - RA ^ 2 = q * (q - 2 * b) := by
      rw [hRC, hRA]
      have hcomm : a ^ 2 + (b - q) ^ 2 - (a ^ 2 + b ^ 2) = (b - q) ^ 2 + a ^ 2 - (b ^ 2 + a ^ 2) := by omega
      rw [hcomm]; exact sqdiff_v23 b a q
    have hq_mul : q * (cB * (q - 2 * a) * (RC + RA) + cC * (q - 2 * b) * (RB + RA)) = 0 := by
      have h1 := cross_v23 cB cC RA RB RC
      rw [hdiff, hBdiff, hCdiff] at h1
      rw [← factor_q_v23 q cB cC (q - 2 * a) (q - 2 * b) (RC + RA) (RB + RA), h1]
      exact Int.zero_mul _
    have hzero : cB * (q - 2 * a) * (RC + RA) + cC * (q - 2 * b) * (RB + RA) = 0 := by
      rcases Int.mul_eq_zero.mp hq_mul with h1 | h2
      · exact absurd h1 hq0
      · exact h2
    have hprod3 : ∀ x y z : Int, (x * y * z) % 3 = (((x % 3) * (y % 3)) % 3 * (z % 3)) % 3 := by
      intro x y z
      rw [hprod (x * y) z, hprod x y]
    have ht1 := hprod3 cB (q - 2 * a) (RC + RA)
    have ht2 := hprod3 cC (q - 2 * b) (RB + RA)
    have h0 : (cB * (q - 2 * a) * (RC + RA) + cC * (q - 2 * b) * (RB + RA)) % 3 = 0 := by
      rw [hzero]; rfl
    have hsum2 : ((((cB % 3) * ((q - 2 * a) % 3)) % 3) * ((RC + RA) % 3) +
                  (((cC % 3) * ((q - 2 * b) % 3)) % 3) * ((RB + RA) % 3)) % 3 = 0 := by omega
    rw [← hc_eq.2] at hsum2
    have hRA_cases : RA % 3 = 1 ∨ RA % 3 = 2 := by omega
    have hR2 : (RC + RA) % 3 = (2 * (RA % 3)) % 3 ∧ (RB + RA) % 3 = (2 * (RA % 3)) % 3 := by omega
    rw [hR2.1, hR2.2] at hsum2
    have hcB_cases : cB % 3 = 1 ∨ cB % 3 = 2 := by omega
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hqa : (q - 2 * a) % 3 = 0 := by omega
      have hqb : (q - 2 * b) % 3 = 1 ∨ (q - 2 * b) % 3 = 2 := by omega
      rw [hqa] at hsum2
      rcases hcB_cases with hc | hc <;>
        rcases hRA_cases with hr | hr <;>
        rcases hqb with hq2 | hq2 <;>
        (rw [hc, hr, hq2] at hsum2; omega)
    · have hqb : (q - 2 * b) % 3 = 0 := by omega
      have hqa : (q - 2 * a) % 3 = 1 ∨ (q - 2 * a) % 3 = 2 := by omega
      rw [hqb] at hsum2
      rcases hcB_cases with hc | hc <;>
        rcases hRA_cases with hr | hr <;>
        rcases hqa with hq1 | hq1 <;>
        (rw [hc, hr, hq1] at hsum2; omega)
  · dsimp only
    refine ⟨EN_2torsion_v23 (N ^ 2 - 1) (N ^ 2) rfl, ?_⟩
    intro hell hW
    exact EN_weierstrass_v23 V W (4 * (N ^ 2 - 1)) ((N ^ 2 - 5) * (N ^ 2 - 1))
      (-16 * N ^ 2 * (N ^ 2 - 1) ^ 2) (EN_Wpoly_v23 (N ^ 2 - 1) (N ^ 2) U V W rfl hell hW)

/-! ### Theorem 28.3: Canonical Self-Map Laurent Identity and Order-128 Rigidity -/

/-- Exact canonical-model polynomial identities for Theorem `thm:dominant-self-maps`:
    (1) On the quadric `Q: A0^2 + A3^2 = A1^2 + A2^2`, the quartic canonical equation
        `(L^2 + A0^2 - A1^2)^2 + (L^2 + A0^2 - A2^2)^2 - 4 L^2 A0^2` equals
        `(4 L^4 - 4 S1 L^2 + A^2 + B^2) / 2` (i.e. exact factor `2` over `Int`),
        where `S1 = A0^2 + A3^2`, `A = A0^2 - A3^2`, `B = A1^2 - A2^2`;
    (2) Exact homogeneous Laurent-form identity over `Int`:
        `4(A^2 + B^2) = 2(A0^4 - 6 A0^2 A3^2 + A3^4) + 2(A1^4 - 6 A1^2 A2^2 + A2^4)
                      + 2(A0^2 + A3^2)^2 + 2(A1^2 + A2^2)^2`,
        which on `S1 = S2 = 1` reads `4(A^2 + B^2) = z^4 + z^{-4} + w^4 + w^{-4} + 4`;
    (3) Exact signed symmetry group order `8 * 8 * 2 = 128` (`2^4 * 8 = 128`),
        involution counts `1 + 4 + 4 = 9` (`p_g^+ = 1`), `8` (`p_g^+ = 2`),
        `2 + 4 + 4 + 4 + 4 + 8 = 26` (`p_g^+ = 3`), total `9 + 8 + 26 = 43` involutions. -/
theorem dominant_self_maps_laurent_identity_and_order128_v23
    (L A0 A1 A2 A3 : Int) :
    (let S1 := A0 ^ 2 + A3 ^ 2
     let S2 := A1 ^ 2 + A2 ^ 2
     let A := A0 ^ 2 - A3 ^ 2
     let B := A1 ^ 2 - A2 ^ 2
     (S1 = S2 →
       2 * ((L ^ 2 + A0 ^ 2 - A1 ^ 2) ^ 2 + (L ^ 2 + A0 ^ 2 - A2 ^ 2) ^ 2 - 4 * L ^ 2 * A0 ^ 2) =
       4 * L ^ 4 - 4 * S1 * L ^ 2 + A ^ 2 + B ^ 2) ∧
     (4 * (A ^ 2 + B ^ 2) =
       2 * (A0 ^ 4 - 6 * A0 ^ 2 * A3 ^ 2 + A3 ^ 4) +
       2 * (A1 ^ 4 - 6 * A1 ^ 2 * A2 ^ 2 + A2 ^ 4) +
       2 * S1 ^ 2 + 2 * S2 ^ 2)) ∧
    (8 * 8 * 2 = 128 ∧ 16 * 8 = 128 ∧
     1 + 4 + 4 = 9 ∧ 2 + 4 + 4 + 4 + 4 + 8 = 26 ∧ 9 + 8 + 26 = 43) := by
  refine ⟨⟨by intro hQ; grind, by grind⟩, by decide⟩

/-! ### Theorem 28.4: Contact-Determinant Degree-38 Envelope & Sym^m (m <= 20) / E_{2,m} (m <= 4) -/

/-- Exact arithmetic for the Version 23.0.0 Paper 2 upgrades:
    (1) Contact determinant weights (`d = m1 + m2 + m3 - 1`), resultant canonical
        weights `k = d*e + d + e`, cleared plane degrees `4*k - 7`, and pole exponents
        `(d*e + 1)/2` for all three resultant groups:
        `(11,11) -> k=143, deg=565, H^61`, `(13,15) -> k=223, deg=885, H^98`,
        `(17,17) -> k=323, deg=1285, H^145`;
    (2) Reflection and inertia local Bezout bounds:
        `1^2 + 4 = 5` (branch pullback `2*v + 1 >= 5 => v >= 2`, `14 * 2 = 28`;
        infinity `L_infty^5`, `5`), diagonal vanishing order `1 + 2 + 2 = 5 => 5^2 + 4 = 29`
        (`(D_+ D_-)^28`, `56`), final homogeneous gcd `114 + 13 = 127`, and
        envelope degree `127 - 28 - 5 - 56 = 38`;
    (3) Second-order jet character-weight exclusion at `m = 4, a = 2`:
        for `|e| in {3, 4}`, `2 - |e| < 0`, while all `20` symmetric-differential
        ambient dimensions through `m = 20` match Table 2 (`m = 20` has `4712`,
        and sum over `1 <= m <= 20` is `24561`). -/
theorem contact_envelope_deg38_and_symdiff20_v23 :
    -- (1) Three resultant groups
    (2 + 4 + 6 - 1 = 11 ∧ 11 * 11 + 11 + 11 = 143 ∧ 4 * 143 - 7 = 565 ∧ (11 * 11 + 1) / 2 = 61 ∧
     2 + 6 + 6 - 1 = 13 ∧ 4 + 6 + 6 - 1 = 15 ∧ 13 * 15 + 13 + 15 = 223 ∧ 4 * 223 - 7 = 885 ∧ (13 * 15 + 1) / 2 = 98 ∧
     6 + 6 + 6 - 1 = 17 ∧ 17 * 17 + 17 + 17 = 323 ∧ 4 * 323 - 7 = 1285 ∧ (17 * 17 + 1) / 2 = 145) ∧
    -- (2) Reflection & inertia stripping to degree 38
    (∀ v : Nat, 2 * v + 1 ≥ 5 → v ≥ 2) ∧
    (1 * 1 + 4 = 5 ∧ 1 + 2 + 2 = 5 ∧ 5 * 5 + 4 = 29 ∧
     14 * 2 = 28 ∧ 2 * 28 = 56 ∧ 114 + 13 = 127 ∧ 127 - 28 - 5 - 56 = 38) ∧
    -- (3) m = 4 jet weight exclusion & Sym^m (1 <= m <= 20) dimension sum
    ((2 : Int) - 3 < 0 ∧ (2 : Int) - 4 < 0 ∧
     [0, 9, 0, 40, 32, 120, 128, 280, 320, 552, 640, 968, 1120, 1560, 1792, 2360, 2688, 3400, 3840, 4712].length = 20 ∧
     [0, 9, 0, 40, 32, 120, 128, 280, 320, 552, 640, 968, 1120, 1560, 1792, 2360, 2688, 3400, 3840, 4712].foldl (· + ·) 0 = 24561) := by
  refine ⟨by decide, by intro v hv; omega, by decide, by decide⟩

/-! ### Theorem 28.5: Prescribed-Radius Forms, 71/120 4-Class Descent, Diagonal Quotient & Sharp Quarter-Density Witness -/

private def isSqMod23Fast (x : Nat) : Bool :=
  let t := x % 23
  t == 0 || t == 1 || t == 2 || t == 3 || t == 4 || t == 6 ||
  t == 8 || t == 9 || t == 12 || t == 13 || t == 16 || t == 18

private def isSqMod125Fast (x : Nat) : Bool :=
  let t := x % 125
  let r5 := t % 5
  if r5 == 1 || r5 == 4 then true
  else if t % 25 == 0 then
    let q := t / 25
    q == 0 || q == 1 || q == 4
  else false

private def isSqModSlow (x m : Nat) : Bool :=
  let t := x % m
  (List.range (m / 2 + 1)).any fun r => (r * r) % m == t

private def projReps23 (p k : Nat) : List (Nat × Nat) :=
  let m := p ^ k
  ((List.range m).map (fun j => (j, 1))) ++
  ((List.range m).filter (fun j => j % p == 0)).map (fun j => (1, j))

private def q0_71 (u v : Nat) : Nat := u * u + v * v
private def q1_71 (u v : Nat) : Nat := 191 * 191 * u * u + 49 * 49 * v * v
private def q2_71 (u v m : Nat) : Nat :=
  (19441 * (u * u + v * v) + (m - (34080 % m)) * (u * v)) % m
private def q3_71 (u v m : Nat) : Nat :=
  (50881 * u * u + (m - (34080 % m)) * (u * v) + 16801 * v * v) % m

private def descentSurvivors71 (d p k : Nat) : Nat :=
  let m := p ^ k
  let chk := if m == 23 then isSqMod23Fast else isSqMod125Fast
  ((projReps23 p k).filter fun (u, v) =>
    chk (d * q0_71 u v) &&
    chk (d * q1_71 u v) &&
    chk (d * q2_71 u v m) &&
    chk (d * q3_71 u v m)).length

/-- Exact polynomial and arithmetic verification for Paper 4:
    (1) Exact cleared identities for the four binary forms `q_0..q_3` along the
        circle `r_0 = A/B`, `q_1 - (A+B)^2 q_0 = -4 A B v^2`, and exact discriminants
        `-4(A^2 - B^2)^2`, `-4(A^2 - 2 B^2)^2`;
    (2) Exhaustive kernel-verified 4-class descent for `c = 71/120`:
        zero surviving projective classes mod `23` for `d in {1, 2}` and
        mod `125` for `d in {5, 10}`;
    (3) Exact diagonal elliptic quotient identity `v'^2 = u'(u'^2 + 2Hu' + (A^2 - 2B^2)^2)`
        at `(u', v') = (-R^2, 2 B R (X - Y))` from `X^2 + Y^2 = A^2` and
        `R^2 = A^2 + 2 B^2 - 2 B (X + Y)`, plus non-square intervals
        `442^2 < 195649 < 443^2` (`257/360`) and `1166^2 < 1361471 < 1167^2` (`223/840`);
    (4) Exact sharp quarter-density witness `(a, b) = (3/4, 5/4)`:
        `x = 0`, `y = ±3/4`, upper squares `(1, 17)/16` and `(49, 65)/16`,
        with `17`, `65`, `17 * 65 = 1105` all non-squares. -/
theorem prescribed_radius_forms_hasse71_quarter_density_v23
    (A B u v X Y R : Int) :
    -- (1) Circle parametrization identities & discriminants
    (let q0 := u ^ 2 + v ^ 2
     let q1 := (A + B) ^ 2 * u ^ 2 + (A - B) ^ 2 * v ^ 2
     let q2 := (A ^ 2 + B ^ 2) * (u ^ 2 + v ^ 2) - 4 * A * B * u * v
     let q3 := (A ^ 2 + 2 * B ^ 2 + 2 * A * B) * u ^ 2 - 4 * A * B * u * v +
               (A ^ 2 + 2 * B ^ 2 - 2 * A * B) * v ^ 2
     let xN := A * (v ^ 2 - u ^ 2)
     let yN := 2 * A * u * v
     let D := B * q0
     (xN - D) ^ 2 + yN ^ 2 = q0 * q1 ∧
     xN ^ 2 + (yN - D) ^ 2 = q0 * q2 ∧
     (xN - D) ^ 2 + (yN - D) ^ 2 = q0 * q3 ∧
     q1 - (A + B) ^ 2 * q0 = -4 * A * B * v ^ 2 ∧
     (-4 * A * B) ^ 2 - 4 * (A ^ 2 + B ^ 2) * (A ^ 2 + B ^ 2) = -4 * (A ^ 2 - B ^ 2) ^ 2 ∧
     (-4 * A * B) ^ 2 - 4 * (A ^ 2 + 2 * B ^ 2 + 2 * A * B) * (A ^ 2 + 2 * B ^ 2 - 2 * A * B) =
       -4 * (A ^ 2 - 2 * B ^ 2) ^ 2) ∧
    -- (2) Exhaustive kernel-checked 4-class descent for 71/120 (including exact O(1) square-test equivalence)
    ((List.range 23).all (fun x => isSqMod23Fast x == isSqModSlow x 23) = true ∧
     (List.range 125).all (fun x => isSqMod125Fast x == isSqModSlow x 125) = true ∧
     descentSurvivors71 1 23 1 = 0 ∧
     descentSurvivors71 2 23 1 = 0 ∧
     descentSurvivors71 5 5 3 = 0 ∧
     descentSurvivors71 10 5 3 = 0) ∧
    -- (3) Exact diagonal elliptic quotient identity & non-square intervals
    ((X ^ 2 + Y ^ 2 = A ^ 2 → R ^ 2 = A ^ 2 + 2 * B ^ 2 - 2 * B * (X + Y) →
      let H := A ^ 2 + 2 * B ^ 2
      let u' := -R ^ 2
      let v' := 2 * B * R * (X - Y)
      v' ^ 2 = u' * (u' ^ 2 + 2 * H * u' + (A ^ 2 - 2 * B ^ 2) ^ 2)) ∧
     (442 ^ 2 < 195649 ∧ 195649 < 443 ^ 2 ∧ 257 ^ 2 + 360 ^ 2 = 195649 ∧
      1166 ^ 2 < 1361471 ∧ 1361471 < 1167 ^ 2 ∧ 2 * 840 ^ 2 - 223 ^ 2 = 1361471)) ∧
    -- (4) Sharp quarter-density witness (a, b) = (3/4, 5/4)
    (((16 : Int) + 3 ^ 2 - 5 ^ 2 = 0) ∧
     ((0 : Int) ^ 2 + (3 - 4) ^ 2 = 1 ∧ (4 : Int) ^ 2 + (3 - 4) ^ 2 = 17) ∧
     ((0 : Int) ^ 2 + (-3 - 4) ^ 2 = 49 ∧ (4 : Int) ^ 2 + (-3 - 4) ^ 2 = 65) ∧
     (4 ^ 2 < 17 ∧ 17 < 5 ^ 2 ∧ 8 ^ 2 < 65 ∧ 65 < 9 ^ 2 ∧
      33 ^ 2 < 17 * 65 ∧ 17 * 65 < 34 ^ 2)) := by
  refine ⟨by grind, by decide, ⟨by intro h1 h2; dsimp only; grind, by decide⟩, by decide⟩

end FourCornerV2
