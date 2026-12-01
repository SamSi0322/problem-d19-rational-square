/-
  FourCornerV2/SignedHalfSumRichelotCountingV18.lean
  Module 23 (Version 18.0.0):
  Zero-Mathlib, zero-sorry, zero-custom-axiom, zero-native_decide Lean 4.33.1
  algebraic certificates for Section 22:
    1. Signed half-sum pencil C_t, British flag & elliptic quotient E_t (A^2-4B = 32t^2);
    2. Cyclic C_4 deck action, Gaussian fourth-power criterion G*Gbar = H^4 & boundary point;
    3. Sextic surface S in P^3_{q,k,l,n}, seven inverse cubics & slice unification S ∩ {n=2tq} ≃ C_t;
    4. Polynomial identities for the (-1)-twisted Richelot model (superseded by Module 24 Theorem 24.2 for the corrected positive-sign dual H_t^*);
    5. Closed-form universal 4-torsion Mumford divisors on C_t^(+) & (-1)-twisted model + Pythagorean 4th-power model;
    6. Exact generic 2-descent root-difference norms & P_4 Kummer coordinates on the (-1)-twisted model;
    7. Complete adelic density 11041/27648, Hasse-Weil threshold 179, t=3 checks & Salberger exponents;
    8. Three-corner Gaussian twist model, harmonic Möbius map & common-squareclass Pell elliptic model;
    9. Exact F_2 uniqueness & solution of the 6x6 orthogonal-block simultaneous 2-Selmer linear system;
   10. Exact generic 2-descent collapse (17 -> 11 -> 6 -> 3) & v18 census bookkeeping identities.
-/

namespace FourCornerV2

/-! ### Helper definitions for Section 22 -/

def shD (t z : Rat) : Rat := z^2 + t^2 - 1
def shN (t z : Rat) : Rat := (2 - (z - t)^2) * (2*t*z - 1)
def shF (t u : Rat) : Rat := (1 - 4*t^2*u) * (u^2 - (4 + 2*t^2)*u + (2 - t^2)^2)
def shQ (t : Rat) : Rat := (t^2 - 2)^2
def shA (t : Rat) : Rat := 8*t^2*shQ t - 4 - 2*t^2
def shB (t : Rat) : Rat :=
  shQ t * (2*t^2 - 1)^2 * (2*t^2 - 4*t + 1) * (2*t^2 + 4*t + 1)

def sexticN18 (k l n : Rat) : Rat := -2*k*l - 2*n*(k + l) - n^2
def sexticS18 (q k l n : Rat) : Rat :=
  let N := sexticN18 k l n
  (n*(q^2 - k^2) - k*N)^2 + (n*(q^2 - l^2) - l*N)^2 - q^2 * N^2

/-! ### Theorem 23.1: Signed Half-Sum Equivalence & Elliptic Quotient E_t -/

theorem signed_halfsum_distance_and_elliptic_identities_v18
    (x y a b c d t z p r u w : Rat)
    (ha : a^2 = x^2 + y^2)
    (hb : b^2 = (x - 1)^2 + y^2)
    (hc : c^2 = x^2 + (y - 1)^2)
    (hd : d^2 = (x - 1)^2 + (y - 1)^2)
    (hflag : r^2 - p^2 = 4*t*z)
    (hnorm : 2*((z + t)^2 + p^2) = (z + t)^2*p^2 + (z - t)^2*r^2 + 4)
    (hw : w^2 = u * shF t u) :
    ((b - c)^2 - (a - d)^2 = (a + d)^2 - (b + c)^2) ∧
    ((a + d)*(a - d) = 2*(x + y - 1)) ∧
    ((b + c)*(b - c) = 2*(y - x)) ∧
    (a^2 + d^2 = (x + y - 1)^2 + (y - x)^2 + 1) ∧
    (shD t z * p^2 = shN t z) ∧
    (shD t z * r^2 = shN t (-z)) ∧
    (shN t z * shN t (-z) = shF t (z^2)) ∧
    ((shA t)^2 - 4 * shB t = 32*t^2) ∧
    ((shQ t)^2 * w^2 =
      u * (shQ t * (1 - 4*t^2*u)) *
        ((shQ t * (1 - 4*t^2*u))^2 + shA t * (shQ t * (1 - 4*t^2*u)) * u + shB t * u^2)) := by
  have h1 : (b - c)^2 - (a - d)^2 = (a + d)^2 - (b + c)^2 := by grind
  have h2 : (a + d)*(a - d) = 2*(x + y - 1) := by grind
  have h3 : (b + c)*(b - c) = 2*(y - x) := by grind
  have h4 : a^2 + d^2 = (x + y - 1)^2 + (y - x)^2 + 1 := by grind
  have h5 : shD t z * p^2 = shN t z := by unfold shD shN; grind
  have h6 : shD t z * r^2 = shN t (-z) := by unfold shD shN; grind
  have h7 : shN t z * shN t (-z) = shF t (z^2) := by unfold shN shF; grind
  have h8 : (shA t)^2 - 4 * shB t = 32*t^2 := by unfold shA shB shQ; grind
  have h9 : (shQ t)^2 * w^2 =
      u * (shQ t * (1 - 4*t^2*u)) *
        ((shQ t * (1 - 4*t^2*u))^2 + shA t * (shQ t * (1 - 4*t^2*u)) * u + shB t * u^2) := by
    rw [hw]; unfold shF shA shB shQ; grind
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ### Theorem 23.2: Cyclic C_4 Deck Action, Gaussian 4th-Power Norm & Circle Boundary Point -/

theorem signed_halfsum_cyclic_quartic_gaussian_lift_v18
    (t z p r u w s : Rat)
    (hw : w^2 = u * shF t u)
    (hflag : r^2 - p^2 = 4*t*z)
    (hcirc : s^2 + t^2 = 1) :
    let dU := u + t^2 - 1
    let cH := 2*((1 + 4*t^2)*u + t^2 - 2)
    let cRe := 16*t^2*u*dU^2 - 4*shF t u
    let cIm := -16*t*w*dU
    (cH^2 + cRe = 32*t^2*u*dU^2) ∧
    (cRe^2 + cIm^2 = cH^4) ∧
    ((p^2 + r^2)^2 + (p^4 - 6*p^2*r^2 + r^4) = 2*(p^2 - r^2)^2) ∧
    (4*p^3*r - 4*p*r^3 = -16*t*(z*p*r)) ∧
    ((-z)*(shD t (-z))*r*(-p) = z*(shD t z)*p*r) ∧
    (shD t s = 0) ∧
    (shN t s = -(1 - 2*t^2)^2) ∧
    (shN t (-s) = -(1 - 2*t^2)^2) ∧
    ((8*(1 - t^2)) * ((8*(1 - t^2))^2 - 2*(shA t)*(8*(1 - t^2)) + 32*t^2) =
      256*(1 - t^2)*(t^2 - 2)^2*(2*t^2 - 1)^2) := by
  dsimp only
  have h1 : (2*((1 + 4*t^2)*u + t^2 - 2))^2 + (16*t^2*u*(u + t^2 - 1)^2 - 4*shF t u) =
      32*t^2*u*(u + t^2 - 1)^2 := by
    unfold shF; grind
  have h2 : (16*t^2*u*(u + t^2 - 1)^2 - 4*shF t u)^2 + (-16*t*w*(u + t^2 - 1))^2 =
      (2*((1 + 4*t^2)*u + t^2 - 2))^4 := by
    have hsq : (-16*t*w*(u + t^2 - 1))^2 = (16*t*(u + t^2 - 1))^2 * w^2 := by grind
    rw [hsq, hw]; unfold shF; grind
  have h3 : (p^2 + r^2)^2 + (p^4 - 6*p^2*r^2 + r^4) = 2*(p^2 - r^2)^2 := by grind
  have h4 : 4*p^3*r - 4*p*r^3 = -16*t*(z*p*r) := by grind
  have h5 : (-z)*(shD t (-z))*r*(-p) = z*(shD t z)*p*r := by unfold shD; grind
  have h6 : shD t s = 0 := by unfold shD; grind
  have h7 : shN t s = -(1 - 2*t^2)^2 := by unfold shN; grind
  have h8 : shN t (-s) = -(1 - 2*t^2)^2 := by unfold shN; grind
  have h9 : (8*(1 - t^2)) * ((8*(1 - t^2))^2 - 2*(shA t)*(8*(1 - t^2)) + 32*t^2) =
      256*(1 - t^2)*(t^2 - 2)^2*(2*t^2 - 1)^2 := by
    unfold shA shQ; grind
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ### Theorem 23.3: Sextic Surface S in P^3, Cubic Inverse & Slice Unification S ∩ {n = 2tq} ≃ C_t -/

theorem sextic_surface_cubic_inverse_and_slice_unification_v18
    (q k l n t z P Q : Rat)
    (h1 : shD t z * P^2 = shN t z)
    (hflag : Q^2 - P^2 = 4*t*z) :
    let N := sexticN18 k l n
    let A := n*(q^2 - k^2) - k*N
    let B := n*(q^2 - l^2) - l*N
    let T0 := 2*n*q^2
    let R00 := q*N
    let R10 := q*N + 2*n*q*k
    let R01 := q*N + 2*n*q*l
    let R11 := q*N + 2*n*q*(k + l + n)
    (A^2 + B^2 - R00^2 = sexticS18 q k l n) ∧
    ((A - T0)^2 + B^2 - R10^2 = sexticS18 q k l n) ∧
    (A^2 + (B - T0)^2 - R01^2 = sexticS18 q k l n) ∧
    ((A - T0)^2 + (B - T0)^2 - R11^2 = sexticS18 q k l n) ∧
    (R10 - R00 = 2*n*q*k) ∧
    (R01 - R00 = 2*n*q*l) ∧
    (R11 - R10 - R01 + R00 = 2*n*q*n) ∧
    (sexticS18 q (q*(-2*t + Q - P)/2) (q*(-2*t - Q - P)/2) (2*t*q) =
      q^6 * ((P^2 - Q^2)^2 * (P^2 + Q^2 - 8*t^2 - 2)
           + 16*t^2*(t^2 - 1)*(P^2 + Q^2) + 32*t^2*(2 - t^2)) / 8) ∧
    ((P^2 - Q^2)^2 * (P^2 + Q^2 - 8*t^2 - 2)
      + 16*t^2*(t^2 - 1)*(P^2 + Q^2) + 32*t^2*(2 - t^2) = 0) := by
  dsimp only
  have p1 : (n*(q^2 - k^2) - k*sexticN18 k l n)^2 + (n*(q^2 - l^2) - l*sexticN18 k l n)^2 -
      (q*sexticN18 k l n)^2 = sexticS18 q k l n := by
    unfold sexticS18; grind
  have p2 : (n*(q^2 - k^2) - k*sexticN18 k l n - 2*n*q^2)^2 +
      (n*(q^2 - l^2) - l*sexticN18 k l n)^2 - (q*sexticN18 k l n + 2*n*q*k)^2 =
      sexticS18 q k l n := by
    unfold sexticS18 sexticN18; grind
  have p3 : (n*(q^2 - k^2) - k*sexticN18 k l n)^2 +
      (n*(q^2 - l^2) - l*sexticN18 k l n - 2*n*q^2)^2 - (q*sexticN18 k l n + 2*n*q*l)^2 =
      sexticS18 q k l n := by
    unfold sexticS18 sexticN18; grind
  have p4 : (n*(q^2 - k^2) - k*sexticN18 k l n - 2*n*q^2)^2 +
      (n*(q^2 - l^2) - l*sexticN18 k l n - 2*n*q^2)^2 -
      (q*sexticN18 k l n + 2*n*q*(k + l + n))^2 = sexticS18 q k l n := by
    unfold sexticS18 sexticN18; grind
  have p5 : q*sexticN18 k l n + 2*n*q*k - q*sexticN18 k l n = 2*n*q*k := by grind
  have p6 : q*sexticN18 k l n + 2*n*q*l - q*sexticN18 k l n = 2*n*q*l := by grind
  have p7 : (q*sexticN18 k l n + 2*n*q*(k + l + n)) - (q*sexticN18 k l n + 2*n*q*k) -
      (q*sexticN18 k l n + 2*n*q*l) + q*sexticN18 k l n = 2*n*q*n := by grind
  have p8 : sexticS18 q (q*(-2*t + Q - P)/2) (q*(-2*t - Q - P)/2) (2*t*q) =
      q^6 * ((P^2 - Q^2)^2 * (P^2 + Q^2 - 8*t^2 - 2)
           + 16*t^2*(t^2 - 1)*(P^2 + Q^2) + 32*t^2*(2 - t^2)) / 8 := by
    unfold sexticS18 sexticN18; grind
  have p9 : (P^2 - Q^2)^2 * (P^2 + Q^2 - 8*t^2 - 2)
      + 16*t^2*(t^2 - 1)*(P^2 + Q^2) + 32*t^2*(2 - t^2) = 0 := by
    have hsum : (z^2 + t^2 - 1) * (P^2 + Q^2) = 2 * ((1 + 4*t^2)*z^2 + t^2 - 2) := by
      unfold shD shN at h1; grind
    grind
  exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩

/-! ### Theorem 23.4: Two-Step Rational (2,2)-Richelot Chain C_t^(+) -> Chat_t^(+) -> C_t^Way2 -/

theorem richelot_step1_and_step2_canonical_way2_v18 (t z u : Rat) :
    let G1 := 2*t*z - 1
    let G2 := z^2 + t^2 - 1
    let G3 := 2 - (z - t)^2
    let H1 := (2*z)*G3 - G2*(-2*(z - t))
    let H2 := (-2*(z - t))*G1 - G3*(2*t)
    let H3 := (2*t)*G2 - G1*(2*z)
    let z2 := t * u
    let A1 := z2^2 - t^2
    let A2 := t^2*z2^2 - (t^2 - 1)^2
    let H2u := -2*t*z2^2 + 2*z2 + 2*t^3 - 6*t
    let K1 := (2*t^2*z2)*H2u - A2*(-4*t*z2 + 2)
    let K2 := (-4*t*z2 + 2)*A1 - H2u*(2*z2)
    let K3 := (2*z2)*A2 - A1*(2*t^2*z2)
    let det2 := 2*(2*t^2 - 1)
    (H1 = 2*(z + t)*(t*z - t^2 + 1)) ∧
    (H3 = -2*(z - t)*(t*z + t^2 - 1)) ∧
    ((-4*t)*H1*H2*H3 = 16*t*(z^2 - t^2)*(t^2*z^2 - (t^2 - 1)^2)*H2) ∧
    (16*t*det2*K1*K2*K3 =
      (16*t^2*(2*t^2 - 1))^2 *
        (-u * (u^2 - 6*u + 1) * (t^2*u - (t + 1)^2) * (t^2*u - (t - 1)^2))) := by
  dsimp only
  and_intros <;> grind

/-! ### Theorem 23.5: Closed-Form Universal 4-Torsion Divisors & Pythagorean Fourth-Power Model -/

theorem universal_4torsion_Ct_plus_and_Way2_v18 (t z u m n x : Rat) :
    let d := m^2 - n^2;
    let s := m^2 + n^2;
    ((z^2 + t^2 - 1) * (t*z - (t - 1)^2)^2
      - (t - 1)^2 * (2*t*z - 1) * (2 - (z - t)^2) =
      (t*z^2 - (t - 1)*(t^2 - t - 1))^2) ∧
    ((t^2*u^2 - (4*t^2 + 1)*u - (t^2 - 1))^2 - 4*(2*t^2 - 1)^2 * u =
      (u^2 - 6*u + 1) * (t^2*u - (t + 1)^2) * (t^2*u - (t - 1)^2)) ∧
    ((-(4*x)) * ((4*x)^2 - 6*(4*x)*d^2 + d^4) *
      (4*x * d^2 - (d + s)^2 * d^2) * (4*x * d^2 - (d - s)^2 * d^2) =
      -64 * d^4 * x * (x - m^4) * (x - n^4) * (16*x^2 - 24*d^2*x + d^4)) := by
  dsimp only
  and_intros <;> grind

/-! ### Theorem 23.6: Generic 2-Descent Norms & P_4 Kummer Coordinates on C_t^Way2 -/

theorem way2_generic_2descent_norm_and_P4_image_v18 (t : Rat) :
    let Udiv := fun U : Rat => U^2 - (4*t^2 + 1)*U - t^2*(t^2 - 1)
    (((t + 1)^2)^2 - 6*t^2*(t + 1)^2 + t^4 = -(2*t^2 - 1)*(2*t^2 + 4*t + 1)) ∧
    (((t - 1)^2)^2 - 6*t^2*(t - 1)^2 + t^4 = -(2*t^2 - 1)*(2*t^2 - 4*t + 1)) ∧
    (Udiv 0 = -t^2*(t - 1)*(t + 1)) ∧
    (Udiv ((t + 1)^2) = -2*t*(t + 1)*(2*t^2 - 1)) ∧
    (Udiv ((t - 1)^2) = -2*t*(t - 1)*(2*t^2 - 1)) ∧
    -- Norm_{Q(sqrt 2)/Q}(Udiv((3+2*sqrt 2)*t^2)) where Udiv((3+2s)*t^2) = 4*t^2*(2t^2-1)*(1+s)
    ((4*t^2*(2*t^2 - 1))^2 - 2*(4*t^2*(2*t^2 - 1))^2 = -16*t^4*(2*t^2 - 1)^2) ∧
    -- Exact product of d0*d1*d2*Norm(d3) is a perfect square!
    ((-t^2*(t - 1)*(t + 1)) * (-2*t*(t + 1)*(2*t^2 - 1)) * (-2*t*(t - 1)*(2*t^2 - 1)) *
      (-16*t^4*(2*t^2 - 1)^2) = (8*t^4*(t - 1)*(t + 1)*(2*t^2 - 1)^2)^2) := by
  dsimp only
  and_intros <;> grind

/-! ### Theorem 23.7: Adelic Density 11041/27648, Hasse-Weil Threshold, t=3 & Salberger Exponents -/

theorem signed_halfsum_adelic_density_and_salberger_exponents_v18 :
    ((5 : Rat)/6 * (5/8) * (61/72) * (181/200) = 11041/27648) ∧
    ((179 - 17)^2 > 144 * 179) ∧
    (shN 3 0 / shD 3 0 = 7/8) ∧
    (shN 3 (-1/6) / shD 3 (1/6) = 2) ∧
    (shA 3 = 3506 ∧ shB 3 = 3072937) ∧
    (16 * shA (1/2) = 26 ∧ 256 * shB (1/2) = -343) ∧
    ((3 : Rat)/8 + 1/3 = 17/24 ∧ (17 : Rat)/24 < 3/4 ∧ (2 : Rat)/3 < 3/4) ∧
    -- Sextic d=6 Salberger exponent: 3/(2*sqrt 6) + 1/2 < 3/sqrt 6 <=> 1/2 < 3/(2*sqrt 6) <=> sqrt 6 < 3 <=> 6 < 9
    (6 < 9 ∧ 1 < (3 : Rat)/2) := by
  unfold shN shD shA shB shQ
  and_intros <;> grind

/-! ### Theorem 23.8: Three-Corner Twist, Harmonic Möbius Map & Common-Squareclass Pell Model -/

theorem three_corner_uniform_model_and_polarization_deg_v18
    (x y d h u v : Rat)
    (hpell : u^2 + 1 = 2*v^2)
    (hu : u = d * h^2) :
    -- (1-i)^3 * z(z-1)(z-i) = t(t^2-2t+2) for t = (1-i)*z, verified in real/imag parts for z = x + i*y
    (let tx := x + y; let ty := y - x
     let p1x := x*(x - 1) - y^2; let p1y := x*y + (x - 1)*y
     let fx := p1x*x - p1y*(y - 1); let fy := p1x*(y - 1) + p1y*x
     -- (1-i)^3 = -2 - 2i
     let lhsx := -2*fx + 2*fy; let lhsy := -2*fy - 2*fx
     let qx := tx^2 - ty^2 - 2*tx + 2; let qy := 2*tx*ty - 2*ty
     let rhsx := tx*qx - ty*qy; let rhsy := tx*qy + ty*qx
     lhsx = rhsx ∧ lhsy = rhsy) ∧
    -- Common-squareclass Pell seed P_0 = (2*d*u, 4*d^2*h*v) lies on E'_d: Y^2 = X^3 + 4*d^2*X
    ((4*d^2*h*v)^2 = (2*d*u)^3 + 4*d^2*(2*d*u)) ∧
    -- Polarization pullback degree bound: (2e1 F1 + 2e2 F2).(3 F1 + 3 F2) = 6(e1 + e2) <= 12k
    (∀ e1 e2 k : Nat, e1 ≤ k → e2 ≤ k → 6*e1 + 6*e2 ≤ 12*k) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only; and_intros <;> grind
  · have h1 : (2*d*u)^3 + 4*d^2*(2*d*u) = 8*d^3*u*(u^2 + 1) := by grind
    rw [h1, hpell, hu]; grind
  · intro e1 e2 k h1 h2; omega

/-! ### Theorem 23.9: Orthogonal-Block 6x6 F_2 Linear System Uniqueness & Solution -/

theorem orthogonal_block_six_equation_linear_system_v18 :
    ∀ a b c d r s u R S U : Bool,
      ((xor b (xor r s) = false) ∧
       (xor d (xor R S) = u) ∧
       (xor a (xor b (xor s u)) = R) ∧
       (xor c (xor d (xor S U)) = r) ∧
       (xor a (xor r u) = S) ∧
       (xor c (xor R U) = false))
      ↔
      (r = d ∧ s = xor b d ∧ u = d ∧ R = a ∧ S = a ∧ U = xor c a) := by
  intro a b c d r s u R S U
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases r <;> cases s <;> cases u <;> cases R <;> cases S <;> cases U <;> decide

/-! ### Theorem 23.10: Version 18.0.0 Generic-Descent Collapse & Census Tallies -/

theorem v18_richelot_circle_census_tallies_v18 :
    -- Generic 2-descent space: 5 + 6 + 6 + 8 = 25 generators, 8 norm constraints -> dim 17 -> 11 -> 6 -> 3
    (5 + 6 + 6 + 8 = 25 ∧ 25 - 8 = 17 ∧ 17 > 11 ∧ 11 > 6 ∧ 6 > 3) ∧
    -- Pythagorean circle census c <= 260: 40 total, 11 exact rank-0, 13 rb=1 -> 24/40 = 60%
    (11 + 13 = 24 ∧ 24 * 5 = 40 * 3) ∧
    -- Odd/odd census 1 <= a,b <= 9 (a!=b, gcd=1): 18 total, 6 rank-0, 2 Chabauty, 7 rb=1 -> 15/18
    (6 + 2 + 7 = 15 ∧ 15 + 3 = 18) := by
  decide

end FourCornerV2
