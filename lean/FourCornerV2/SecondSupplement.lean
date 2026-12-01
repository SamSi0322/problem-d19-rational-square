/-
  FourCornerV2/SecondSupplement.lean
  First-principles zero-dependency proof of:
    1. Bezout's identity & Euclid's Lemma over Nat/Int,
    2. Binomial Theorem & Freshman's Dream `(x + y)^p ≡ x^p + y^p (mod p)` in `Z[i]`,
    3. Fermat's Little Theorem `a^(p-1) ≡ 1 (mod p)`,
    4. Second Supplement of Quadratic Reciprocity:
         for any odd prime `p`, if `p ∣ (a^2 - 2*b^2)` with `p ∤ b`, then `p ≡ ±1 (mod 8)`,
    5. Unconditional `8 ∣ L`, `24 ∣ L`, corner-divisor `p ≡ ±1 (mod 8)` (Lemma 2.2),
       and unconditional `120 ∣ L` when `leg5(m0*m3) = +1` (Theorem 1.2 corollary).
  Zero external dependencies (pure Lean 4.33.1 kernel).
-/
import FourCornerV2.Mod5Mod13Mod7
import FourCornerV2.DegenerateLoci
import FourCornerV2.FormalIdentitiesAndPadic

namespace FourCornerV2

-- =========================================================================
-- 1. ELEMENTARY ARITHMETIC: BEZOUT & EUCLID'S LEMMA (using IsPrimeNat from Basic)
-- =========================================================================

/-- Bezout's identity over `Nat`/`Int` proved directly by Euclidean induction. -/
theorem bezout_nat (a b : Nat) :
    ∃ g : Nat, g ∣ a ∧ g ∣ b ∧ ∃ x y : Int, (a : Int) * x + (b : Int) * y = (g : Int) := by
  if hb : b = 0 then
    subst hb
    exact ⟨a, Nat.dvd_refl a, Nat.dvd_zero a, 1, 0, by omega⟩
  else
    have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    obtain ⟨g, hgb, hgr, x, y, hxy⟩ := bezout_nat b (a % b)
    refine ⟨g, ?_, hgb, y, x - (a / b : Int) * y, ?_⟩
    · rcases hgb with ⟨k1, hk1⟩
      rcases hgr with ⟨k2, hk2⟩
      refine ⟨(a / b) * k1 + k2, ?_⟩
      have hdiv := Nat.div_add_mod a b
      grind
    · have hdiv : (a : Int) = (b : Int) * (a / b : Int) + (a % b : Int) := by
        have hnat := Nat.div_add_mod a b
        have hcast := congrArg (fun t : Nat => (t : Int)) hnat
        rw [Int.natCast_add, Int.natCast_mul] at hcast
        exact hcast.symm
      grind
termination_by b

/-- Euclid's Lemma on `Nat`: if prime `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem prime_dvd_mul_nat {p a b : Nat} (hp : IsPrimeNat p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    obtain ⟨g, hga, hgp, x, y, hxy⟩ := bezout_nat a p
    have hg1 : g = 1 := by
      rcases hp.2 g hgp with rfl | rfl
      · rfl
      · exact absurd hga ha
    rw [hg1] at hxy
    rcases hd with ⟨k, hk⟩
    have hki : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by
      rw [← Int.natCast_mul, ← Int.natCast_mul, hk]
    have hb1 : (b : Int) = (p : Int) * ((k : Int) * x + (b : Int) * y) := by grind
    exact Int.ofNat_dvd.mp ⟨(k : Int) * x + (b : Int) * y, hb1⟩

/-- Euclid's Lemma on `Int`: if prime `p` divides `a * b` in `Int`, then `p ∣ a ∨ p ∣ b`. -/
theorem prime_dvd_mul_int {p : Nat} {a b : Int} (hp : IsPrimeNat p)
    (hd : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hd_nat : p ∣ a.natAbs * b.natAbs := by
    have h1 : (p : Int) ∣ ((a * b).natAbs : Int) := Int.dvd_natAbs.mpr hd
    rw [Int.natAbs_mul] at h1
    exact Int.ofNat_dvd.mp h1
  rcases prime_dvd_mul_nat hp hd_nat with ha | hb
  · left
    exact Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr ha)
  · right
    exact Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hb)

/-- Every `n ≥ 2` has a prime divisor (smallest divisor `≥ 2`). -/
theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrimeNat p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hprim : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, hprim⟩, Nat.dvd_refl n⟩
    · -- Find a proper divisor `2 ≤ d < n` by strong search
      have hex : ∃ d : Nat, 2 ≤ d ∧ d < n ∧ d ∣ n := by
        -- Use decidable bounded search over `d ∈ [2, n - 1]`
        have hsearch : ∀ k : Nat, k ≤ n → (∀ d, 2 ≤ d → d < k → ¬(d ∣ n)) ∨ (∃ d, 2 ≤ d ∧ d < k ∧ d ∣ n) := by
          intro k
          induction k with
          | zero => intro _; left; intro d hd1 hd2; omega
          | succ k ihk =>
            intro hk
            rcases ihk (by omega) with hnone | hsome
            · by_cases hk2 : 2 ≤ k
              · by_cases hkd : k ∣ n
                · exact Or.inr ⟨k, hk2, by omega, hkd⟩
                · left; intro d hd1 hd2
                  by_cases hdk : d = k
                  · subst hdk; exact hkd
                  · exact hnone d hd1 (by omega)
              · left; intro d hd1 hd2; omega
            · rcases hsome with ⟨d, hd1, hd2, hdn⟩
              exact Or.inr ⟨d, hd1, by omega, hdn⟩
        rcases hsearch n (Nat.le_refl n) with hnone | hsome
        · exfalso; apply hprim; intro d hdn
          have hd_pos : 0 < d := by
            rcases hdn with ⟨k, hk⟩
            by_cases h0 : d = 0
            · subst h0; omega
            · omega
          have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
          by_cases h1 : d = 1
          · exact Or.inl h1
          · by_cases h2 : d = n
            · exact Or.inr h2
            · exact absurd hdn (hnone d (by omega) (by omega))
        · exact hsome
      rcases hex with ⟨d, hd2, hdlt, hdn⟩
      rcases ih d hdlt hd2 with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hdn⟩

-- =========================================================================
-- 2. BINOMIAL THEOREM & FROBENIUS IN `Z[i]`
-- =========================================================================

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [binom, binom_self n]
    have hgt : ∀ m k : Nat, m < k → binom m k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with | zero => omega | succ k => rfl
      | succ m ihm =>
        intro k hk
        cases k with
        | zero => omega
        | succ k => simp [binom, ihm k (by omega), ihm (k + 1) (by omega)]
    rw [hgt n (n + 1) (by omega)]

theorem binom_mul_eq : ∀ n k : Nat, (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ k => simp [binom]
  | succ n ihn =>
    intro k
    cases k with
    | zero =>
      have h1 : ∀ m : Nat, binom m 1 = m := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => simp [binom, ihm]; omega
      simp [binom, h1]; omega
    | succ k =>
      have hA := ihn k
      have hB := ihn (k + 1)
      have hrec1 : binom (n + 1 + 1) (k + 1 + 1) = binom (n + 1) (k + 1) + binom (n + 1) (k + 1 + 1) := rfl
      have hrec2 : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
      rw [hrec1]
      grind

/-- For prime `p` and `0 < k < p`, `p ∣ binom p k`. -/
theorem prime_dvd_binom {p k : Nat} (hp : IsPrimeNat p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ binom p k := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hmul := binom_mul_eq p' k'
  have hd : (p' + 1) ∣ (k' + 1) * binom (p' + 1) (k' + 1) := ⟨binom p' k', hmul⟩
  rcases prime_dvd_mul_nat hp hd with hk | hb
  · exfalso
    have hle : p' + 1 ≤ k' + 1 := Nat.le_of_dvd (by omega) hk
    omega
  · exact hb

/-- Power in `Z[i]`. -/
def zpow (z : ZGauss) : Nat → ZGauss
  | 0 => 1
  | n + 1 => z * zpow z n

theorem zpow_add (z : ZGauss) (a b : Nat) : zpow z (a + b) = zpow z a * zpow z b := by
  induction a with
  | zero =>
    simp [zpow]
    ext <;> simp
  | succ a iha =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1, zpow, zpow, iha]
    ext <;> simp <;> grind

theorem zpow_mul_distrib (x y : ZGauss) (n : Nat) : zpow (x * y) n = zpow x n * zpow y n := by
  induction n with
  | zero => ext <;> simp [zpow]
  | succ n ihn =>
    simp only [zpow, ihn]
    ext <;> simp <;> grind

theorem zpow_ofInt (a : Int) (n : Nat) : zpow (ZGauss.ofInt a) n = ZGauss.ofInt (ipow a n) := by
  induction n with
  | zero => rfl
  | succ n ihn =>
    simp only [zpow, ipow, ihn]
    ext <;> simp

theorem zpow_succ (z : ZGauss) (m : Nat) : zpow z (m + 1) = z * zpow z m := rfl

/-- Finite sum `∑_{k=0}^{m-1} f(k)` in `Z[i]`. -/
def zsum (f : Nat → ZGauss) : Nat → ZGauss
  | 0 => 0
  | m + 1 => zsum f m + f m

theorem zsum_succ (f : Nat → ZGauss) (m : Nat) : zsum f (m + 1) = zsum f m + f m := rfl

theorem zsum_add (f g : Nat → ZGauss) (m : Nat) :
    zsum (fun k => f k + g k) m = zsum f m + zsum g m := by
  induction m with
  | zero => ext <;> simp [zsum]
  | succ m ihm =>
    simp only [zsum, ihm]
    ext <;> simp <;> grind

theorem zsum_mul_left (c : ZGauss) (f : Nat → ZGauss) (m : Nat) :
    c * zsum f m = zsum (fun k => c * f k) m := by
  induction m with
  | zero => ext <;> simp [zsum]
  | succ m ihm =>
    simp only [zsum]
    have : c * (zsum f m + f m) = c * zsum f m + c * f m := by ext <;> simp <;> grind
    rw [this, ihm]

theorem zsum_congr_fun {f g : Nat → ZGauss} {m : Nat} (h : ∀ k, k < m → f k = g k) :
    zsum f m = zsum g m := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    simp only [zsum, ihm (fun k hk => h k (by omega)), h m (by omega)]

theorem zsum_succ_shift (f : Nat → ZGauss) (m : Nat) :
    zsum f (m + 1) = f 0 + zsum (fun k => f (k + 1)) m := by
  induction m with
  | zero => ext <;> simp [zsum]
  | succ m ihm =>
    rw [zsum_succ f (m + 1), ihm, zsum_succ (fun k => f (k + 1)) m]
    ext <;> simp <;> omega

/-- Binomial Theorem in `Z[i]`. -/
theorem zgauss_binomial (x y : ZGauss) (n : Nat) :
    zpow (x + y) n =
      zsum (fun k => ZGauss.ofInt (binom n k : Int) * zpow x k * zpow y (n - k)) (n + 1) := by
  induction n with
  | zero =>
    simp only [zpow, zsum, binom, Nat.sub_zero]
    ext <;> simp
  | succ n ihn =>
    rw [zpow_succ, ihn]
    have hsplit : (x + y) * zsum (fun k => ZGauss.ofInt (binom n k : Int) * zpow x k * zpow y (n - k)) (n + 1)
      = x * zsum (fun k => ZGauss.ofInt (binom n k : Int) * zpow x k * zpow y (n - k)) (n + 1) +
        y * zsum (fun k => ZGauss.ofInt (binom n k : Int) * zpow x k * zpow y (n - k)) (n + 1) := by
      ext <;> simp <;> grind
    rw [hsplit, zsum_mul_left, zsum_mul_left]
    -- Peel off top term `k = n` from the `x`-sum, and bottom term `k = 0` from the `y`-sum
    rw [zsum_succ (fun k => x * (ZGauss.ofInt (binom n k : Int) * zpow x k * zpow y (n - k))) n]
    rw [zsum_succ_shift (fun k => y * (ZGauss.ofInt (binom n k : Int) * zpow x k * zpow y (n - k))) n]
    -- Also peel bottom `k = 0` and top `k = n + 1` from the RHS
    rw [zsum_succ_shift (fun k => ZGauss.ofInt (binom (n + 1) k : Int) * zpow x k * zpow y (n + 1 - k)) (n + 1)]
    rw [zsum_succ (fun k => ZGauss.ofInt (binom (n + 1) (k + 1) : Int) * zpow x (k + 1) * zpow y (n + 1 - (k + 1))) n]
    have hmid :
        zsum (fun k => x * (ZGauss.ofInt (binom n k : Int) * zpow x k * zpow y (n - k))) n +
        zsum (fun k => y * (ZGauss.ofInt (binom n (k + 1) : Int) * zpow x (k + 1) * zpow y (n - (k + 1)))) n =
        zsum (fun k => ZGauss.ofInt (binom (n + 1) (k + 1) : Int) * zpow x (k + 1) * zpow y (n + 1 - (k + 1))) n := by
      rw [← zsum_add]
      apply zsum_congr_fun
      intro k hk
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      have hbin : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
      rw [hsub1, hbin, Int.natCast_add, zpow_succ x k]
      have hy : zpow y (n - k) = y * zpow y (n - (k + 1)) := by rw [hsub2, zpow_succ]
      rw [hy]
      ext <;> simp <;> grind
    have htop :
        x * (ZGauss.ofInt (binom n n : Int) * zpow x n * zpow y (n - n)) =
        ZGauss.ofInt (binom (n + 1) (n + 1) : Int) * zpow x (n + 1) * zpow y (n + 1 - (n + 1)) := by
      rw [binom_self n, binom_self (n + 1)]
      have h0 : n - n = 0 := by omega
      have h1 : n + 1 - (n + 1) = 0 := by omega
      rw [h0, h1, zpow_succ x n]
      ext <;> simp [zpow] <;> grind
    have hbot :
        y * (ZGauss.ofInt (binom n 0 : Int) * zpow x 0 * zpow y (n - 0)) =
        ZGauss.ofInt (binom (n + 1) 0 : Int) * zpow x 0 * zpow y (n + 1 - 0) := by
      simp only [binom, Nat.sub_zero, zpow]
      ext <;> simp <;> grind
    have hcomb : ∀ A B C D : ZGauss, (A + B) + (C + D) = C + ((A + D) + B) := by
      intro A B C D; ext <;> simp <;> grind
    rw [hcomb, hmid, htop, hbot]

/-- Congruence modulo `p` on `Z[i]`. -/
def zcongr (p : Int) (u v : ZGauss) : Prop :=
  p ∣ (u.re - v.re) ∧ p ∣ (u.im - v.im)

theorem zcongr_refl (p : Int) (u : ZGauss) : zcongr p u u :=
  ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩

theorem zcongr_symm {p : Int} {u v : ZGauss} (h : zcongr p u v) : zcongr p v u := by
  rcases h with ⟨⟨kr, hkr⟩, ⟨ki, hki⟩⟩
  exact ⟨⟨-kr, by grind⟩, ⟨-ki, by grind⟩⟩

theorem zcongr_trans {p : Int} {u v w : ZGauss} (h1 : zcongr p u v) (h2 : zcongr p v w) :
    zcongr p u w := by
  rcases h1 with ⟨⟨kr1, hkr1⟩, ⟨ki1, hki1⟩⟩
  rcases h2 with ⟨⟨kr2, hkr2⟩, ⟨ki2, hki2⟩⟩
  exact ⟨⟨kr1 + kr2, by grind⟩, ⟨ki1 + ki2, by grind⟩⟩

theorem zcongr_add {p : Int} {u1 v1 u2 v2 : ZGauss}
    (h1 : zcongr p u1 v1) (h2 : zcongr p u2 v2) : zcongr p (u1 + u2) (v1 + v2) := by
  rcases h1 with ⟨⟨kr1, hkr1⟩, ⟨ki1, hki1⟩⟩
  rcases h2 with ⟨⟨kr2, hkr2⟩, ⟨ki2, hki2⟩⟩
  exact ⟨⟨kr1 + kr2, by simp; grind⟩, ⟨ki1 + ki2, by simp; grind⟩⟩

theorem zcongr_mul {p : Int} {u1 v1 u2 v2 : ZGauss}
    (h1 : zcongr p u1 v1) (h2 : zcongr p u2 v2) : zcongr p (u1 * u2) (v1 * v2) := by
  rcases h1 with ⟨⟨kr1, hkr1⟩, ⟨ki1, hki1⟩⟩
  rcases h2 with ⟨⟨kr2, hkr2⟩, ⟨ki2, hki2⟩⟩
  refine ⟨⟨kr1 * u2.re + v1.re * kr2 - ki1 * u2.im - v1.im * ki2, ?_⟩,
          ⟨kr1 * u2.im + v1.re * ki2 + ki1 * u2.re + v1.im * kr2, ?_⟩⟩ <;> (simp; grind)

theorem zcongr_zsum_zero {p : Int} {f : Nat → ZGauss} {m : Nat}
    (h : ∀ k, k < m → zcongr p (f k) 0) : zcongr p (zsum f m) 0 := by
  induction m with
  | zero => exact zcongr_refl p 0
  | succ m ihm =>
    have h1 := ihm (fun k hk => h k (by omega))
    have h2 := h m (by omega)
    have h3 := zcongr_add h1 h2
    have h00 : (0 : ZGauss) + 0 = 0 := by ext <;> simp
    rw [h00] at h3
    exact h3

/-- Freshman's Dream in `Z[i]`: `(x + y)^p ≡ x^p + y^p (mod p)` for every prime `p`. -/
theorem frobenius_zgauss {p : Nat} (hp : IsPrimeNat p) (x y : ZGauss) :
    zcongr (p : Int) (zpow (x + y) p) (zpow x p + zpow y p) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  rw [zgauss_binomial x y p]
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [hq]
  rw [zsum_succ_shift _ (q + 1)]
  rw [zsum_succ (fun k => ZGauss.ofInt (binom (q + 1) (k + 1) : Int) * zpow x (k + 1) * zpow y (q + 1 - (k + 1))) q]
  have hmid : zcongr (q + 1 : Nat)
      (zsum (fun k => ZGauss.ofInt (binom (q + 1) (k + 1) : Int) * zpow x (k + 1) * zpow y (q + 1 - (k + 1))) q)
      0 := by
    apply zcongr_zsum_zero
    intro k hk
    have hd : (q + 1) ∣ binom (q + 1) (k + 1) := by
      have hp' : IsPrimeNat (q + 1) := hq ▸ hp
      exact prime_dvd_binom hp' (by omega) (by omega)
    rcases hd with ⟨c, hc⟩
    have hci : (binom (q + 1) (k + 1) : Int) = ((q + 1 : Nat) : Int) * (c : Int) := by
      rw [← Int.natCast_mul, hc]
    let z := zpow x (k + 1) * zpow y (q + 1 - (k + 1))
    refine ⟨⟨(c : Int) * z.re, ?_⟩, ⟨(c : Int) * z.im, ?_⟩⟩ <;> (dsimp [z]; simp [hci]; grind)
  have hbot : ZGauss.ofInt (binom (q + 1) 0 : Int) * zpow x 0 * zpow y (q + 1 - 0) = zpow y (q + 1) := by
    simp only [binom, Nat.sub_zero, zpow]
    ext <;> simp
  have htop : ZGauss.ofInt (binom (q + 1) (q + 1) : Int) * zpow x (q + 1) * zpow y (q + 1 - (q + 1)) = zpow x (q + 1) := by
    rw [binom_self (q + 1)]
    have h0 : q + 1 - (q + 1) = 0 := by omega
    rw [h0, zpow]
    ext <;> simp
  rw [hbot, htop]
  have hsum := zcongr_add (zcongr_refl ((q + 1 : Nat) : Int) (zpow y (q + 1)))
                 (zcongr_add hmid (zcongr_refl ((q + 1 : Nat) : Int) (zpow x (q + 1))))
  have heq : zpow y (q + 1) + (0 + zpow x (q + 1)) = zpow x (q + 1) + zpow y (q + 1) := by
    ext <;> simp <;> grind
  rw [heq] at hsum
  exact hsum

-- =========================================================================
-- 3. FERMAT'S LITTLE THEOREM & SECOND SUPPLEMENT OF QUADRATIC RECIPROCITY
-- =========================================================================

/-- Fermat's Little Theorem (additive form): `p ∣ (n^p - n)` for all `n : Nat`. -/
theorem fermat_nat {p : Nat} (hp : IsPrimeNat p) (n : Nat) :
    (p : Int) ∣ (ipow (n : Int) p - (n : Int)) := by
  induction n with
  | zero =>
    have hp1 : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.1; omega⟩
    rcases hp1 with ⟨q, rfl⟩
    simp only [ipow]
    exact ⟨0, by simp⟩
  | succ n ihn =>
    have hfr := (frobenius_zgauss hp (ZGauss.ofInt (n : Int)) 1).1
    have h1 : ZGauss.ofInt (n : Int) + 1 = ZGauss.ofInt ((n + 1 : Nat) : Int) := by
      ext <;> simp <;> omega
    rw [h1, zpow_ofInt, zpow_ofInt] at hfr
    have hpow1 : zpow (1 : ZGauss) p = 1 := by
      have : ∀ k : Nat, zpow (1 : ZGauss) k = 1 := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => simp only [zpow, ihk]; ext <;> simp
      exact this p
    rw [hpow1] at hfr
    simp only [ZGauss.add_re, ZGauss.ofInt_re, ZGauss.one_re] at hfr
    rcases hfr with ⟨k1, hk1⟩
    rcases ihn with ⟨k2, hk2⟩
    refine ⟨k1 + k2, ?_⟩
    grind

/-- Fermat's Little Theorem (multiplicative form on `Int`): if `p ∤ a`, then `p ∣ (a^(p-1) - 1)`. -/
theorem fermat_int {p : Nat} {a : Int} (hp : IsPrimeNat p) (ha : ¬((p : Int) ∣ a)) :
    (p : Int) ∣ (ipow a (p - 1) - 1) := by
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  let r : Nat := (a % (p : Int)).toNat
  have hr_eq : (r : Int) = a % (p : Int) := by
    have := Int.emod_nonneg a (by omega : (p : Int) ≠ 0)
    dsimp [r]; omega
  have ha_congr : (p : Int) ∣ (a - (r : Int)) := by
    refine ⟨a / (p : Int), ?_⟩
    have := Int.mul_ediv_add_emod a (p : Int)
    omega
  have hpow_congr : ∀ k : Nat, (p : Int) ∣ (ipow a k - ipow (r : Int) k) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp [ipow]⟩
    | succ k ihk =>
      rcases ha_congr with ⟨c1, hc1⟩
      rcases ihk with ⟨c2, hc2⟩
      refine ⟨c1 * ipow a k + (r : Int) * c2, ?_⟩
      simp only [ipow]; grind
  have hf := fermat_nat hp r
  have hp_sub : p = (p - 1) + 1 := by have := hp.1; omega
  have hfp : (p : Int) ∣ (ipow a p - a) := by
    rcases hpow_congr p with ⟨c1, hc1⟩
    rcases hf with ⟨c2, hc2⟩
    rcases ha_congr with ⟨c3, hc3⟩
    exact ⟨c1 + c2 - c3, by grind⟩
  have hfac : ipow a p - a = a * (ipow a (p - 1) - 1) := by
    have hp_eq : ipow a p = a * ipow a (p - 1) := by rw [hp_sub]; rfl
    rw [hp_eq]; grind
  rw [hfac] at hfp
  rcases prime_dvd_mul_int hp hfp with hpa | hpm1
  · exact absurd hpa ha
  · exact hpm1

/-- Periodicity of powers of `i`: `i^k = i^(k % 4)`. -/
theorem zpow_I_mod4 (k : Nat) : zpow ZGauss.I k = zpow ZGauss.I (k % 4) := by
  have hI4 : zpow ZGauss.I 4 = 1 := by decide
  have h4q : ∀ q : Nat, zpow ZGauss.I (4 * q) = 1 := by
    intro q
    induction q with
    | zero => rfl
    | succ q ihq =>
      have : 4 * (q + 1) = 4 + 4 * q := by omega
      rw [this, zpow_add, hI4, ihq]
      ext <;> simp
  have hdiv : k = 4 * (k / 4) + k % 4 := by omega
  have heq : zpow ZGauss.I k = zpow ZGauss.I (4 * (k / 4) + k % 4) := congrArg (zpow ZGauss.I) hdiv
  rw [heq, zpow_add, h4q (k / 4)]
  ext <;> simp

/-- **SECOND SUPPLEMENT OF QUADRATIC RECIPROCITY:**
    If `p` is an odd prime and `p ∣ (a^2 - 2*b^2)` with `p ∤ b`, then `p ≡ 1 or 7 (mod 8)`. -/
theorem second_supplement_qr2 {p : Nat} {a b : Int}
    (hp : IsPrimeNat p) (hp_odd : p % 2 = 1)
    (hnb : ¬((p : Int) ∣ b)) (hd : (p : Int) ∣ (a * a - 2 * b * b)) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hna : ¬((p : Int) ∣ a) := by
    intro ha
    have h2bb : (p : Int) ∣ (2 * (b * b)) := by
      rcases ha with ⟨ka, hka⟩
      rcases hd with ⟨kd, hkd⟩
      exact ⟨(p : Int) * ka * ka - kd, by grind⟩
    rcases prime_dvd_mul_int hp h2bb with hp2 | hpbb
    · have : p ∣ 2 := Int.ofNat_dvd.mp hp2
      have hle := Nat.le_of_dvd (by decide : 0 < 2) this
      omega
    · rcases prime_dvd_mul_int hp hpbb with hpb | hpb <;> exact hnb hpb
  let m : Nat := (p - 1) / 2
  have hpm : p = 2 * m + 1 := by dsimp [m]; omega
  -- Step 1: `2^m ≡ 1 (mod p)` from `a^(2m) ≡ 2^m * b^(2m)` and Fermat's Little Theorem
  have hpow_m : ∀ k : Nat, (p : Int) ∣ (ipow (a * a) k - ipow (2 * (b * b)) k) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp [ipow]⟩
    | succ k ihk =>
      rcases hd with ⟨c1, hc1⟩
      rcases ihk with ⟨c2, hc2⟩
      refine ⟨c1 * ipow (a * a) k + (2 * (b * b)) * c2, ?_⟩
      simp only [ipow]; grind
  have hipow_mul : ∀ u v : Int, ∀ k : Nat, ipow (u * v) k = ipow u k * ipow v k := by
    intro u v k
    induction k with
    | zero => simp [ipow]
    | succ k ihk => simp only [ipow, ihk]; grind
  have hipow_sq : ∀ u : Int, ∀ k : Nat, ipow (u * u) k = ipow u (2 * k) := by
    intro u k
    induction k with
    | zero => simp [ipow]
    | succ k ihk =>
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this]; simp only [ipow, ihk]; grind
  have h2m_b : (p : Int) ∣ (ipow a (2 * m) - ipow 2 m * ipow b (2 * m)) := by
    have h0 := hpow_m m
    rw [hipow_sq a m, hipow_mul 2 (b * b) m, hipow_sq b m] at h0
    exact h0
  have hfa : (p : Int) ∣ (ipow a (2 * m) - 1) := by
    have := fermat_int hp hna
    have h2m : p - 1 = 2 * m := by omega
    rwa [h2m] at this
  have hfb : (p : Int) ∣ (ipow b (2 * m) - 1) := by
    have := fermat_int hp hnb
    have h2m : p - 1 = 2 * m := by omega
    rwa [h2m] at this
  have h2m_one : (p : Int) ∣ (ipow 2 m - 1) := by
    rcases h2m_b with ⟨c1, hc1⟩
    rcases hfa with ⟨c2, hc2⟩
    rcases hfb with ⟨c3, hc3⟩
    exact ⟨c2 - c1 - ipow 2 m * c3, by grind⟩
  -- Step 2: Compute `(1 + i)^p` two ways modulo `p` in `Z[i]`
  have hway1 : zcongr (p : Int) (zpow (1 + ZGauss.I) p) (1 + zpow ZGauss.I p) := by
    have hfr := frobenius_zgauss hp 1 ZGauss.I
    have h1p : zpow (1 : ZGauss) p = 1 := by
      have : ∀ k : Nat, zpow (1 : ZGauss) k = 1 := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => simp only [zpow, ihk]; ext <;> simp
      exact this p
    rwa [h1p] at hfr
  have hway2_exact : zpow (1 + ZGauss.I) p = (1 + ZGauss.I) * ZGauss.ofInt (ipow 2 m) * zpow ZGauss.I m := by
    have hsq : zpow (1 + ZGauss.I) 2 = ZGauss.ofInt 2 * ZGauss.I := by decide
    have hpow2k : ∀ k : Nat, zpow (1 + ZGauss.I) (2 * k) = ZGauss.ofInt (ipow 2 k) * zpow ZGauss.I k := by
      intro k
      induction k with
      | zero => ext <;> simp [zpow, ipow]
      | succ k ihk =>
        have : 2 * (k + 1) = 2 + 2 * k := by omega
        rw [this, zpow_add, hsq, ihk]
        simp only [ipow, zpow]
        ext <;> simp <;> grind
    have hp_eq : p = 1 + 2 * m := by omega
    rw [hp_eq, zpow_add, hpow2k m]
    have h1 : zpow (1 + ZGauss.I) 1 = 1 + ZGauss.I := by ext <;> simp [zpow]
    rw [h1]
    ext <;> simp <;> grind
  have hway2 : zcongr (p : Int) (zpow (1 + ZGauss.I) p) ((1 + ZGauss.I) * zpow ZGauss.I m) := by
    rw [hway2_exact]
    have h2c : zcongr (p : Int) (ZGauss.ofInt (ipow 2 m)) 1 := ⟨h2m_one, ⟨0, by simp⟩⟩
    have hc1 := zcongr_mul (zcongr_refl (p : Int) (1 + ZGauss.I)) h2c
    have hc2 := zcongr_mul hc1 (zcongr_refl (p : Int) (zpow ZGauss.I m))
    have hsimp : (1 + ZGauss.I) * 1 * zpow ZGauss.I m = (1 + ZGauss.I) * zpow ZGauss.I m := by
      ext <;> simp
    rwa [hsimp] at hc2
  have hcmp : zcongr (p : Int) (1 + zpow ZGauss.I p) ((1 + ZGauss.I) * zpow ZGauss.I m) :=
    zcongr_trans (zcongr_symm hway1) hway2
  -- Step 3: Case split on `p % 8 ∈ {1, 3, 5, 7}`
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hmod8 with h1 | h3 | h5 | h7
  · exact Or.inl h1
  · exfalso
    have hp4 : p % 4 = 3 := by omega
    have hm4 : m % 4 = 1 := by omega
    rw [zpow_I_mod4 p, hp4, zpow_I_mod4 m, hm4] at hcmp
    have hre : (p : Int) ∣ 2 := by
      have := hcmp.1
      simpa [zpow, ZGauss.I] using this
    have hp2 : p ∣ 2 := Int.ofNat_dvd.mp hre
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hp2
    omega
  · exfalso
    have hp4 : p % 4 = 1 := by omega
    have hm4 : m % 4 = 2 := by omega
    rw [zpow_I_mod4 p, hp4, zpow_I_mod4 m, hm4] at hcmp
    have hre : (p : Int) ∣ 2 := by
      have := hcmp.1
      simpa [zpow, ZGauss.I] using this
    have hp2 : p ∣ 2 := Int.ofNat_dvd.mp hre
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hp2
    omega
  · exact Or.inr h7

-- =========================================================================
-- 4. UNCONDITIONAL `8 ∣ L`, `24 ∣ L`, `120 ∣ L`, AND CORNER PRIME `p ≡ ±1 (mod 8)`
-- =========================================================================

/-- If an odd positive `N : Nat` has every prime divisor `≡ ±1 (mod 8)`,
    then `N ≡ ±1 (mod 8)`. -/
theorem odd_nat_mod8_of_primes :
    ∀ N : Nat, 0 < N → (∀ p : Nat, IsPrimeNat p → p ∣ N → p % 8 = 1 ∨ p % 8 = 7) →
    N % 8 = 1 ∨ N % 8 = 7 := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro hpos hprimes
    by_cases h1 : N = 1
    · subst h1; exact Or.inl rfl
    · have hN2 : 2 ≤ N := by omega
      rcases exists_prime_dvd N hN2 with ⟨p, hp, hpd⟩
      have hp8 : p % 8 = 1 ∨ p % 8 = 7 := hprimes p hp hpd
      rcases hpd with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        by_cases hq0 : q = 0
        · subst hq0; omega
        · omega
      have hq_lt : q < N := by
        have hp2 := hp.1
        have haux : q < p * q := by
          have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
          omega
        omega
      have hq8 : q % 8 = 1 ∨ q % 8 = 7 :=
        ih q hq_lt hq_pos (fun r hr hrq => hprimes r hr (Nat.dvd_trans hrq ⟨p, by rw [Nat.mul_comm]; exact hq⟩))
      rw [hq]
      have hpq : (p * q) % 8 = ((p % 8) * (q % 8)) % 8 := Nat.mul_mod p q 8
      rw [hpq]
      rcases hp8 with hp8 | hp8 <;> rcases hq8 with hq8 | hq8 <;> simp [hp8, hq8]

/-- Swap the `X` and `Y` coordinates of a `FourCornerInt` (preserving `L`). -/
private def swapXY (P : FourCornerInt) : FourCornerInt where
  X := P.Y
  Y := P.X
  L := P.L
  A0 := P.A0
  A1 := P.A2
  A2 := P.A1
  A3 := P.A3
  L_pos := P.L_pos
  A0_pos := P.A0_pos
  A1_pos := P.A2_pos
  A2_pos := P.A1_pos
  A3_pos := P.A3_pos
  h0 := by have := P.h0; grind
  h1 := by have := P.h2; grind
  h2 := by have := P.h1; grind
  h3 := by have := P.h3; grind
  prim := fun d hY hX hL => P.prim d hX hY hL

private theorem eight_div_L_of_X_odd (P : FourCornerInt) (hX : P.X % 2 = 1) : P.L % 8 = 0 := by
  have hdiag1 : P.X ≠ P.Y := no_point_on_main_diagonal P
  have hdiag2 : P.X + P.Y ≠ P.L := no_point_on_anti_diagonal P
  have ⟨hY4, hL4, _, _, _, _, _⟩ := P.dyadic_normalization_step1 hX
  let M : Int := (P.X - P.Y) * (P.X + P.Y - P.L)
  have hM_ne : M ≠ 0 := by
    dsimp [M]
    intro h0
    rcases Int.mul_eq_zero.mp h0 with h1 | h2
    · exact hdiag1 (by omega)
    · exact hdiag2 (by omega)
  have hM_odd : M % 2 = 1 := by
    dsimp [M]
    have q1 : P.X - P.Y = 2 * ((P.X - P.Y) / 2) + 1 := by omega
    have q2 : P.X + P.Y - P.L = 2 * ((P.X + P.Y - P.L) / 2) + 1 := by omega
    have : (P.X - P.Y) * (P.X + P.Y - P.L)
        = 2 * (2 * ((P.X - P.Y)/2) * ((P.X + P.Y - P.L)/2) + (P.X - P.Y)/2 + (P.X + P.Y - P.L)/2) + 1 := by grind
    omega
  have hN_pos : 0 < M.natAbs := by omega
  have hN_primes : ∀ p : Nat, IsPrimeNat p → p ∣ M.natAbs → p % 8 = 1 ∨ p % 8 = 7 := by
    intro p hp hpN
    have hpM : (p : Int) ∣ M := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hpN)
    have hp_odd : p % 2 = 1 := by
      by_cases hpe : p % 2 = 0
      · exfalso
        have h2p : (2 : Int) ∣ (p : Int) := ⟨(p / 2 : Int), by omega⟩
        have h2M : (2 : Int) ∣ M := Int.dvd_trans h2p hpM
        omega
      · omega
    have hp_split : (p : Int) ∣ (P.X - P.Y) ∨ (p : Int) ∣ (P.X + P.Y - P.L) :=
      prime_dvd_mul_int hp hpM
    have hp_gt1 : (1 : Int) < (p : Int) := by have := hp.1; omega
    obtain ⟨a, b, hnb, hqr⟩ := P.diag_divisor_qr2 hp_gt1 hp_split
    exact second_supplement_qr2 hp hp_odd hnb hqr
  have hN8 : M.natAbs % 8 = 1 ∨ M.natAbs % 8 = 7 := odd_nat_mod8_of_primes M.natAbs hN_pos hN_primes
  have hM8 : M % 8 = 1 ∨ M % 8 = 7 := by
    have hsign : M = (M.natAbs : Int) ∨ M = -(M.natAbs : Int) := by
      cases M with
      | ofNat k => left; rfl
      | negSucc k => right; omega
    rcases hsign with hpos | hneg
    · rw [hpos]; omega
    · rw [hneg]; omega
  exact P.eight_div_L_of_diag_mod8 hX hM8

/-- **UNCONDITIONAL `8 ∣ L` (Lemma 2.2):**
    Every primitive integer four-corner point satisfies `8 ∣ L` with ZERO extra assumptions! -/
theorem eight_div_L (P : FourCornerInt) : P.L % 8 = 0 := by
  rcases P.parity_basic.2 with ⟨hX, _⟩ | ⟨_, hY⟩
  · exact eight_div_L_of_X_odd P hX
  · exact eight_div_L_of_X_odd (swapXY P) hY

/-- **UNCONDITIONAL `24 ∣ L`:** Every primitive integer four-corner point satisfies `24 ∣ L`. -/
theorem twenty_four_div_L (P : FourCornerInt) : P.L % 24 = 0 := by
  have h8 := eight_div_L P
  have h3 := P.three_div_L
  omega

/-- **UNCONDITIONAL Corner-Content Congruence (Lemma 2.2):**
    Every odd prime `p` dividing both `X` and `Y` satisfies `p ≡ 1 or 7 (mod 8)`. -/
theorem corner0_prime_mod8 (P : FourCornerInt) {p : Nat}
    (hp : IsPrimeNat p) (hp_odd : p % 2 = 1)
    (hX : (p : Int) ∣ P.X) (hY : (p : Int) ∣ P.Y) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have hp1 : (1 : Int) < (p : Int) := by have := hp.1; omega
  obtain ⟨hnL, hqr⟩ := P.corner0_divisor_qr2 hp1 hX hY
  exact second_supplement_qr2 hp hp_odd hnL hqr

/-- **UNCONDITIONAL `120 ∣ L` (Theorem 1.2 Corollary):**
    Whenever `leg5(m0 * m3) = +1`, we unconditionally obtain `120 ∣ L`! -/
theorem forced_120_div_L_unconditional (G : GaussianModel)
    (h5pos : leg5 (G.m0 * G.m3) = 1) : G.L % 120 = 0 :=
  forced_120_div_L G (eight_div_L G.toFourCornerInt) h5pos

end FourCornerV2
