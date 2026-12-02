import A362732Lean.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
Copyright (c) 2026 Formalization of OEIS A362732.
Released under Apache 2.0 license.

# Lemma 3: Base-`p` carries, `multiplicity p (c u)`, and multi-term addition carries
-/

set_option linter.style.header false
set_option linter.style.longLine false

namespace A362732

open Finset

def dig (p u t : ℕ) : ℕ :=
  (u / p ^ t) % p

lemma dig_lt {p : ℕ} (hp : 0 < p) (u t : ℕ) : dig p u t < p :=
  Nat.mod_lt _ hp

lemma mod_pow_succ_eq (p u t : ℕ) (hp : 0 < p) :
    u % p ^ (t + 1) = p ^ t * dig p u t + u % p ^ t := by
  have hpt_pos : 0 < p ^ t := pow_pos hp t
  have hq := Nat.div_add_mod (u / p ^ t) p
  have heq : p ^ t * (u / p ^ t) + u % p ^ t =
      (p ^ t * p) * ((u / p ^ t) / p) + (p ^ t * ((u / p ^ t) % p) + u % p ^ t) := by
    calc
      p ^ t * (u / p ^ t) + u % p ^ t
          = p ^ t * (p * ((u / p ^ t) / p) + (u / p ^ t) % p) + u % p ^ t := by rw [hq]
      _ = (p ^ t * p) * ((u / p ^ t) / p) + (p ^ t * ((u / p ^ t) % p) + u % p ^ t) := by ring
  have hrem_lt : p ^ t * ((u / p ^ t) % p) + u % p ^ t < p ^ t * p := by
    have h1' : (u / p ^ t) % p ≤ p - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hp)
    have h2' : u % p ^ t < p ^ t := Nat.mod_lt _ hpt_pos
    calc
      p ^ t * ((u / p ^ t) % p) + u % p ^ t
          ≤ p ^ t * (p - 1) + (p ^ t - 1) := by gcongr; omega
      _ < p ^ t * (p - 1) + p ^ t := by omega
      _ = p ^ t * p := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        have : p ^ t ≤ p ^ t * p := Nat.le_mul_of_pos_right _ hp
        omega
  have hdiv : u = p ^ t * (u / p ^ t) + u % p ^ t := (Nat.div_add_mod u (p ^ t)).symm
  conv_lhs => rw [pow_succ, hdiv, heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  rfl

lemma dig_mul_pow (p k u t : ℕ) (hp : 0 < p) :
    dig p (p ^ k * u) t = if t < k then 0 else dig p u (t - k) := by
  dsimp [dig]
  split_ifs with hlt
  · have hmod : p ∣ (p ^ k * u) / p ^ t := by
      have hk : p ^ k = p ^ t * p ^ (k - t) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
      rw [hk, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp t)]
      exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) u
    exact Nat.mod_eq_zero_of_dvd hmod
  · have hge : k ≤ t := not_lt.mp hlt
    have ht : p ^ t = p ^ k * p ^ (t - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hge]
    rw [ht, Nat.mul_div_mul_left _ _ (pow_pos hp k)]

lemma dig_zero_of_ge {p u t : ℕ} (_hp : 1 < p) (hu : u < p ^ t) : dig p u t = 0 := by
  dsimp [dig]
  rw [Nat.div_eq_of_lt hu, Nat.zero_mod]

lemma dig_zero_pos_of_not_dvd {p u : ℕ} (_hp : p.Prime) (hu : ¬ p ∣ u) : 1 ≤ dig p u 0 := by
  dsimp [dig]
  simp only [pow_zero, Nat.div_one]
  exact Nat.pos_of_ne_zero (fun h0 => hu (Nat.dvd_of_mod_eq_zero h0))

lemma dig_mul_pow_eq_zero_of_lt {p k u t : ℕ} (hp : 0 < p) (ht : t < k) :
    dig p (p ^ k * u) t = 0 := by
  rw [dig_mul_pow p k u t hp]
  split_ifs
  rfl

lemma dig_mul_pow_at {p k u : ℕ} (hp : 0 < p) :
    dig p (p ^ k * u) k = dig p u 0 := by
  rw [dig_mul_pow p k u k hp]
  split_ifs with h
  · omega
  · simp

def carry3 (p u t : ℕ) : ℕ :=
  (3 * (u % p ^ (t + 1))) / p ^ (t + 1)

lemma three_mul_div_pow_sub (p u k : ℕ) (hp : 0 < p) :
    (3 * u) / p ^ k - 3 * (u / p ^ k) = (3 * (u % p ^ k)) / p ^ k := by
  have hpk : 0 < p ^ k := pow_pos hp k
  have hu : u = p ^ k * (u / p ^ k) + u % p ^ k := (Nat.div_add_mod u (p ^ k)).symm
  have h3u : 3 * u = p ^ k * (3 * (u / p ^ k)) + 3 * (u % p ^ k) := by
    conv_lhs => rw [hu]
    ring
  conv_lhs => rw [h3u, Nat.mul_add_div hpk]
  exact Nat.add_sub_cancel_left _ _

lemma three_mul_div_le (p u k : ℕ) (hp : 0 < p) :
    3 * (u / p ^ k) ≤ (3 * u) / p ^ k := by
  have hpk : 0 < p ^ k := pow_pos hp k
  have hu : u = p ^ k * (u / p ^ k) + u % p ^ k := (Nat.div_add_mod u (p ^ k)).symm
  have h3u : 3 * u = p ^ k * (3 * (u / p ^ k)) + 3 * (u % p ^ k) := by
    conv_lhs => rw [hu]
    ring
  conv_rhs => rw [h3u, Nat.mul_add_div hpk]
  exact Nat.le_add_right _ _

lemma multiplicity_c_eq_sum_carry3 (p u B : ℕ) (hp : p.Prime) (hB : 3 * u < p ^ (B + 1)) :
    multiplicity p (c u) = ∑ t ∈ Finset.range B, carry3 p u t := by
  have : Fact p.Prime := ⟨hp⟩
  have hlog3u : Nat.log p (3 * u) < B + 1 := by
    by_cases hu0 : 3 * u = 0
    · rw [hu0]; simp
    · exact Nat.log_lt_of_lt_pow hu0 hB
  have hlogu : Nat.log p u < B + 1 := by
    by_cases hu0 : u = 0
    · rw [hu0]; simp
    · exact Nat.log_lt_of_lt_pow hu0 (lt_of_le_of_lt (by omega) hB)
  have hleg1 := multiplicity_factorial (p := p) hlog3u
  have hleg2 := multiplicity_factorial (p := p) hlogu
  have hmul_c : multiplicity p (c u) + 3 * multiplicity p u.factorial =
      multiplicity p (3 * u).factorial := by
    have hmul_eq : c u * u.factorial ^ 3 = (3 * u).factorial := c_mul_factorial_cube u
    have hp_prime : Prime p := Nat.prime_iff.mp hp
    have hfin_3u : FiniteMultiplicity p (3 * u).factorial :=
      Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.factorial_pos (3 * u)⟩
    have hfin_u3 : FiniteMultiplicity p (u.factorial ^ 3) :=
      Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, pow_pos (Nat.factorial_pos u) 3⟩
    have hfin_u : FiniteMultiplicity p u.factorial :=
      Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.factorial_pos u⟩
    have h1 : multiplicity p (c u * u.factorial ^ 3) =
        multiplicity p (c u) + multiplicity p (u.factorial ^ 3) :=
      multiplicity_mul hp_prime (by rwa [hmul_eq])
    have h2 : multiplicity p (u.factorial ^ 3) = 3 * multiplicity p u.factorial := by
      have hfin_u2 : FiniteMultiplicity p (u.factorial ^ 2) :=
        Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, pow_pos (Nat.factorial_pos u) 2⟩
      have hsq : multiplicity p (u.factorial * u.factorial) =
          multiplicity p u.factorial + multiplicity p u.factorial :=
        multiplicity_mul hp_prime (by rw [← pow_two]; exact hfin_u2)
      have hcb : multiplicity p (u.factorial * u.factorial ^ 2) =
          multiplicity p u.factorial + multiplicity p (u.factorial ^ 2) :=
        multiplicity_mul hp_prime (by rw [← pow_succ']; exact hfin_u3)
      have hcub : u.factorial * u.factorial ^ 2 = u.factorial ^ 3 := by ring
      rw [← pow_two] at hsq
      rw [hcub] at hcb
      omega
    rw [hmul_eq, h2] at h1
    omega
  have hdiff : multiplicity p (c u) = multiplicity p (3 * u).factorial - 3 * multiplicity p u.factorial := by
    omega
  rw [hdiff, hleg1, hleg2, Finset.mul_sum]
  have hIco : ∀ f : ℕ → ℕ, (∑ t ∈ Finset.Ico 1 (B + 1), f t) = ∑ t ∈ Finset.range B, f (t + 1) := by
    intro f
    refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_Ico] at ht
      rw [Finset.mem_range]
      omega
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_Ico] at ht₁ ht₂
      omega
    · intro s hs
      rw [Finset.mem_range] at hs
      refine ⟨s + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      rw [Finset.mem_Ico] at ht
      congr 1
      omega
  rw [hIco (fun t => (3 * u) / p ^ t), hIco (fun t => 3 * (u / p ^ t))]
  have hsub_sum : (∑ t ∈ Finset.range B, (3 * u) / p ^ (t + 1)) -
      (∑ t ∈ Finset.range B, 3 * (u / p ^ (t + 1))) =
      ∑ t ∈ Finset.range B, ((3 * u) / p ^ (t + 1) - 3 * (u / p ^ (t + 1))) := by
    clear hdiff hmul_c hleg1 hleg2 hlog3u hlogu hB hIco
    induction B with
    | zero => simp
    | succ B ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hle1 : 3 * (u / p ^ (B + 1)) ≤ (3 * u) / p ^ (B + 1) := three_mul_div_le p u (B + 1) hp.pos
      have hle2 : ∑ t ∈ Finset.range B, 3 * (u / p ^ (t + 1)) ≤
          ∑ t ∈ Finset.range B, (3 * u) / p ^ (t + 1) :=
        Finset.sum_le_sum (fun t _ => three_mul_div_le p u (t + 1) hp.pos)
      omega
  rw [hsub_sum]
  apply Finset.sum_congr rfl
  intro t _
  exact three_mul_div_pow_sub p u (t + 1) hp.pos

lemma one_le_carry3_of_dig {p u t : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : (p - 1) / 2 ≤ dig p u t) : 1 ≤ carry3 p u t := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  rcases hp_odd with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hdiv2 : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hdiv2] at hd
  have hmod : (2 * k + 1) ^ t * dig (2 * k + 1) u t ≤ u % (2 * k + 1) ^ (t + 1) := by
    rw [mod_pow_succ_eq _ u t (by omega)]
    exact Nat.le_add_right _ _
  have h3mod : (2 * k + 1) ^ (t + 1) ≤ 3 * (u % (2 * k + 1) ^ (t + 1)) := by
    calc
      (2 * k + 1) ^ (t + 1) = (2 * k + 1) ^ t * (2 * k + 1) := pow_succ _ t
      _ ≤ (2 * k + 1) ^ t * (3 * k) := by
        apply Nat.mul_le_mul_left
        omega
      _ ≤ (2 * k + 1) ^ t * (3 * dig (2 * k + 1) u t) := by
        gcongr
      _ = 3 * ((2 * k + 1) ^ t * dig (2 * k + 1) u t) := by ring
      _ ≤ 3 * (u % (2 * k + 1) ^ (t + 1)) := by
        gcongr
  dsimp [carry3]
  exact Nat.div_pos h3mod (pow_pos (by omega) _)

lemma carry3_three_eq_dig (u t : ℕ) : carry3 3 u t = dig 3 u t := by
  dsimp [carry3]
  rw [pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 3), ← pow_succ']
  have hmod := mod_pow_succ_eq 3 u t (by decide : 0 < 3)
  have hpt : 0 < 3 ^ t := pow_pos (by decide) t
  have hlt : u % 3 ^ t < 3 ^ t := Nat.mod_lt u hpt
  rw [hmod, Nat.mul_add_div hpt, Nat.div_eq_of_lt hlt, add_zero]

lemma multiplicity_three_c_pos {u : ℕ} (hu : 1 ≤ u) : 1 ≤ multiplicity 3 (c u) := by
  let B := 3 * u + 1
  have hB : 3 * u < 3 ^ (B + 1) := by
    have hpow : 3 * u < 3 ^ (3 * u) := Nat.lt_pow_self (by decide : 1 < 3)
    exact lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by decide) (by omega))
  rw [multiplicity_c_eq_sum_carry3 3 u B (by decide) hB]
  simp_rw [carry3_three_eq_dig]
  by_contra hlt
  have hzero : ∑ t ∈ Finset.range B, dig 3 u t = 0 := by omega
  have hdig0 : ∀ t < B, dig 3 u t = 0 := by
    intro t ht
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)).trans hzero.le)
  have hmod0 : ∀ k ≤ B, u % 3 ^ k = 0 := by
    intro k hk
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      rw [mod_pow_succ_eq 3 u k (by decide), hdig0 k (by omega), ih (by omega)]
      simp
  have huB : u < 3 ^ B := lt_of_le_of_lt (by omega) (Nat.lt_pow_self (by decide : 1 < 3))
  have hmodB := hmod0 B le_rfl
  rw [Nat.mod_eq_of_lt huB] at hmodB
  omega

def sumCarry (p : ℕ) {M : ℕ} (T : Fin M → ℕ) (t : ℕ) : ℕ :=
  (∑ i : Fin M, T i % p ^ t) / p ^ t

lemma sumCarry_zero (p : ℕ) {M : ℕ} (T : Fin M → ℕ) : sumCarry p T 0 = 0 := by
  simp [sumCarry, Nat.mod_one]

lemma sumCarry_eq_zero_of_dvd {p M : ℕ} (T : Fin M → ℕ) {t₀ : ℕ} (hdvd : ∀ i, p ^ t₀ ∣ T i) :
    sumCarry p T t₀ = 0 := by
  dsimp [sumCarry]
  have hsum : ∑ i : Fin M, T i % p ^ t₀ = 0 :=
    Finset.sum_eq_zero (fun i _ => Nat.mod_eq_zero_of_dvd (hdvd i))
  rw [hsum, Nat.zero_div]

lemma mul_sumCarry_succ {p M r : ℕ} (hp : 0 < p) (T : Fin M → ℕ) (hsum : p ^ r ∣ ∑ i, T i)
    {t : ℕ} (ht : t < r) :
    p * sumCarry p T (t + 1) = (∑ i, dig p (T i) t) + sumCarry p T t := by
  have hdvd_succ : p ^ (t + 1) ∣ ∑ i, T i :=
    (Nat.pow_dvd_pow p (by omega : t + 1 ≤ r)).trans hsum
  have hsplit : ∑ i : Fin M, T i =
      p ^ (t + 1) * (∑ i, T i / p ^ (t + 1)) + ∑ i, T i % p ^ (t + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (Nat.div_add_mod (T i) (p ^ (t + 1))).symm
  have hdvd_mod : p ^ (t + 1) ∣ ∑ i, T i % p ^ (t + 1) := by
    have h1 : p ^ (t + 1) ∣ p ^ (t + 1) * ∑ i, T i / p ^ (t + 1) := dvd_mul_right _ _
    have h2 : ∑ i, T i % p ^ (t + 1) = ∑ i, T i - p ^ (t + 1) * ∑ i, T i / p ^ (t + 1) := by
      omega
    rw [h2]
    exact Nat.dvd_sub hdvd_succ h1
  have hpt : 0 < p ^ t := pow_pos hp t
  have hmod_eq : ∑ i, T i % p ^ (t + 1) = p ^ t * (∑ i, dig p (T i) t) + ∑ i, T i % p ^ t := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact mod_pow_succ_eq p (T i) t hp
  have hd_step : p * sumCarry p T (t + 1) = (p ^ (t + 1) * sumCarry p T (t + 1)) / p ^ t := by
    have hmul_pt : p ^ (t + 1) * sumCarry p T (t + 1) = (p * sumCarry p T (t + 1)) * p ^ t := by
      rw [pow_succ]; ring
    rw [hmul_pt, Nat.mul_div_cancel _ hpt]
  calc
    p * sumCarry p T (t + 1)
        = (p ^ (t + 1) * sumCarry p T (t + 1)) / p ^ t := hd_step
    _ = (∑ i, T i % p ^ (t + 1)) / p ^ t := by
          dsimp [sumCarry]
          rw [Nat.mul_div_cancel' hdvd_mod]
    _ = (p ^ t * (∑ i, dig p (T i) t) + ∑ i, T i % p ^ t) / p ^ t := by
          rw [hmod_eq]
    _ = (∑ i, dig p (T i) t) + sumCarry p T t := by
          rw [Nat.mul_add_div hpt]
          rfl

lemma two_term_carries_extract {p M r t₀ t₁ : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (T : Fin M → ℕ) (hsum : p ^ r ∣ ∑ i, T i)
    (ht01 : t₀ ≤ t₁) (ht1r : t₁ ≤ r)
    (i₁ i₂ : Fin M) (hne : i₁ ≠ i₂)
    (u₁ u₂ : ℕ) (hT1 : T i₁ = p ^ t₀ * u₁) (hT2 : T i₂ = p ^ t₀ * u₂)
    (hu1 : ¬ p ∣ u₁) (hu2 : ¬ p ∣ u₂)
    (hdvd_all : ∀ i, p ^ t₀ ∣ T i)
    (hdvd_other : ∀ i, i ≠ i₁ → i ≠ i₂ → p ^ t₁ ∣ T i) :
    (t₁ - t₀ ≤ multiplicity p (c u₁) + multiplicity p (c u₂)) ∧
      (p = 3 → t₀ < t₁ → 2 * (t₁ - t₀) + 1 ≤ multiplicity 3 (c u₁) + multiplicity 3 (c u₂)) := by
  have hcarry : ∀ t, t₀ ≤ t → t ≤ t₁ →
      (t = t₀ → sumCarry p T t = 0) ∧
      (t₀ < t → sumCarry p T t = 1) ∧
      (t < t₁ → (t = t₀ → dig p (T i₁) t + dig p (T i₂) t = p) ∧
        (t₀ < t → dig p (T i₁) t + dig p (T i₂) t = p - 1)) := by
    intro t ht0 ht1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht0
    clear ht0
    induction k with
    | zero =>
      rw [add_zero]
      refine ⟨fun _ => sumCarry_eq_zero_of_dvd T hdvd_all, fun h => by omega, fun hlt => ?_⟩
      refine ⟨fun _ => ?_, fun h => by omega⟩
      have hmul := mul_sumCarry_succ hp.pos T hsum (by omega : t₀ < r)
      rw [sumCarry_eq_zero_of_dvd T hdvd_all, add_zero] at hmul
      have hdig_other : ∀ i, i ≠ i₁ → i ≠ i₂ → dig p (T i) t₀ = 0 := by
        intro i hi1 hi2
        rcases hdvd_other i hi1 hi2 with ⟨w, hw⟩
        have ht0_lt_t1 : t₀ + 1 ≤ t₁ := hlt
        have hpow : p ^ t₁ = p ^ (t₀ + 1) * p ^ (t₁ - (t₀ + 1)) := by
          rw [← pow_add, Nat.add_sub_cancel' ht0_lt_t1]
        have hdiv : p ^ (t₀ + 1) ∣ T i := by
          rw [hw, hpow, mul_assoc]
          exact dvd_mul_right _ _
        rcases hdiv with ⟨z, hz⟩
        rw [hz]
        exact dig_mul_pow_eq_zero_of_lt hp.pos (Nat.lt_succ_self t₀)
      have hsum_two : ∑ i : Fin M, dig p (T i) t₀ = dig p (T i₁) t₀ + dig p (T i₂) t₀ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
        have hi2_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
        rw [← Finset.add_sum_erase _ _ hi2_mem]
        have hzero : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, dig p (T i) t₀ = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_erase, Finset.mem_erase] at hi
          exact hdig_other i hi.2.1 hi.1
        rw [hzero, add_zero]
      rw [hsum_two] at hmul
      have hd1_pos : 1 ≤ dig p (T i₁) t₀ := by
        rw [hT1, dig_mul_pow_at hp.pos]
        exact dig_zero_pos_of_not_dvd hp hu1
      have hd2_pos : 1 ≤ dig p (T i₂) t₀ := by
        rw [hT2, dig_mul_pow_at hp.pos]
        exact dig_zero_pos_of_not_dvd hp hu2
      have hd1_lt : dig p (T i₁) t₀ < p := dig_lt hp.pos _ _
      have hd2_lt : dig p (T i₂) t₀ < p := dig_lt hp.pos _ _
      have hC_pos : 1 ≤ sumCarry p T (t₀ + 1) := by
        by_contra h0
        have : sumCarry p T (t₀ + 1) = 0 := by omega
        rw [this, mul_zero] at hmul
        omega
      have hC_le : sumCarry p T (t₀ + 1) ≤ 1 := by
        by_contra h2
        have : 2 ≤ sumCarry p T (t₀ + 1) := by omega
        nlinarith
      have hC1 : sumCarry p T (t₀ + 1) = 1 := by omega
      rw [hC1, mul_one] at hmul
      exact hmul.symm
    | succ k ih =>
      have hk_le : t₀ + k ≤ t₁ := by omega
      have ih' := ih hk_le
      have hC_k : sumCarry p T (t₀ + k) = if k = 0 then 0 else 1 := by
        split_ifs with hk0
        · subst hk0; exact ih'.1 rfl
        · exact ih'.2.1 (by omega)
      have hprev_sum : dig p (T i₁) (t₀ + k) + dig p (T i₂) (t₀ + k) =
          if k = 0 then p else p - 1 := by
        split_ifs with hk0
        · subst hk0; exact (ih'.2.2 (by omega)).1 rfl
        · exact (ih'.2.2 (by omega)).2 (by omega)
      have hC_succ : sumCarry p T (t₀ + (k + 1)) = 1 := by
        have hmul := mul_sumCarry_succ hp.pos T hsum (by omega : t₀ + k < r)
        have hdig_other : ∀ i, i ≠ i₁ → i ≠ i₂ → dig p (T i) (t₀ + k) = 0 := by
          intro i hi1 hi2
          rcases hdvd_other i hi1 hi2 with ⟨w, hw⟩
          have hpow : p ^ t₁ = p ^ (t₀ + k + 1) * p ^ (t₁ - (t₀ + k + 1)) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          have hdiv : p ^ (t₀ + k + 1) ∣ T i := by
            rw [hw, hpow, mul_assoc]
            exact dvd_mul_right _ _
          rcases hdiv with ⟨z, hz⟩
          rw [hz]
          exact dig_mul_pow_eq_zero_of_lt hp.pos (Nat.lt_succ_self (t₀ + k))
        have hsum_two : ∑ i : Fin M, dig p (T i) (t₀ + k) =
            dig p (T i₁) (t₀ + k) + dig p (T i₂) (t₀ + k) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
          have hi2_mem : i₂ ∈ Finset.univ.erase i₁ :=
            Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
          rw [← Finset.add_sum_erase _ _ hi2_mem]
          have hzero : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, dig p (T i) (t₀ + k) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            rw [Finset.mem_erase, Finset.mem_erase] at hi
            exact hdig_other i hi.2.1 hi.1
          rw [hzero, add_zero]
        rw [hsum_two, hC_k, hprev_sum] at hmul
        have hp_mul : p * sumCarry p T (t₀ + k + 1) = p * 1 := by
          split_ifs at hmul <;> omega
        rw [← add_assoc t₀ k 1]
        exact Nat.eq_of_mul_eq_mul_left hp.pos hp_mul
      refine ⟨fun h => by omega, fun _ => hC_succ, fun hlt => ⟨fun h => by omega, fun _ => ?_⟩⟩
      have hmul := mul_sumCarry_succ hp.pos T hsum (by omega : t₀ + (k + 1) < r)
      have hdig_other : ∀ i, i ≠ i₁ → i ≠ i₂ → dig p (T i) (t₀ + (k + 1)) = 0 := by
        intro i hi1 hi2
        rcases hdvd_other i hi1 hi2 with ⟨w, hw⟩
        have hpow : p ^ t₁ = p ^ (t₀ + (k + 1) + 1) * p ^ (t₁ - (t₀ + (k + 1) + 1)) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        have hdiv : p ^ (t₀ + (k + 1) + 1) ∣ T i := by
          rw [hw, hpow, mul_assoc]
          exact dvd_mul_right _ _
        rcases hdiv with ⟨z, hz⟩
        rw [hz]
        exact dig_mul_pow_eq_zero_of_lt hp.pos (Nat.lt_succ_self (t₀ + (k + 1)))
      have hsum_two : ∑ i : Fin M, dig p (T i) (t₀ + (k + 1)) =
          dig p (T i₁) (t₀ + (k + 1)) + dig p (T i₂) (t₀ + (k + 1)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
        have hi2_mem : i₂ ∈ Finset.univ.erase i₁ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
        rw [← Finset.add_sum_erase _ _ hi2_mem]
        have hzero : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, dig p (T i) (t₀ + (k + 1)) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_erase, Finset.mem_erase] at hi
          exact hdig_other i hi.2.1 hi.1
        rw [hzero, add_zero]
      rw [hsum_two, hC_succ] at hmul
      have hd1_lt : dig p (T i₁) (t₀ + (k + 1)) < p := dig_lt hp.pos _ _
      have hd2_lt : dig p (T i₂) (t₀ + (k + 1)) < p := dig_lt hp.pos _ _
      have hC_next : sumCarry p T (t₀ + (k + 1) + 1) = 1 := by
        have hpos : 1 ≤ sumCarry p T (t₀ + (k + 1) + 1) := by
          by_contra h0
          have : sumCarry p T (t₀ + (k + 1) + 1) = 0 := by omega
          rw [this, mul_zero] at hmul
          omega
        have hle : sumCarry p T (t₀ + (k + 1) + 1) ≤ 1 := by
          by_contra h2
          have : 2 ≤ sumCarry p T (t₀ + (k + 1) + 1) := by omega
          nlinarith
        omega
      rw [hC_next, mul_one] at hmul
      omega
  let B := 3 * (u₁ + u₂) + (t₁ - t₀) + 2
  have hB1 : 3 * u₁ < p ^ (B + 1) := by
    have hlt1 : 3 * u₁ ≤ B := by omega
    have hltp : B < p ^ B := Nat.lt_pow_self hp.one_lt
    exact lt_of_le_of_lt hlt1 (lt_of_lt_of_le hltp (Nat.pow_le_pow_right hp.pos (by omega)))
  have hB2 : 3 * u₂ < p ^ (B + 1) := by
    have hlt2 : 3 * u₂ ≤ B := by omega
    have hltp : B < p ^ B := Nat.lt_pow_self hp.one_lt
    exact lt_of_le_of_lt hlt2 (lt_of_lt_of_le hltp (Nat.pow_le_pow_right hp.pos (by omega)))
  rw [multiplicity_c_eq_sum_carry3 p u₁ B hp hB1, multiplicity_c_eq_sum_carry3 p u₂ B hp hB2]
  have hsub_range : Finset.range (t₁ - t₀) ⊆ Finset.range B := Finset.range_mono (by omega)
  have hsum_le1 : ∑ j ∈ Finset.range (t₁ - t₀), (carry3 p u₁ j + carry3 p u₂ j) ≤
      (∑ j ∈ Finset.range B, carry3 p u₁ j) + ∑ j ∈ Finset.range B, carry3 p u₂ j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum_of_subset hsub_range
  have hge_one : ∀ j ∈ Finset.range (t₁ - t₀), 1 ≤ carry3 p u₁ j + carry3 p u₂ j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hc := hcarry (t₀ + j) (by omega) (by omega)
    have hdig_sum : p - 1 ≤ dig p u₁ j + dig p u₂ j := by
      have hd1 : dig p (T i₁) (t₀ + j) = dig p u₁ j := by
        rw [hT1, dig_mul_pow p t₀ u₁ (t₀ + j) hp.pos]
        split_ifs with hlt <;> [omega; simp]
      have hd2 : dig p (T i₂) (t₀ + j) = dig p u₂ j := by
        rw [hT2, dig_mul_pow p t₀ u₂ (t₀ + j) hp.pos]
        split_ifs with hlt <;> [omega; simp]
      rw [← hd1, ← hd2]
      by_cases hj0 : j = 0
      · subst hj0
        have heq := (hc.2.2 (by omega)).1 rfl
        omega
      · have heq := (hc.2.2 (by omega)).2 (by omega)
        omega
    by_cases h1 : (p - 1) / 2 ≤ dig p u₁ j
    · exact Nat.le_add_right_of_le (one_le_carry3_of_dig hp hp3 h1)
    · have h2 : (p - 1) / 2 ≤ dig p u₂ j := by omega
      exact Nat.le_add_left_of_le (one_le_carry3_of_dig hp hp3 h2)
  refine ⟨?_, ?_⟩
  · calc
      t₁ - t₀ = ∑ _ ∈ Finset.range (t₁ - t₀), 1 := by simp
      _ ≤ ∑ j ∈ Finset.range (t₁ - t₀), (carry3 p u₁ j + carry3 p u₂ j) :=
        Finset.sum_le_sum hge_one
      _ ≤ (∑ j ∈ Finset.range B, carry3 p u₁ j) + ∑ j ∈ Finset.range B, carry3 p u₂ j := hsum_le1
  · intro hp_eq3 hlt
    subst hp_eq3
    rw [multiplicity_c_eq_sum_carry3 3 u₁ B hp hB1, multiplicity_c_eq_sum_carry3 3 u₂ B hp hB2]
    simp_rw [carry3_three_eq_dig] at hsum_le1 ⊢
    have hsplit : ∑ j ∈ Finset.range (t₁ - t₀), (dig 3 u₁ j + dig 3 u₂ j) =
        (dig 3 u₁ 0 + dig 3 u₂ 0) +
          ∑ j ∈ Finset.Ico 1 (t₁ - t₀), (dig 3 u₁ j + dig 3 u₂ j) := by
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) (by omega : 1 ≤ t₁ - t₀)]
      have h01 : Finset.Ico 0 1 = {0} := by decide
      rw [h01, Finset.sum_singleton]
    have h0 : dig 3 u₁ 0 + dig 3 u₂ 0 = 3 := by
      have hc0 := ((hcarry t₀ le_rfl ht01).2.2 hlt).1 rfl
      have hd1 : dig 3 (T i₁) t₀ = dig 3 u₁ 0 := by rw [hT1, dig_mul_pow_at (by decide)]
      have hd2 : dig 3 (T i₂) t₀ = dig 3 u₂ 0 := by rw [hT2, dig_mul_pow_at (by decide)]
      linarith
    have htail : ∑ j ∈ Finset.Ico 1 (t₁ - t₀), (dig 3 u₁ j + dig 3 u₂ j) = 2 * (t₁ - t₀ - 1) := by
      calc
        ∑ j ∈ Finset.Ico 1 (t₁ - t₀), (dig 3 u₁ j + dig 3 u₂ j)
            = ∑ _ ∈ Finset.Ico 1 (t₁ - t₀), 2 := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [Finset.mem_Ico] at hj
              have hcj := ((hcarry (t₀ + j) (by omega) (by omega)).2.2 (by omega)).2 (by omega)
              have hd1 : dig 3 (T i₁) (t₀ + j) = dig 3 u₁ j := by
                rw [hT1, dig_mul_pow 3 t₀ u₁ (t₀ + j) (by decide)]
                split_ifs with hlt' <;> [omega; simp]
              have hd2 : dig 3 (T i₂) (t₀ + j) = dig 3 u₂ j := by
                rw [hT2, dig_mul_pow 3 t₀ u₂ (t₀ + j) (by decide)]
                split_ifs with hlt' <;> [omega; simp]
              rw [← hd1, ← hd2]
              exact hcj
        _ = 2 * (t₁ - t₀ - 1) := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
    calc
      2 * (t₁ - t₀) + 1 = 3 + 2 * (t₁ - t₀ - 1) := by omega
      _ = ∑ j ∈ Finset.range (t₁ - t₀), (dig 3 u₁ j + dig 3 u₂ j) := by rw [hsplit, h0, htail]
      _ ≤ (∑ j ∈ Finset.range B, dig 3 u₁ j) + ∑ j ∈ Finset.range B, dig 3 u₂ j := hsum_le1

end A362732
