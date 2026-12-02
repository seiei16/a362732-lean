import A362732Lean.Defs
import A362732Lean.PadicGe
import A362732Lean.Lemma1Ratio
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
Copyright (c) 2026 Formalization of OEIS A362732.
Released under Apache 2.0 license.

# Dwork's Lemma and Integrality of `E(x)`

Proves:
- `b p k` and `B p`
- `PadicGe p 0 (PowerSeries.coeff k (B p))` for every prime `p ≥ 2`
- `PowerSeries.exp.subst (f + g) = PowerSeries.exp.subst f * PowerSeries.exp.subst g`
- `PowerSeries.coeff n E ∈ ℤ` for all `n` (hence `aSeq n ∈ ℤ`)
-/

set_option linter.style.header false
set_option linter.style.longLine false

namespace A362732

open Finset

lemma c_eq_choose_mul (k : ℕ) : c k = (3 * k).choose (2 * k) * (2 * k).choose k := by
  have hmul : c k * k.factorial ^ 3 = ((3 * k).choose (2 * k) * (2 * k).choose k) * k.factorial ^ 3 := by
    rw [c_mul_factorial_cube]
    have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 3 * k by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 3 * k - 2 * k = k by omega] at h1
    rw [show 2 * k - k = k by omega] at h2
    calc
      (3 * k).factorial = (3 * k).choose (2 * k) * (2 * k).factorial * k.factorial := h1.symm
      _ = (3 * k).choose (2 * k) * ((2 * k).choose k * k.factorial * k.factorial) * k.factorial := by
        rw [h2]
      _ = (3 * k).choose (2 * k) * (2 * k).choose k * k.factorial ^ 3 := by
        rw [pow_three]; ring
  have hpos : 0 < k.factorial ^ 3 := pow_pos (Nat.factorial_pos k) 3
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

lemma two_dvd_c {m : ℕ} (hm : 1 ≤ m) : 2 ∣ c m := by
  rw [c_eq_choose_mul]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hch : (2 * k.succ).choose k.succ = 2 * (2 * k + 1).choose k := by
    rw [show 2 * k.succ = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
    have hsymm := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    rw [show 2 * k + 1 - k = k + 1 by omega] at hsymm
    rw [show k.succ = k + 1 by rfl, hsymm]
    ring
  rw [hch]
  exact dvd_mul_of_dvd_right (dvd_mul_right 2 _) _

lemma padicGe_two_Pblock_div_zero_sub_one (a k : ℕ) :
    PadicGe 2 (a + 1 : ℤ) (Pblock 2 (2 ^ (a + 1)) k / Pblock 2 (2 ^ (a + 1)) 0 - 1) := by
  let q := 2 ^ (a + 1)
  let J := (Finset.Ico 1 q).filter (fun j => ¬ 2 ∣ j)
  let f : ℕ → ℚ := fun j => (k : ℚ) * (q : ℚ) / (j : ℚ)
  have hP_eq : Pblock 2 q k / Pblock 2 q 0 = ∏ j ∈ J, (1 + f j) := by
    unfold Pblock
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    simp only [J, Finset.mem_filter, Finset.mem_Ico] at hj
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [f]
    field_simp [hj0]
    ring
  have hf_val : ∀ j ∈ J, PadicGe 2 (a + 1 : ℤ) (f j) := by
    intro j hj
    simp only [J, Finset.mem_filter, Finset.mem_Ico] at hj
    have hj0 : j ≠ 0 := by omega
    refine ⟨(k : ℤ), j, hj.2, hj0, ?_⟩
    dsimp [f, q]
    have h2z : ((a : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) := by omega
    rw [h2z, zpow_natCast]
    push_cast
    ring
  have h_err := padicGe_one_add_prod_sub_one Nat.prime_two (by omega : (0 : ℤ) ≤ a + 1) J
    (fun j => 1 + f j) (fun j hj => by simpa using hf_val j hj)
  rwa [← hP_eq] at h_err

lemma padicGe_two_c_ratio_sub_one (a u : ℕ) :
    PadicGe 2 (a + 1 : ℤ) ((c (2 * (2 ^ a * u)) : ℚ) / (c (2 ^ a * u) : ℚ) - 1) := by
  rw [c_ratio_eq_prod_Pblock 2 a u Nat.prime_two]
  have hv0 : (0 : ℤ) ≤ a + 1 := by omega
  have hv_pos : (1 : ℕ) ≤ a + 1 := by omega
  have hP : ∀ k, PadicGe 2 (a + 1 : ℤ)
      (Pblock 2 (2 ^ (a + 1)) k / Pblock 2 (2 ^ (a + 1)) 0 - 1) :=
    fun k => padicGe_two_Pblock_div_zero_sub_one a k
  have hnum := padicGe_one_add_prod_sub_one Nat.prime_two hv0 (Finset.range (3 * u))
    (fun k => Pblock 2 (2 ^ (a + 1)) k / Pblock 2 (2 ^ (a + 1)) 0) (fun k _ => hP k)
  have hden0 := padicGe_one_add_prod_sub_one Nat.prime_two hv0 (Finset.range u)
    (fun k => Pblock 2 (2 ^ (a + 1)) k / Pblock 2 (2 ^ (a + 1)) 0) (fun k _ => hP k)
  have hden3 : PadicGe 2 (a + 1 : ℤ)
      ((∏ k ∈ Finset.range u, Pblock 2 (2 ^ (a + 1)) k / Pblock 2 (2 ^ (a + 1)) 0) ^ 3 - 1) := by
    have h2 := padicGe_one_add_mul_sub_one Nat.prime_two hv0 hden0 hden0
    have h3 := padicGe_one_add_mul_sub_one Nat.prime_two hv0 h2 hden0
    convert h3 using 2
    ring
  have hinv := padicGe_one_add_inv_sub_one Nat.prime_two hv_pos hden3
  rw [div_eq_mul_one_div]
  exact padicGe_one_add_mul_sub_one Nat.prime_two hv0 hnum (by simpa using hinv)

def b (p k : ℕ) : ℤ :=
  if k = 0 then 0 else if p ∣ k then (c k : ℤ) - (c (k / p) : ℤ) else (c k : ℤ)

noncomputable def B (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 0 else (b p k : ℚ) / (k : ℚ)

@[simp]
lemma coeff_B (p k : ℕ) :
    PowerSeries.coeff k (B p) = if k = 0 then 0 else (b p k : ℚ) / (k : ℚ) :=
  PowerSeries.coeff_mk _ _

@[simp]
lemma constantCoeff_B (p : ℕ) : PowerSeries.constantCoeff (B p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_B]
  simp

lemma hasSubst_B (p : ℕ) : PowerSeries.HasSubst (B p) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_B p)

lemma hasSubst_smul_B (p : ℕ) (r : ℚ) : PowerSeries.HasSubst (r • B p) := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero'
  simp [constantCoeff_B]

lemma nat_eq_pow_multiplicity_mul {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    ∃ a u : ℕ, m = p ^ a * u ∧ ¬ p ∣ u ∧ a = multiplicity p m := by
  let a := multiplicity p m
  refine ⟨a, m / p ^ a, (Nat.mul_div_cancel' (pow_multiplicity_dvd p m)).symm, ?_, rfl⟩
  intro hpd
  have hpow : p ^ (a + 1) ∣ m := by
    have hmul : p ^ a * (m / p ^ a) = m := Nat.mul_div_cancel' (pow_multiplicity_dvd p m)
    rcases hpd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [pow_succ, ← hmul, hk]
    ring
  have := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hm).mp hpow
  omega

lemma padicGe_coeff_B_nonneg {p : ℕ} (hp : p.Prime) (k : ℕ) :
    PadicGe p 0 (PowerSeries.coeff k (B p)) := by
  rw [coeff_B]
  split_ifs with hk0
  · exact padicGe_zero p hp 0
  · rcases nat_eq_pow_multiplicity_mul hp hk0 with ⟨a, u, hk_eq, hndvd_u, ha⟩
    have hu0 : u ≠ 0 := by
      intro hu
      rw [hu, mul_zero] at hk_eq
      exact hk0 hk_eq
    by_cases hpk : p ∣ k
    · have ha1 : 1 ≤ a := by
        rw [ha]
        exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hk0).mp (by simpa using hpk)
      have hdiv_eq : k / p = p ^ (a - 1) * u := by
        have hk' : k = p * (p ^ (a - 1) * u) := by
          rw [hk_eq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha1]
        rw [hk', Nat.mul_div_cancel_left _ hp.pos]
      have hb_eq : (b p k : ℚ) =
          (c (p ^ (a - 1) * u) : ℚ) * ((c (p * (p ^ (a - 1) * u)) : ℚ) / (c (p ^ (a - 1) * u) : ℚ) - 1) := by
        have hcm0 : (c (p ^ (a - 1) * u) : ℚ) ≠ 0 := by exact_mod_cast c_ne_zero _
        have hk_mul : k = p * (p ^ (a - 1) * u) := by
          rw [hk_eq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha1]
        dsimp [b]
        rw [if_neg hk0, if_pos hpk, hdiv_eq, ← hk_mul]
        push_cast
        field_simp [hcm0]
      rw [div_eq_mul_one_div, hb_eq]
      have hinv : PadicGe p (-(a : ℤ)) (1 / (k : ℚ)) := by
        simpa [ha] using padicGe_inv_nat hp hk0
      by_cases hp2 : p = 2
      · subst hp2
        have hratio := padicGe_two_c_ratio_sub_one (a - 1) u
        have hcm_pos : 1 ≤ 2 ^ (a - 1) * u :=
          Nat.mul_pos (pow_pos (by decide) _) (Nat.pos_of_ne_zero hu0)
        have hcm_ge : PadicGe 2 1 (c (2 ^ (a - 1) * u) : ℚ) :=
          padicGe_of_nat_mul_pow Nat.prime_two 1 (by simpa using two_dvd_c hcm_pos)
        have hmul1 := padicGe_mul Nat.prime_two hcm_ge hratio
        have hmul2 := padicGe_mul Nat.prime_two hmul1 hinv
        refine padicGe_mono Nat.prime_two ?_ hmul2
        omega
      · have hp3 : 3 ≤ p := by
          have := hp.two_le
          omega
        have hratio := padicGe_c_ratio_sub_one p (a - 1) u hp hp3
        have hcm_ge : PadicGe p 0 (c (p ^ (a - 1) * u) : ℚ) := padicGe_of_nat hp _
        have hmul1 := padicGe_mul hp hcm_ge hratio
        have hmul2 := padicGe_mul hp hmul1 hinv
        refine padicGe_mono hp ?_ hmul2
        split_ifs <;> omega
    · have ha0 : a = 0 := by
        rw [ha]
        by_contra hne
        have h1 : 1 ≤ multiplicity p k := Nat.pos_of_ne_zero hne
        exact hpk (by simpa using (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hk0).mpr h1)
      have hinv : PadicGe p 0 (1 / (k : ℚ)) := by
        have := padicGe_inv_nat hp hk0
        rwa [← ha, ha0, Nat.cast_zero, neg_zero] at this
      have hb_eq : (b p k : ℚ) = (c k : ℚ) := by
        dsimp [b]
        rw [if_neg hk0, if_neg hpk]
        simp
      rw [div_eq_mul_one_div, hb_eq]
      have := padicGe_mul hp (padicGe_of_nat hp (c k)) hinv
      simpa using this

lemma coeff_pow_eq_zero_of_constantCoeff_zero {f : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 0) :
    ∀ d n : ℕ, n < d → PowerSeries.coeff n (f ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro n hn; omega
  | succ d ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_range] at hx
    by_cases hxn : x = n
    · subst hxn
      simp [hf]
    · have hlt : x < d := by omega
      rw [ih x hlt, zero_mul]

lemma coeff_subst_exp_eq_sum (f : PowerSeries ℚ) (hf : PowerSeries.constantCoeff f = 0) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp ℚ).subst f) =
      ∑ d ∈ Finset.range (n + 1), (1 / (d.factorial : ℚ)) * PowerSeries.coeff n (f ^ d) := by
  have hsub : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf
  rw [PowerSeries.coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro d _
    simp [PowerSeries.coeff_exp, smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hle
    have hlt : n < d := by omega
    apply hd
    rw [coeff_pow_eq_zero_of_constantCoeff_zero hf d n hlt, smul_zero]

lemma subst_exp_add (f g : PowerSeries ℚ)
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.exp ℚ).subst (f + g) =
      (PowerSeries.exp ℚ).subst f * (PowerSeries.exp ℚ).subst g := by
  ext n
  have hfg : PowerSeries.constantCoeff (f + g) = 0 := by simp [hf, hg]
  rw [coeff_subst_exp_eq_sum (f + g) hfg n, PowerSeries.coeff_mul]
  -- Expand (f + g)^d
  have hpow_expand : ∀ d : ℕ,
      (1 / (d.factorial : ℚ)) * PowerSeries.coeff n ((f + g) ^ d) =
        ∑ i ∈ Finset.range (d + 1),
          (1 / ((i.factorial : ℚ) * ((d - i).factorial : ℚ))) * PowerSeries.coeff n (f ^ i * g ^ (d - i)) := by
    intro d
    rw [add_pow, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hch : (d.choose i : ℚ) * (1 / (d.factorial : ℚ)) =
        1 / ((i.factorial : ℚ) * ((d - i).factorial : ℚ)) := by
      have hid := Nat.choose_mul_factorial_mul_factorial (show i ≤ d by omega)
      have hidq : (d.choose i : ℚ) * (i.factorial : ℚ) * ((d - i).factorial : ℚ) = (d.factorial : ℚ) := by
        exact_mod_cast hid
      have hfac1 : (d.factorial : ℚ) ≠ 0 := by positivity
      have hfac2 : (i.factorial : ℚ) ≠ 0 := by positivity
      have hfac3 : ((d - i).factorial : ℚ) ≠ 0 := by positivity
      field_simp [hfac1, hfac2, hfac3]
      linarith
    have hc : PowerSeries.coeff n (f ^ i * g ^ (d - i) * (d.choose i : PowerSeries ℚ)) =
        (d.choose i : ℚ) * PowerSeries.coeff n (f ^ i * g ^ (d - i)) := by
      have hC : (d.choose i : PowerSeries ℚ) = PowerSeries.C (d.choose i : ℚ) := by simp
      rw [hC, mul_comm, PowerSeries.coeff_C_mul]
    rw [hc]
    calc
      1 / (d.factorial : ℚ) * ((d.choose i : ℚ) * PowerSeries.coeff n (f ^ i * g ^ (d - i)))
          = ((d.choose i : ℚ) * (1 / (d.factorial : ℚ))) * PowerSeries.coeff n (f ^ i * g ^ (d - i)) := by ring
      _ = (1 / ((i.factorial : ℚ) * ((d - i).factorial : ℚ))) * PowerSeries.coeff n (f ^ i * g ^ (d - i)) := by
        rw [hch]
  simp_rw [hpow_expand]
  have hleft_eq : (∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1),
      (1 / ((i.factorial : ℚ) * ((d - i).factorial : ℚ))) * PowerSeries.coeff n (f ^ i * g ^ (d - i))) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (1 / ((i.factorial : ℚ) * (j.factorial : ℚ))) * PowerSeries.coeff n (f ^ i * g ^ j) := by
    have hterm_zero : ∀ i j : ℕ, n < i + j → PowerSeries.coeff n (f ^ i * g ^ j) = 0 := by
      intro i j hlt
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_range] at hx
      by_cases hxi : x < i
      · rw [coeff_pow_eq_zero_of_constantCoeff_zero hf i x hxi, zero_mul]
      · have hnj : n - x < j := by omega
        rw [coeff_pow_eq_zero_of_constantCoeff_zero hg j (n - x) hnj, mul_zero]
    have h1 : (∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1),
        (1 / ((i.factorial : ℚ) * ((d - i).factorial : ℚ))) * PowerSeries.coeff n (f ^ i * g ^ (d - i))) =
        ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
          (1 / ((p.1.factorial : ℚ) * (p.2.factorial : ℚ))) * PowerSeries.coeff n (f ^ p.1 * g ^ p.2) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases p₁ with ⟨d₁, i₁⟩
        rcases p₂ with ⟨d₂, i₂⟩
        simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
        have h1' : i₁ = i₂ := congrArg Prod.fst heq
        have h2' : d₁ - i₁ = d₂ - i₂ := congrArg Prod.snd heq
        have hd : d₁ = d₂ := by omega
        subst hd h1'
        rfl
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]
          omega
        · ext <;> simp
      · intro _ _
        rfl
    have h2 : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (1 / ((i.factorial : ℚ) * (j.factorial : ℚ))) * PowerSeries.coeff n (f ^ i * g ^ j)) =
        ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
          (1 / ((p.1.factorial : ℚ) * (p.2.factorial : ℚ))) * PowerSeries.coeff n (f ^ p.1 * g ^ p.2) := by
      rw [← Finset.sum_product']
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnot
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hp hnot
      have hlt : n < p.1 + p.2 := by
        by_contra hle
        exact hnot hp (by omega)
      rw [hterm_zero p.1 p.2 hlt, mul_zero]
    rw [h1, h2]
  rw [hleft_eq]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hRHS : (∑ x ∈ Finset.range (n + 1),
      PowerSeries.coeff x ((PowerSeries.exp ℚ).subst f) *
        PowerSeries.coeff (n - x) ((PowerSeries.exp ℚ).subst g)) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (1 / ((i.factorial : ℚ) * (j.factorial : ℚ))) * PowerSeries.coeff n (f ^ i * g ^ j) := by
    have hexp_f : ∀ x ≤ n, PowerSeries.coeff x ((PowerSeries.exp ℚ).subst f) =
        ∑ i ∈ Finset.range (n + 1), (1 / (i.factorial : ℚ)) * PowerSeries.coeff x (f ^ i) := by
      intro x hx
      rw [coeff_subst_exp_eq_sum f hf x]
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i hi hnot
      rw [Finset.mem_range] at hi hnot
      push Not at hnot
      rw [coeff_pow_eq_zero_of_constantCoeff_zero hf i x (by omega), mul_zero]
    have hexp_g : ∀ y ≤ n, PowerSeries.coeff y ((PowerSeries.exp ℚ).subst g) =
        ∑ j ∈ Finset.range (n + 1), (1 / (j.factorial : ℚ)) * PowerSeries.coeff y (g ^ j) := by
      intro y hy
      rw [coeff_subst_exp_eq_sum g hg y]
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j hj hnot
      rw [Finset.mem_range] at hj hnot
      push Not at hnot
      rw [coeff_pow_eq_zero_of_constantCoeff_zero hg j y (by omega), mul_zero]
    calc
      ∑ x ∈ Finset.range (n + 1),
          PowerSeries.coeff x ((PowerSeries.exp ℚ).subst f) *
            PowerSeries.coeff (n - x) ((PowerSeries.exp ℚ).subst g)
          = ∑ x ∈ Finset.range (n + 1),
              (∑ i ∈ Finset.range (n + 1), (1 / (i.factorial : ℚ)) * PowerSeries.coeff x (f ^ i)) *
                (∑ j ∈ Finset.range (n + 1), (1 / (j.factorial : ℚ)) * PowerSeries.coeff (n - x) (g ^ j)) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.mem_range] at hx
            rw [hexp_f x (by omega), hexp_g (n - x) (by omega)]
      _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            (1 / ((i.factorial : ℚ) * (j.factorial : ℚ))) *
              ∑ x ∈ Finset.range (n + 1), PowerSeries.coeff x (f ^ i) * PowerSeries.coeff (n - x) (g ^ j) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro x _
            ring
      _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            (1 / ((i.factorial : ℚ) * (j.factorial : ℚ))) * PowerSeries.coeff n (f ^ i * g ^ j) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact hRHS.symm

lemma subst_exp_smul_nat (f : PowerSeries ℚ) (hf : PowerSeries.constantCoeff f = 0) (n : ℕ) :
    ((PowerSeries.exp ℚ).subst f) ^ n = (PowerSeries.exp ℚ).subst ((n : ℚ) • f) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_smul]
    ext k
    rw [coeff_subst_exp_eq_sum 0 rfl k, PowerSeries.coeff_one]
    split_ifs with hk0
    · subst hk0; simp
    · symm
      apply Finset.sum_eq_zero
      intro d _
      by_cases hd0 : d = 0
      · subst hd0; simp [hk0]
      · simp [zero_pow hd0]
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_add_one, add_smul, one_smul]
    have hnf : PowerSeries.constantCoeff ((n : ℚ) • f) = 0 := by simp [hf]
    exact (subst_exp_add _ _ hnf hf).symm

lemma L_mul_p_eq (p : ℕ) (hp : p.Prime) :
    (p : ℚ) • L = (p : ℚ) • B p + L.expand p hp.ne_zero := by
  ext k
  rw [map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, PowerSeries.coeff_expand,
    coeff_L, coeff_B, coeff_L]
  by_cases hk0 : k = 0
  · simp [hk0]
  · simp only [hk0, ↓reduceIte, smul_eq_mul]
    by_cases hpk : p ∣ k
    · rcases hpk with ⟨m, rfl⟩
      have hm0 : m ≠ 0 := by
        intro hm
        rw [hm, mul_zero] at hk0
        exact hk0 rfl
      have hdiv_eq : p * m / p = m := Nat.mul_div_cancel_left m hp.pos
      have hdiv_mem : p ∣ p * m := dvd_mul_right p m
      simp only [hdiv_mem, ↓reduceIte, hm0, hdiv_eq, b, hk0]
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hm0q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      push_cast
      field_simp [hp0, hm0q]
      ring
    · simp only [hpk, ↓reduceIte, b, hk0, add_zero, Int.cast_natCast]

lemma E_pow_p_eq {p : ℕ} (hp : p.Prime) :
    E ^ p = ((PowerSeries.exp ℚ).subst ((p : ℚ) • B p)) * (E.expand p hp.ne_zero) := by
  rw [E, subst_exp_smul_nat L constantCoeff_L p, L_mul_p_eq p hp]
  have h1 : PowerSeries.constantCoeff ((p : ℚ) • B p) = 0 := by simp [constantCoeff_B]
  have h2 : PowerSeries.constantCoeff (L.expand p hp.ne_zero) = 0 := by simp [constantCoeff_L]
  rw [subst_exp_add _ _ h1 h2]
  congr 1
  symm
  exact PowerSeries.expand_subst p hp.ne_zero hasSubst_L (PowerSeries.exp ℚ)

lemma padicGe_coeff_B_pow {p : ℕ} (hp : p.Prime) (d m : ℕ) :
    PadicGe p 0 (PowerSeries.coeff m ((B p) ^ d)) := by
  induction d generalizing m with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact padicGe_one hp
    · exact padicGe_zero p hp 0
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply padicGe_sum hp 0
    intro x _
    simpa using padicGe_mul hp (ih x) (padicGe_coeff_B_nonneg hp (m - x))

lemma padicGe_F_sub_one {p : ℕ} (hp : p.Prime) (n : ℕ) :
    PadicGe p 1 (PowerSeries.coeff n ((PowerSeries.exp ℚ).subst ((p : ℚ) • B p) - 1)) := by
  rw [map_sub, PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst hn0
    have hc : PowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst ((p : ℚ) • B p)) = 1 := by
      rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
        (by rw [← PowerSeries.constantCoeff_eq]; simp [constantCoeff_B])]
      simp
    rw [PowerSeries.coeff_zero_eq_constantCoeff, hc]
    simp [padicGe_zero p hp 1]
  · simp only [hn0, ↓reduceIte, sub_zero]
    have hconst : PowerSeries.constantCoeff ((p : ℚ) • B p) = 0 := by simp [constantCoeff_B]
    rw [coeff_subst_exp_eq_sum _ hconst n]
    apply padicGe_sum hp 1
    intro d _
    by_cases hd0 : d = 0
    · subst hd0
      simp [hn0, padicGe_zero p hp 1]
    · have hsmul_pow : PowerSeries.coeff n (((p : ℚ) • B p) ^ d) =
          (p : ℚ) ^ d * PowerSeries.coeff n ((B p) ^ d) := by
        rw [smul_pow, PowerSeries.coeff_smul, smul_eq_mul]
      rw [hsmul_pow]
      have hpd_ge : PadicGe p (d : ℤ) ((p : ℚ) ^ d) := by
        simpa using padicGe_of_nat_mul_pow hp d (dvd_refl (p ^ d))
      have hfac_inv : PadicGe p (-(multiplicity p d.factorial : ℤ)) (1 / (d.factorial : ℚ)) :=
        padicGe_inv_nat hp (Nat.factorial_ne_zero d)
      have hlt : multiplicity p d.factorial < d := by
        have : Fact p.Prime := ⟨hp⟩
        exact multiplicity_factorial_lt_of_ne_zero p hd0
      have hprod := padicGe_mul hp hfac_inv (padicGe_mul hp hpd_ge (padicGe_coeff_B_pow hp d n))
      refine padicGe_mono hp ?_ hprod
      omega

lemma padicGe_fermat_rat {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : PadicGe p 0 x) :
    PadicGe p 1 (x ^ p - x) := by
  rcases hx with ⟨num, den, hden, hden0, rfl⟩
  simp only [zpow_zero, one_mul]
  have hdenq : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden0
  have heq : ((num : ℚ) / (den : ℚ)) ^ p - (num : ℚ) / (den : ℚ) =
      ((num ^ p - num * (den : ℤ) ^ (p - 1) : ℤ) : ℚ) / ((den ^ p : ℕ) : ℚ) := by
    rw [div_pow]
    push_cast
    have hdenp : (den : ℚ) ^ (p - 1) * (den : ℚ) = (den : ℚ) ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp.pos]
    field_simp [hdenq]
    linear_combination (num : ℚ) * hdenp
  rw [heq]
  have hzmod : ((num ^ p - num * (den : ℤ) ^ (p - 1) : ℤ) : ZMod p) = 0 := by
    have : Fact p.Prime := ⟨hp⟩
    push_cast
    have hnum_p : (num : ZMod p) ^ p = (num : ZMod p) := ZMod.pow_card (num : ZMod p)
    have hden_ne : (den : ZMod p) ≠ 0 := by
      intro h0
      exact hden ((ZMod.natCast_eq_zero_iff den p).mp h0)
    have hden_p : (den : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hden_ne
    rw [hnum_p, hden_p, mul_one, sub_self]
  have hdvd_p : (p : ℤ) ∣ num ^ p - num * (den : ℤ) ^ (p - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzmod
  rcases hdvd_p with ⟨t, ht⟩
  have hndvd_denp : ¬ p ∣ den ^ p := mt hp.dvd_of_dvd_pow hden
  refine ⟨t, den ^ p, hndvd_denp, pow_ne_zero p hden0, ?_⟩
  rw [ht, zpow_one]
  push_cast
  ring

lemma padicGe_poly_pow_sub_expand {p : ℕ} (hp : p.Prime) (f : ℕ → ℚ)
    (hf : ∀ i, PadicGe p 0 (f i)) (k : ℕ) :
    ∀ n : ℕ, PadicGe p 1 (PowerSeries.coeff n
      ((∑ i ∈ Finset.range k, PowerSeries.C (f i) * PowerSeries.X ^ i) ^ p -
        (∑ i ∈ Finset.range k, PowerSeries.C (f i) * PowerSeries.X ^ (p * i)))) := by
  induction k with
  | zero =>
    intro n
    simp [hp.ne_zero, padicGe_zero p hp 1]
  | succ k ih =>
    intro n
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    set S : PowerSeries ℚ := ∑ i ∈ Finset.range k, PowerSeries.C (f i) * PowerSeries.X ^ i
    set T : PowerSeries ℚ := PowerSeries.C (f k) * PowerSeries.X ^ k
    have hS0 : ∀ m, PadicGe p 0 (PowerSeries.coeff m S) := by
      intro m
      dsimp [S]
      rw [map_sum]
      apply padicGe_sum hp 0
      intro i _
      rw [PowerSeries.coeff_C_mul_X_pow]
      split_ifs
      · exact hf i
      · exact padicGe_zero p hp 0
    have hpow0 : ∀ (P : PowerSeries ℚ), (∀ m, PadicGe p 0 (PowerSeries.coeff m P)) →
        ∀ e m, PadicGe p 0 (PowerSeries.coeff m (P ^ e)) := by
      intro P hP e
      induction e with
      | zero =>
        intro m
        rw [pow_zero, PowerSeries.coeff_one]
        split_ifs
        · exact padicGe_one hp
        · exact padicGe_zero p hp 0
      | succ e ihe =>
        intro m
        rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        apply padicGe_sum hp 0
        intro x _
        simpa using padicGe_mul hp (ihe x) (hP (m - x))
    have hT0 : ∀ m, PadicGe p 0 (PowerSeries.coeff m T) := by
      intro m
      dsimp [T]
      rw [PowerSeries.coeff_C_mul_X_pow]
      split_ifs
      · exact hf k
      · exact padicGe_zero p hp 0
    rw [add_pow]
    have hsplit : (∑ m ∈ Finset.range (p + 1), S ^ m * T ^ (p - m) * ↑(p.choose m)) =
        T ^ p + S ^ p + ∑ m ∈ Finset.Ioo 0 p, S ^ m * T ^ (p - m) * ↑(p.choose m) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one]
      have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
      have hrem : Finset.range p \ {0} = Finset.Ioo 0 p := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ioo]
        omega
      rw [← Finset.sum_erase_add _ _ h0, Finset.erase_eq, hrem]
      simp [Nat.choose_zero_right]
      ring
    rw [hsplit]
    have hT_pow : T ^ p = PowerSeries.C (f k ^ p) * PowerSeries.X ^ (p * k) := by
      dsimp [T]
      rw [mul_pow, ← map_pow, ← pow_mul, mul_comm k p]
    have hrearr : T ^ p + S ^ p + ∑ m ∈ Finset.Ioo 0 p, S ^ m * T ^ (p - m) * ↑(p.choose m) -
        ((∑ i ∈ Finset.range k, PowerSeries.C (f i) * PowerSeries.X ^ (p * i)) +
          PowerSeries.C (f k) * PowerSeries.X ^ (p * k)) =
        (S ^ p - ∑ i ∈ Finset.range k, PowerSeries.C (f i) * PowerSeries.X ^ (p * i)) +
          (PowerSeries.C (f k ^ p - f k) * PowerSeries.X ^ (p * k)) +
          ∑ m ∈ Finset.Ioo 0 p, S ^ m * T ^ (p - m) * ↑(p.choose m) := by
      rw [hT_pow, map_sub, sub_mul]
      ring
    rw [hrearr, map_add, map_add]
    refine padicGe_add hp (padicGe_add hp (ih n) ?_) ?_
    · rw [PowerSeries.coeff_C_mul_X_pow]
      split_ifs
      · exact padicGe_fermat_rat hp (hf k)
      · exact padicGe_zero p hp 1
    · rw [map_sum]
      apply padicGe_sum hp 1
      intro m hm
      rw [Finset.mem_Ioo] at hm
      have hdvd_ch : p ∣ p.choose m := Nat.Prime.dvd_choose_self hp hm.1.ne' hm.2
      have hC_ch : PowerSeries.coeff n (S ^ m * T ^ (p - m) * (p.choose m : PowerSeries ℚ)) =
          (p.choose m : ℚ) * PowerSeries.coeff n (S ^ m * T ^ (p - m)) := by
        have hC : (p.choose m : PowerSeries ℚ) = PowerSeries.C (p.choose m : ℚ) := by simp
        rw [hC, mul_comm, PowerSeries.coeff_C_mul]
      rw [hC_ch]
      have hprod_ST : PadicGe p 0 (PowerSeries.coeff n (S ^ m * T ^ (p - m))) := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        apply padicGe_sum hp 0
        intro x _
        simpa using padicGe_mul hp (hpow0 S hS0 m x) (hpow0 T hT0 (p - m) (n - x))
      have hch_ge : PadicGe p 1 (p.choose m : ℚ) :=
        padicGe_of_nat_mul_pow hp 1 (by simpa using hdvd_ch)
      simpa using padicGe_mul hp hch_ge hprod_ST

lemma padicGe_coeff_E_prime {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, PadicGe p 0 (PowerSeries.coeff n E) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN0 : N = 0
    · subst hN0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_E]
      exact padicGe_one hp
    · let e' : ℕ → ℚ := fun i => if i < N then PowerSeries.coeff i E else 0
      have he' : ∀ i, PadicGe p 0 (e' i) := by
        intro i
        dsimp [e']
        split_ifs with hi
        · exact ih i hi
        · exact padicGe_zero p hp 0
      let P : PowerSeries ℚ := ∑ i ∈ Finset.range N, PowerSeries.C (e' i) * PowerSeries.X ^ i
      have hP_coeff : ∀ i < N, PowerSeries.coeff i P = PowerSeries.coeff i E := by
        intro i hi
        dsimp [P]
        rw [map_sum]
        simp_rw [PowerSeries.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single i]
        · simp [e', hi]
        · intro j _ hji
          rw [ite_eq_right]
          intro h; exact absurd h.symm hji
        · intro hnot
          exact absurd (Finset.mem_range.mpr hi) hnot
      have hE_split : E = P + PowerSeries.X ^ N * PowerSeries.mk (fun k => PowerSeries.coeff (k + N) E) := by
        ext i
        rw [map_add, PowerSeries.coeff_X_pow_mul']
        split_ifs with hi
        · have hPi0 : PowerSeries.coeff i P = 0 := by
            dsimp [P]
            rw [map_sum]
            apply Finset.sum_eq_zero
            intro j hj
            rw [Finset.mem_range] at hj
            rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right]
            intro heq
            omega
          rw [hPi0, zero_add, PowerSeries.coeff_mk, Nat.sub_add_cancel hi]
        · have hi_lt : i < N := by omega
          rw [hP_coeff i hi_lt, add_zero]
      set R := PowerSeries.mk (fun k => PowerSeries.coeff (k + N) E)
      have hEp_coeff : PowerSeries.coeff N (E ^ p) =
          PowerSeries.coeff N (P ^ p) + (p : ℚ) * PowerSeries.coeff N E := by
        conv_lhs => rw [hE_split, add_pow]
        have hsplit : (∑ m ∈ Finset.range (p + 1),
            P ^ m * (PowerSeries.X ^ N * R) ^ (p - m) * (p.choose m : PowerSeries ℚ)) =
            P ^ p + P ^ (p - 1) * (PowerSeries.X ^ N * R) * (p : PowerSeries ℚ) +
              ∑ m ∈ Finset.range (p - 1), P ^ m * (PowerSeries.X ^ N * R) ^ (p - m) * (p.choose m : PowerSeries ℚ) := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one]
          have hp_pos : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
          nth_rw 1 [hp_pos]
          rw [Finset.sum_range_succ, Nat.choose_symm (by omega), Nat.sub_sub_self hp.pos, Nat.choose_one_right]
          simp only [show Nat.succ 0 = 1 by rfl, pow_one]
          ring
        rw [hsplit, map_add, map_add]
        have hrem0 : PowerSeries.coeff N
            (∑ m ∈ Finset.range (p - 1), P ^ m * (PowerSeries.X ^ N * R) ^ (p - m) * (p.choose m : PowerSeries ℚ)) = 0 := by
          rw [map_sum]
          apply Finset.sum_eq_zero
          intro m hm
          rw [Finset.mem_range] at hm
          have hge2 : 2 ≤ p - m := by omega
          have heq : P ^ m * (PowerSeries.X ^ N * R) ^ (p - m) * (p.choose m : PowerSeries ℚ) =
              PowerSeries.X ^ (N * (p - m)) * (P ^ m * R ^ (p - m) * (p.choose m : PowerSeries ℚ)) := by
            rw [mul_pow, ← pow_mul]
            ring
          rw [heq, PowerSeries.coeff_X_pow_mul']
          have hlt : N < N * (p - m) := by
            have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
            nlinarith
          rw [ite_eq_right]
          intro hle
          omega
        have hmid : PowerSeries.coeff N (P ^ (p - 1) * (PowerSeries.X ^ N * R) * (p : PowerSeries ℚ)) =
            (p : ℚ) * PowerSeries.coeff N E := by
          have hCp : (p : PowerSeries ℚ) = PowerSeries.C (p : ℚ) := by simp
          have heq : P ^ (p - 1) * (PowerSeries.X ^ N * R) * (p : PowerSeries ℚ) =
              PowerSeries.X ^ N * (PowerSeries.C (p : ℚ) * P ^ (p - 1) * R) := by
            rw [hCp]; ring
          rw [heq, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
          rw [PowerSeries.coeff_zero_eq_constantCoeff]
          simp only [map_mul, map_pow, PowerSeries.constantCoeff_C]
          have hP0 : PowerSeries.constantCoeff P = 1 := by
            rw [← PowerSeries.coeff_zero_eq_constantCoeff, hP_coeff 0 (Nat.pos_of_ne_zero hN0),
              PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_E]
          have hR0 : PowerSeries.constantCoeff R = PowerSeries.coeff N E := by
            rw [← PowerSeries.coeff_zero_eq_constantCoeff]
            simp [R]
          rw [hP0, one_pow, mul_one, hR0]
        rw [hrem0, add_zero, hmid]
      have hF_const0 : PowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst ((p : ℚ) • B p) - 1) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_sub, PowerSeries.coeff_one, if_pos rfl]
        rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_eq,
          PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by
            rw [← PowerSeries.constantCoeff_eq]; simp [constantCoeff_B])]
        simp
      have hRHS_eq : PowerSeries.coeff N (E ^ p) =
          PowerSeries.coeff N (E.expand p hp.ne_zero) +
            PowerSeries.coeff N (((PowerSeries.exp ℚ).subst ((p : ℚ) • B p) - 1) * (E.expand p hp.ne_zero)) := by
        rw [E_pow_p_eq hp]
        have heq : (PowerSeries.exp ℚ).subst ((p : ℚ) • B p) * E.expand p hp.ne_zero =
            E.expand p hp.ne_zero +
              ((PowerSeries.exp ℚ).subst ((p : ℚ) • B p) - 1) * E.expand p hp.ne_zero := by ring
        rw [heq, map_add]
      have hE_exp_eq : PowerSeries.coeff N (E.expand p hp.ne_zero) =
          PowerSeries.coeff N (∑ i ∈ Finset.range N, PowerSeries.C (e' i) * PowerSeries.X ^ (p * i)) := by
        have hP_exp : P.expand p hp.ne_zero =
            ∑ i ∈ Finset.range N, PowerSeries.C (e' i) * PowerSeries.X ^ (p * i) := by
          dsimp [P]
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_mul, PowerSeries.expand_C, map_pow, PowerSeries.expand_X, ← pow_mul]
        rw [← hP_exp, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
        split_ifs with hpN
        · have hdiv_lt : N / p < N := Nat.div_lt_self (Nat.pos_of_ne_zero hN0) hp.one_lt
          exact (hP_coeff (N / p) hdiv_lt).symm
        · rfl
      have hFE_ge : PadicGe p 1 (PowerSeries.coeff N
          (((PowerSeries.exp ℚ).subst ((p : ℚ) • B p) - 1) * E.expand p hp.ne_zero)) := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        apply padicGe_sum hp 1
        intro x _
        by_cases hx0 : x = 0
        · subst hx0
          rw [PowerSeries.coeff_zero_eq_constantCoeff, hF_const0, zero_mul]
          exact padicGe_zero p hp 1
        · have hF_ge := padicGe_F_sub_one hp x
          have hE_exp_ge : PadicGe p 0 (PowerSeries.coeff (N - x) (E.expand p hp.ne_zero)) := by
            rw [PowerSeries.coeff_expand]
            split_ifs with hpx
            · have hlt : (N - x) / p < N := by
                calc (N - x) / p ≤ N - x := Nat.div_le_self _ _
                _ < N := by omega
              exact ih ((N - x) / p) hlt
            · exact padicGe_zero p hp 0
          simpa using padicGe_mul hp hF_ge hE_exp_ge
      have hpoly_ge : PadicGe p 1 (PowerSeries.coeff N
          (∑ i ∈ Finset.range N, PowerSeries.C (e' i) * PowerSeries.X ^ (p * i)) -
            PowerSeries.coeff N (P ^ p)) := by
        rw [← map_sub, ← neg_sub (P ^ p), map_neg]
        exact padicGe_neg (padicGe_poly_pow_sub_expand hp e' he' N N)
      have hp_mul_ge : PadicGe p 1 ((p : ℚ) * PowerSeries.coeff N E) := by
        have heq : (p : ℚ) * PowerSeries.coeff N E =
            (PowerSeries.coeff N (∑ i ∈ Finset.range N, PowerSeries.C (e' i) * PowerSeries.X ^ (p * i)) -
              PowerSeries.coeff N (P ^ p)) +
              PowerSeries.coeff N (((PowerSeries.exp ℚ).subst ((p : ℚ) • B p) - 1) * E.expand p hp.ne_zero) := by
          linarith
        rw [heq]
        exact padicGe_add hp hpoly_ge hFE_ge
      rcases hp_mul_ge with ⟨num, den, hden, hden0, hq⟩
      refine ⟨num, den, hden, hden0, ?_⟩
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [zpow_one] at hq
      rw [zpow_zero, one_mul]
      exact mul_left_cancel₀ hp0 hq

lemma padicGe_zero_all_primes_imp_int {x : ℚ}
    (hx : ∀ p : ℕ, p.Prime → PadicGe p 0 x) : ∃ z : ℤ, x = z := by
  by_cases hden : x.den = 1
  · refine ⟨x.num, ?_⟩
    rw [← Rat.num_div_den x, hden]
    simp
  · let p := x.den.minFac
    have hp : p.Prime := Nat.minFac_prime hden
    have hpdvd : p ∣ x.den := Nat.minFac_dvd x.den
    rcases hx p hp with ⟨num, den, hndvd, hden0, hq⟩
    simp only [zpow_zero, one_mul] at hq
    have hmul : (x.num : ℚ) * (den : ℚ) = (x.den : ℚ) * (num : ℚ) := by
      have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      rw [hx_eq] at hq
      have hd1 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hd2 : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden0
      field_simp [hd1, hd2] at hq
      exact hq
    have hmulz : x.num * (den : ℤ) = (x.den : ℤ) * num := by exact_mod_cast hmul
    have hcop : IsCoprime x.num (x.den : ℤ) := by
      rw [← Int.natAbs_natCast x.den]
      exact Int.isCoprime_iff_nat_coprime.mpr x.reduced
    have hdvd_den : (x.den : ℤ) ∣ (den : ℤ) :=
      hcop.symm.dvd_of_dvd_mul_left ⟨num, hmulz⟩
    have hdvd_den_nat : x.den ∣ den := Int.ofNat_dvd.mp hdvd_den
    exact absurd (hpdvd.trans hdvd_den_nat) hndvd

lemma coeff_E_int (n : ℕ) : ∃ z : ℤ, PowerSeries.coeff n E = z :=
  padicGe_zero_all_primes_imp_int (fun _ hp => padicGe_coeff_E_prime hp n)

lemma coeff_pow_E_int (k n : ℕ) : ∃ z : ℤ, PowerSeries.coeff n (E ^ k) = z := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    choose f hf using ih
    choose g hg using coeff_E_int
    refine ⟨∑ x ∈ Finset.range (n + 1), f x * g (n - x), ?_⟩
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    rw [hf x, hg (n - x)]

noncomputable def aInt (n : ℕ) : ℤ :=
  Classical.choose (coeff_pow_E_int n n)

lemma aInt_spec (n : ℕ) : (aInt n : ℚ) = aSeq n :=
  (Classical.choose_spec (coeff_pow_E_int n n)).symm

end A362732
