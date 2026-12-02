import A362732Lean.Defs
import A362732Lean.PadicGe
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-!
Copyright (c) 2026 Formalization of OEIS A362732.
Released under Apache 2.0 license.

# Lemma 1: `p`-adic valuation of `c (p * m) / c m - 1`
-/

set_option linter.style.header false
set_option linter.style.longLine false

namespace A362732

open Finset

lemma prod_not_dvd_mul_factorial_mul_pow (p N : ℕ) (hp : p.Prime) :
    (∏ j ∈ (Finset.Icc 1 (p * N)).filter (fun j => ¬ p ∣ j), j) * N.factorial * p ^ N =
      (p * N).factorial := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : (Finset.Icc 1 (p * (N + 1))) =
        Finset.Icc 1 (p * N) ∪ Finset.Ioc (p * N) (p * (N + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have hmul : p * (N + 1) = p * N + p := by ring
      omega
    have hdisj : Disjoint (Finset.Icc 1 (p * N)) (Finset.Ioc (p * N) (p * (N + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1
      simp only [Finset.mem_Ioc] at hx2
      omega
    have hfilt : (Finset.Icc 1 (p * (N + 1))).filter (fun j => ¬ p ∣ j) =
        (Finset.Icc 1 (p * N)).filter (fun j => ¬ p ∣ j) ∪
          (Finset.Ioc (p * N) (p * (N + 1))).filter (fun j => ¬ p ∣ j) := by
      rw [hsplit, Finset.filter_union]
    have hdisj_f : Disjoint ((Finset.Icc 1 (p * N)).filter (fun j => ¬ p ∣ j))
        ((Finset.Ioc (p * N) (p * (N + 1))).filter (fun j => ¬ p ∣ j)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
    have hIoc_filt : (Finset.Ioc (p * N) (p * (N + 1))).filter (fun j => ¬ p ∣ j) =
        Finset.Ioo (p * N) (p * (N + 1)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioo]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hnd⟩
        refine ⟨hx1, lt_of_le_of_ne hx2 ?_⟩
        rintro rfl
        exact hnd ⟨N + 1, rfl⟩
      · rintro ⟨hx1, hx2⟩
        refine ⟨⟨hx1, hx2.le⟩, ?_⟩
        rintro ⟨k, rfl⟩
        have hp_pos : 0 < p := hp.pos
        have h1 : N < k := by nlinarith
        have h2 : k < N + 1 := by nlinarith
        omega
    have hIoc_prod : (∏ x ∈ Finset.Ioo (p * N) (p * (N + 1)), x) * (p * (N + 1)) =
        ∏ x ∈ Finset.Ioc (p * N) (p * (N + 1)), x := by
      have hmem : p * (N + 1) ∉ Finset.Ioo (p * N) (p * (N + 1)) := by simp
      have heq : Finset.Ioc (p * N) (p * (N + 1)) =
          insert (p * (N + 1)) (Finset.Ioo (p * N) (p * (N + 1))) := by
        ext x
        simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]
        have hp_pos : 0 < p := hp.pos
        constructor
        · rintro ⟨hx1, hx2⟩
          rcases eq_or_lt_of_le hx2 with rfl | hxlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hx1, hxlt⟩
        · rintro (rfl | ⟨hx1, hx2⟩)
          · exact ⟨by nlinarith, le_rfl⟩
          · exact ⟨hx1, hx2.le⟩
      rw [heq, Finset.prod_insert hmem, mul_comm]
    have hfac_Ioc : (p * N).factorial * (∏ x ∈ Finset.Ioc (p * N) (p * (N + 1)), x) =
        (p * (N + 1)).factorial := by
      have hsub : ∀ a b : ℕ, a ≤ b → a.factorial * (∏ x ∈ Finset.Ioc a b, x) = b.factorial := by
        intro a b hab
        induction b with
        | zero =>
          have ha : a = 0 := by omega
          subst ha
          simp
        | succ b ihb =>
          rcases eq_or_lt_of_le hab with rfl | hlt
          · simp
          · have hab' : a ≤ b := by omega
            have hIoc_ins : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
              ext x
              simp only [Finset.mem_Ioc, Finset.mem_insert]
              omega
            have hnot : b + 1 ∉ Finset.Ioc a b := by simp
            rw [hIoc_ins, Finset.prod_insert hnot, mul_comm (b + 1), ← mul_assoc, ihb hab',
              Nat.factorial_succ, mul_comm]
      exact hsub (p * N) (p * (N + 1)) (by nlinarith [hp.pos])
    rw [hfilt, Finset.prod_union hdisj_f, hIoc_filt]
    calc
      (∏ j ∈ (Finset.Icc 1 (p * N)).filter (fun j => ¬ p ∣ j), j) *
          (∏ x ∈ Finset.Ioo (p * N) (p * (N + 1)), x) * (N + 1).factorial * p ^ (N + 1)
          = ((∏ j ∈ (Finset.Icc 1 (p * N)).filter (fun j => ¬ p ∣ j), j) *
              N.factorial * p ^ N) *
              ((∏ x ∈ Finset.Ioo (p * N) (p * (N + 1)), x) * (p * (N + 1))) := by
              rw [Nat.factorial_succ, pow_succ]
              ring
      _ = (p * N).factorial * (∏ x ∈ Finset.Ioc (p * N) (p * (N + 1)), x) := by
              rw [ih, hIoc_prod]
      _ = (p * (N + 1)).factorial := hfac_Ioc

noncomputable def Pblock (p q k : ℕ) : ℚ :=
  ∏ j ∈ (Finset.Ico 1 q).filter (fun j => ¬ p ∣ j), ((k : ℚ) * (q : ℚ) + (j : ℚ))

lemma Pblock_zero_pos (p q : ℕ) : 0 < Pblock p q 0 := by
  unfold Pblock
  apply Finset.prod_pos
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Ico] at hj
  have hj0 : 0 < (j : ℚ) := by exact_mod_cast hj.1.1
  simpa using hj0

lemma Pblock_zero_ne_zero (p q : ℕ) : Pblock p q 0 ≠ 0 :=
  (Pblock_zero_pos p q).ne'

lemma prod_Icc_mul_eq_prod_Pblock (p q L : ℕ) (hpq : p ∣ q) (hq0 : 0 < q) :
    (∏ r ∈ (Finset.Icc 1 (L * q)).filter (fun r => ¬ p ∣ r), (r : ℚ)) =
      ∏ k ∈ Finset.range L, Pblock p q k := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hsplit : (Finset.Icc 1 ((L + 1) * q)).filter (fun r => ¬ p ∣ r) =
        (Finset.Icc 1 (L * q)).filter (fun r => ¬ p ∣ r) ∪
          (Finset.Ioc (L * q) ((L + 1) * q)).filter (fun r => ¬ p ∣ r) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hr1, hr2⟩, hnd⟩
        by_cases hle : r ≤ L * q
        · exact Or.inl ⟨⟨hr1, hle⟩, hnd⟩
        · exact Or.inr ⟨⟨by omega, hr2⟩, hnd⟩
      · rintro (⟨⟨hr1, hr2⟩, hnd⟩ | ⟨⟨hr1, hr2⟩, hnd⟩)
        · exact ⟨⟨hr1, by nlinarith⟩, hnd⟩
        · exact ⟨⟨by omega, hr2⟩, hnd⟩
    have hdisj : Disjoint ((Finset.Icc 1 (L * q)).filter (fun r => ¬ p ∣ r))
        ((Finset.Ioc (L * q) ((L + 1) * q)).filter (fun r => ¬ p ∣ r)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr1
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hr2
      omega
    have hbij : (∏ r ∈ (Finset.Ioc (L * q) ((L + 1) * q)).filter (fun r => ¬ p ∣ r), (r : ℚ)) =
        Pblock p q L := by
      unfold Pblock
      symm
      refine Finset.prod_bij (fun j _ => L * q + j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at hj ⊢
        refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
        intro hdvd
        exact hj.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpq L)).mp hdvd)
      · intro j₁ _ j₂ _ h
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico] at hr ⊢
        have hlt_q : r - L * q < q := by
          have hle : r - L * q ≤ q := by
            have : (L + 1) * q = L * q + q := by ring
            omega
          refine lt_of_le_of_ne hle ?_
          intro heq
          apply hr.2
          have hreq : r = (L + 1) * q := by
            have : (L + 1) * q = L * q + q := by ring
            omega
          rw [hreq]
          exact dvd_mul_of_dvd_right hpq (L + 1)
        refine ⟨r - L * q, ⟨⟨by omega, hlt_q⟩, ?_⟩, by omega⟩
        intro hdvd
        apply hr.2
        have : r = L * q + (r - L * q) := by omega
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_right hpq L) hdvd
      · intro j _
        push_cast
        ring
    rw [hsplit, Finset.prod_union hdisj, ih, hbij, Finset.prod_range_succ]

lemma c_ratio_eq_prod_Pblock (p a u : ℕ) (hp : p.Prime) :
    let m := p ^ a * u
    let q := p ^ (a + 1)
    (c (p * m) : ℚ) / (c m : ℚ) =
      (∏ k ∈ Finset.range (3 * u), (Pblock p q k / Pblock p q 0)) /
        (∏ k ∈ Finset.range u, (Pblock p q k / Pblock p q 0)) ^ 3 := by
  intro m q
  let A : ℕ → ℚ := fun N => ∏ r ∈ (Finset.Icc 1 (p * N)).filter (fun r => ¬ p ∣ r), (r : ℚ)
  have hAm_eq : A m * (m.factorial : ℚ) * (p : ℚ) ^ m = ((p * m).factorial : ℚ) := by
    dsimp [A]
    rw [← Nat.cast_prod]
    exact_mod_cast prod_not_dvd_mul_factorial_mul_pow p m hp
  have hA3m_eq : A (3 * m) * ((3 * m).factorial : ℚ) * (p : ℚ) ^ (3 * m) =
      ((p * (3 * m)).factorial : ℚ) := by
    dsimp [A]
    rw [← Nat.cast_prod]
    exact_mod_cast prod_not_dvd_mul_factorial_mul_pow p (3 * m) hp
  have hc1 : (c (p * m) : ℚ) * ((p * m).factorial : ℚ) ^ 3 = ((3 * (p * m)).factorial : ℚ) := by
    exact_mod_cast c_mul_factorial_cube (p * m)
  have hc2 : (c m : ℚ) * (m.factorial : ℚ) ^ 3 = ((3 * m).factorial : ℚ) := by
    exact_mod_cast c_mul_factorial_cube m
  have hAm_pos : 0 < A m := by
    apply Finset.prod_pos
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    exact_mod_cast hr.1.1
  have hm_fac : (m.factorial : ℚ) ≠ 0 := by positivity
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcm0 : (c m : ℚ) ≠ 0 := by exact_mod_cast c_ne_zero m
  have hratio_A : (c (p * m) : ℚ) / (c m : ℚ) = A (3 * m) / (A m) ^ 3 := by
    have hmul_eq : (c (p * m) : ℚ) * (A m) ^ 3 * (m.factorial : ℚ) ^ 3 * (p : ℚ) ^ (3 * m) =
        A (3 * m) * (c m : ℚ) * (m.factorial : ℚ) ^ 3 * (p : ℚ) ^ (3 * m) := by
      calc
        (c (p * m) : ℚ) * (A m) ^ 3 * (m.factorial : ℚ) ^ 3 * (p : ℚ) ^ (3 * m)
            = (c (p * m) : ℚ) * (A m * (m.factorial : ℚ) * (p : ℚ) ^ m) ^ 3 := by
              rw [mul_pow, mul_pow, ← pow_mul, mul_comm m 3]; ring
        _ = (c (p * m) : ℚ) * ((p * m).factorial : ℚ) ^ 3 := by rw [hAm_eq]
        _ = ((3 * (p * m)).factorial : ℚ) := hc1
        _ = ((p * (3 * m)).factorial : ℚ) := by rw [mul_left_comm 3 p m]
        _ = A (3 * m) * ((3 * m).factorial : ℚ) * (p : ℚ) ^ (3 * m) := hA3m_eq.symm
        _ = A (3 * m) * ((c m : ℚ) * (m.factorial : ℚ) ^ 3) * (p : ℚ) ^ (3 * m) := by rw [hc2]
        _ = A (3 * m) * (c m : ℚ) * (m.factorial : ℚ) ^ 3 * (p : ℚ) ^ (3 * m) := by ring
    have hcancel : (m.factorial : ℚ) ^ 3 * (p : ℚ) ^ (3 * m) ≠ 0 := by positivity
    have hAm3 : (c (p * m) : ℚ) * (A m) ^ 3 = A (3 * m) * (c m : ℚ) := by
      apply mul_right_cancel₀ hcancel
      linear_combination hmul_eq
    field_simp [hAm_pos.ne', hcm0]
    linarith
  have hpq : p ∣ q := ⟨p ^ a, by simp [q, pow_succ, mul_comm]⟩
  have hq0 : 0 < q := pow_pos hp.pos _
  have hpm_q : p * m = u * q := by simp [m, q, pow_succ]; ring
  have hp3m_q : p * (3 * m) = (3 * u) * q := by simp [m, q, pow_succ]; ring
  have hAm_P : A m = ∏ k ∈ Finset.range u, Pblock p q k := by
    change (∏ r ∈ (Finset.Icc 1 (p * m)).filter (fun r => ¬ p ∣ r), (r : ℚ)) = _
    rw [hpm_q]
    exact prod_Icc_mul_eq_prod_Pblock p q u hpq hq0
  have hA3m_P : A (3 * m) = ∏ k ∈ Finset.range (3 * u), Pblock p q k := by
    change (∏ r ∈ (Finset.Icc 1 (p * (3 * m))).filter (fun r => ¬ p ∣ r), (r : ℚ)) = _
    rw [hp3m_q]
    exact prod_Icc_mul_eq_prod_Pblock p q (3 * u) hpq hq0
  have hP0 : Pblock p q 0 ≠ 0 := Pblock_zero_ne_zero p q
  rw [hratio_A, hAm_P, hA3m_P]
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  have h3u : (Pblock p q 0) ^ (3 * u) = ((Pblock p q 0) ^ u) ^ 3 := by
    rw [← pow_mul, mul_comm u 3]
  field_simp [hP0]
  rw [h3u]

lemma padicGe_one_add_mul_sub_one {p : ℕ} (hp : p.Prime) {v : ℤ} (hv : 0 ≤ v) {x y : ℚ}
    (hx : PadicGe p v (x - 1)) (hy : PadicGe p v (y - 1)) :
    PadicGe p v (x * y - 1) := by
  have hy0 : PadicGe p 0 y := by
    have : y = 1 + (y - 1) := by ring
    rw [this]
    exact padicGe_add hp (padicGe_one hp) (padicGe_mono hp hv hy)
  have heq : x * y - 1 = (x - 1) * y + (y - 1) := by ring
  rw [heq]
  have hmul := padicGe_mul hp hx hy0
  rw [add_zero] at hmul
  exact padicGe_add hp hmul hy

lemma padicGe_one_add_prod_sub_one {ι : Type*} {p : ℕ} (hp : p.Prime) {v : ℤ} (hv : 0 ≤ v)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PadicGe p v (f i - 1)) :
    PadicGe p v ((∏ i ∈ s, f i) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using padicGe_zero p hp v
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact padicGe_one_add_mul_sub_one hp hv (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma padicGe_one_add_inv_sub_one {p : ℕ} (hp : p.Prime) {v : ℕ} (_hv : 1 ≤ v) {x : ℚ}
    (hx : PadicGe p (v : ℤ) (x - 1)) : PadicGe p (v : ℤ) (1 / x - 1) := by
  rcases hx with ⟨num, den, hden, hden0, hsub⟩
  have hx_eq : x = ((den : ℤ) + (p : ℤ) ^ v * num : ℤ) / (den : ℚ) := by
    have hdq : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden0
    have heq : x = 1 + (p : ℚ) ^ (v : ℤ) * ((num : ℚ) / (den : ℚ)) := by linarith
    rw [heq, zpow_natCast]
    push_cast
    field_simp
  let denomZ : ℤ := (den : ℤ) + (p : ℤ) ^ v * num
  have hndvd_Z : ¬ (p : ℤ) ∣ denomZ := by
    intro hpd
    have hp_pow : (p : ℤ) ∣ (p : ℤ) ^ v * num :=
      dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) num
    have hpd_den : (p : ℤ) ∣ (den : ℤ) := by
      have : (den : ℤ) = denomZ - (p : ℤ) ^ v * num := by dsimp [denomZ]; ring
      rw [this]
      exact dvd_sub hpd hp_pow
    exact hden (by exact_mod_cast hpd_den)
  have hdenomZ_ne : denomZ ≠ 0 := by
    intro h0
    apply hndvd_Z
    rw [h0]
    exact dvd_zero _
  let denomNat : ℕ := denomZ.natAbs
  have hdenomNat0 : denomNat ≠ 0 := Int.natAbs_ne_zero.mpr hdenomZ_ne
  have hndvd_Nat : ¬ p ∣ denomNat := by
    intro hpd
    apply hndvd_Z
    exact Int.natCast_dvd.mpr hpd
  have hdenq : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden0
  have hdenomZq : (denomZ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenomZ_ne
  have hinv_sub : 1 / x - 1 = (1 - x) / x := by
    field_simp [show x ≠ 0 by rw [hx_eq]; exact div_ne_zero hdenomZq hdenq]
  have h1_sub_x : 1 - x = - ((p : ℚ) ^ (v : ℤ) * ((num : ℚ) / (den : ℚ))) := by linarith
  have hquot : 1 / x - 1 = (p : ℚ) ^ (v : ℤ) * ((-num : ℤ) / (denomZ : ℚ)) := by
    rw [hinv_sub, h1_sub_x, hx_eq]
    have hdenomZ_q : ((den : ℤ) + (p : ℤ) ^ v * num : ℤ) = denomZ := rfl
    rw [hdenomZ_q]
    push_cast
    field_simp [hdenq, hdenomZq]
  rcases Int.natAbs_eq denomZ with hpos | hneg
  · refine ⟨-num, denomNat, hndvd_Nat, hdenomNat0, ?_⟩
    rw [hquot]
    have hq_pos : (denomZ : ℚ) = (denomNat : ℚ) := by
      simpa [denomNat] using congrArg (Int.cast : ℤ → ℚ) hpos
    rw [hq_pos]
  · refine ⟨num, denomNat, hndvd_Nat, hdenomNat0, ?_⟩
    rw [hquot]
    have hq_neg : (denomZ : ℚ) = -(denomNat : ℚ) := by
      simpa [denomNat] using congrArg (Int.cast : ℤ → ℚ) hneg
    rw [hq_neg]
    push_cast
    ring

lemma padicGe_prod_add_one_sub_linear {ι : Type*} {p : ℕ} (hp : p.Prime) {v : ℤ} (hv : 0 ≤ v)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PadicGe p v (f i)) :
    PadicGe p (2 * v) ((∏ i ∈ s, (1 + f i)) - (1 + ∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using padicGe_zero p hp (2 * v)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    set P := ∏ i ∈ s, (1 + f i)
    set S := ∑ i ∈ s, f i
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfa0 : PadicGe p 0 (1 + f a) :=
      padicGe_add hp (padicGe_one hp) (padicGe_mono hp hv hfa)
    have hS : PadicGe p v S :=
      padicGe_sum hp v s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih : PadicGe p (2 * v) (P - (1 + S)) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (1 + f a) * P - (1 + (f a + S)) = (1 + f a) * (P - (1 + S)) + f a * S := by
      ring
    rw [heq]
    have h1 := padicGe_mul hp hfa0 hih
    rw [zero_add] at h1
    have h2 := padicGe_mul hp hfa hS
    rw [← two_mul] at h2
    exact padicGe_add hp h1 h2

lemma Pblock_div_zero_eq_half_prod (p a k : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    let q := p ^ (a + 1)
    let H := (Finset.Icc 1 (q / 2)).filter (fun j => ¬ p ∣ j)
    Pblock p q k / Pblock p q 0 =
      ∏ j ∈ H, (1 + (k : ℚ) * ((k : ℚ) + 1) * (q : ℚ) ^ 2 / ((j : ℚ) * ((q - j : ℕ) : ℚ))) := by
  intro q H
  have hq_odd : q % 2 = 1 := by
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    exact Nat.odd_iff.mp (hp_odd.pow)
  have hsplit : (Finset.Ico 1 q).filter (fun j => ¬ p ∣ j) =
      H ∪ (Finset.Ioc (q / 2) (q - 1)).filter (fun j => ¬ p ∣ j) := by
    ext j
    simp only [H, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_Ioc]
    omega
  have hdisj : Disjoint H ((Finset.Ioc (q / 2) (q - 1)).filter (fun j => ¬ p ∣ j)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [H, Finset.mem_filter, Finset.mem_Icc] at hj1
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hj2
    omega
  have hbij : ∀ g : ℕ → ℚ,
      (∏ j ∈ (Finset.Ioc (q / 2) (q - 1)).filter (fun j => ¬ p ∣ j), g j) =
        ∏ j ∈ H, g (q - j) := by
    intro g
    symm
    refine Finset.prod_bij (fun j _ => q - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [H, Finset.mem_filter, Finset.mem_Icc] at hj
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro hdvd
      apply hj.2
      have hqp : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero a)
      have hj_eq : j = q - (q - j) := by omega
      rw [hj_eq]
      exact Nat.dvd_sub hqp hdvd
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [H, Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hr
      simp only [H, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨q - r, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      intro hdvd
      apply hr.2
      have hqp : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero a)
      have hr_eq : r = q - (q - r) := by omega
      rw [hr_eq]
      exact Nat.dvd_sub hqp hdvd
    · intro _ _; rfl
  have hP0_eq : Pblock p q 0 = ∏ j ∈ H, ((j : ℚ) * ((q - j : ℕ) : ℚ)) := by
    unfold Pblock
    rw [hsplit, Finset.prod_union hdisj, hbij]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [← Finset.prod_mul_distrib]
  have hPk_eq : Pblock p q k =
      ∏ j ∈ H, (((k : ℚ) * (q : ℚ) + (j : ℚ)) * ((k : ℚ) * (q : ℚ) + ((q - j : ℕ) : ℚ))) := by
    unfold Pblock
    rw [hsplit, Finset.prod_union hdisj, hbij]
    rw [← Finset.prod_mul_distrib]
  rw [hPk_eq, hP0_eq, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [H, Finset.mem_filter, Finset.mem_Icc] at hj
  have hj_pos : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hj.1.1)
  have hqj_nat : 0 < q - j := by omega
  have hqj_pos : ((q - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqj_nat.ne'
  have hqj_cast : ((q - j : ℕ) : ℚ) = (q : ℚ) - (j : ℚ) := Nat.cast_sub (by omega)
  rw [hqj_cast] at hqj_pos ⊢
  field_simp [hj_pos, hqj_pos]
  ring

lemma sum_inv_sq_zmod_zero_or_three (p a : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    let q := p ^ (a + 1)
    let J := (Finset.Ico 1 q).filter (fun j => ¬ p ∣ j)
    let T : ZMod q := ∑ j ∈ J, ((j : ZMod q)⁻¹) ^ 2
    (3 : ZMod q) * T = 0 := by
  intro q J T
  have hq0 : 0 < q := pow_pos hp.pos _
  have hcop2 : Nat.Coprime 2 q := by
    apply Nat.Coprime.pow_right
    have hp2 : p ≠ 2 := by omega
    exact (Nat.coprime_primes (by decide) hp).mpr hp2.symm
  have hu2 : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop2
  let f : ℕ → ℕ := fun j => (2 * j) % q
  have hT_eq : T = ∑ j ∈ J, ((f j : ZMod q)⁻¹) ^ 2 := by
    dsimp [T]
    symm
    refine Finset.sum_bij (fun j _ => f j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [J, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
      have hcopj : Nat.Coprime j q :=
        Nat.Coprime.pow_right _ (hp.coprime_iff_not_dvd.mpr hj.2).symm
      have hcop2j : Nat.Coprime (2 * j) q := hcop2.mul_left hcopj
      have hcopf : Nat.Coprime (f j) q := by
        dsimp [f, Nat.Coprime]
        rw [← Nat.gcd_rec]
        exact hcop2j.symm
      have hf_ne0 : f j ≠ 0 := by
        intro h0
        have hq_le1 : q = 1 := by
          rw [h0] at hcopf
          simpa using hcopf
        have : 3 ≤ q := le_trans hp3 (Nat.le_self_pow (Nat.succ_ne_zero a) p)
        omega
      have hndvd : ¬ p ∣ f j := by
        intro hpd
        have hqp : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero a)
        have : p ∣ Nat.gcd (f j) q := Nat.dvd_gcd hpd hqp
        rw [hcopf] at this
        exact hp.not_dvd_one this
      exact ⟨⟨Nat.pos_of_ne_zero hf_ne0, Nat.mod_lt _ hq0⟩, hndvd⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [J, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
      have heqZ : ((2 * j₁ : ℕ) : ZMod q) = ((2 * j₂ : ℕ) : ZMod q) := by
        have h1 : ((f j₁ : ℕ) : ZMod q) = ((2 * j₁ : ℕ) : ZMod q) := by
          simp [f, ZMod.natCast_mod]
        have h2 : ((f j₂ : ℕ) : ZMod q) = ((2 * j₂ : ℕ) : ZMod q) := by
          simp [f, ZMod.natCast_mod]
        rw [← h1, ← h2, heq]
      push_cast at heqZ
      have hjZ : (j₁ : ZMod q) = (j₂ : ZMod q) := hu2.mul_left_cancel heqZ
      have := congrArg ZMod.val hjZ
      rwa [ZMod.val_natCast_of_lt hj₁.1.2, ZMod.val_natCast_of_lt hj₂.1.2] at this
    · intro y hy
      simp only [J, Finset.mem_filter, Finset.mem_Ico] at hy
      let u2 := hu2.unit
      let xZ : ZMod q := (u2⁻¹ : (ZMod q)ˣ) * (y : ZMod q)
      refine ⟨xZ.val, ?_, ?_⟩
      · simp only [J, Finset.mem_filter, Finset.mem_Ico]
        have : NeZero q := ⟨hq0.ne'⟩
        have hcop_y : Nat.Coprime y q :=
          Nat.Coprime.pow_right _ (hp.coprime_iff_not_dvd.mpr hy.2).symm
        have huy : IsUnit (y : ZMod q) := (ZMod.isUnit_iff_coprime y q).mpr hcop_y
        have hux : IsUnit xZ := (Units.isUnit _).mul huy
        have hx_cast : (xZ.val : ZMod q) = xZ := ZMod.natCast_zmod_val xZ
        have hcop_x : Nat.Coprime xZ.val q := (ZMod.isUnit_iff_coprime xZ.val q).mp (by rwa [hx_cast])
        have hx_ne0 : xZ.val ≠ 0 := by
          intro h0
          rw [h0] at hcop_x
          have : q = 1 := by simpa using hcop_x
          have : 3 ≤ q := le_trans hp3 (Nat.le_self_pow (Nat.succ_ne_zero a) p)
          omega
        have hndvd_x : ¬ p ∣ xZ.val := by
          intro hpd
          have : p ∣ Nat.gcd xZ.val q := Nat.dvd_gcd hpd (dvd_pow_self p (Nat.succ_ne_zero a))
          rw [hcop_x] at this
          exact hp.not_dvd_one this
        exact ⟨⟨Nat.pos_of_ne_zero hx_ne0, ZMod.val_lt xZ⟩, hndvd_x⟩
      · have : NeZero q := ⟨hq0.ne'⟩
        dsimp [f]
        have hcast : ((2 * xZ.val : ℕ) : ZMod q) = (y : ZMod q) := by
          calc
            ((2 * xZ.val : ℕ) : ZMod q) = 2 * (xZ.val : ZMod q) := by push_cast; rfl
            _ = 2 * xZ := by rw [ZMod.natCast_zmod_val]
            _ = (u2 : ZMod q) * ((u2⁻¹ : (ZMod q)ˣ) * (y : ZMod q)) := by
              dsimp [xZ]
              rw [hu2.unit_spec]
            _ = (y : ZMod q) := by rw [← mul_assoc, Units.mul_inv, one_mul]
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hy.1.2] at hval
        exact hval
    · intro _ _; rfl
  have hT_four : (4 : ZMod q) * T = T := by
    calc
      (4 : ZMod q) * T = (4 : ZMod q) * ∑ j ∈ J, ((f j : ZMod q)⁻¹) ^ 2 := by rw [← hT_eq]
      _ = ∑ j ∈ J, (4 : ZMod q) * ((f j : ZMod q)⁻¹) ^ 2 := by rw [Finset.mul_sum]
      _ = ∑ j ∈ J, ((j : ZMod q)⁻¹) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [J, Finset.mem_filter, Finset.mem_Ico] at hj
        have hfj : (f j : ZMod q) = (2 : ZMod q) * (j : ZMod q) := by
          simp [f, ZMod.natCast_mod]
        have hcopj : Nat.Coprime j q :=
          Nat.Coprime.pow_right _ (hp.coprime_iff_not_dvd.mpr hj.2).symm
        have huj : IsUnit (j : ZMod q) := (ZMod.isUnit_iff_coprime j q).mpr hcopj
        have h2inv : (2 * (j : ZMod q))⁻¹ = (2 : ZMod q)⁻¹ * (j : ZMod q)⁻¹ := by
          refine ZMod.inv_eq_of_mul_eq_one q _ _ ?_
          calc
            2 * (j : ZMod q) * ((2 : ZMod q)⁻¹ * (j : ZMod q)⁻¹)
                = (2 * (2 : ZMod q)⁻¹) * ((j : ZMod q) * (j : ZMod q)⁻¹) := by ring
            _ = 1 * 1 := by rw [ZMod.mul_inv_of_unit _ hu2, ZMod.mul_inv_of_unit _ huj]
            _ = 1 := mul_one 1
        rw [hfj, h2inv, mul_pow]
        have h2sq : (4 : ZMod q) * ((2 : ZMod q)⁻¹) ^ 2 = 1 := by
          calc
            (4 : ZMod q) * ((2 : ZMod q)⁻¹) ^ 2 = ((2 : ZMod q) * (2 : ZMod q)⁻¹) ^ 2 := by ring
            _ = 1 ^ 2 := by rw [ZMod.mul_inv_of_unit _ hu2]
            _ = 1 := one_pow 2
        calc
          (4 : ZMod q) * (((2 : ZMod q)⁻¹) ^ 2 * ((j : ZMod q)⁻¹) ^ 2)
              = ((4 : ZMod q) * ((2 : ZMod q)⁻¹) ^ 2) * ((j : ZMod q)⁻¹) ^ 2 := by ring
          _ = ((j : ZMod q)⁻¹) ^ 2 := by rw [h2sq, one_mul]
  calc
    (3 : ZMod q) * T = (4 : ZMod q) * T - T := by ring
    _ = T - T := by rw [hT_four]
    _ = 0 := sub_self T

lemma padicGe_S_half (p a : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    let q := p ^ (a + 1)
    let H := (Finset.Icc 1 (q / 2)).filter (fun j => ¬ p ∣ j)
    let S : ℚ := ∑ j ∈ H, (1 : ℚ) / ((j : ℚ) * ((q - j : ℕ) : ℚ))
    PadicGe p (if p = 3 then (a : ℤ) else ((a + 1 : ℕ) : ℤ)) S := by
  intro q H S
  have hq0 : 0 < q := pow_pos hp.pos _
  have hq_odd : q % 2 = 1 := Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).pow)
  let D : ℕ := ∏ j ∈ H, (j * (q - j))
  have hD_pos : 0 < D := by
    apply Finset.prod_pos
    intro j hj
    simp only [H, Finset.mem_filter, Finset.mem_Icc] at hj
    exact Nat.mul_pos hj.1.1 (by omega)
  have hD_ne0 : D ≠ 0 := hD_pos.ne'
  have hndvd_D : ¬ p ∣ D := by
    dsimp [D]
    have hprod_ndvd : ∀ s : Finset ℕ, (∀ j ∈ s, j ∈ H) → ¬ p ∣ ∏ j ∈ s, j * (q - j) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simpa using hp.not_dvd_one
      | insert j s hj_not ih =>
        rw [Finset.prod_insert hj_not]
        intro hpd
        have hjH := hs j (Finset.mem_insert_self j s)
        simp only [H, Finset.mem_filter, Finset.mem_Icc] at hjH
        rcases hp.dvd_mul.mp hpd with h1 | h2
        · rcases hp.dvd_mul.mp h1 with h1a | h1b
          · exact hjH.2 h1a
          · have hqp : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero a)
            have hj_eq : j = q - (q - j) := by omega
            apply hjH.2
            rw [hj_eq]
            exact Nat.dvd_sub hqp h1b
        · exact ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)) h2
    exact hprod_ndvd H (fun _ hj => hj)
  let N_S : ℕ := ∑ j ∈ H, D / (j * (q - j))
  have hS_eq : S = (N_S : ℚ) / (D : ℚ) := by
    dsimp [S, N_S]
    rw [Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have hdvd_j : j * (q - j) ∣ D := Finset.dvd_prod_of_mem _ hj
    have hmul : (D / (j * (q - j)) : ℕ) * (j * (q - j)) = D := Nat.div_mul_cancel hdvd_j
    have hmulq : ((D / (j * (q - j)) : ℕ) : ℚ) * ((j : ℚ) * ((q - j : ℕ) : ℚ)) = (D : ℚ) := by
      exact_mod_cast hmul
    simp only [H, Finset.mem_filter, Finset.mem_Icc] at hj
    have hjq0 : (j : ℚ) * ((q - j : ℕ) : ℚ) ≠ 0 := by
      have hqj_pos : 0 < q - j := by omega
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hj.1.1)) (Nat.cast_ne_zero.mpr hqj_pos.ne')
    have hDq0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_ne0
    rw [eq_comm, div_eq_div_iff hDq0 hjq0, one_mul, hmulq]
  let J := (Finset.Ico 1 q).filter (fun j => ¬ p ∣ j)
  let T : ZMod q := ∑ j ∈ J, ((j : ZMod q)⁻¹) ^ 2
  have h2NS_zmod : ((2 * N_S : ℕ) : ZMod q) = -(D : ZMod q) * T := by
    have hsplit : J = H ∪ (Finset.Ioc (q / 2) (q - 1)).filter (fun j => ¬ p ∣ j) := by
      ext j
      simp only [J, H, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc,
        Finset.mem_Ioc]
      omega
    have hdisj : Disjoint H ((Finset.Ioc (q / 2) (q - 1)).filter (fun j => ¬ p ∣ j)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [H, Finset.mem_filter, Finset.mem_Icc] at hj1
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hj2
      omega
    have hT_half : T = ∑ j ∈ H, (((j : ZMod q)⁻¹) ^ 2 + (((q - j : ℕ) : ZMod q)⁻¹) ^ 2) := by
      dsimp [T]
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_add_distrib]
      congr 1
      symm
      refine Finset.sum_bij (fun j _ => q - j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [H, Finset.mem_filter, Finset.mem_Icc] at hj
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro hdvd
        apply hj.2
        have : j = q - (q - j) := by omega
        rw [this]
        exact Nat.dvd_sub (dvd_pow_self p (Nat.succ_ne_zero a)) hdvd
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [H, Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hr
        simp only [H, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨q - r, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        intro hdvd
        apply hr.2
        have : r = q - (q - r) := by omega
        rw [this]
        exact Nat.dvd_sub (dvd_pow_self p (Nat.succ_ne_zero a)) hdvd
      · intro _ _; rfl
    have hT_half2 : T = 2 * ∑ j ∈ H, ((j : ZMod q)⁻¹) ^ 2 := by
      rw [hT_half, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [H, Finset.mem_filter, Finset.mem_Icc] at hj
      have hcopj : Nat.Coprime j q :=
        Nat.Coprime.pow_right _ (hp.coprime_iff_not_dvd.mpr hj.2).symm
      have huj : IsUnit (j : ZMod q) := (ZMod.isUnit_iff_coprime j q).mpr hcopj
      have hqj : ((q - j : ℕ) : ZMod q) = -(j : ZMod q) := by
        rw [Nat.cast_sub (by omega)]
        simp
      have hneg_inv : (-(j : ZMod q))⁻¹ = -(j : ZMod q)⁻¹ := by
        refine ZMod.inv_eq_of_mul_eq_one q _ _ ?_
        calc
          -(j : ZMod q) * -(j : ZMod q)⁻¹ = (j : ZMod q) * (j : ZMod q)⁻¹ := by ring
          _ = 1 := ZMod.mul_inv_of_unit _ huj
      rw [hqj, hneg_inv, neg_sq, two_mul]
    rw [hT_half2]
    push_cast [N_S]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hjH
    have hj := hjH
    simp only [H, Finset.mem_filter, Finset.mem_Icc] at hj
    have hdvd_j : j * (q - j) ∣ D := Finset.dvd_prod_of_mem _ hjH
    have hmul : (D / (j * (q - j)) : ℕ) * (j * (q - j)) = D := Nat.div_mul_cancel hdvd_j
    have hmulZ : ((D / (j * (q - j)) : ℕ) : ZMod q) * (j : ZMod q) * ((q - j : ℕ) : ZMod q) =
        (D : ZMod q) := by
      have := congrArg (Nat.cast : ℕ → ZMod q) hmul
      simpa [mul_assoc] using this
    have hqj : ((q - j : ℕ) : ZMod q) = -(j : ZMod q) := by
      rw [Nat.cast_sub (by omega)]
      simp
    have hcopj : Nat.Coprime j q :=
      Nat.Coprime.pow_right _ (hp.coprime_iff_not_dvd.mpr hj.2).symm
    have huj : IsUnit (j : ZMod q) := (ZMod.isUnit_iff_coprime j q).mpr hcopj
    have hmul_sq : ((D / (j * (q - j)) : ℕ) : ZMod q) * (j : ZMod q) ^ 2 = -(D : ZMod q) := by
      rw [hqj] at hmulZ
      linear_combination -hmulZ
    calc
      2 * ((D / (j * (q - j)) : ℕ) : ZMod q)
          = 2 * (((D / (j * (q - j)) : ℕ) : ZMod q) * ((j : ZMod q) ^ 2 * ((j : ZMod q)⁻¹) ^ 2)) := by
            rw [← mul_pow, ZMod.mul_inv_of_unit _ huj, one_pow, mul_one]
      _ = 2 * (((D / (j * (q - j)) : ℕ) : ZMod q) * (j : ZMod q) ^ 2) * ((j : ZMod q)⁻¹) ^ 2 := by ring
      _ = -(D : ZMod q) * (2 * ((j : ZMod q)⁻¹) ^ 2) := by rw [hmul_sq]; ring
  have h3T : (3 : ZMod q) * T = 0 := sum_inv_sq_zmod_zero_or_three p a hp hp3
  have hcop2 : Nat.Coprime 2 q := by
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_primes (by decide) hp).mpr (by omega)
  split_ifs with hp_eq3
  · subst hp_eq3
    have hdvd_nat : 3 ^ a ∣ N_S := by
      have h3_zmod : ((3 * (2 * N_S) : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_mul, h2NS_zmod]
        linear_combination -(D : ZMod q) * h3T
      have hq_dvd : q ∣ 3 * (2 * N_S) := (ZMod.natCast_eq_zero_iff (3 * (2 * N_S)) q).mp h3_zmod
      have h3a_dvd : 3 ^ a ∣ 2 * N_S := by
        have hq_eq : q = 3 * 3 ^ a := by simp [q, pow_succ, mul_comm]
        rw [hq_eq] at hq_dvd
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hq_dvd
      have hcop32 : Nat.Coprime (3 ^ a) 2 := Nat.Coprime.pow_left a (by decide)
      exact hcop32.dvd_of_dvd_mul_left h3a_dvd
    rcases hdvd_nat with ⟨t, ht⟩
    refine ⟨t, D, hndvd_D, hD_ne0, ?_⟩
    rw [hS_eq, ht, zpow_natCast]
    push_cast
    ring
  · have hcop3 : Nat.Coprime 3 q := by
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes (by decide) hp).mpr (by omega)
    have hu3 : IsUnit (3 : ZMod q) := (ZMod.isUnit_iff_coprime 3 q).mpr hcop3
    have hT0 : T = 0 := hu3.mul_left_cancel (by simpa using h3T)
    have h2NS0 : ((2 * N_S : ℕ) : ZMod q) = 0 := by rw [h2NS_zmod, hT0, mul_zero]
    have hq_dvd2 : q ∣ 2 * N_S := (ZMod.natCast_eq_zero_iff (2 * N_S) q).mp h2NS0
    have hq_dvd : q ∣ N_S := hcop2.symm.dvd_of_dvd_mul_left hq_dvd2
    rcases hq_dvd with ⟨t, ht⟩
    refine ⟨t, D, hndvd_D, hD_ne0, ?_⟩
    rw [hS_eq, ht, zpow_natCast]
    dsimp [q]
    push_cast
    ring

lemma padicGe_Pblock_div_zero_sub_one (p a k : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    PadicGe p (if p = 3 then (3 * a + 2 : ℤ) else (3 * a + 3 : ℤ))
      (Pblock p (p ^ (a + 1)) k / Pblock p (p ^ (a + 1)) 0 - 1) := by
  let q := p ^ (a + 1)
  let H := (Finset.Icc 1 (q / 2)).filter (fun j => ¬ p ∣ j)
  let f : ℕ → ℚ := fun j =>
    (k : ℚ) * ((k : ℚ) + 1) * (q : ℚ) ^ 2 / ((j : ℚ) * ((q - j : ℕ) : ℚ))
  have hP_eq : Pblock p q k / Pblock p q 0 = ∏ j ∈ H, (1 + f j) :=
    Pblock_div_zero_eq_half_prod p a k hp hp3
  have hf_val : ∀ j ∈ H, PadicGe p (2 * (a + 1 : ℤ)) (f j) := by
    intro j hj
    simp only [H, Finset.mem_filter, Finset.mem_Icc] at hj
    have hq_div : p ^ (2 * (a + 1)) ∣ q ^ 2 := by
      dsimp [q]
      rw [← pow_mul, mul_comm (a + 1) 2]
    have hj_ndvd : ¬ p ∣ j * (q - j) := by
      intro hpd
      rcases hp.dvd_mul.mp hpd with h1 | h2
      · exact hj.2 h1
      · have hqp : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero a)
        have hj_eq : j = q - (q - j) := by omega
        apply hj.2
        rw [hj_eq]
        exact Nat.dvd_sub hqp h2
    have hqj_pos : 0 < q - j := by
      have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
      have hq_odd : q % 2 = 1 := Nat.odd_iff.mp hp_odd.pow
      omega
    have hjqj_ne : j * (q - j) ≠ 0 := (Nat.mul_pos hj.1.1 hqj_pos).ne'
    have hterm_q : f j = ((k : ℚ) * ((k : ℚ) + 1)) * ((q ^ 2 : ℕ) / ((j * (q - j) : ℕ) : ℚ)) := by
      dsimp [f]
      push_cast
      ring
    rw [hterm_q]
    have hdiv : PadicGe p (2 * (a + 1 : ℤ)) ((q ^ 2 : ℕ) / ((j * (q - j) : ℕ) : ℚ)) := by
      let m := q ^ 2 / p ^ (2 * (a + 1))
      refine ⟨(m : ℤ), j * (q - j), hj_ndvd, hjqj_ne, ?_⟩
      have hq2_eq : (q ^ 2 : ℕ) = p ^ (2 * (a + 1)) * m :=
        (Nat.mul_div_cancel' hq_div).symm
      have h2a : (2 : ℤ) * ((a : ℤ) + 1) = ((2 * (a + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [h2a, zpow_natCast]
      have hq2q : ((q ^ 2 : ℕ) : ℚ) = (p : ℚ) ^ (2 * (a + 1)) * (m : ℚ) := by
        exact_mod_cast hq2_eq
      rw [hq2q, Int.cast_natCast]
      ring
    have hk_ge : PadicGe p 0 ((k : ℚ) * ((k : ℚ) + 1)) :=
      padicGe_mul hp (padicGe_of_nat hp k) (padicGe_add hp (padicGe_of_nat hp k) (padicGe_one hp))
    have := padicGe_mul hp hk_ge hdiv
    simpa [zero_add] using this
  have hprod_err := padicGe_prod_add_one_sub_linear hp (by omega : (0 : ℤ) ≤ 2 * (a + 1)) H f hf_val
  have hS_lin : ∑ j ∈ H, f j =
      ((k : ℚ) * ((k : ℚ) + 1) * (q : ℚ) ^ 2) *
        (∑ j ∈ H, (1 : ℚ) / ((j : ℚ) * ((q - j : ℕ) : ℚ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f]
    ring
  have hS_ge := padicGe_S_half p a hp hp3
  have hk2_ge : PadicGe p (2 * (a + 1 : ℤ)) ((k : ℚ) * ((k : ℚ) + 1) * (q : ℚ) ^ 2) := by
    have hk := padicGe_mul hp (padicGe_of_nat hp k) (padicGe_add hp (padicGe_of_nat hp k) (padicGe_one hp))
    have hq_ge : PadicGe p (2 * (a + 1 : ℤ)) ((q : ℚ) ^ 2) := by
      have := padicGe_of_nat_mul_pow hp (2 * (a + 1)) (n := q ^ 2) (by dsimp [q]; rw [← pow_mul, mul_comm (a+1) 2])
      simpa [Nat.cast_mul, Nat.cast_add] using this
    have := padicGe_mul hp hk hq_ge
    simpa [zero_add] using this
  have hS_lin_ge : PadicGe p (if p = 3 then (3 * a + 2 : ℤ) else (3 * a + 3 : ℤ)) (∑ j ∈ H, f j) := by
    rw [hS_lin]
    have hmul := padicGe_mul hp hk2_ge hS_ge
    refine padicGe_mono hp ?_ hmul
    split_ifs <;> omega
  have herr_mono : PadicGe p (if p = 3 then (3 * a + 2 : ℤ) else (3 * a + 3 : ℤ))
      ((∏ j ∈ H, (1 + f j)) - (1 + ∑ j ∈ H, f j)) := by
    refine padicGe_mono hp ?_ hprod_err
    split_ifs <;> omega
  have heq_sub : Pblock p q k / Pblock p q 0 - 1 =
      ((∏ j ∈ H, (1 + f j)) - (1 + ∑ j ∈ H, f j)) + (∑ j ∈ H, f j) := by
    rw [hP_eq]
    ring
  rw [heq_sub]
  exact padicGe_add hp herr_mono hS_lin_ge

lemma padicGe_c_ratio_sub_one (p a u : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    PadicGe p (if p = 3 then (3 * a + 2 : ℤ) else (3 * a + 3 : ℤ))
      ((c (p * (p ^ a * u)) : ℚ) / (c (p ^ a * u) : ℚ) - 1) := by
  rw [c_ratio_eq_prod_Pblock p a u hp]
  set v : ℤ := if p = 3 then (3 * a + 2 : ℤ) else (3 * a + 3 : ℤ)
  have hv_pos : (1 : ℕ) ≤ v.toNat := by
    dsimp [v]
    split_ifs <;> omega
  have hv_eq : (v.toNat : ℤ) = v := by
    dsimp [v]
    split_ifs <;> omega
  have hPblock : ∀ k, PadicGe p v (Pblock p (p ^ (a + 1)) k / Pblock p (p ^ (a + 1)) 0 - 1) :=
    fun k => padicGe_Pblock_div_zero_sub_one p a k hp hp3
  have hv0 : 0 ≤ v := by
    dsimp [v]
    split_ifs <;> omega
  have hnum : PadicGe p v ((∏ k ∈ Finset.range (3 * u), Pblock p (p ^ (a + 1)) k / Pblock p (p ^ (a + 1)) 0) - 1) :=
    padicGe_one_add_prod_sub_one hp hv0 _ _ (fun k _ => hPblock k)
  have hden0 : PadicGe p v ((∏ k ∈ Finset.range u, Pblock p (p ^ (a + 1)) k / Pblock p (p ^ (a + 1)) 0) - 1) :=
    padicGe_one_add_prod_sub_one hp hv0 _ _ (fun k _ => hPblock k)
  have hden3 : PadicGe p v ((∏ k ∈ Finset.range u, Pblock p (p ^ (a + 1)) k / Pblock p (p ^ (a + 1)) 0) ^ 3 - 1) := by
    have h2 := padicGe_one_add_mul_sub_one hp hv0 hden0 hden0
    have h3 := padicGe_one_add_mul_sub_one hp hv0 h2 hden0
    convert h3 using 2
    ring
  have hinv : PadicGe p v (1 / (∏ k ∈ Finset.range u, Pblock p (p ^ (a + 1)) k / Pblock p (p ^ (a + 1)) 0) ^ 3 - 1) := by
    rw [← hv_eq] at hden3 ⊢
    exact padicGe_one_add_inv_sub_one hp hv_pos hden3
  rw [div_eq_mul_one_div]
  exact padicGe_one_add_mul_sub_one hp hv0 hnum hinv

end A362732
