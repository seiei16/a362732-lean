import A362732Lean.Defs
import A362732Lean.PadicGe
import A362732Lean.Lemma1Ratio
import A362732Lean.Dwork
import A362732Lean.Carries

namespace A362732

open scoped BigOperators

/-!
## 1. p-adic valuation of `b p m / m` and combinatorial lower bounds
-/

lemma padicGe_c_pow_mul {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (u k : ℕ) :
    PadicGe p (multiplicity p (c u) : ℤ) (c (p ^ k * u) : ℚ) := by
  induction k with
  | zero =>
    simpa using padicGe_of_nat_mul_pow hp (multiplicity p (c u)) (pow_multiplicity_dvd p (c u))
  | succ k ih =>
    have hk_eq : p ^ (k + 1) * u = p * (p ^ k * u) := by ring
    have hc_ne : (c (p ^ k * u) : ℚ) ≠ 0 := by exact_mod_cast c_ne_zero _
    have heq : (c (p ^ (k + 1) * u) : ℚ) =
        (c (p ^ k * u) : ℚ) * (((c (p * (p ^ k * u)) : ℚ) / (c (p ^ k * u) : ℚ) - 1) + 1) := by
      rw [hk_eq]
      field_simp [hc_ne]
      ring
    have hr := padicGe_c_ratio_sub_one p k u hp hp3
    have hr0 : PadicGe p 0 ((c (p * (p ^ k * u)) : ℚ) / (c (p ^ k * u) : ℚ) - 1) :=
      padicGe_mono hp (by split_ifs <;> omega) hr
    simpa [heq] using padicGe_mul hp ih (padicGe_add hp hr0 (padicGe_one hp))

lemma padicGe_b_div {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    let a := multiplicity p m
    let u := m / p ^ a
    PadicGe p ((multiplicity p (c u) : ℤ) + 2 * (a : ℤ) - (if p = 3 ∧ 1 ≤ a then 1 else 0))
      ((b p m : ℚ) / (m : ℚ)) := by
  intro a u
  have hm0 : m ≠ 0 := by omega
  rcases nat_eq_pow_multiplicity_mul hp hm0 with ⟨a', u', hm_eq, hndvd_u, ha'⟩
  have ha : a = a' := ha'.symm
  have hu : u = u' := by
    dsimp [u]
    rw [ha, hm_eq, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have hinv : PadicGe p (-(a : ℤ)) (1 / (m : ℚ)) := by
    simpa using padicGe_inv_nat hp hm0
  by_cases ha0 : a = 0
  · have hndvd_m : ¬ p ∣ m := by
      rw [hm_eq, ← ha, ha0, pow_zero, one_mul]
      exact hndvd_u
    have hu_eq : u = m := by
      dsimp [u]
      rw [ha0, pow_zero, Nat.div_one]
    have hb_eq : (b p m : ℚ) / (m : ℚ) = (c u : ℚ) * (1 / (m : ℚ)) := by
      dsimp [b]
      simp only [hm0, hndvd_m, ↓reduceIte, hu_eq]
      push_cast
      ring
    rw [hb_eq, ha0]
    have hc_ge : PadicGe p (multiplicity p (c u) : ℤ) (c u : ℚ) :=
      padicGe_of_nat_mul_pow hp (multiplicity p (c u)) (pow_multiplicity_dvd p (c u))
    have hmul := padicGe_mul hp hc_ge hinv
    refine padicGe_mono hp ?_ hmul
    simp [ha0]
  · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
    have hpm : p ∣ m := by
      rw [hm_eq, ← ha]
      have hp_pow : p ^ a = p * p ^ (a - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel ha1]
      rw [hp_pow, mul_assoc]
      exact dvd_mul_right _ _
    have hm_mul : m = p * (p ^ (a - 1) * u) := by
      rw [hm_eq, ← ha, ← hu, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha1]
    have hm_div : m / p = p ^ (a - 1) * u := by
      rw [hm_mul, Nat.mul_div_cancel_left _ hp.pos]
    have hc_ne : (c (p ^ (a - 1) * u) : ℚ) ≠ 0 := by exact_mod_cast c_ne_zero _
    have hb_eq : (b p m : ℚ) / (m : ℚ) =
        (c (p ^ (a - 1) * u) : ℚ) *
          ((c (p * (p ^ (a - 1) * u)) : ℚ) / (c (p ^ (a - 1) * u) : ℚ) - 1) *
          (1 / (m : ℚ)) := by
      dsimp [b]
      simp only [hm0, hpm, ↓reduceIte, hm_div, ← hm_mul]
      push_cast
      field_simp [hc_ne]
    rw [hb_eq]
    have hc_ge := padicGe_c_pow_mul hp hp3 u (a - 1)
    have hrat_ge := padicGe_c_ratio_sub_one p (a - 1) u hp hp3
    have hmul := padicGe_mul hp (padicGe_mul hp hc_ge hrat_ge) hinv
    refine padicGe_mono hp ?_ hmul
    split_ifs <;> omega

lemma padicGe_fac_term {p : ℕ} (hp : p.Prime) (r s j n : ℕ) (hs : s < r) :
    PadicGe p (((r - s : ℕ) : ℤ) * (j : ℤ) - (multiplicity p j.factorial : ℤ))
      ((1 / (j.factorial : ℚ)) * ((n : ℚ) * (p : ℚ) ^ (r - s)) ^ j) := by
  have hfac := padicGe_inv_nat hp (Nat.factorial_ne_zero j)
  have hn := padicGe_of_nat hp n
  have hpow_p : PadicGe p ((r - s : ℕ) : ℤ) ((p : ℚ) ^ (r - s)) := by
    simpa using padicGe_of_nat_mul_pow hp (r - s) (dvd_refl (p ^ (r - s)))
  have hbase : PadicGe p ((r - s : ℕ) : ℤ) ((n : ℚ) * (p : ℚ) ^ (r - s)) := by
    simpa using padicGe_mul hp hn hpow_p
  have hj := padicGe_pow hp hbase j
  have hmul := padicGe_mul hp hfac hj
  have heq : ((r - s : ℕ) : ℤ) * (j : ℤ) - (multiplicity p j.factorial : ℤ) =
      -(multiplicity p j.factorial : ℤ) + (j : ℤ) * ((r - s : ℕ) : ℤ) := by
    ring
  have _ := hs
  exact padicGe_mono hp heq.le hmul

lemma multiplicity_factorial_le_sub {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (j q : ℕ)
    (hq : q ≤ min 2 j) : multiplicity p j.factorial ≤ j - q := by
  have : Fact p.Prime := ⟨hp⟩
  rcases Nat.lt_or_ge j 3 with hj3 | hj3
  · interval_cases j
    · simp [Nat.factorial_zero]
    · simp
    · have hndvd : ¬ p ∣ 2 := by
        intro hd
        have := Nat.le_of_dvd (by decide) hd
        omega
      have hmz : multiplicity p (Nat.factorial 2) = 0 := by
        rw [show Nat.factorial 2 = 2 by decide]
        exact multiplicity_eq_zero_of_not_dvd hndvd
      omega
  · have hlt := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (by omega : j ≠ 0)
    have h2 : 2 * multiplicity p j.factorial < j := by
      have hle : 2 * multiplicity p j.factorial ≤ (p - 1) * multiplicity p j.factorial :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    omega

lemma fac_term_ge_of_q {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {r s j q : ℕ}
    (hs : s < r) (hq : q ≤ min 2 j) :
    ((r - s : ℕ) : ℤ) * (q : ℤ) ≤
      ((r - s : ℕ) : ℤ) * (j : ℤ) - (multiplicity p j.factorial : ℤ) := by
  have hle := multiplicity_factorial_le_sub hp hp3 j q hq
  have h1 : (1 : ℤ) ≤ ((r - s : ℕ) : ℤ) := by omega
  have hmult_nonneg : (0 : ℤ) ≤ (multiplicity p j.factorial : ℤ) := Int.natCast_nonneg _
  have hle_z : (q : ℤ) ≤ (j : ℤ) - (multiplicity p j.factorial : ℤ) := by omega
  nlinarith

private lemma val_2Bi_r_aux {p r t₀ s₂ a₂ m₁ m₂ : ℕ}
    (hs₂ : s₂ < r) (ht₀ : t₀ < r) (hka₂ : s₂ + a₂ = t₀)
    (hcar1 : r - t₀ ≤ m₁ + m₂)
    (hcar2 : p = 3 → 2 * (r - t₀) + 1 ≤ m₁ + m₂) :
    (3 * r : ℤ) ≤ (r : ℤ) + ((r - s₂ : ℕ) : ℤ) +
      ((m₁ : ℤ) + 2 * (t₀ : ℤ) - (if p = 3 ∧ 1 ≤ t₀ then 1 else 0)) +
      ((m₂ : ℤ) + 2 * (a₂ : ℤ) - (if p = 3 ∧ 1 ≤ a₂ then 1 else 0)) := by
  by_cases hp3 : p = 3
  · have := hcar2 hp3; subst hp3; split_ifs <;> omega
  · split_ifs <;> omega

private lemma val_2Bi_lt_aux {p r t₀ t₁ s₂ a₂ s₃ a₃ m₁ m₂ m₃ : ℕ}
    (hs₂ : s₂ < r) (hs₃ : s₃ < r) (ht₀₁ : t₀ ≤ t₁)
    (hka₂ : s₂ + a₂ = t₀) (hka₃ : s₃ + a₃ = t₁)
    (hcar1 : t₁ - t₀ ≤ m₁ + m₂)
    (hcar2 : p = 3 → t₀ < t₁ → 2 * (t₁ - t₀) + 1 ≤ m₁ + m₂)
    (hm3 : p = 3 → 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ m₃)
    (ht₀_pos : p = 3 → t₀ = t₁ → 1 ≤ t₀) :
    (3 * r : ℤ) ≤ (r : ℤ) + ((r - s₂ : ℕ) : ℤ) + ((r - s₃ : ℕ) : ℤ) +
      ((m₁ : ℤ) + 2 * (t₀ : ℤ) - (if p = 3 ∧ 1 ≤ t₀ then 1 else 0)) +
      ((m₂ : ℤ) + 2 * (a₂ : ℤ) - (if p = 3 ∧ 1 ≤ a₂ then 1 else 0)) +
      ((m₃ : ℤ) + 2 * (a₃ : ℤ) - (if p = 3 ∧ 1 ≤ a₃ then 1 else 0)) := by
  by_cases hp3 : p = 3
  · subst hp3
    rcases hm3 rfl with ⟨h1, h2, h3⟩
    by_cases hlt : t₀ < t₁
    · have := hcar2 rfl hlt; split_ifs <;> omega
    · have ht0_ge := ht₀_pos rfl (by omega); split_ifs <;> omega
  · split_ifs <;> omega

private lemma val_2Bii_aux {p r t₀ t₁ s₁ a₁ s₂ a₂ a₀ m₀ m₁ m₂ : ℕ}
    (hs₁ : s₁ < r) (hs₂ : s₂ < r) (ht₀₁ : t₀ ≤ t₁) (ha₀ : t₁ ≤ a₀)
    (hka₁ : s₁ + a₁ = t₀) (hka₂ : s₂ + a₂ = t₀)
    (hcar1 : t₁ - t₀ ≤ m₁ + m₂)
    (hm₀ : p = 3 → 1 ≤ m₀) :
    (3 * r : ℤ) ≤ (r : ℤ) + ((r - s₁ : ℕ) : ℤ) + ((r - s₂ : ℕ) : ℤ) +
      ((m₀ : ℤ) + 2 * (a₀ : ℤ) - (if p = 3 ∧ 1 ≤ a₀ then 1 else 0)) +
      ((m₁ : ℤ) + 2 * (a₁ : ℤ) - (if p = 3 ∧ 1 ≤ a₁ then 1 else 0)) +
      ((m₂ : ℤ) + 2 * (a₂ : ℤ) - (if p = 3 ∧ 1 ≤ a₂ then 1 else 0)) := by
  by_cases hp3 : p = 3
  · have := hm₀ hp3; subst hp3; split_ifs <;> omega
  · split_ifs <;> omega

lemma tuple_val_ge_3r {p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 1 ≤ r)
    (j : Fin r → ℕ) (hj0 : 1 ≤ j ⟨0, hr⟩)
    (m : ∀ s : Fin r, Fin (j s) → ℕ) (hm1 : ∀ s i, 1 ≤ m s i)
    (hsum : p ^ r ∣ ∑ s : Fin r, p ^ s.val * ∑ i : Fin (j s), m s i) :
    (3 * r : ℤ) ≤
      (∑ s : Fin r, (((r - s.val : ℕ) : ℤ) * (j s : ℤ) -
        (multiplicity p (j s).factorial : ℤ))) +
        ∑ s : Fin r, ∑ i : Fin (j s),
          ((multiplicity p (c (m s i / p ^ multiplicity p (m s i))) : ℤ) +
            2 * (multiplicity p (m s i) : ℤ) -
            (if p = 3 ∧ 1 ≤ multiplicity p (m s i) then 1 else 0)) := by
  let a : ∀ s : Fin r, Fin (j s) → ℕ := fun s i => multiplicity p (m s i)
  let u : ∀ s : Fin r, Fin (j s) → ℕ := fun s i => m s i / p ^ a s i
  let w : ∀ s : Fin r, Fin (j s) → ℤ := fun s i =>
    (multiplicity p (c (u s i)) : ℤ) + 2 * (a s i : ℤ) - (if p = 3 ∧ 1 ≤ a s i then 1 else 0)
  let fac : Fin r → ℤ := fun s =>
    ((r - s.val : ℕ) : ℤ) * (j s : ℤ) - (multiplicity p (j s).factorial : ℤ)
  have hu_pos : ∀ s i, 1 ≤ u s i := by
    intro s i
    have hdvd : p ^ a s i ∣ m s i := pow_multiplicity_dvd p (m s i)
    have hmul : p ^ a s i * u s i = m s i := Nat.mul_div_cancel' hdvd
    by_contra hu0
    have h0 : u s i = 0 := by omega
    rw [h0, mul_zero] at hmul
    have := hm1 s i
    omega
  have hu_ndvd : ∀ s i, ¬ p ∣ u s i := by
    intro s i hpd
    have hm0 : m s i ≠ 0 := by have := hm1 s i; omega
    have hdvd : p ^ a s i ∣ m s i := pow_multiplicity_dvd p (m s i)
    have hmul : p ^ a s i * u s i = m s i := Nat.mul_div_cancel' hdvd
    rcases hpd with ⟨t, ht⟩
    have hpow : p ^ (a s i + 1) ∣ m s i := ⟨t, by rw [pow_succ, ← hmul, ht]; ring⟩
    have := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hm0).mp hpow
    dsimp [a] at this
    omega
  have hw_nonneg : ∀ s i, 0 ≤ w s i := by
    intro s i
    dsimp [w]
    split_ifs <;> omega
  have hw3_pos : p = 3 → ∀ s i, 1 ≤ w s i := by
    intro hp3' s i
    dsimp [w]
    subst hp3'
    have hcpos : 1 ≤ multiplicity 3 (c (u s i)) := multiplicity_three_c_pos (hu_pos s i)
    split_ifs <;> omega
  have hfac_nonneg : ∀ s : Fin r, 0 ≤ fac s := by
    intro s
    have hge := fac_term_ge_of_q hp hp3 (j := j s) (q := 0) s.isLt (by omega)
    simpa [fac] using hge
  have hsum_w_nonneg : ∀ s : Fin r, 0 ≤ ∑ i : Fin (j s), w s i :=
    fun s => Finset.sum_nonneg (fun i _ => hw_nonneg s i)
  let s0 : Fin r := ⟨0, hr⟩
  -- Case 1: j 0 ≥ 3
  by_cases hj3 : 3 ≤ j s0
  · have hcase1 : (3 * r : ℤ) ≤ fac s0 + ∑ i : Fin (j s0), w s0 i := by
      have : Fact p.Prime := ⟨hp⟩
      have hlt := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (by omega : j s0 ≠ 0)
      by_cases hp3' : p = 3
      · have hw_sum : (j s0 : ℤ) ≤ ∑ i : Fin (j s0), w s0 i := by
          calc
            (j s0 : ℤ) = ∑ _ : Fin (j s0), (1 : ℤ) := by simp
            _ ≤ ∑ i : Fin (j s0), w s0 i := Finset.sum_le_sum (fun i _ => hw3_pos hp3' s0 i)
        have hmult_lt : (multiplicity p (j s0).factorial : ℤ) < (j s0 : ℤ) := by
          have := multiplicity_factorial_lt_of_ne_zero p (by omega : j s0 ≠ 0)
          exact_mod_cast this
        have hfac_eq : fac s0 = (r : ℤ) * (j s0 : ℤ) - (multiplicity p (j s0).factorial : ℤ) := by
          simp [fac, s0]
        rw [hfac_eq]
        have hrz : (1 : ℤ) ≤ (r : ℤ) := by omega
        have hjz : (3 : ℤ) ≤ (j s0 : ℤ) := by omega
        nlinarith
      · have hp5 : 5 ≤ p := by
          have := hp.two_le
          have := hp.eq_two_or_odd
          omega
        have hfac_only : (3 * r : ℤ) ≤ fac s0 := by
          have hsub : 3 ≤ j s0 - multiplicity p (j s0).factorial := by
            by_cases hj4 : j s0 = 3
            · have hndvd : ¬ p ∣ Nat.factorial 3 := by
                rw [show Nat.factorial 3 = 6 by decide]
                intro hd
                have hcases : p ∣ 2 ∨ p ∣ 3 := hp.dvd_mul.mp (by simpa using hd)
                rcases hcases with hd2 | hd3
                · exact absurd (Nat.le_of_dvd (by decide) hd2) (by omega)
                · exact absurd (Nat.le_of_dvd (by decide) hd3) (by omega)
              rw [hj4, multiplicity_eq_zero_of_not_dvd hndvd]
            · have h4 : 4 * multiplicity p (j s0).factorial < j s0 := by
                have hle : 4 * multiplicity p (j s0).factorial ≤
                    (p - 1) * multiplicity p (j s0).factorial :=
                  Nat.mul_le_mul_right _ (by omega)
                omega
              omega
          have hfac_eq : fac s0 = (r : ℤ) * (j s0 : ℤ) - (multiplicity p (j s0).factorial : ℤ) := by
            simp [fac, s0]
          rw [hfac_eq]
          have hrz : (1 : ℤ) ≤ (r : ℤ) := by omega
          have hmz : (0 : ℤ) ≤ (multiplicity p (j s0).factorial : ℤ) := Int.natCast_nonneg _
          have hsubz : (3 : ℤ) ≤ (j s0 : ℤ) - (multiplicity p (j s0).factorial : ℤ) := by omega
          nlinarith
        linarith [hsum_w_nonneg s0]
    have hrest_fac : fac s0 ≤ ∑ s : Fin r, fac s :=
      Finset.single_le_sum (fun s _ => hfac_nonneg s) (Finset.mem_univ s0)
    have hrest_w : (∑ i : Fin (j s0), w s0 i) ≤ ∑ s : Fin r, ∑ i : Fin (j s), w s i :=
      Finset.single_le_sum (fun s _ => hsum_w_nonneg s) (Finset.mem_univ s0)
    linarith
  · -- Case 2: j 0 ∈ {1, 2}
    have hj_le2 : j s0 ≤ 2 := by omega
    let Idx := Σ s : Fin r, Fin (j s)
    obtain ⟨M, e, -⟩ : ∃ M : ℕ, ∃ _ : Fin M ≃ Idx, True :=
      ⟨Fintype.card Idx, (Fintype.equivFin Idx).symm, trivial⟩
    let sOf : Fin M → Fin r := fun ℓ => (e ℓ).1
    let iOf : ∀ ℓ : Fin M, Fin (j (sOf ℓ)) := fun ℓ => (e ℓ).2
    let aOf : Fin M → ℕ := fun ℓ => a (sOf ℓ) (iOf ℓ)
    let uOf : Fin M → ℕ := fun ℓ => u (sOf ℓ) (iOf ℓ)
    let wOf : Fin M → ℤ := fun ℓ => w (sOf ℓ) (iOf ℓ)
    let kOf : Fin M → ℕ := fun ℓ => (sOf ℓ).val + aOf ℓ
    let T : Fin M → ℕ := fun ℓ => p ^ (sOf ℓ).val * m (sOf ℓ) (iOf ℓ)
    have hT_eq : ∀ ℓ, T ℓ = p ^ kOf ℓ * uOf ℓ := by
      intro ℓ
      dsimp [T, kOf, uOf, aOf]
      have hm_eq : m (sOf ℓ) (iOf ℓ) = p ^ a (sOf ℓ) (iOf ℓ) * u (sOf ℓ) (iOf ℓ) :=
        (Nat.mul_div_cancel' (pow_multiplicity_dvd p _)).symm
      rw [hm_eq, pow_add, mul_assoc]
    have hsum_T : ∑ ℓ : Fin M, T ℓ = ∑ s : Fin r, p ^ s.val * ∑ i : Fin (j s), m s i := by
      calc
        ∑ ℓ : Fin M, T ℓ = ∑ x : Idx, p ^ x.1.val * m x.1 x.2 := Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ s : Fin r, ∑ i : Fin (j s), p ^ s.val * m s i := Fintype.sum_sigma _
        _ = ∑ s : Fin r, p ^ s.val * ∑ i : Fin (j s), m s i := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
    have hsum' : p ^ r ∣ ∑ ℓ : Fin M, T ℓ := by rwa [hsum_T]
    have hw_sum : ∑ s : Fin r, ∑ i : Fin (j s), w s i = ∑ ℓ : Fin M, wOf ℓ := by
      symm
      calc
        ∑ ℓ : Fin M, wOf ℓ = ∑ x : Idx, w x.1 x.2 := Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ s : Fin r, ∑ i : Fin (j s), w s i := Fintype.sum_sigma _
    have hwOf_nonneg : ∀ ℓ, 0 ≤ wOf ℓ := fun ℓ => hw_nonneg _ _
    let ℓ₀ : Fin M := e.symm ⟨s0, ⟨0, hj0⟩⟩
    have hs0_ℓ₀ : sOf ℓ₀ = s0 := by
      dsimp [sOf, ℓ₀]
      simp
    let t₀ := Finset.univ.inf' ⟨ℓ₀, Finset.mem_univ ℓ₀⟩ kOf
    have ht₀_le : ∀ ℓ, t₀ ≤ kOf ℓ := fun ℓ => Finset.inf'_le kOf (Finset.mem_univ ℓ)
    obtain ⟨i₁, -, hi₁⟩ := Finset.exists_mem_eq_inf' ⟨ℓ₀, Finset.mem_univ ℓ₀⟩ kOf
    have hi₁_eq : kOf i₁ = t₀ := hi₁.symm
    have hfac_s0_ge : (r : ℤ) ≤ fac s0 := by
      have hge := fac_term_ge_of_q hp hp3 (j := j s0) (q := 1) hr (by dsimp [s0]; omega)
      simpa [fac, s0] using hge
    -- Subcase 2A: r ≤ t₀
    by_cases hrt₀ : r ≤ t₀
    · have ha₀_ge : r ≤ aOf ℓ₀ := by
        have hk := ht₀_le ℓ₀
        dsimp [kOf] at hk
        rw [hs0_ℓ₀] at hk
        simp only [s0] at hk
        omega
      have hw₀_ge : (2 * r : ℤ) ≤ wOf ℓ₀ := by
        dsimp [wOf, w, aOf, uOf] at ha₀_ge ⊢
        by_cases hp3' : p = 3
        · have hc : 1 ≤ multiplicity 3 (c (u (sOf ℓ₀) (iOf ℓ₀))) := multiplicity_three_c_pos (hu_pos _ _)
          subst hp3'
          split_ifs <;> omega
        · split_ifs <;> omega
      have hfac_le : fac s0 ≤ ∑ s : Fin r, fac s :=
        Finset.single_le_sum (fun s _ => hfac_nonneg s) (Finset.mem_univ s0)
      have hw_le : wOf ℓ₀ ≤ ∑ ℓ : Fin M, wOf ℓ :=
        Finset.single_le_sum (fun ℓ _ => hwOf_nonneg ℓ) (Finset.mem_univ ℓ₀)
      rw [hw_sum]
      linarith
    · -- Subcase 2B: t₀ < r
      have ht₀_lt : t₀ < r := by omega
      have hi₂_exists : ∃ i₂ : Fin M, i₂ ≠ i₁ ∧ kOf i₂ = t₀ := by
        by_contra hno
        push Not at hno
        have hdiv_other : p ^ (t₀ + 1) ∣ ∑ ℓ ∈ Finset.univ.erase i₁, T ℓ := by
          apply Finset.dvd_sum
          intro ℓ hℓ
          rw [Finset.mem_erase] at hℓ
          have hge : t₀ + 1 ≤ kOf ℓ := by
            have := ht₀_le ℓ
            have := hno ℓ hℓ.1
            omega
          rw [hT_eq]
          have hpow : p ^ (t₀ + 1) ∣ p ^ kOf ℓ := Nat.pow_dvd_pow p hge
          exact dvd_mul_of_dvd_left hpow _
        have hdiv_sum : p ^ (t₀ + 1) ∣ ∑ ℓ : Fin M, T ℓ :=
          (Nat.pow_dvd_pow p (by omega : t₀ + 1 ≤ r)).trans hsum'
        have hTi₁ : T i₁ = (∑ ℓ : Fin M, T ℓ) - ∑ ℓ ∈ Finset.univ.erase i₁, T ℓ := by
          have := Finset.add_sum_erase Finset.univ T (Finset.mem_univ i₁)
          omega
        have hdiv_i₁ : p ^ (t₀ + 1) ∣ T i₁ := by
          rw [hTi₁]
          exact Nat.dvd_sub hdiv_sum hdiv_other
        rw [hT_eq, hi₁_eq, pow_succ] at hdiv_i₁
        have hpu : p ∣ uOf i₁ := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos t₀)).mp hdiv_i₁
        exact hu_ndvd _ _ hpu
      rcases hi₂_exists with ⟨i₂, hi₂_ne, hi₂_eq⟩
      let S_other := (Finset.univ.erase i₁).erase i₂
      have hS_other_spec : ∃ t₁ : ℕ, t₀ ≤ t₁ ∧ t₁ ≤ r ∧
          (∀ ℓ, ℓ ≠ i₁ → ℓ ≠ i₂ → p ^ t₁ ∣ T ℓ) ∧
          (t₁ < r → ∃ i₃ : Fin M, i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ kOf i₃ = t₁) := by
        by_cases hne : S_other.Nonempty
        · obtain ⟨i₃, hi₃_mem, hi₃_eq⟩ := Finset.exists_mem_eq_inf' hne kOf
          have hi₃_ne1 : i₃ ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₃_mem).2).1
          have hi₃_ne2 : i₃ ≠ i₂ := (Finset.mem_erase.mp hi₃_mem).1
          let t₁ := min r (kOf i₃)
          refine ⟨t₁, ?_, min_le_left _ _, ?_, ?_⟩
          · exact le_min ht₀_lt.le (ht₀_le i₃)
          · intro ℓ h1 h2
            have hℓ : ℓ ∈ S_other := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ ℓ⟩⟩
            have hle_k : kOf i₃ ≤ kOf ℓ := by
              rw [← hi₃_eq]
              exact Finset.inf'_le kOf hℓ
            rw [hT_eq]
            exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p ((min_le_right _ _).trans hle_k)) _
          · intro hlt
            have heq : t₁ = kOf i₃ := min_eq_right (by omega)
            exact ⟨i₃, hi₃_ne1, hi₃_ne2, heq.symm⟩
        · refine ⟨r, ht₀_lt.le, le_rfl, ?_, fun hlt => absurd hlt (lt_irrefl r)⟩
          intro ℓ h1 h2
          exfalso
          apply hne
          exact ⟨ℓ, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ ℓ⟩⟩⟩
      rcases hS_other_spec with ⟨t₁, ht01, ht1r, hdvd_other, hi₃_spec⟩
      have hdvd_all : ∀ ℓ, p ^ t₀ ∣ T ℓ := by
        intro ℓ
        rw [hT_eq]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (ht₀_le ℓ)) _
      have hcarries := two_term_carries_extract hp hp3 T hsum' ht01 ht1r i₁ i₂ hi₂_ne.symm
        (uOf i₁) (uOf i₂) (by rw [hT_eq, hi₁_eq]) (by rw [hT_eq, hi₂_eq])
        (hu_ndvd _ _) (hu_ndvd _ _) hdvd_all hdvd_other
      have hfiber_le : ∀ (A : Finset (Fin M)) (s : Fin r),
          (A.filter (fun ℓ => sOf ℓ = s)).card ≤ j s := by
        intro A s
        have hsub : A.filter (fun ℓ => sOf ℓ = s) ⊆ Finset.univ.image (fun i : Fin (j s) => e.symm ⟨s, i⟩) := by
          intro ℓ hℓ
          rw [Finset.mem_filter] at hℓ
          rw [Finset.mem_image]
          have hs : sOf ℓ = s := hℓ.2
          refine ⟨hs ▸ iOf ℓ, Finset.mem_univ _, ?_⟩
          have heq : (⟨s, hs ▸ iOf ℓ⟩ : Idx) = e ℓ := by
            have h : ∀ (x : Fin r) (y : Fin (j x)) (hx : x = s),
                (⟨s, hx ▸ y⟩ : Idx) = ⟨x, y⟩ := by
              rintro x y rfl
              rfl
            exact h (sOf ℓ) (iOf ℓ) hs
          rw [heq, e.symm_apply_apply]
        calc
          (A.filter (fun ℓ => sOf ℓ = s)).card
              ≤ (Finset.univ.image (fun i : Fin (j s) => e.symm ⟨s, i⟩)).card :=
                Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin (j s))).card := Finset.card_image_le
          _ = j s := Fintype.card_fin (j s)
      have hfac_from_set : ∀ (A : Finset (Fin M)),
          (∀ s : Fin r, (A.filter (fun ℓ => sOf ℓ = s)).card ≤ 2) →
          (∑ ℓ ∈ A, ((r - (sOf ℓ).val : ℕ) : ℤ)) ≤ ∑ s : Fin r, fac s := by
        intro A hcardA
        let qA : Fin r → ℕ := fun s => (A.filter (fun ℓ => sOf ℓ = s)).card
        have hqA_le : ∀ s : Fin r, qA s ≤ min 2 (j s) := fun s => le_min (hcardA s) (hfiber_le A s)
        have hsum_q : ∑ ℓ ∈ A, ((r - (sOf ℓ).val : ℕ) : ℤ) =
            ∑ s : Fin r, ((r - s.val : ℕ) : ℤ) * (qA s : ℤ) := by
          have hpart : A = Finset.univ.biUnion (fun s : Fin r => A.filter (fun ℓ => sOf ℓ = s)) := by
            ext ℓ
            simp
          conv_lhs => rw [hpart, Finset.sum_biUnion (fun s₁ _ s₂ _ hne =>
            Finset.disjoint_filter.mpr (fun ℓ _ h1 h2 => hne (h1.symm.trans h2)))]
          apply Finset.sum_congr rfl
          intro s _
          have hcon : ∑ ℓ ∈ A.filter (fun ℓ => sOf ℓ = s), ((r - (sOf ℓ).val : ℕ) : ℤ) =
              ∑ _ ∈ A.filter (fun ℓ => sOf ℓ = s), ((r - s.val : ℕ) : ℤ) := by
            apply Finset.sum_congr rfl
            intro ℓ hℓ
            rw [(Finset.mem_filter.mp hℓ).2]
          rw [hcon, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hsum_q]
        exact Finset.sum_le_sum (fun s _ => fac_term_ge_of_q hp hp3 s.isLt (hqA_le s))
      have hsymm_2Bi : ∀ (j₁ j₂ : Fin M), j₁ ≠ j₂ →
          (j₁ = i₁ ∨ j₁ = i₂) → (j₂ = i₁ ∨ j₂ = i₂) →
          sOf j₁ = s0 → kOf j₁ = t₀ → kOf j₂ = t₀ →
          (t₁ - t₀ ≤ multiplicity p (c (uOf j₁)) + multiplicity p (c (uOf j₂))) →
          (p = 3 → t₀ < t₁ → 2 * (t₁ - t₀) + 1 ≤ multiplicity 3 (c (uOf j₁)) + multiplicity 3 (c (uOf j₂))) →
          (3 * r : ℤ) ≤ ∑ s : Fin r, fac s + ∑ ℓ : Fin M, wOf ℓ := by
        intro j₁ j₂ hjne hj1_mem hj2_mem hsj1 hkj1 hkj2 hcar1 hcar2
        have ha1_eq : aOf j₁ = t₀ := by
          dsimp [kOf] at hkj1
          rw [hsj1] at hkj1
          simpa [s0] using hkj1
        by_cases ht1_eq : t₁ = r
        · let A : Finset (Fin M) := {j₁, j₂}
          have hcardA : ∀ s : Fin r, (A.filter (fun ℓ => sOf ℓ = s)).card ≤ 2 := fun s =>
            (Finset.card_filter_le A _).trans Finset.card_le_two
          have hfac := hfac_from_set A hcardA
          have hsum_A_fac : ∑ ℓ ∈ A, ((r - (sOf ℓ).val : ℕ) : ℤ) =
              (r : ℤ) + ((r - (sOf j₂).val : ℕ) : ℤ) := by
            rw [Finset.sum_pair hjne, hsj1]
            rfl
          have hw_A : wOf j₁ + wOf j₂ ≤ ∑ ℓ : Fin M, wOf ℓ := by
            rw [← Finset.sum_pair hjne]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
              (fun ℓ _ _ => hwOf_nonneg ℓ)
          have haux := val_2Bi_r_aux (sOf j₂).isLt ht₀_lt hkj2
            (by rw [← ht1_eq]; exact hcar1)
            (fun (hp3' : p = 3) => by
              subst hp3'
              rw [← ht1_eq]
              exact hcar2 rfl (by omega))
          have hw12 : (3 * r : ℤ) ≤ (r : ℤ) + ((r - (sOf j₂).val : ℕ) : ℤ) + (wOf j₁ + wOf j₂) := by
            dsimp [wOf, w, aOf, uOf] at ha1_eq ⊢
            rw [ha1_eq]
            dsimp [aOf, uOf] at haux
            linarith
          linarith
        · have ht1_lt : t₁ < r := by omega
          rcases hi₃_spec ht1_lt with ⟨i₃, hi3_1, hi3_2, hi3_eq⟩
          have hi3_j1 : i₃ ≠ j₁ := by rcases hj1_mem with rfl | rfl <;> assumption
          have hi3_j2 : i₃ ≠ j₂ := by rcases hj2_mem with rfl | rfl <;> assumption
          let A : Finset (Fin M) := {j₁, j₂, i₃}
          have hcardA : ∀ s : Fin r, (A.filter (fun ℓ => sOf ℓ = s)).card ≤ 2 := by
            intro s
            by_cases hs_eq : s = s0
            · subst hs_eq
              exact (hfiber_le A s0).trans hj_le2
            · calc (A.filter (fun ℓ => sOf ℓ = s)).card
                  ≤ ({j₂, i₃} : Finset (Fin M)).card := by
                    apply Finset.card_le_card
                    intro x hx
                    simp only [A, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                    rcases hx with ⟨rfl | rfl | rfl, hsx⟩
                    · exact absurd (hsj1.symm.trans hsx) (Ne.symm hs_eq)
                    · left; rfl
                    · right; rfl
                _ ≤ 2 := Finset.card_le_two
          have hfac := hfac_from_set A hcardA
          have hj1_not : j₁ ∉ ({j₂, i₃} : Finset (Fin M)) := by simp [hjne, hi3_j1.symm]
          have hsum_A_fac : ∑ ℓ ∈ A, ((r - (sOf ℓ).val : ℕ) : ℤ) =
              (r : ℤ) + ((r - (sOf j₂).val : ℕ) : ℤ) + ((r - (sOf i₃).val : ℕ) : ℤ) := by
            rw [Finset.sum_insert hj1_not, Finset.sum_pair hi3_j2.symm, hsj1]
            change ((r - 0 : ℕ) : ℤ) + (_ + _) = _
            rw [Nat.sub_zero, add_assoc]
          have hw_A : wOf j₁ + wOf j₂ + wOf i₃ ≤ ∑ ℓ : Fin M, wOf ℓ := by
            have hsum_eq : ∑ ℓ ∈ A, wOf ℓ = wOf j₁ + wOf j₂ + wOf i₃ := by
              rw [Finset.sum_insert hj1_not, Finset.sum_pair hi3_j2.symm]
              ring
            rw [← hsum_eq]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
              (fun ℓ _ _ => hwOf_nonneg ℓ)
          have haux := val_2Bi_lt_aux
            (m₁ := multiplicity p (c (uOf j₁)))
            (m₂ := multiplicity p (c (uOf j₂)))
            (m₃ := multiplicity p (c (uOf i₃)))
            (sOf j₂).isLt (sOf i₃).isLt ht01 hkj2 hi3_eq
            hcar1
            (fun (hp3' : p = 3) hlt => by
              subst hp3'
              exact hcar2 rfl hlt)
            (fun (hp3' : p = 3) => by
              subst hp3'
              exact ⟨multiplicity_three_c_pos (hu_pos (sOf j₁) (iOf j₁)),
                multiplicity_three_c_pos (hu_pos (sOf j₂) (iOf j₂)),
                multiplicity_three_c_pos (hu_pos (sOf i₃) (iOf i₃))⟩)
            (fun _ heq => by
              by_contra h0
              have ht0_0 : t₀ = 0 := by omega
              have hka2 : (sOf j₂).val + aOf j₂ = t₀ := hkj2
              have hka3 : (sOf i₃).val + aOf i₃ = t₁ := hi3_eq
              have hsj2_0 : sOf j₂ = s0 := Fin.ext (by dsimp [s0]; omega)
              have hsi3_0 : sOf i₃ = s0 := Fin.ext (by dsimp [s0]; omega)
              have hsub3 : A ⊆ A.filter (fun ℓ => sOf ℓ = s0) := by
                intro x hx
                rw [Finset.mem_filter]
                refine ⟨hx, ?_⟩
                simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                · exact hsj1
                · exact hsj2_0
                · exact hsi3_0
              have hcard3 : A.card = 3 := by
                rw [Finset.card_insert_of_notMem hj1_not, Finset.card_pair hi3_j2.symm]
              have hle2 := (hfiber_le A s0).trans hj_le2
              have hle3 := Finset.card_le_card hsub3
              omega)
          have hw123 : (3 * r : ℤ) ≤
              (r : ℤ) + ((r - (sOf j₂).val : ℕ) : ℤ) + ((r - (sOf i₃).val : ℕ) : ℤ) +
                (wOf j₁ + wOf j₂ + wOf i₃) := by
            dsimp [wOf, w, aOf, uOf] at ha1_eq ⊢
            rw [ha1_eq]
            dsimp [aOf, uOf] at haux
            linarith
          linarith
      by_cases hs12 : sOf i₁ = s0 ∨ sOf i₂ = s0
      · rw [hw_sum]
        rcases hs12 with hs1 | hs2
        · exact hsymm_2Bi i₁ i₂ hi₂_ne.symm (Or.inl rfl) (Or.inr rfl) hs1 hi₁_eq hi₂_eq
            hcarries.1 hcarries.2
        · exact hsymm_2Bi i₂ i₁ hi₂_ne (Or.inr rfl) (Or.inl rfl) hs2 hi₂_eq hi₁_eq
            (by rw [add_comm (multiplicity p _)]; exact hcarries.1)
            (fun h1 h2 => by rw [add_comm (multiplicity 3 _)]; exact hcarries.2 h1 h2)
      · -- Case 2B-ii: 1 ≤ s₁ ∧ 1 ≤ s₂
        push Not at hs12
        have hl0_ne1 : ℓ₀ ≠ i₁ := fun h => by rw [h] at hs0_ℓ₀; exact hs12.1 hs0_ℓ₀
        have hl0_ne2 : ℓ₀ ≠ i₂ := fun h => by rw [h] at hs0_ℓ₀; exact hs12.2 hs0_ℓ₀
        have ha0_ge : t₁ ≤ aOf ℓ₀ := by
          have hdvd := hdvd_other ℓ₀ hl0_ne1 hl0_ne2
          rw [hT_eq] at hdvd
          have hk0_eq : kOf ℓ₀ = aOf ℓ₀ := by dsimp [kOf]; rw [hs0_ℓ₀]; simp [s0]
          rw [hk0_eq] at hdvd
          by_contra hlt
          have hstep : p ^ (aOf ℓ₀ + 1) ∣ p ^ aOf ℓ₀ * uOf ℓ₀ :=
            (Nat.pow_dvd_pow p (by omega : aOf ℓ₀ + 1 ≤ t₁)).trans hdvd
          rw [pow_succ] at hstep
          have hpu : p ∣ uOf ℓ₀ := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (aOf ℓ₀))).mp hstep
          exact hu_ndvd _ _ hpu
        let A : Finset (Fin M) := {ℓ₀, i₁, i₂}
        have hcardA : ∀ s : Fin r, (A.filter (fun ℓ => sOf ℓ = s)).card ≤ 2 := by
          intro s
          by_cases hs_eq : s = s0
          · subst hs_eq
            calc (A.filter (fun ℓ => sOf ℓ = s0)).card
                ≤ ({ℓ₀} : Finset (Fin M)).card := by
                  apply Finset.card_le_card
                  intro x hx
                  simp only [A, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                  rcases hx with ⟨rfl | rfl | rfl, hsx⟩
                  · rfl
                  · exact absurd hsx hs12.1
                  · exact absurd hsx hs12.2
              _ ≤ 2 := by simp
          · calc (A.filter (fun ℓ => sOf ℓ = s)).card
                ≤ ({i₁, i₂} : Finset (Fin M)).card := by
                  apply Finset.card_le_card
                  intro x hx
                  simp only [A, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                  rcases hx with ⟨rfl | rfl | rfl, hsx⟩
                  · exact absurd (hs0_ℓ₀.symm.trans hsx) (Ne.symm hs_eq)
                  · left; rfl
                  · right; rfl
              _ ≤ 2 := Finset.card_le_two
        have hfac := hfac_from_set A hcardA
        have hl0_not : ℓ₀ ∉ ({i₁, i₂} : Finset (Fin M)) := by simp [hl0_ne1, hl0_ne2]
        have hsum_A_fac : ∑ ℓ ∈ A, ((r - (sOf ℓ).val : ℕ) : ℤ) =
            (r : ℤ) + ((r - (sOf i₁).val : ℕ) : ℤ) + ((r - (sOf i₂).val : ℕ) : ℤ) := by
          rw [Finset.sum_insert hl0_not, Finset.sum_pair hi₂_ne.symm, hs0_ℓ₀]
          change ((r - 0 : ℕ) : ℤ) + (_ + _) = _
          rw [Nat.sub_zero, add_assoc]
        have hw_A : wOf ℓ₀ + wOf i₁ + wOf i₂ ≤ ∑ ℓ : Fin M, wOf ℓ := by
          have hsum_eq : ∑ ℓ ∈ A, wOf ℓ = wOf ℓ₀ + wOf i₁ + wOf i₂ := by
            rw [Finset.sum_insert hl0_not, Finset.sum_pair hi₂_ne.symm]
            ring
          rw [← hsum_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
            (fun ℓ _ _ => hwOf_nonneg ℓ)
        have haux := val_2Bii_aux
          (m₀ := multiplicity p (c (uOf ℓ₀)))
          (m₁ := multiplicity p (c (uOf i₁)))
          (m₂ := multiplicity p (c (uOf i₂)))
          (sOf i₁).isLt (sOf i₂).isLt ht01 ha0_ge hi₁_eq hi₂_eq
          hcarries.1
          (fun (hp3' : p = 3) => by
            subst hp3'
            exact multiplicity_three_c_pos (hu_pos (sOf ℓ₀) (iOf ℓ₀)))
        have hw123 : (3 * r : ℤ) ≤
            (r : ℤ) + ((r - (sOf i₁).val : ℕ) : ℤ) + ((r - (sOf i₂).val : ℕ) : ℤ) +
              (wOf ℓ₀ + wOf i₁ + wOf i₂) := by
          dsimp [wOf, w]
          dsimp [aOf, uOf] at haux
          linarith
        rw [hw_sum]
        linarith

/-!
## 2. Frobenius telescoping and coefficient expansion
-/

lemma expand_one_eq (f : PowerSeries ℚ) :
    f.expand 1 one_ne_zero = f := by
  ext k
  simp [PowerSeries.coeff_expand]

lemma expand_expand_eq (f : PowerSeries ℚ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (f.expand a ha).expand b hb = f.expand (a * b) (mul_ne_zero ha hb) := by
  ext k
  conv_lhs => rw [PowerSeries.coeff_expand]
  conv_rhs => rw [PowerSeries.coeff_expand]
  by_cases hbk : b ∣ k
  · rw [if_pos hbk, PowerSeries.coeff_expand]
    by_cases hak : a ∣ k / b
    · have habk : a * b ∣ k := by
        rcases hak with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        calc
          k = b * (k / b) := (Nat.mul_div_cancel' hbk).symm
          _ = b * (a * t) := by rw [ht]
          _ = a * b * t := by ring
      rw [if_pos hak, if_pos habk, Nat.div_div_eq_div_mul, mul_comm b a]
    · have hnabk : ¬ a * b ∣ k := by
        intro ⟨t, ht⟩
        apply hak
        refine ⟨t, ?_⟩
        rw [ht, mul_comm a b, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hb)]
      rw [if_neg hak, if_neg hnabk]
  · have hnabk : ¬ a * b ∣ k := fun h => hbk (dvd_trans (dvd_mul_left b a) h)
    rw [if_neg hbk, if_neg hnabk]

lemma expand_eq_of_eq (f : PowerSeries ℚ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a = b) :
    f.expand a ha = f.expand b hb := by
  subst h
  rfl

lemma expand_pow_zero (f : PowerSeries ℚ) {p : ℕ} (h : p ^ 0 ≠ 0) :
    f.expand (p ^ 0) h = f := by
  ext k
  simp [PowerSeries.coeff_expand]

@[simp]
lemma constantCoeff_expand (f : PowerSeries ℚ) {a : ℕ} (ha : a ≠ 0) :
    PowerSeries.constantCoeff (f.expand a ha) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_expand]
  simp

lemma subst_exp_zero : (PowerSeries.exp ℚ).subst (0 : PowerSeries ℚ) = 1 := by
  ext k
  rw [coeff_subst_exp_eq_sum 0 rfl k, PowerSeries.coeff_one]
  split_ifs with hk0
  · subst hk0; simp
  · apply Finset.sum_eq_zero
    intro d _
    by_cases hd0 : d = 0
    · subst hd0; simp [hk0]
    · simp [zero_pow hd0]

lemma subst_exp_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ S, PowerSeries.constantCoeff (f i) = 0) :
    (PowerSeries.exp ℚ).subst (∑ i ∈ S, f i) =
      ∏ i ∈ S, (PowerSeries.exp ℚ).subst (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [subst_exp_zero]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hfi : PowerSeries.constantCoeff (f i) = 0 := hf i (Finset.mem_insert_self i S)
    have hfS : PowerSeries.constantCoeff (∑ j ∈ S, f j) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [subst_exp_add _ _ hfi hfS, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

lemma L_mul_pow_eq {p : ℕ} (hp : p.Prime) : ∀ r : ℕ,
    ((p : ℚ) ^ r) • L =
      (∑ s ∈ Finset.range r,
        ((p : ℚ) ^ (r - s)) • (B p).expand (p ^ s) (pow_ne_zero s hp.ne_zero)) +
        L.expand (p ^ r) (pow_ne_zero r hp.ne_zero) := by
  intro r
  induction r with
  | zero => simp [expand_one_eq]
  | succ r ih =>
    have hstep : (p : ℚ) • L.expand (p ^ r) (pow_ne_zero r hp.ne_zero) =
        (p : ℚ) • (B p).expand (p ^ r) (pow_ne_zero r hp.ne_zero) +
          L.expand (p ^ (r + 1)) (pow_ne_zero (r + 1) hp.ne_zero) := by
      have hL := congrArg (fun f : PowerSeries ℚ => f.expand (p ^ r) (pow_ne_zero r hp.ne_zero))
        (L_mul_p_eq p hp)
      simpa [map_add, map_smul, expand_expand_eq, ← pow_succ'] using hL
    have hmul : ((p : ℚ) ^ (r + 1)) • L = (p : ℚ) • (((p : ℚ) ^ r) • L) := by
      rw [pow_succ', mul_smul]
    rw [hmul, ih, smul_add, Finset.smul_sum, hstep, ← add_assoc]
    congr 1
    rw [Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_range] at hs
      rw [← mul_smul, ← pow_succ', show r - s + 1 = r + 1 - s by omega]
    · simp

lemma E_pow_mul_pow_eq {p : ℕ} (hp : p.Prime) (n r : ℕ) :
    E ^ (n * p ^ r) =
      (E.expand (p ^ r) (pow_ne_zero r hp.ne_zero)) ^ n *
        ∏ s ∈ Finset.range r,
          (PowerSeries.exp ℚ).subst
            (((n : ℚ) * (p : ℚ) ^ (r - s)) • (B p).expand (p ^ s) (pow_ne_zero s hp.ne_zero)) := by
  let g : ℕ → PowerSeries ℚ := fun s =>
    ((n : ℚ) * (p : ℚ) ^ (r - s)) • (B p).expand (p ^ s) (pow_ne_zero s hp.ne_zero)
  have hg_const : ∀ s, PowerSeries.constantCoeff (g s) = 0 := by
    intro s
    simp [g, constantCoeff_B]
  have hL_scaled : ((n * p ^ r : ℕ) : ℚ) • L =
      (∑ s ∈ Finset.range r, g s) + (n : ℚ) • L.expand (p ^ r) (pow_ne_zero r hp.ne_zero) := by
    have hL := congrArg (fun f : PowerSeries ℚ => (n : ℚ) • f) (L_mul_pow_eq hp r)
    simp only [smul_add, Finset.smul_sum, ← mul_smul] at hL
    push_cast
    simpa [g] using hL
  rw [E, subst_exp_smul_nat L constantCoeff_L (n * p ^ r), hL_scaled]
  have hS_const : PowerSeries.constantCoeff (∑ s ∈ Finset.range r, g s) = 0 := by
    simp [map_sum, hg_const]
  have hL_const : PowerSeries.constantCoeff ((n : ℚ) • L.expand (p ^ r) (pow_ne_zero r hp.ne_zero)) = 0 := by
    simp [constantCoeff_L]
  rw [subst_exp_add _ _ hS_const hL_const, subst_exp_sum _ g (fun s _ => hg_const s), mul_comm]
  congr 1
  rw [← subst_exp_smul_nat _ (by simp [constantCoeff_L]) n]
  congr 1
  exact (PowerSeries.expand_subst (p ^ r) (pow_ne_zero r hp.ne_zero) hasSubst_L (PowerSeries.exp ℚ)).symm

lemma E_pow_diff_eq {p : ℕ} (hp : p.Prime) (n r : ℕ) (hr : 1 ≤ r) :
    E ^ (n * p ^ r) - (E.expand p hp.ne_zero) ^ (n * p ^ (r - 1)) =
      (E.expand (p ^ r) (pow_ne_zero r hp.ne_zero)) ^ n *
        ∏ s : Fin r,
          if s.val = 0 then
            (PowerSeries.exp ℚ).subst (((n : ℚ) * (p : ℚ) ^ r) • B p) - 1
          else
            (PowerSeries.exp ℚ).subst
              (((n : ℚ) * (p : ℚ) ^ (r - s.val)) •
                (B p).expand (p ^ s.val) (pow_ne_zero s.val hp.ne_zero)) := by
  let g : ℕ → PowerSeries ℚ := fun s =>
    ((n : ℚ) * (p : ℚ) ^ (r - s)) • (B p).expand (p ^ s) (pow_ne_zero s hp.ne_zero)
  have hg0 : g 0 = ((n : ℚ) * (p : ℚ) ^ r) • B p := by
    simp [g, expand_one_eq]
  have hE1 := E_pow_mul_pow_eq hp n r
  have hE2_pre := congrArg (fun f : PowerSeries ℚ => f.expand p hp.ne_zero)
    (E_pow_mul_pow_eq hp n (r - 1))
  have hE2_lhs : (E ^ (n * p ^ (r - 1))).expand p hp.ne_zero =
      (E.expand p hp.ne_zero) ^ (n * p ^ (r - 1)) := by
    simp [map_pow]
  have hE2_rhs_pow : ((E.expand (p ^ (r - 1)) (pow_ne_zero (r - 1) hp.ne_zero)) ^ n).expand p hp.ne_zero =
      (E.expand (p ^ r) (pow_ne_zero r hp.ne_zero)) ^ n := by
    rw [map_pow, expand_expand_eq,
      expand_eq_of_eq E _ _ (by rw [← pow_succ, Nat.sub_add_cancel hr])]
  have hE2_rhs_prod :
      (∏ s ∈ Finset.range (r - 1), (PowerSeries.exp ℚ).subst
        (((n : ℚ) * (p : ℚ) ^ ((r - 1) - s)) •
          (B p).expand (p ^ s) (pow_ne_zero s hp.ne_zero))).expand p hp.ne_zero =
      ∏ s ∈ Finset.Ico 1 r, (PowerSeries.exp ℚ).subst (g s) := by
    rw [map_prod]
    refine Finset.prod_bij (fun s _ => s + 1) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_range] at hs
      rw [Finset.mem_Ico]
      omega
    · intro s₁ _ s₂ _ heq
      omega
    · intro s hs
      rw [Finset.mem_Ico] at hs
      refine ⟨s - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro s _
      have hconst : PowerSeries.HasSubst (((n : ℚ) * (p : ℚ) ^ ((r - 1) - s)) •
          (B p).expand (p ^ s) (pow_ne_zero s hp.ne_zero)) := by
        apply PowerSeries.HasSubst.of_constantCoeff_zero'
        simp [constantCoeff_B]
      rw [PowerSeries.expand_subst p hp.ne_zero hconst]
      dsimp [g]
      congr 2
      have hsub_eq : (r - 1) - s = r - (s + 1) := by omega
      rw [hsub_eq, map_smul]
      congr 1
      change ((B p).expand (p ^ s) (pow_ne_zero s hp.ne_zero)).expand p hp.ne_zero =
        (B p).expand (p ^ (s + 1)) (pow_ne_zero (s + 1) hp.ne_zero)
      rw [expand_expand_eq, expand_eq_of_eq (B p) _ _ (pow_succ p s).symm]
  have hE2 : (E.expand p hp.ne_zero) ^ (n * p ^ (r - 1)) =
      (E.expand (p ^ r) (pow_ne_zero r hp.ne_zero)) ^ n *
        ∏ s ∈ Finset.Ico 1 r, (PowerSeries.exp ℚ).subst (g s) := by
    calc
      (E.expand p hp.ne_zero) ^ (n * p ^ (r - 1))
          = (E ^ (n * p ^ (r - 1))).expand p hp.ne_zero := hE2_lhs.symm
      _ = ((E.expand (p ^ (r - 1)) (pow_ne_zero (r - 1) hp.ne_zero)) ^ n *
            ∏ s ∈ Finset.range (r - 1), (PowerSeries.exp ℚ).subst
              (((n : ℚ) * (p : ℚ) ^ ((r - 1) - s)) •
                (B p).expand (p ^ s) (pow_ne_zero s hp.ne_zero))).expand p hp.ne_zero := hE2_pre
      _ = (E.expand (p ^ r) (pow_ne_zero r hp.ne_zero)) ^ n *
            ∏ s ∈ Finset.Ico 1 r, (PowerSeries.exp ℚ).subst (g s) := by
          rw [map_mul, hE2_rhs_pow]
          erw [hE2_rhs_prod]
  have hsplit_range : Finset.range r = insert 0 (Finset.Ico 1 r) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hprod_fin :
      (∏ s : Fin r,
        if s.val = 0 then (PowerSeries.exp ℚ).subst (((n : ℚ) * (p : ℚ) ^ r) • B p) - 1
        else (PowerSeries.exp ℚ).subst (g s.val)) =
      ((PowerSeries.exp ℚ).subst (g 0) - 1) * ∏ s ∈ Finset.Ico 1 r, (PowerSeries.exp ℚ).subst (g s) := by
    let s0 : Fin r := ⟨0, hr⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0)]
    have hfirst : (if s0.val = 0 then (PowerSeries.exp ℚ).subst (((n : ℚ) * (p : ℚ) ^ r) • B p) - 1
        else (PowerSeries.exp ℚ).subst (g s0.val)) = (PowerSeries.exp ℚ).subst (g 0) - 1 := by
      simp [s0, hg0]
    rw [hfirst]
    congr 1
    refine Finset.prod_bij (fun s _ => s.val) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_erase] at hs
      rw [Finset.mem_Ico]
      have hne : s.val ≠ 0 := fun h => hs.1 (Fin.ext h)
      exact ⟨Nat.pos_of_ne_zero hne, s.isLt⟩
    · intro s₁ _ s₂ _ heq
      exact Fin.ext heq
    · intro s hs
      rw [Finset.mem_Ico] at hs
      refine ⟨⟨s, hs.2⟩, Finset.mem_erase.mpr ⟨fun h => by
        have hv := congrArg Fin.val h
        dsimp [s0] at hv
        omega, Finset.mem_univ _⟩, rfl⟩
    · intro s hs
      rw [Finset.mem_erase] at hs
      have hne : s.val ≠ 0 := fun h => hs.1 (Fin.ext h)
      simp [hne]
  rw [hE1, hE2, hsplit_range, Finset.prod_insert (by simp)]
  dsimp [g] at hprod_fin ⊢
  rw [hprod_fin]
  ring

lemma coeff_prod_fin_bound : ∀ {r : ℕ} (f : Fin r → PowerSeries ℚ) (M N : ℕ), N ≤ M →
    PowerSeries.coeff N (∏ s : Fin r, f s) =
      ∑ d ∈ (Fintype.piFinset (fun _ : Fin r => Finset.range (M + 1))).filter
          (fun d => ∑ s : Fin r, d s = N),
        ∏ s : Fin r, PowerSeries.coeff (d s) (f s)
  | 0, f, M, N, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, PowerSeries.coeff_one, Finset.sum_empty]
    by_cases hN0 : N = 0
    · subst hN0
      have hsing : ((Fintype.piFinset (fun _ : Fin 0 => Finset.range (M + 1))).filter
          (fun _ => (0 : ℕ) = 0)) = {default} := by
        ext d
        exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim d default),
          fun _ => Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => Fin.elim0 i), rfl⟩⟩
      rw [hsing, Finset.sum_singleton]
      simp
    · have hemp : ((Fintype.piFinset (fun _ : Fin 0 => Finset.range (M + 1))).filter
          (fun _ => (0 : ℕ) = N)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro _ _
        exact Ne.symm hN0
      rw [hemp, Finset.sum_empty]
      simp [hN0]
  | r + 1, f, M, N, hNM => by
    rw [Fin.prod_univ_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hih : ∀ x ∈ Finset.range (N + 1),
        PowerSeries.coeff (N - x) (∏ s : Fin r, f s.succ) =
          ∑ d ∈ (Fintype.piFinset (fun _ : Fin r => Finset.range (M + 1))).filter
              (fun d => ∑ s : Fin r, d s = N - x),
            ∏ s : Fin r, PowerSeries.coeff (d s) (f s.succ) :=
      fun x _ => coeff_prod_fin_bound (fun s => f s.succ) M (N - x) (by omega)
    calc
      ∑ x ∈ Finset.range (N + 1),
          PowerSeries.coeff x (f 0) * PowerSeries.coeff (N - x) (∏ s : Fin r, f s.succ)
          = ∑ x ∈ Finset.range (N + 1), PowerSeries.coeff x (f 0) *
              ∑ d ∈ (Fintype.piFinset (fun _ : Fin r => Finset.range (M + 1))).filter
                  (fun d => ∑ s : Fin r, d s = N - x),
                ∏ s : Fin r, PowerSeries.coeff (d s) (f s.succ) := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [hih x hx]
      _ = ∑ p ∈ (Finset.range (N + 1)).sigma (fun x =>
              (Fintype.piFinset (fun _ : Fin r => Finset.range (M + 1))).filter
                (fun d => ∑ s : Fin r, d s = N - x)),
            PowerSeries.coeff p.1 (f 0) * ∏ s : Fin r, PowerSeries.coeff (p.2 s) (f s.succ) := by
          rw [Finset.sum_sigma]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
      _ = ∑ d ∈ (Fintype.piFinset (fun _ : Fin (r + 1) => Finset.range (M + 1))).filter
              (fun d => ∑ s : Fin (r + 1), d s = N),
            ∏ s : Fin (r + 1), PowerSeries.coeff (d s) (f s) := by
          refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
          · intro ⟨x, d⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Fintype.mem_piFinset] at hp ⊢
            refine ⟨fun i => Fin.cases (by simp; omega) (fun j => by simpa using hp.2.1 j) i, ?_⟩
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            omega
          · intro ⟨x₁, d₁⟩ _ ⟨x₂, d₂⟩ _ heq
            have hx : x₁ = x₂ := by
              have := congrFun heq 0
              simpa using this
            have hd : d₁ = d₂ := by
              ext j
              have := congrFun heq j.succ
              simpa using this
            subst hx hd
            rfl
          · intro d hd
            simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hd
            have hsum : d 0 + ∑ j : Fin r, d j.succ = N := by
              simpa [Fin.sum_univ_succ] using hd.2
            refine ⟨⟨d 0, Fin.tail d⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Fintype.mem_piFinset]
              refine ⟨by omega, fun j => hd.1 j.succ, ?_⟩
              dsimp [Fin.tail]
              omega
            · exact Fin.cons_self_tail d
          · intro ⟨x, d⟩ _
            rw [Fin.prod_univ_succ]
            simp

lemma coeff_pow_bound (g : PowerSeries ℚ) (hg : PowerSeries.constantCoeff g = 0)
    (M : ℕ) : ∀ (j k : ℕ), k ≤ M →
    PowerSeries.coeff k (g ^ j) =
      ∑ m ∈ (Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 M)).filter
          (fun m => ∑ i : Fin j, m i = k),
        ∏ i : Fin j, PowerSeries.coeff (m i) g
  | 0, k, _ => by
    simp only [pow_zero, PowerSeries.coeff_one, Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
    by_cases hk0 : k = 0
    · subst hk0
      have hsing : ((Fintype.piFinset (fun _ : Fin 0 => Finset.Icc 1 M)).filter
          (fun _ => (0 : ℕ) = 0)) = {default} := by
        ext m
        exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim m default),
          fun _ => Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => Fin.elim0 i), rfl⟩⟩
      rw [hsing, Finset.sum_singleton]
      simp
    · have hemp : ((Fintype.piFinset (fun _ : Fin 0 => Finset.Icc 1 M)).filter
          (fun _ => (0 : ℕ) = k)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro _ _
        exact Ne.symm hk0
      rw [hemp, Finset.sum_empty]
      simp [hk0]
  | j + 1, k, hkM => by
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsplit : (∑ x ∈ Finset.range (k + 1),
        PowerSeries.coeff x g * PowerSeries.coeff (k - x) (g ^ j)) =
        ∑ x ∈ Finset.Icc 1 k,
          PowerSeries.coeff x g * PowerSeries.coeff (k - x) (g ^ j) := by
      have hsub : Finset.Icc 1 k ⊆ Finset.range (k + 1) := by
        intro x hx
        rw [Finset.mem_Icc] at hx
        rw [Finset.mem_range]
        omega
      symm
      apply Finset.sum_subset hsub
      intro x hx hnot
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Icc] at hnot
      have hx0 : x = 0 := by omega
      subst hx0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hg, zero_mul]
    rw [hsplit]
    have hih : ∀ x ∈ Finset.Icc 1 k,
        PowerSeries.coeff (k - x) (g ^ j) =
          ∑ m ∈ (Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 M)).filter
              (fun m => ∑ i : Fin j, m i = k - x),
            ∏ i : Fin j, PowerSeries.coeff (m i) g :=
      fun x _ => coeff_pow_bound g hg M j (k - x) (by omega)
    calc
      ∑ x ∈ Finset.Icc 1 k, PowerSeries.coeff x g * PowerSeries.coeff (k - x) (g ^ j)
          = ∑ x ∈ Finset.Icc 1 k, PowerSeries.coeff x g *
              ∑ m ∈ (Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 M)).filter
                  (fun m => ∑ i : Fin j, m i = k - x),
                ∏ i : Fin j, PowerSeries.coeff (m i) g := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [hih x hx]
      _ = ∑ p ∈ (Finset.Icc 1 k).sigma (fun x =>
              (Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 M)).filter
                (fun m => ∑ i : Fin j, m i = k - x)),
            PowerSeries.coeff p.1 g * ∏ i : Fin j, PowerSeries.coeff (p.2 i) g := by
          rw [Finset.sum_sigma]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
      _ = ∑ m ∈ (Fintype.piFinset (fun _ : Fin (j + 1) => Finset.Icc 1 M)).filter
              (fun m => ∑ i : Fin (j + 1), m i = k),
            ∏ i : Fin (j + 1), PowerSeries.coeff (m i) g := by
          refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
          · intro ⟨x, m⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Fintype.mem_piFinset] at hp ⊢
            refine ⟨fun i => Fin.cases ⟨by simp; exact hp.1.1, by simp; omega⟩
                (fun t => by simpa using hp.2.1 t) i, ?_⟩
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            omega
          · intro ⟨x₁, m₁⟩ _ ⟨x₂, m₂⟩ _ heq
            have hx : x₁ = x₂ := by
              have := congrFun heq 0
              simpa using this
            have hm : m₁ = m₂ := by
              ext i
              have := congrFun heq i.succ
              simpa using this
            subst hx hm
            rfl
          · intro m hm
            simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hm
            have hsum : m 0 + ∑ i : Fin j, m i.succ = k := by
              simpa [Fin.sum_univ_succ] using hm.2
            refine ⟨⟨m 0, Fin.tail m⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Fintype.mem_piFinset]
              refine ⟨⟨(hm.1 0).1, by omega⟩, fun i => hm.1 i.succ, ?_⟩
              dsimp [Fin.tail]
              omega
            · exact Fin.cons_self_tail m
          · intro ⟨x, m⟩ _
            rw [Fin.prod_univ_succ]
            simp

lemma padicGe_diff_coeff {p n r N : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 1 ≤ r)
    (hN_pos : 1 ≤ N) (hN_dvd : p ^ r ∣ N) :
    PadicGe p (3 * r : ℤ) (PowerSeries.coeff N
      (∏ s : Fin r,
        if s.val = 0 then
          (PowerSeries.exp ℚ).subst (((n : ℚ) * (p : ℚ) ^ r) • B p) - 1
        else
          (PowerSeries.exp ℚ).subst
            (((n : ℚ) * (p : ℚ) ^ (r - s.val)) •
              (B p).expand (p ^ s.val) (pow_ne_zero s.val hp.ne_zero)))) := by
  let H : Fin r → PowerSeries ℚ := fun s =>
    if s.val = 0 then
      (PowerSeries.exp ℚ).subst (((n : ℚ) * (p : ℚ) ^ r) • B p) - 1
    else
      (PowerSeries.exp ℚ).subst
        (((n : ℚ) * (p : ℚ) ^ (r - s.val)) •
          (B p).expand (p ^ s.val) (pow_ne_zero s.val hp.ne_zero))
  rw [coeff_prod_fin_bound H N N le_rfl]
  apply padicGe_sum hp (3 * r : ℤ)
  intro d hd
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hd
  let scal : Fin r → ℕ → ℚ := fun s j =>
    (1 / (j.factorial : ℚ)) * ((n : ℚ) * (p : ℚ) ^ (r - s.val)) ^ j
  let Bpow : Fin r → ℕ → PowerSeries ℚ := fun s j =>
    ((B p) ^ j).expand (p ^ s.val) (pow_ne_zero s.val hp.ne_zero)
  let Jset : Fin r → Finset ℕ := fun s =>
    if s.val = 0 then Finset.Ico 1 (N + 1) else Finset.range (N + 1)
  have hcoeff_H : ∀ s : Fin r, PowerSeries.coeff (d s) (H s) =
      ∑ j ∈ Jset s, scal s j * PowerSeries.coeff (d s) (Bpow s j) := by
    intro s
    have hds_le : d s ≤ N := by have := hd.1 s; omega
    have hpow_eq : ∀ j,
        (((B p).expand (p ^ s.val) (pow_ne_zero s.val hp.ne_zero)) ^ j) = Bpow s j := by
      intro j
      dsimp [Bpow]
      exact (map_pow _ _ _).symm
    have hsmul_pow : ∀ j, PowerSeries.coeff (d s)
        ((((n : ℚ) * (p : ℚ) ^ (r - s.val)) •
          (B p).expand (p ^ s.val) (pow_ne_zero s.val hp.ne_zero)) ^ j) =
        ((n : ℚ) * (p : ℚ) ^ (r - s.val)) ^ j * PowerSeries.coeff (d s) (Bpow s j) := by
      intro j
      rw [smul_pow, PowerSeries.coeff_smul, smul_eq_mul, hpow_eq]
    by_cases hs0 : s.val = 0
    · have hB0_const : PowerSeries.constantCoeff (((n : ℚ) * (p : ℚ) ^ r) • B p) = 0 := by
        simp [constantCoeff_B]
      have hH_eq : H s = (PowerSeries.exp ℚ).subst (((n : ℚ) * (p : ℚ) ^ r) • B p) - 1 := by
        simp [H, hs0]
      rw [hH_eq, map_sub, PowerSeries.coeff_one, coeff_subst_exp_eq_sum _ hB0_const (d s)]
      have hds_expr : (∑ j ∈ Finset.range (d s + 1),
          (1 / (j.factorial : ℚ)) *
            PowerSeries.coeff (d s) ((((n : ℚ) * (p : ℚ) ^ r) • B p) ^ j)) -
          (if d s = 0 then 1 else 0) =
          ∑ j ∈ Finset.Ico 1 (N + 1), scal s j * PowerSeries.coeff (d s) (Bpow s j) := by
        have hexp_pow : ∀ j, PowerSeries.coeff (d s) ((((n : ℚ) * (p : ℚ) ^ r) • B p) ^ j) =
            ((n : ℚ) * (p : ℚ) ^ r) ^ j * PowerSeries.coeff (d s) ((B p) ^ j) := by
          intro j
          rw [smul_pow, PowerSeries.coeff_smul, smul_eq_mul]
        simp_rw [hexp_pow]
        have hBpow_eq : ∀ j, PowerSeries.coeff (d s) (Bpow s j) = PowerSeries.coeff (d s) ((B p) ^ j) := by
          intro j
          dsimp [Bpow]
          rw [hs0, expand_pow_zero]
        simp_rw [hBpow_eq, scal, hs0, Nat.sub_zero]
        by_cases hd0 : d s = 0
        · rw [hd0]
          simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
            Nat.cast_one, one_div, inv_one, pow_zero, PowerSeries.coeff_one, ↓reduceIte,
            mul_one, sub_self]
          symm
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_Ico] at hj
          have h0 : PowerSeries.coeff 0 ((B p) ^ j) = 0 :=
            coeff_pow_eq_zero_of_constantCoeff_zero (constantCoeff_B p) j 0 hj.1
          simp [h0]
        · rw [if_neg hd0, sub_zero]
          have hrange_split : Finset.range (d s + 1) = insert 0 (Finset.Ico 1 (d s + 1)) := by
            ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hrange_split, Finset.sum_insert (by simp)]
          have hj0_term : (1 / ((0 : ℕ).factorial : ℚ)) * (((n : ℚ) * (p : ℚ) ^ r) ^ 0 *
              PowerSeries.coeff (d s) ((B p) ^ 0)) = 0 := by
            simp [pow_zero, PowerSeries.coeff_one, hd0]
          rw [hj0_term, zero_add]
          simp_rw [← mul_assoc]
          apply Finset.sum_subset_zero_on_sdiff (Finset.Ico_subset_Ico_right (Nat.succ_le_succ hds_le))
          · intro j hj
            rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico] at hj
            have hlt : d s < j := by omega
            rw [coeff_pow_eq_zero_of_constantCoeff_zero (constantCoeff_B p) j (d s) hlt, mul_zero]
          · intro _ _
            rfl
      dsimp [Jset]
      rw [if_pos hs0]
      exact hds_expr
    · have hH_eq : H s = (PowerSeries.exp ℚ).subst
          (((n : ℚ) * (p : ℚ) ^ (r - s.val)) •
            (B p).expand (p ^ s.val) (pow_ne_zero s.val hp.ne_zero)) := by
        simp [H, hs0]
      have hg_const : PowerSeries.constantCoeff
          (((n : ℚ) * (p : ℚ) ^ (r - s.val)) •
            (B p).expand (p ^ s.val) (pow_ne_zero s.val hp.ne_zero)) = 0 := by
        simp [constantCoeff_B]
      rw [hH_eq, coeff_subst_exp_eq_sum _ hg_const (d s)]
      dsimp [Jset]
      rw [if_neg hs0]
      simp_rw [hsmul_pow, ← mul_assoc]
      dsimp [scal]
      apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (Nat.succ_le_succ hds_le))
      · intro j hj
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
        have hlt : d s < j := by omega
        have hBconst : PowerSeries.constantCoeff
            ((B p).expand (p ^ s.val) (pow_ne_zero s.val hp.ne_zero)) = 0 := by
          simp [constantCoeff_B]
        rw [← hpow_eq j, coeff_pow_eq_zero_of_constantCoeff_zero hBconst j (d s) hlt, mul_zero]
      · intro _ _
        rfl
  have hprod_sum : ∏ s : Fin r, PowerSeries.coeff (d s) (H s) =
      ∑ j ∈ Fintype.piFinset Jset,
        (∏ s : Fin r, scal s (j s)) * ∏ s : Fin r, PowerSeries.coeff (d s) (Bpow s (j s)) := by
    simp_rw [hcoeff_H, Finset.prod_univ_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.prod_mul_distrib]
  rw [hprod_sum]
  apply padicGe_sum hp (3 * r : ℤ)
  intro j hj
  rw [Fintype.mem_piFinset] at hj
  have hj0 : 1 ≤ j ⟨0, hr⟩ := by
    have hmem := hj ⟨0, hr⟩
    dsimp [Jset] at hmem
    simpa using (Finset.mem_Ico.mp hmem).1
  by_cases hd_dvd : ∀ s : Fin r, p ^ s.val ∣ d s
  · have hcoeff_Bpow : ∀ s : Fin r,
        PowerSeries.coeff (d s) (Bpow s (j s)) =
          ∑ m_s ∈ (Fintype.piFinset (fun _ : Fin (j s) => Finset.Icc 1 N)).filter
              (fun m_s => ∑ i : Fin (j s), m_s i = d s / p ^ s.val),
            ∏ i : Fin (j s), PowerSeries.coeff (m_s i) (B p) := by
      intro s
      dsimp [Bpow]
      rw [PowerSeries.coeff_expand, if_pos (hd_dvd s)]
      exact coeff_pow_bound (B p) (constantCoeff_B p) N (j s) (d s / p ^ s.val)
        ((Nat.div_le_self (d s) _).trans (by have := hd.1 s; omega))
    simp_rw [hcoeff_Bpow, Finset.prod_univ_sum, Finset.mul_sum]
    apply padicGe_sum hp (3 * r : ℤ)
    intro m hm
    rw [Fintype.mem_piFinset] at hm
    have hm1 : ∀ s i, 1 ≤ m s i := by
      intro s i
      have hms := Finset.mem_filter.mp (hm s)
      exact (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hms.1) i)).1
    have hsum_m : p ^ r ∣ ∑ s : Fin r, p ^ s.val * ∑ i : Fin (j s), m s i := by
      have heq : ∑ s : Fin r, p ^ s.val * ∑ i : Fin (j s), m s i = ∑ s : Fin r, d s := by
        apply Finset.sum_congr rfl
        intro s _
        have hms := (Finset.mem_filter.mp (hm s)).2
        rw [hms]
        exact Nat.mul_div_cancel' (hd_dvd s)
      rw [heq, hd.2]
      exact hN_dvd
    have hscal_prod : PadicGe p (∑ s : Fin r,
        (((r - s.val : ℕ) : ℤ) * (j s : ℤ) - (multiplicity p (j s).factorial : ℤ)))
        (∏ s : Fin r, scal s (j s)) :=
      padicGe_prod hp (Finset.univ : Finset (Fin r))
        (fun s => ((r - s.val : ℕ) : ℤ) * (j s : ℤ) - (multiplicity p (j s).factorial : ℤ))
        (fun s => scal s (j s))
        (fun s _ => padicGe_fac_term hp r s.val (j s) n s.isLt)
    have hB_prod : PadicGe p (∑ s : Fin r, ∑ i : Fin (j s),
        ((multiplicity p (c (m s i / p ^ multiplicity p (m s i))) : ℤ) +
          2 * (multiplicity p (m s i) : ℤ) -
          (if p = 3 ∧ 1 ≤ multiplicity p (m s i) then 1 else 0)))
        (∏ s : Fin r, ∏ i : Fin (j s), PowerSeries.coeff (m s i) (B p)) := by
      refine padicGe_prod hp Finset.univ _ _ (fun s _ => ?_)
      refine padicGe_prod hp Finset.univ _ _ (fun i _ => ?_)
      have hm0 : m s i ≠ 0 := by have := hm1 s i; omega
      rw [coeff_B]
      simp only [hm0, ↓reduceIte]
      exact padicGe_b_div hp hp3 (hm1 s i)
    exact padicGe_mono hp (tuple_val_ge_3r hp hp3 hr j hj0 m hm1 hsum_m)
      (padicGe_mul hp hscal_prod hB_prod)
  · push Not at hd_dvd
    rcases hd_dvd with ⟨s, hs_ndvd⟩
    have hzero : PowerSeries.coeff (d s) (Bpow s (j s)) = 0 := by
      dsimp [Bpow]
      rw [PowerSeries.coeff_expand, if_neg hs_ndvd]
    have hprod_zero : ∏ t : Fin r, PowerSeries.coeff (d t) (Bpow t (j t)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) hzero
    rw [hprod_zero, mul_zero]
    exact padicGe_zero p hp (3 * r : ℤ)

/--
**OEIS A362732 Supercongruence Theorem**:
For all primes `p ≥ 3`, all `n : ℕ`, and all `r ≥ 1`,
`aInt (n * p ^ r) ≡ aInt (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)]`.
-/
theorem oeis_a362732 {p n r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 1 ≤ r) :
    (p : ℤ) ^ (3 * r) ∣ aInt (n * p ^ r) - aInt (n * p ^ (r - 1)) := by
  apply int_dvd_of_padicGe hp (3 * r)
  have hcast : ((aInt (n * p ^ r) - aInt (n * p ^ (r - 1)) : ℤ) : ℚ) =
      PowerSeries.coeff (n * p ^ r) (E ^ (n * p ^ r) - (E.expand p hp.ne_zero) ^ (n * p ^ (r - 1))) := by
    push_cast
    rw [aInt_spec, aInt_spec, map_sub]
    congr 1
    rw [← map_pow, PowerSeries.coeff_expand]
    have hmul : n * p ^ r = p * (n * p ^ (r - 1)) := by
      have hp_pow : p ^ r = p * p ^ (r - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hr]
      rw [hp_pow]
      ring
    rw [if_pos ⟨n * p ^ (r - 1), hmul⟩, hmul, Nat.mul_div_cancel_left _ hp.pos]
    rfl
  rw [hcast, E_pow_diff_eq hp n r hr, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply padicGe_sum hp (3 * r : ℤ)
  intro x hx
  rw [Finset.mem_range] at hx
  by_cases hx_eq : x = n * p ^ r
  · subst hx_eq
    have hprod_zero :
        PowerSeries.constantCoeff
          (∏ s : Fin r,
            if s.val = 0 then (PowerSeries.exp ℚ).subst (((n : ℚ) * (p : ℚ) ^ r) • B p) - 1
            else (PowerSeries.exp ℚ).subst (((n : ℚ) * (p : ℚ) ^ (r - s.val)) •
              (B p).expand (p ^ s.val) (pow_ne_zero s.val hp.ne_zero))) = 0 := by
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hr⟩ : Fin r)) ?_
      simp only [Fin.val_mk, ↓reduceIte, map_sub, map_one]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff,
        coeff_subst_exp_eq_sum _ (by simp [constantCoeff_B]) 0]
      simp
    rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hprod_zero, mul_zero]
    exact padicGe_zero p hp (3 * r : ℤ)
  · have hN_pos : 1 ≤ n * p ^ r - x := by omega
    rw [← map_pow, PowerSeries.coeff_expand]
    by_cases hdiv : p ^ r ∣ x
    · rw [if_pos hdiv]
      rcases coeff_pow_E_int n (x / p ^ r) with ⟨z, hz⟩
      rw [hz]
      have hN_dvd : p ^ r ∣ n * p ^ r - x :=
        Nat.dvd_sub (dvd_mul_left (p ^ r) n) hdiv
      have hz_ge : PadicGe p 0 (z : ℚ) := padicGe_of_int hp z
      have hdiff_ge := padicGe_diff_coeff (n := n) hp hp3 hr hN_pos hN_dvd
      simpa using padicGe_mul hp hz_ge hdiff_ge
    · rw [if_neg hdiv, zero_mul]
      exact padicGe_zero p hp (3 * r : ℤ)

end A362732
