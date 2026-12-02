import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
Copyright (c) 2026 Formalization of OEIS A362732.
Released under Apache 2.0 license.

# Clean `p`-adic valuation lower-bound predicate `PadicGe p v x`
-/

set_option linter.style.header false
set_option linter.style.longLine false

namespace A362732

def PadicGe (p : ℕ) (v : ℤ) (x : ℚ) : Prop :=
  ∃ (num : ℤ) (den : ℕ), ¬ p ∣ den ∧ den ≠ 0 ∧ x = (p : ℚ) ^ v * ((num : ℚ) / (den : ℚ))

lemma padicGe_zero (p : ℕ) (hp : p.Prime) (v : ℤ) : PadicGe p v 0 :=
  ⟨0, 1, hp.not_dvd_one, one_ne_zero, by simp⟩

lemma padicGe_of_int {p : ℕ} (hp : p.Prime) (z : ℤ) : PadicGe p 0 (z : ℚ) :=
  ⟨z, 1, hp.not_dvd_one, one_ne_zero, by simp⟩

lemma padicGe_of_nat {p : ℕ} (hp : p.Prime) (n : ℕ) : PadicGe p 0 (n : ℚ) :=
  padicGe_of_int hp (n : ℤ)

lemma padicGe_one {p : ℕ} (hp : p.Prime) : PadicGe p 0 1 := by
  simpa using padicGe_of_nat hp 1

lemma padicGe_mono {p : ℕ} (hp : p.Prime) {v₁ v₂ : ℤ} (h : v₂ ≤ v₁) {x : ℚ}
    (hx : PadicGe p v₁ x) : PadicGe p v₂ x := by
  rcases hx with ⟨num, den, hden, hden0, rfl⟩
  let k : ℕ := (v₁ - v₂).toNat
  refine ⟨num * (p : ℤ) ^ k, den, hden, hden0, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hv : v₁ = v₂ + (k : ℤ) := by dsimp [k]; omega
  rw [hv, zpow_add₀ hp0, zpow_natCast]
  push_cast
  ring

lemma padicGe_add {p : ℕ} (hp : p.Prime) {v : ℤ} {x y : ℚ}
    (hx : PadicGe p v x) (hy : PadicGe p v y) : PadicGe p v (x + y) := by
  rcases hx with ⟨n₁, d₁, hd₁, hd₁0, rfl⟩
  rcases hy with ⟨n₂, d₂, hd₂, hd₂0, rfl⟩
  refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, mt hp.dvd_mul.mp (not_or.mpr ⟨hd₁, hd₂⟩),
    Nat.mul_ne_zero hd₁0 hd₂0, ?_⟩
  have hd₁q : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁0
  have hd₂q : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂0
  push_cast
  field_simp

lemma padicGe_neg {p : ℕ} {v : ℤ} {x : ℚ} (hx : PadicGe p v x) : PadicGe p v (-x) := by
  rcases hx with ⟨num, den, hden, hden0, rfl⟩
  refine ⟨-num, den, hden, hden0, ?_⟩
  push_cast
  ring

lemma padicGe_sub {p : ℕ} (hp : p.Prime) {v : ℤ} {x y : ℚ}
    (hx : PadicGe p v x) (hy : PadicGe p v y) : PadicGe p v (x - y) := by
  rw [sub_eq_add_neg]
  exact padicGe_add hp hx (padicGe_neg hy)

lemma padicGe_mul {p : ℕ} (hp : p.Prime) {v₁ v₂ : ℤ} {x y : ℚ}
    (hx : PadicGe p v₁ x) (hy : PadicGe p v₂ y) : PadicGe p (v₁ + v₂) (x * y) := by
  rcases hx with ⟨n₁, d₁, hd₁, hd₁0, rfl⟩
  rcases hy with ⟨n₂, d₂, hd₂, hd₂0, rfl⟩
  refine ⟨n₁ * n₂, d₁ * d₂, mt hp.dvd_mul.mp (not_or.mpr ⟨hd₁, hd₂⟩),
    Nat.mul_ne_zero hd₁0 hd₂0, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [zpow_add₀ hp0]
  push_cast
  ring

lemma padicGe_pow {p : ℕ} (hp : p.Prime) {v : ℤ} {x : ℚ}
    (hx : PadicGe p v x) (k : ℕ) : PadicGe p (k * v) (x ^ k) := by
  induction k with
  | zero => simpa using padicGe_one hp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add_one, add_mul, one_mul]
    exact padicGe_mul hp ih hx

lemma padicGe_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (v : ℤ) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PadicGe p v (f i)) : PadicGe p v (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using padicGe_zero p hp v
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact padicGe_add hp (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma padicGe_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (v : ι → ℤ) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PadicGe p (v i) (f i)) : PadicGe p (∑ i ∈ s, v i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using padicGe_one hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact padicGe_mul hp (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma padicGe_of_nat_mul_pow {p : ℕ} (hp : p.Prime) (a : ℕ) {n : ℕ} (hn : p ^ a ∣ n) :
    PadicGe p (a : ℤ) (n : ℚ) := by
  rcases hn with ⟨m, rfl⟩
  refine ⟨m, 1, hp.not_dvd_one, one_ne_zero, ?_⟩
  simp

lemma padicGe_natCast_multiplicity {p : ℕ} (hp : p.Prime) {n : ℕ} (_hn : n ≠ 0) :
    PadicGe p (multiplicity p n : ℤ) (n : ℚ) :=
  padicGe_of_nat_mul_pow hp (multiplicity p n) (pow_multiplicity_dvd p n)

lemma padicGe_inv_nat {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    PadicGe p (-(multiplicity p n : ℤ)) (1 / (n : ℚ)) := by
  let v := multiplicity p n
  have hdvd : p ^ v ∣ n := pow_multiplicity_dvd p n
  let d := n / p ^ v
  have hn_eq : n = p ^ v * d := (Nat.mul_div_cancel' hdvd).symm
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hn_eq
    exact hn hn_eq
  have hndvd : ¬ p ∣ d := by
    intro hpd
    have hpow : p ^ (v + 1) ∣ n := by
      rw [hn_eq, pow_succ]
      rcases hpd with ⟨k, hk⟩
      exact ⟨k, by rw [hk]; ring⟩
    have := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn).mp hpow
    omega
  refine ⟨1, d, hndvd, hd0, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  rw [zpow_neg, zpow_natCast]
  have hnq : (n : ℚ) = (p : ℚ) ^ v * (d : ℚ) := by exact_mod_cast hn_eq
  rw [hnq]
  dsimp only [v]
  simp only [Int.cast_one]
  field_simp

lemma padicGe_div_nat {p : ℕ} (hp : p.Prime) {v : ℕ} {m n : ℕ} (hn : n ≠ 0) (hm : p ^ v ∣ m) :
    PadicGe p ((v : ℤ) - (multiplicity p n : ℤ)) ((m : ℚ) / (n : ℚ)) := by
  rw [div_eq_mul_one_div, sub_eq_add_neg]
  exact padicGe_mul hp (padicGe_of_nat_mul_pow hp v hm) (padicGe_inv_nat hp hn)

lemma int_dvd_of_padicGe {p : ℕ} (hp : p.Prime) (k : ℕ) (z : ℤ)
    (hz : PadicGe p (k : ℤ) (z : ℚ)) : (p : ℤ) ^ k ∣ z := by
  rcases hz with ⟨num, den, hden, hden0, hq⟩
  have hdenq : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden0
  have hmul : (z : ℚ) * (den : ℚ) = (p : ℚ) ^ k * (num : ℚ) := by
    rw [hq, zpow_natCast]
    field_simp
  have hmulz : z * (den : ℤ) = (p : ℤ) ^ k * num := by
    exact_mod_cast hmul
  have hcop : IsCoprime ((p : ℤ) ^ k) (den : ℤ) := by
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hndvd : ¬ (p : ℤ) ∣ (den : ℤ) := by exact_mod_cast hden
    exact (hpz.irreducible.coprime_iff_not_dvd.mpr hndvd).pow_left
  have hdvd_mul : (p : ℤ) ^ k ∣ z * (den : ℤ) := ⟨num, hmulz⟩
  exact hcop.dvd_of_dvd_mul_right hdvd_mul

end A362732
