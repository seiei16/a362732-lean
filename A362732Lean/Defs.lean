import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic

/-!
Copyright (c) 2026 Formalization of OEIS A362732.
Released under Apache 2.0 license.

# OEIS A362732 Definitions
-/

set_option linter.style.header false
set_option linter.style.longLine false

namespace A362732

def c (k : ℕ) : ℕ :=
  (3 * k).factorial / (k.factorial ^ 3)

lemma factorial_cube_dvd (k : ℕ) : k.factorial ^ 3 ∣ (3 * k).factorial := by
  have h1 : (2 * k).factorial * k.factorial ∣ (3 * k).factorial := by
    have := Nat.factorial_mul_factorial_dvd_factorial (show 2 * k ≤ 3 * k by omega)
    simpa [show 3 * k - 2 * k = k by omega] using this
  have h2 : k.factorial * k.factorial ∣ (2 * k).factorial := by
    have := Nat.factorial_mul_factorial_dvd_factorial (show k ≤ 2 * k by omega)
    simpa [show 2 * k - k = k by omega] using this
  have h3 : (k.factorial * k.factorial) * k.factorial ∣ (2 * k).factorial * k.factorial :=
    Nat.mul_dvd_mul_right h2 k.factorial
  have h4 := h3.trans h1
  simpa [pow_three, mul_assoc] using h4

lemma c_mul_factorial_cube (k : ℕ) : c k * k.factorial ^ 3 = (3 * k).factorial :=
  Nat.div_mul_cancel (factorial_cube_dvd k)

@[simp]
lemma c_zero : c 0 = 1 := by simp [c]

lemma c_pos (k : ℕ) : 0 < c k := by
  have h : 0 < c k * k.factorial ^ 3 := by
    rw [c_mul_factorial_cube]
    exact Nat.factorial_pos (3 * k)
  exact Nat.pos_of_mul_pos_right h

lemma c_ne_zero (k : ℕ) : c k ≠ 0 := (c_pos k).ne'

noncomputable def L : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 0 else (c k : ℚ) / (k : ℚ)

@[simp]
lemma coeff_L (k : ℕ) :
    PowerSeries.coeff k L = if k = 0 then 0 else (c k : ℚ) / (k : ℚ) :=
  PowerSeries.coeff_mk _ _

@[simp]
lemma constantCoeff_L : PowerSeries.constantCoeff L = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_L]
  simp

lemma hasSubst_L : PowerSeries.HasSubst L :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_L

noncomputable def E : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst L

@[simp]
lemma constantCoeff_E : PowerSeries.constantCoeff E = 1 := by
  rw [E, PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (R := ℚ) (by
      rw [← PowerSeries.constantCoeff_eq]
      exact constantCoeff_L)]
  simp

noncomputable def aSeq (n : ℕ) : ℚ :=
  PowerSeries.coeff n (E ^ n)

end A362732
