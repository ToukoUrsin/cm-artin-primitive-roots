/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

`CMArtin.kumDiscBound`: `log |d_L| ≤ C [L:ℚ] log q` for `L = Kum F a q`, from `q² c₀ ∈` different
(part CD, 1 December 2026).  Uses `Artin.KDISC1.absNorm_le_of_intCast_mem`.
-/
import Mathlib
import ArtinPrimitiveRoots.W.KDISC1
import CMArtin.Interfaces

open Polynomial NumberField Ideal
open scoped NumberField

namespace CMArtin

/-- If `q² c₀` lies in the different of `L = Kum F a q` then `|d_L| ≤ (q² c₀)^[L:ℚ]`, so
`log |d_L| ≤ (2 + log c₀ / log 2) [L:ℚ] log q`. -/
theorem kumDiscBound (F : Type) [Field F] [NumberField F] (a : F) :
    KumDifferent F a → KumDiscBound F a := by
  rintro ⟨c₀, hc₀, h⟩
  refine ⟨2 + Real.log c₀ / Real.log 2, fun q hq => ?_⟩
  have hmem := h q hq
  have hz : ((q ^ 2 * c₀ : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (pow_ne_zero 2 hq.ne_zero) hc₀
  have hmem' : (((q ^ 2 * c₀ : ℕ) : ℤ) : 𝓞 (Kum F a q)) ∈
      differentIdeal ℤ (𝓞 (Kum F a q)) := by
    rw [Int.cast_natCast]; exact hmem
  have hle := Artin.KDISC1.absNorm_le_of_intCast_mem _ hz hmem'
  rw [NumberField.absNorm_differentIdeal (Kum F a q) (𝓞 (Kum F a q)), Int.natAbs_natCast] at hle
  have hd : 0 < ((NumberField.discr (Kum F a q)).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hc1 : (1 : ℝ) ≤ c₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc₀
  have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlc : 0 ≤ Real.log c₀ := Real.log_nonneg hc1
  have h1 : Real.log ((NumberField.discr (Kum F a q)).natAbs : ℝ) ≤
      (Module.finrank ℚ (Kum F a q) : ℝ) * (2 * Real.log q + Real.log c₀) := by
    have hle' : ((NumberField.discr (Kum F a q)).natAbs : ℝ) ≤
        ((q : ℝ) ^ 2 * c₀) ^ Module.finrank ℚ (Kum F a q) := by
      exact_mod_cast hle
    calc _ ≤ Real.log (((q : ℝ) ^ 2 * c₀) ^ Module.finrank ℚ (Kum F a q)) :=
          Real.log_le_log hd hle'
      _ = _ := by
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast; ring
  have h2 : Real.log c₀ ≤ Real.log c₀ / Real.log 2 * Real.log q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hlq hlc
  calc _ ≤ (Module.finrank ℚ (Kum F a q) : ℝ) * (2 * Real.log q + Real.log c₀) := h1
    _ ≤ (Module.finrank ℚ (Kum F a q) : ℝ) *
        (2 * Real.log q + Real.log c₀ / Real.log 2 * Real.log q) := by gcongr
    _ = _ := by ring

end CMArtin

#print axioms CMArtin.kumDiscBound
