/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

`CircleDiscFromCalc`: |d_L| ≤ (2560000 q⁴)^[L:ℚ] for L = CircleField q (part CDISC,
30 November 2026).

The tower argument (ℚ ⊆ E = ℚ(x) ⊆ L, different of each step bounded by an integer it contains,
`|d_L| = N(𝔇_{L/E}) |d_E|^[L:E]`) is modelled on `Artin.kummerDiscBound` of
`ArtinPrimitiveRoots/W/KDISC1.lean`, whose helper lemmas are imported (through `CDISCA`).
-/
import Mathlib
import CircleArtin.Interfaces
import CircleArtin.W.CDISCA
import CircleArtin.W.CDISCB

open Polynomial NumberField IntermediateField Ideal
open scoped NumberField

namespace CircleArtin

/-- Odd primes: the tower `ℚ ⊆ ℚ(x) ⊆ L`. -/
lemma CDISC_odd (hC : CircleCalc) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    (NumberField.discr (CircleField q)).natAbs ≤
      (1600 * q ^ 2 * (1600 * q ^ 2)) ^ Module.finrank ℚ (CircleField q) := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  obtain ⟨x, x', hx, hx', hne⟩ := CDISC_roots hC q hq hq2
  obtain ⟨-, hB5, hat, hgen⟩ := hC q hq hq2
  obtain ⟨hFm, -⟩ := CDISC_divPolyZ_monic hq.ne_zero
  obtain ⟨hGm, -⟩ := CDISC_auxPolyZ_monic hq.ne_zero
  let E : IntermediateField ℚ (CircleField q) := ℚ⟮x⟯
  have hxE : x ∈ E := mem_adjoin_simple_self ℚ x
  have htE : tOf q x ∈ E := CDISC_tOf_mem q E hxE
  have hc := hat x hx
  have hc' := hat x' hx'
  -- Step A: the different of `E / ℚ` contains `1600 q²`.
  have HA : absNorm (differentIdeal ℤ (𝓞 E)) ≤ (1600 * q ^ 2) ^ Module.finrank ℚ E := by
    refine CDISC_core (L := E) (Ω := CircleField q) _ (fun y => Algebra.adjoin ℚ {y} = ⊤)
      (fun u f hu hf => CDISC_mem_differentZ E u hu f hf)
      ⟨x, hxE⟩ ⟨tOf q x, htE⟩ ?_ ?_ (divPolyZ q) (auxPolyZ q) hFm hGm hx hc.aux_root q hq3 _ hB5
      hc.deriv_sq hc.deriv_sq'
    · exact CDISC_adjoin_top_sub E _ (fun z hz => hz)
    · exact CDISC_adjoin_top_sub E _ (fun z hz =>
        (adjoin_simple_le_iff.mpr (CDISC_x_mem q _ hc (mem_adjoin_simple_self ℚ _))) hz)
  -- Step B: the different of `L / E` contains `1600 q²`.
  have hS : Algebra.adjoin ℚ ((divPoly q).rootSet (CircleField q)) = ⊤ :=
    IsSplittingField.adjoin_rootSet _ _
  have hrootT : ∀ T : IntermediateField ℚ (CircleField q), x ∈ T → x' ∈ T →
      (divPoly q).rootSet (CircleField q) ⊆ T := by
    intro T h1 h2 r hr
    have h := hgen x x' r hx hx' hne (CDISC_of_mem_rootSet q hr)
    exact (adjoin_le_iff.mpr (by rintro y (rfl | rfl) <;> assumption)) h
  have HB : absNorm (differentIdeal (𝓞 E) (𝓞 (CircleField q))) ≤
      (1600 * q ^ 2) ^ Module.finrank ℚ (CircleField q) := by
    refine CDISC_core (L := CircleField q) (Ω := CircleField q) _
      (fun y => Algebra.adjoin E {y} = ⊤)
      (fun u f hu hf => CDISC_mem_differentE E (CircleField q) u hu f hf)
      x' (tOf q x') ?_ ?_ (divPolyZ q) (auxPolyZ q) hFm hGm hx' hc'.aux_root q hq3 _ hB5
      hc'.deriv_sq hc'.deriv_sq'
    · exact CDISC_adjoin_top E x' _ hS (fun T hET hy => hrootT T (hET hxE) hy)
    · exact CDISC_adjoin_top E _ _ hS
        (fun T hET hy => hrootT T (hET hxE) (CDISC_x_mem q T hc' hy))
  -- Step C: the tower.
  have hdeg : Module.finrank ℚ E * Module.finrank E (CircleField q) =
      Module.finrank ℚ (CircleField q) := Module.finrank_mul_finrank ℚ E (CircleField q)
  have hdE : (NumberField.discr E).natAbs ≤ (1600 * q ^ 2) ^ Module.finrank ℚ E := by
    rw [← NumberField.absNorm_differentIdeal E (𝓞 E)]
    exact HA
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow E (𝓞 E) (CircleField q)
    (𝓞 (CircleField q))]
  calc
    _ ≤ (1600 * q ^ 2) ^ Module.finrank ℚ (CircleField q) *
        ((1600 * q ^ 2) ^ Module.finrank ℚ E) ^ Module.finrank E (CircleField q) :=
      Nat.mul_le_mul HB (Nat.pow_le_pow_left hdE _)
    _ = _ := by rw [← pow_mul, hdeg, ← mul_pow]

/-- `q = 2`: `L = ℚ(x)` with `x² = 80`, and `(2x)² = 320` lies in the different. -/
lemma CDISC_two : (NumberField.discr (CircleField 2)).natAbs ≤
    320 ^ Module.finrank ℚ (CircleField 2) := by
  have hF : divPolyZ 2 = X ^ 2 - C 80 := by
    rw [divPolyZ, dickson_two]
    have h2 : (3 - ((1 : ℕ) : ℤ[X])) = C 2 := by norm_num
    rw [h2, ← C_mul, sub_sub, ← C_add]
    norm_num
  have hsq : ∀ r : CircleField 2, aeval r (divPolyZ 2) = 0 ↔ r ^ 2 = 80 := by
    intro r
    rw [hF, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero, map_ofNat]
  obtain ⟨hFm, hFd⟩ := CDISC_divPolyZ_monic (k := 2) (by norm_num)
  obtain ⟨x, hx⟩ := (CDISC_splits 2).exists_eval_eq_zero (by
    rw [degree_eq_natDegree (hFm.map _).ne_zero, hFm.natDegree_map, hFd]; norm_num)
  rw [eval_map, ← aeval_def] at hx
  have hx2 : x ^ 2 = 80 := (hsq x).mp hx
  have hgen : Algebra.adjoin ℚ {x} = ⊤ := by
    have hS : Algebra.adjoin ℚ ((divPoly 2).rootSet (CircleField 2)) = ⊤ :=
      IsSplittingField.adjoin_rootSet _ _
    rw [eq_top_iff, ← hS,
      ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic x)]
    refine Algebra.adjoin_le fun r hr => ?_
    have hr2 : r ^ 2 = 80 := (hsq r).mp (CDISC_of_mem_rootSet 2 hr)
    have hmul : (r - x) * (r + x) = 0 := by rw [← hx2] at hr2; linear_combination hr2
    rcases mul_eq_zero.mp hmul with h | h
    · rw [sub_eq_zero.mp h]; exact mem_adjoin_simple_self ℚ x
    · rw [eq_neg_of_add_eq_zero_left h]; exact neg_mem (mem_adjoin_simple_self ℚ x)
  have hxi : IsIntegral ℤ x := ⟨divPolyZ 2, hFm, by rw [← aeval_def]; exact hx⟩
  let u : 𝓞 (CircleField 2) := ⟨x, hxi⟩
  have hu2 : u ^ 2 = 80 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 (CircleField 2)) (CircleField 2)
    rw [map_pow, map_ofNat]
    exact hx2
  have hmem := CDISC_mem_differentZ (CircleField 2) u hgen (X ^ 2 - C 80)
    (by rw [map_sub, map_pow, aeval_X, aeval_C, hu2, map_ofNat, sub_self])
  have hder : derivative (X ^ 2 - C (80 : ℤ)) = C 2 * X := by
    rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
    norm_num
  have hval : aeval u (derivative (X ^ 2 - C (80 : ℤ))) = 2 * u := by
    rw [hder, map_mul, aeval_C, aeval_X, map_ofNat]
  rw [hval] at hmem
  have h320 : (((320 : ℕ) : ℤ) : 𝓞 (CircleField 2)) ∈
      differentIdeal ℤ (𝓞 (CircleField 2)) := by
    have e : (((320 : ℕ) : ℤ) : 𝓞 (CircleField 2)) = 2 * u * (2 * u) := by
      push_cast; linear_combination (-4 : 𝓞 (CircleField 2)) * hu2
    rw [e]
    exact Ideal.mul_mem_left _ _ hmem
  have h := Artin.KDISC1.absNorm_le_of_intCast_mem _ (by norm_num) h320
  rwa [Int.natAbs_natCast, NumberField.absNorm_differentIdeal (CircleField 2)
    (𝓞 (CircleField 2))] at h

/-- `|d_L| ≤ (2560000 q⁴)^[L:ℚ]` for `L = CircleField q`, `q` prime. -/
theorem circleDiscFromCalc : CircleDiscFromCalc := by
  intro hC
  refine ⟨2560000, 4, fun q hq => ?_⟩
  by_cases hq2 : q = 2
  · subst hq2
    exact CDISC_two.trans (Nat.pow_le_pow_left (by norm_num) _)
  · refine (CDISC_odd hC q hq hq2).trans (le_of_eq ?_)
    congr 1
    ring

end CircleArtin

#print axioms CircleArtin.circleDiscFromCalc
