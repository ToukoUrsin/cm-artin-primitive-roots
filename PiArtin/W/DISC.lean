/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

`PiArtin.circleDiscFromCalc`: `|d_L| ≤ ((K² + M) q⁴)^[L:ℚ]` for `L = CircleField m n q`,
`K = 4 B² ℓ²`, `M = 16 m² ℓ` (part PDEG, 30 November 2026).
Adapted from `CircleArtin/W/CDISC.lean` (part CDISC); changed on 30 November 2026: parameters
`m, n`; `1600` becomes `K = 4 B² ℓ²`, `320` becomes `M = 16 m² ℓ`.

The tower argument (ℚ ⊆ E = ℚ(x) ⊆ L, different of each step bounded by an integer it contains,
`|d_L| = N(𝔇_{L/E}) |d_E|^[L:E]`) is modelled on `Artin.kummerDiscBound` of
`ArtinPrimitiveRoots/W/KDISC1.lean`, whose helper lemmas are imported (through `DISCA`).
-/
import Mathlib
import PiArtin.Interfaces
import PiArtin.W.DEG
import PiArtin.W.DISCA

open Polynomial NumberField IntermediateField Ideal
open scoped NumberField

namespace PiArtin

/-- Odd primes: the tower `ℚ ⊆ ℚ(x) ⊆ L`. -/
lemma PDEG_disc_odd (m n : ℤ) (h : Good m n) (hC : CircleCalc m n) (q : ℕ) (hq : q.Prime)
    (hq2 : q ≠ 2) :
    (NumberField.discr (CircleField m n q)).natAbs ≤
      ((4 * imB m n ^ 2 * ell m n ^ 2).natAbs * q ^ 2 *
        ((4 * imB m n ^ 2 * ell m n ^ 2).natAbs * q ^ 2)) ^
        Module.finrank ℚ (CircleField m n q) := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hl := PDEG_ell_prime m n h
  have hb := PDEG_imB_ne_zero m n h
  obtain ⟨x, x', hx, hx', hne⟩ := PDEG_two_roots m n h hC hq hq2
  obtain ⟨-, hB5, hat, hgen⟩ := hC q hq hq2
  obtain ⟨hFm, -⟩ := PDEG_divPolyZ_monic m n hq.ne_zero
  obtain ⟨hGm, -⟩ := PDEG_auxPolyZ_monic m n hq.ne_zero
  let E : IntermediateField ℚ (CircleField m n q) := ℚ⟮x⟯
  have hxE : x ∈ E := mem_adjoin_simple_self ℚ x
  have htE : tOf m n q x ∈ E := PDEG_tOf_mem m n q E hxE
  have hc := hat x hx
  have hc' := hat x' hx'
  -- Step A: the different of `E / ℚ` contains `4 B² ℓ² q²`.
  have HA : absNorm (differentIdeal ℤ (𝓞 E)) ≤
      ((4 * imB m n ^ 2 * ell m n ^ 2).natAbs * q ^ 2) ^ Module.finrank ℚ E := by
    refine PDEG_core (L := E) (Ω := CircleField m n q) _ (fun y => Algebra.adjoin ℚ {y} = ⊤)
      (fun u f hu hf => CircleArtin.CDISC_mem_differentZ E u hu f hf)
      ⟨x, hxE⟩ ⟨tOf m n q x, htE⟩ ?_ ?_ (divPolyZ m n q) (auxPolyZ m n q) hFm hGm hx hc.aux_root
      q hq3 (ell m n) (imB m n) _ hl hb hB5 hc.deriv_sq hc.deriv_sq'
    · exact CircleArtin.CDISC_adjoin_top_sub E _ (fun z hz => hz)
    · exact CircleArtin.CDISC_adjoin_top_sub E _ (fun z hz =>
        (adjoin_simple_le_iff.mpr (PDEG_x_mem m n q _ hc (mem_adjoin_simple_self ℚ _))) hz)
  -- Step B: the different of `L / E` contains `4 B² ℓ² q²`.
  have hS : Algebra.adjoin ℚ ((divPoly m n q).rootSet (CircleField m n q)) = ⊤ :=
    IsSplittingField.adjoin_rootSet _ _
  have hrootT : ∀ T : IntermediateField ℚ (CircleField m n q), x ∈ T → x' ∈ T →
      (divPoly m n q).rootSet (CircleField m n q) ⊆ T := by
    intro T h1 h2 r hr
    have hmem := hgen x x' r hx hx' hne (PDEG_of_mem_rootSet m n q hr)
    exact (adjoin_le_iff.mpr (by rintro y (rfl | rfl) <;> assumption)) hmem
  have HB : absNorm (differentIdeal (𝓞 E) (𝓞 (CircleField m n q))) ≤
      ((4 * imB m n ^ 2 * ell m n ^ 2).natAbs * q ^ 2) ^
        Module.finrank ℚ (CircleField m n q) := by
    refine PDEG_core (L := CircleField m n q) (Ω := CircleField m n q) _
      (fun y => Algebra.adjoin E {y} = ⊤)
      (fun u f hu hf => CircleArtin.CDISC_mem_differentE E (CircleField m n q) u hu f hf)
      x' (tOf m n q x') ?_ ?_ (divPolyZ m n q) (auxPolyZ m n q) hFm hGm hx' hc'.aux_root
      q hq3 (ell m n) (imB m n) _ hl hb hB5 hc'.deriv_sq hc'.deriv_sq'
    · exact CircleArtin.CDISC_adjoin_top E x' _ hS (fun T hET hy => hrootT T (hET hxE) hy)
    · exact CircleArtin.CDISC_adjoin_top E _ _ hS
        (fun T hET hy => hrootT T (hET hxE) (PDEG_x_mem m n q T hc' hy))
  -- Step C: the tower.
  have hdeg : Module.finrank ℚ E * Module.finrank E (CircleField m n q) =
      Module.finrank ℚ (CircleField m n q) := Module.finrank_mul_finrank ℚ E (CircleField m n q)
  have hdE : (NumberField.discr E).natAbs ≤
      ((4 * imB m n ^ 2 * ell m n ^ 2).natAbs * q ^ 2) ^ Module.finrank ℚ E := by
    rw [← NumberField.absNorm_differentIdeal E (𝓞 E)]
    exact HA
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow E (𝓞 E) (CircleField m n q)
    (𝓞 (CircleField m n q))]
  calc
    _ ≤ ((4 * imB m n ^ 2 * ell m n ^ 2).natAbs * q ^ 2) ^
          Module.finrank ℚ (CircleField m n q) *
        (((4 * imB m n ^ 2 * ell m n ^ 2).natAbs * q ^ 2) ^ Module.finrank ℚ E) ^
          Module.finrank E (CircleField m n q) :=
      Nat.mul_le_mul HB (Nat.pow_le_pow_left hdE _)
    _ = _ := by rw [← pow_mul, hdeg, ← mul_pow]

/-- `q = 2`: `L = ℚ(x)` with `x² = 4m²ℓ`, and `(2x)² = 16m²ℓ` lies in the different. -/
lemma PDEG_disc_two (m n : ℤ) (h : Good m n) :
    (NumberField.discr (CircleField m n 2)).natAbs ≤
      (16 * m ^ 2 * ell m n).natAbs ^ Module.finrank ℚ (CircleField m n 2) := by
  obtain ⟨hFm, hFd⟩ := PDEG_divPolyZ_monic m n (k := 2) (by norm_num)
  obtain ⟨x, hx⟩ := PDEG_exists_root m n (q := 2) (by norm_num)
  have hx2 : x ^ 2 = 4 * (m : CircleField m n 2) ^ 2 * (ell m n : CircleField m n 2) :=
    (PDEG_two_root_iff m n x).mp hx
  have hgen : Algebra.adjoin ℚ {x} = ⊤ := by
    have hS : Algebra.adjoin ℚ ((divPoly m n 2).rootSet (CircleField m n 2)) = ⊤ :=
      IsSplittingField.adjoin_rootSet _ _
    rw [eq_top_iff, ← hS,
      ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic x)]
    refine Algebra.adjoin_le fun r hr => ?_
    have hr2 : r ^ 2 = 4 * (m : CircleField m n 2) ^ 2 * (ell m n : CircleField m n 2) :=
      (PDEG_two_root_iff m n r).mp (PDEG_of_mem_rootSet m n 2 hr)
    have hmul : (r - x) * (r + x) = 0 := by rw [← hx2] at hr2; linear_combination hr2
    rcases mul_eq_zero.mp hmul with h' | h'
    · rw [sub_eq_zero.mp h']; exact mem_adjoin_simple_self ℚ x
    · rw [eq_neg_of_add_eq_zero_left h']; exact neg_mem (mem_adjoin_simple_self ℚ x)
  have hxi : IsIntegral ℤ x := ⟨divPolyZ m n 2, hFm, by rw [← aeval_def]; exact hx⟩
  let u : 𝓞 (CircleField m n 2) := ⟨x, hxi⟩
  have hu0 : aeval u (divPolyZ m n 2) = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 (CircleField m n 2)) (CircleField m n 2)
    rw [← aeval_algebraMap_apply, map_zero]
    exact hx
  have hu2 : u ^ 2 = 4 * (m : 𝓞 (CircleField m n 2)) ^ 2 * (ell m n : 𝓞 (CircleField m n 2)) :=
    (PDEG_two_root_iff m n u).mp hu0
  have hmem := CircleArtin.CDISC_mem_differentZ (CircleField m n 2) u hgen (divPolyZ m n 2) hu0
  have hder : derivative (divPolyZ m n 2) = C 2 * X := by
    rw [PDEG_divPolyZ_two, derivative_sub, derivative_C, sub_zero, derivative_X_pow]
    norm_num
  have hval : aeval u (derivative (divPolyZ m n 2)) = 2 * u := by
    rw [hder, map_mul, aeval_C, aeval_X, map_ofNat]
  rw [hval] at hmem
  have hM : (((16 * m ^ 2 * ell m n : ℤ)) : 𝓞 (CircleField m n 2)) ∈
      differentIdeal ℤ (𝓞 (CircleField m n 2)) := by
    have e : (((16 * m ^ 2 * ell m n : ℤ)) : 𝓞 (CircleField m n 2)) = 2 * u * (2 * u) := by
      push_cast; linear_combination (-4 : 𝓞 (CircleField m n 2)) * hu2
    rw [e]
    exact Ideal.mul_mem_left _ _ hmem
  have hz : 16 * m ^ 2 * ell m n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (PDEG_m_ne_zero m n h)))
      (PDEG_ell_ne_zero m n h)
  have hfin := Artin.KDISC1.absNorm_le_of_intCast_mem _ hz hM
  rwa [NumberField.absNorm_differentIdeal (CircleField m n 2) (𝓞 (CircleField m n 2))] at hfin

/-- `|d_L| ≤ ((K² + M) q⁴)^[L:ℚ]` for `L = CircleField m n q`, `q` prime, `K = 4B²ℓ²`,
`M = 16m²ℓ`. -/
theorem circleDiscFromCalc (m n : ℤ) (h : Good m n) :
    CircleCalc m n → CircleDiscBound m n := by
  intro hC
  refine ⟨(4 * imB m n ^ 2 * ell m n ^ 2).natAbs * (4 * imB m n ^ 2 * ell m n ^ 2).natAbs +
    (16 * m ^ 2 * ell m n).natAbs, 4, fun q hq => ?_⟩
  by_cases hq2 : q = 2
  · subst hq2
    refine (PDEG_disc_two m n h).trans (Nat.pow_le_pow_left ?_ _)
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by norm_num))
  · refine (PDEG_disc_odd m n h hC q hq hq2).trans (Nat.pow_le_pow_left ?_ _)
    calc (4 * imB m n ^ 2 * ell m n ^ 2).natAbs * q ^ 2 *
          ((4 * imB m n ^ 2 * ell m n ^ 2).natAbs * q ^ 2) =
          (4 * imB m n ^ 2 * ell m n ^ 2).natAbs * (4 * imB m n ^ 2 * ell m n ^ 2).natAbs *
            q ^ 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

end PiArtin

#print axioms PiArtin.circleDiscFromCalc
