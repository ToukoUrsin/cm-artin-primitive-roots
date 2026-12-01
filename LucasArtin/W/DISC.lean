/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

`LucasArtin.torusDiscFromCalc`: `|d_L| ≤ ((K² + M) q⁴)^[L:ℚ]` for `L = TorusField P Q q`,
`K = |Q² P² D|`, `M = |4 Q P²|` (part LDISC, 1 December 2026).
Adapted from `PiArtin/W/DISC.lean` (part PDEG), itself adapted from `CircleArtin/W/CDISC.lean`
(part CDISC); changed on 1 December 2026: parameters `P, Q` instead of `m, n`;
`K = 4 B² ℓ²` becomes `|Q² P² D|`, `M = 16 m² ℓ` becomes `4 Q P²`; `ℓ ∤ B'` (ℓ prime) is replaced
by `gcd(Q, U_(q-2)) = 1`, which follows from `IsCoprime P Q`.

The tower argument (ℚ ⊆ E = ℚ(x) ⊆ L, different of each step bounded by an integer it contains,
`|d_L| = N(𝔇_{L/E}) |d_E|^[L:E]`) is modelled on `Artin.kummerDiscBound` of
`ArtinPrimitiveRoots/W/KDISC1.lean`, whose helper lemmas are imported (through `DISCA`).
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.W.DISCA

open Polynomial NumberField IntermediateField Ideal
open scoped NumberField

namespace LucasArtin

/-- Odd primes: the tower `ℚ ⊆ ℚ(x) ⊆ L`. -/
lemma LDISC_disc_odd (P Q : ℤ) (h : NonDeg P Q) (hcop : IsCoprime P Q) (hC : TorusCalc P Q)
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    (NumberField.discr (TorusField P Q q)).natAbs ≤
      ((Q ^ 2 * P ^ 2 * disc P Q).natAbs * q ^ 2 *
        ((Q ^ 2 * P ^ 2 * disc P Q).natAbs * q ^ 2)) ^
        Module.finrank ℚ (TorusField P Q q) := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hP : P ≠ 0 := h.2.1
  have hQ : Q ≠ 0 := by
    have h1 := h.1
    have h2 := sq_nonneg P
    intro h0; rw [h0] at h1; linarith
  have hD : disc P Q ≠ 0 := by
    have h1 := h.1
    unfold disc
    intro h0; linarith
  have hU : IsCoprime Q (lucasU P Q (q - 2)) := by
    have e : q - 2 = (q - 3) + 1 := by omega
    rw [e]
    exact LDISC_coprime_lucasU P Q hcop (q - 3)
  obtain ⟨x, x', hx, hx', hne⟩ := LDISC_two_roots P Q h hC q hq hq2
  obtain ⟨hat, hgen⟩ := hC q hq hq2
  obtain ⟨hFm, -⟩ := LDISC_divPolyZ_monic P Q hq.ne_zero
  obtain ⟨hGm, -⟩ := LDISC_auxPolyZ_monic P Q hq.ne_zero
  let E : IntermediateField ℚ (TorusField P Q q) := ℚ⟮x⟯
  have hxE : x ∈ E := mem_adjoin_simple_self ℚ x
  have htE : tOf P Q q x ∈ E := LDISC_tOf_mem P Q q E hxE
  have hc := hat x hx
  have hc' := hat x' hx'
  -- Step A: the different of `E / ℚ` contains `Q² P² D q²`.
  have HA : absNorm (differentIdeal ℤ (𝓞 E)) ≤
      ((Q ^ 2 * P ^ 2 * disc P Q).natAbs * q ^ 2) ^ Module.finrank ℚ E := by
    refine LDISC_core (L := E) (Ω := TorusField P Q q) _ (fun y => Algebra.adjoin ℚ {y} = ⊤)
      (fun u f hu hf => CircleArtin.CDISC_mem_differentZ E u hu f hf)
      ⟨x, hxE⟩ ⟨tOf P Q q x, htE⟩ ?_ ?_ (divPolyZ P Q q) (auxPolyZ P Q q) hFm hGm hx hc.aux_root
      q hq3 P Q (disc P Q) _ hP hQ hD hU hc.deriv_sq hc.deriv_sq'
    · exact CircleArtin.CDISC_adjoin_top_sub E _ (fun z hz => hz)
    · exact CircleArtin.CDISC_adjoin_top_sub E _ (fun z hz =>
        (adjoin_simple_le_iff.mpr (LDISC_x_mem P Q q _ hc (mem_adjoin_simple_self ℚ _))) hz)
  -- Step B: the different of `L / E` contains `Q² P² D q²`.
  have hS : Algebra.adjoin ℚ ((divPoly P Q q).rootSet (TorusField P Q q)) = ⊤ :=
    IsSplittingField.adjoin_rootSet _ _
  have hrootT : ∀ T : IntermediateField ℚ (TorusField P Q q), x ∈ T → x' ∈ T →
      (divPoly P Q q).rootSet (TorusField P Q q) ⊆ T := by
    intro T h1 h2 r hr
    have hmem := hgen x x' r hx hx' hne (LDISC_of_mem_rootSet P Q q hr)
    exact (adjoin_le_iff.mpr (by rintro y (rfl | rfl) <;> assumption)) hmem
  have HB : absNorm (differentIdeal (𝓞 E) (𝓞 (TorusField P Q q))) ≤
      ((Q ^ 2 * P ^ 2 * disc P Q).natAbs * q ^ 2) ^
        Module.finrank ℚ (TorusField P Q q) := by
    refine LDISC_core (L := TorusField P Q q) (Ω := TorusField P Q q) _
      (fun y => Algebra.adjoin E {y} = ⊤)
      (fun u f hu hf => CircleArtin.CDISC_mem_differentE E (TorusField P Q q) u hu f hf)
      x' (tOf P Q q x') ?_ ?_ (divPolyZ P Q q) (auxPolyZ P Q q) hFm hGm hx' hc'.aux_root
      q hq3 P Q (disc P Q) _ hP hQ hD hU hc'.deriv_sq hc'.deriv_sq'
    · exact CircleArtin.CDISC_adjoin_top E x' _ hS (fun T hET hy => hrootT T (hET hxE) hy)
    · exact CircleArtin.CDISC_adjoin_top E _ _ hS
        (fun T hET hy => hrootT T (hET hxE) (LDISC_x_mem P Q q T hc' hy))
  -- Step C: the tower.
  have hdeg : Module.finrank ℚ E * Module.finrank E (TorusField P Q q) =
      Module.finrank ℚ (TorusField P Q q) := Module.finrank_mul_finrank ℚ E (TorusField P Q q)
  have hdE : (NumberField.discr E).natAbs ≤
      ((Q ^ 2 * P ^ 2 * disc P Q).natAbs * q ^ 2) ^ Module.finrank ℚ E := by
    rw [← NumberField.absNorm_differentIdeal E (𝓞 E)]
    exact HA
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow E (𝓞 E) (TorusField P Q q)
    (𝓞 (TorusField P Q q))]
  calc
    _ ≤ ((Q ^ 2 * P ^ 2 * disc P Q).natAbs * q ^ 2) ^
          Module.finrank ℚ (TorusField P Q q) *
        (((Q ^ 2 * P ^ 2 * disc P Q).natAbs * q ^ 2) ^ Module.finrank ℚ E) ^
          Module.finrank E (TorusField P Q q) :=
      Nat.mul_le_mul HB (Nat.pow_le_pow_left hdE _)
    _ = _ := by rw [← pow_mul, hdeg, ← mul_pow]

/-- `q = 2`: `L = ℚ(x)` with `x² = Q P²`, and `(2x)² = 4 Q P²` lies in the different.  (No case
distinction: when `Q` is a square, `L = ℚ = ℚ(x)` and the argument is the same, because
`f'(x)` lies in the different of `ℚ(x)` for every integer polynomial `f` with `f(x) = 0`,
irreducible or not.) -/
lemma LDISC_disc_two (P Q : ℤ) (h : NonDeg P Q) :
    (NumberField.discr (TorusField P Q 2)).natAbs ≤
      (4 * Q * P ^ 2).natAbs ^ Module.finrank ℚ (TorusField P Q 2) := by
  obtain ⟨hFm, hFd⟩ := LDISC_divPolyZ_monic P Q (k := 2) (by norm_num)
  obtain ⟨x, hx⟩ := LDISC_exists_root P Q (k := 2) (by norm_num)
  have hx2 : x ^ 2 = (Q : TorusField P Q 2) * (P : TorusField P Q 2) ^ 2 :=
    (LDISC_two_root_iff P Q x).mp hx
  have hgen : Algebra.adjoin ℚ {x} = ⊤ := by
    have hS : Algebra.adjoin ℚ ((divPoly P Q 2).rootSet (TorusField P Q 2)) = ⊤ :=
      IsSplittingField.adjoin_rootSet _ _
    rw [eq_top_iff, ← hS,
      ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic x)]
    refine Algebra.adjoin_le fun r hr => ?_
    have hr2 : r ^ 2 = (Q : TorusField P Q 2) * (P : TorusField P Q 2) ^ 2 :=
      (LDISC_two_root_iff P Q r).mp (LDISC_of_mem_rootSet P Q 2 hr)
    have hmul : (r - x) * (r + x) = 0 := by rw [← hx2] at hr2; linear_combination hr2
    rcases mul_eq_zero.mp hmul with h' | h'
    · rw [sub_eq_zero.mp h']; exact mem_adjoin_simple_self ℚ x
    · rw [eq_neg_of_add_eq_zero_left h']; exact neg_mem (mem_adjoin_simple_self ℚ x)
  have hxi : IsIntegral ℤ x := ⟨divPolyZ P Q 2, hFm, by rw [← aeval_def]; exact hx⟩
  let u : 𝓞 (TorusField P Q 2) := ⟨x, hxi⟩
  have hu0 : aeval u (divPolyZ P Q 2) = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 (TorusField P Q 2)) (TorusField P Q 2)
    rw [← aeval_algebraMap_apply, map_zero]
    exact hx
  have hu2 : u ^ 2 = (Q : 𝓞 (TorusField P Q 2)) * (P : 𝓞 (TorusField P Q 2)) ^ 2 :=
    (LDISC_two_root_iff P Q u).mp hu0
  have hmem := CircleArtin.CDISC_mem_differentZ (TorusField P Q 2) u hgen (divPolyZ P Q 2) hu0
  have hder : derivative (divPolyZ P Q 2) = C 2 * X := by
    rw [LDISC_divPolyZ_two, derivative_sub, derivative_C, sub_zero, derivative_X_pow]
    norm_num
  have hval : aeval u (derivative (divPolyZ P Q 2)) = 2 * u := by
    rw [hder, map_mul, aeval_C, aeval_X, map_ofNat]
  rw [hval] at hmem
  have hM : (((4 * Q * P ^ 2 : ℤ)) : 𝓞 (TorusField P Q 2)) ∈
      differentIdeal ℤ (𝓞 (TorusField P Q 2)) := by
    have e : (((4 * Q * P ^ 2 : ℤ)) : 𝓞 (TorusField P Q 2)) = 2 * u * (2 * u) := by
      push_cast; linear_combination (-4 : 𝓞 (TorusField P Q 2)) * hu2
    rw [e]
    exact Ideal.mul_mem_left _ _ hmem
  have hQ : Q ≠ 0 := by
    have h1 := h.1
    have h2 := sq_nonneg P
    intro h0; rw [h0] at h1; linarith
  have hz : 4 * Q * P ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hQ) (pow_ne_zero _ h.2.1)
  have hfin := Artin.KDISC1.absNorm_le_of_intCast_mem _ hz hM
  rwa [NumberField.absNorm_differentIdeal (TorusField P Q 2) (𝓞 (TorusField P Q 2))] at hfin

/-- `|d_L| ≤ ((K² + M) q⁴)^[L:ℚ]` for `L = TorusField P Q q`, `q` prime, `K = |Q² P² D|`,
`M = 4 Q P²`. -/
theorem torusDiscFromCalc (P Q : ℤ) (h : NonDeg P Q) (hc : IsCoprime P Q) :
    TorusCalc P Q → TorusDiscBound P Q := by
  intro hC
  refine ⟨(Q ^ 2 * P ^ 2 * disc P Q).natAbs * (Q ^ 2 * P ^ 2 * disc P Q).natAbs +
    (4 * Q * P ^ 2).natAbs, 4, fun q hq => ?_⟩
  by_cases hq2 : q = 2
  · subst hq2
    refine (LDISC_disc_two P Q h).trans (Nat.pow_le_pow_left ?_ _)
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by norm_num))
  · refine (LDISC_disc_odd P Q h hc hC q hq hq2).trans (Nat.pow_le_pow_left ?_ _)
    calc (Q ^ 2 * P ^ 2 * disc P Q).natAbs * q ^ 2 *
          ((Q ^ 2 * P ^ 2 * disc P Q).natAbs * q ^ 2) =
          (Q ^ 2 * P ^ 2 * disc P Q).natAbs * (Q ^ 2 * P ^ 2 * disc P Q).natAbs *
            q ^ 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

end LucasArtin

#print axioms LucasArtin.torusDiscFromCalc
