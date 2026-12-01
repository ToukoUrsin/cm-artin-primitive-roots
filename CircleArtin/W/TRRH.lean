/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
TRRH: `CircleArtin.totallyRealZeroFree : TotallyRealZeroFree`, i.e. `ζ_K(s) ≠ 0` for `Re s > 1/2`,
`s ≠ 1`, for every totally real number field `K`, from the upstream axiom
`LiteratureERH.totallyReal_poleRemovedZeta` and the identity theorem on `ℂ \\ {1}`.
This is the only file where that axiom is used.

The identity-theorem step (`TRRH_eqOn`) is the lemma `RankArtin.ZF_eqOn` of `RankArtin/W/ZF.lean`,
repeated here (30 November 2026) so that this file does not import the other upstream axiom.
-/
import CircleArtin.Upstream
import CircleArtin.Interfaces
import CircleArtin.Port.ZetaChar

open Filter
open scoped Topology
open ArtinPrimitiveRootsConjecture

namespace CircleArtin

/-- The function of the upstream axiom, `(s - 1) ζ_K(s)`. -/
noncomputable abbrev TRRH_L (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  New.entireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1))

/-- By the axiom at `ρ = 2` the function `New.entireRayHeckeL K χ₀` is not the junk function `0`:
the `dite` in its definition is in its first branch, so it is the entire completion. -/
theorem TRRH_isEntireRayHeckeL (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] :
    New.IsEntireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) (TRRH_L K) := by
  have h2 : TRRH_L K 2 ≠ 0 :=
    LiteratureERH.totallyReal_poleRemovedZeta K (ρ := 2) (by norm_num)
  by_cases h : ∃ L : ℂ → ℂ,
      New.IsEntireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) L
  · obtain ⟨L, hL⟩ := h
    rw [TRRH_L, New.entireRayHeckeL_eq_of_isEntireRayHeckeL hL]
    exact hL
  · exfalso
    apply h2
    rw [TRRH_L, New.entireRayHeckeL, dite_eq_right h]
    rfl

/-- `L(s) = (s - 1) ζ_K(s)` on `Re s > 1`. -/
theorem TRRH_L_eq (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {s : ℂ} (hs : 1 < s.re) : TRRH_L K s = (s - 1) * NumberField.dedekindZeta K s := by
  rw [(TRRH_isEntireRayHeckeL K).2 s hs, ite_eq_left (TRRH_normRayClassChar_one_isPrincipal K),
    TRRH_tsum_normRayClassChar_one_eq_dedekindZeta K hs]

/-- Two Dedekind zeta functions of `K` (holomorphic on `{1}ᶜ`, equal to the series on `Re s > 1`)
agree on `{1}ᶜ`. -/
theorem TRRH_eqOn (K : Type) [Field K] [NumberField K] {Z f : ℂ → ℂ}
    (hZ : IsDedekindZeta K Z) (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hfeq : ∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) :
    Set.EqOn Z f ({1}ᶜ : Set ℂ) := by
  refine (hZ.1.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (hf.analyticOnNhd isOpen_compl_singleton)
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
    (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num) ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by change (1 : ℝ) < (2 : ℂ).re; norm_num)] with z hz
  rw [hZ.2 z hz, hfeq z hz]

theorem totallyRealZeroFree : TotallyRealZeroFree := by
  intro K _ _ _ Z hZ s hs hs1
  have hf : DifferentiableOn ℂ (fun z : ℂ => TRRH_L K z / (z - 1)) ({1}ᶜ : Set ℂ) :=
    (TRRH_isEntireRayHeckeL K).1.differentiableOn.div
      ((differentiable_id.sub_const (1 : ℂ)).differentiableOn)
      (fun z hz => sub_ne_zero.mpr hz)
  have hfeq : ∀ z : ℂ, 1 < z.re → TRRH_L K z / (z - 1) = NumberField.dedekindZeta K z := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := by
      intro h0
      rw [sub_eq_zero.mp h0] at hz
      simp at hz
    rw [TRRH_L_eq K hz, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hz1]
  rw [TRRH_eqOn K hZ hf hfeq (show s ∈ ({1}ᶜ : Set ℂ) from hs1)]
  exact div_ne_zero (LiteratureERH.totallyReal_poleRemovedZeta K hs) (sub_ne_zero.mpr hs1)

end CircleArtin

#print axioms CircleArtin.totallyRealZeroFree
