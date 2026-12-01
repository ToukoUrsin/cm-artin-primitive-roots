/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
GZF: `CircleArtin.centralConjZeroFree : CentralConjZeroFree`, i.e. `ζ_K(s) ≠ 0` for `Re s > 1/2`,
`s ≠ 1`, for every number field `K` on which complex conjugation is the same automorphism under all
embeddings into `ℂ`, from the upstream axiom `LiteratureERH.centralConj_poleRemovedZeta` and the
identity theorem on `ℂ \\ {1}` (as in `CircleArtin/W/TRRH.lean`).
This is the only file where that axiom is used.
-/
import CircleArtin.Upstream
import CircleArtin.InterfacesG
import CircleArtin.W.TRRH

open Filter
open scoped Topology
open ArtinPrimitiveRootsConjecture

namespace CircleArtin

theorem GZF_isEntireRayHeckeL (K : Type) [Field K] [NumberField K]
    (hconj : ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x)) :
    New.IsEntireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) (TRRH_L K) := by
  have h2 : TRRH_L K 2 ≠ 0 :=
    LiteratureERH.centralConj_poleRemovedZeta K hconj (ρ := 2) (by norm_num)
  by_cases h : ∃ L : ℂ → ℂ,
      New.IsEntireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) L
  · obtain ⟨L, hL⟩ := h
    rw [TRRH_L, New.entireRayHeckeL_eq_of_isEntireRayHeckeL hL]
    exact hL
  · exfalso
    apply h2
    rw [TRRH_L, New.entireRayHeckeL, dite_eq_right h]
    rfl

theorem GZF_L_eq (K : Type) [Field K] [NumberField K]
    (hconj : ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x))
    {s : ℂ} (hs : 1 < s.re) : TRRH_L K s = (s - 1) * NumberField.dedekindZeta K s := by
  rw [(GZF_isEntireRayHeckeL K hconj).2 s hs,
    ite_eq_left (TRRH_normRayClassChar_one_isPrincipal K),
    TRRH_tsum_normRayClassChar_one_eq_dedekindZeta K hs]

theorem centralConjZeroFree : CentralConjZeroFree := by
  intro K _ _ hconj Z hZ s hs hs1
  have hf : DifferentiableOn ℂ (fun z : ℂ => TRRH_L K z / (z - 1)) ({1}ᶜ : Set ℂ) :=
    (GZF_isEntireRayHeckeL K hconj).1.differentiableOn.div
      ((differentiable_id.sub_const (1 : ℂ)).differentiableOn)
      (fun z hz => sub_ne_zero.mpr hz)
  have hfeq : ∀ z : ℂ, 1 < z.re → TRRH_L K z / (z - 1) = NumberField.dedekindZeta K z := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := by
      intro h0
      rw [sub_eq_zero.mp h0] at hz
      simp at hz
    rw [GZF_L_eq K hconj hz, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hz1]
  rw [TRRH_eqOn K hZ hf hfeq (show s ∈ ({1}ᶜ : Set ℂ) from hs1)]
  exact div_ne_zero (LiteratureERH.centralConj_poleRemovedZeta K hconj hs) (sub_ne_zero.mpr hs1)

end CircleArtin

#print axioms CircleArtin.centralConjZeroFree
