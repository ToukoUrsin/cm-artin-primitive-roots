/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

TA (part TA, 1 December 2026): complex conjugation of a CM field `F` as the non-trivial element of
`Gal(F/F0)` (`conjF`), and of the Kummer field `Kum F a k` as a central element `c ≠ 1` of
`Gal(Kum F a k/F0)` with fixed field `MKum F0 F a k`; `Kum F a k` is Galois over `F0` (`kumConj0`).
-/
import Mathlib
import CMArtin.InterfacesT
import CMArtin.W.KUM

open Polynomial NumberField

namespace CMArtin

/-- A field with "complex conjugation independent of the embedding" has a ring automorphism inducing
complex conjugation at every embedding. -/
theorem TA_conjEquiv (K : Type) [Field K] [NumberField K]
    (h : ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x)) :
    ∃ c : K ≃+* K, ∀ (x : K) (φ : K →+* ℂ), φ (c x) = star (φ x) := by
  choose f hf using h
  obtain ⟨φ₀⟩ := (inferInstance : Nonempty (K →+* ℂ))
  have inj := φ₀.injective
  refine ⟨{ toFun := f, invFun := f, left_inv := ?_, right_inv := ?_, map_mul' := ?_, map_add' := ?_ },
    fun x φ => hf x φ⟩
  · intro x
    apply inj
    rw [hf, hf, star_star]
  · intro x
    apply inj
    rw [hf, hf, star_star]
  · intro x y
    apply inj
    rw [hf, map_mul, map_mul, hf, hf, star_mul']
  · intro x y
    apply inj
    rw [hf, map_add, map_add, hf, hf, star_add]

/-- A real number of absolute value one has square one. -/
theorem TA_sq_eq_one {K : Type} [Field K] (φ : K →+* ℂ) (x : K) (hr : star (φ x) = φ x)
    (hn : ‖φ x‖ = 1) : x ^ 2 = 1 := by
  apply φ.injective
  have h1 : (φ x)⁻¹ = star (φ x) := Complex.inv_eq_conj hn
  have h0 : φ x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  rw [map_pow, map_one, pow_two]
  rw [hr] at h1
  calc φ x * φ x = φ x * (φ x)⁻¹ := by rw [h1]
    _ = 1 := mul_inv_cancel₀ h0

theorem conjF (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F] [Algebra F0 F]
    (a : F) (h : CMData F0 F a) : ConjF F0 F a := by
  obtain ⟨c0, hc0⟩ := TA_conjEquiv F h.conj
  obtain ⟨φ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have inj := φ₀.injective
  have hcomm : ∀ r : F0, c0 (algebraMap F0 F r) = algebraMap F0 F r := by
    intro r
    apply inj
    rw [hc0, h.real]
  let c : F ≃ₐ[F0] F := AlgEquiv.ofRingEquiv (f := c0) hcomm
  have hc : ∀ (x : F) (φ : F →+* ℂ), φ (c x) = star (φ x) := fun x φ => hc0 x φ
  have hne : c ≠ 1 := by
    intro h1
    have h2 : star (φ₀ a) = φ₀ a := by
      rw [← hc, h1]
      rfl
    exact h.nu 2 two_ne_zero (TA_sq_eq_one φ₀ a h2 (h.norm φ₀))
  have hQ : Algebra.IsQuadraticExtension F0 F := ⟨h.deg⟩
  have hG : IsGalois F0 F := inferInstance
  refine ⟨hG, c, hc, hne, ?_, ?_⟩
  · apply inj
    rw [hc, map_inv₀, Complex.inv_eq_conj (h.norm φ₀)]
    rfl
  · have hcard : Nat.card (F ≃ₐ[F0] F) = 2 := by
      rw [IsGalois.card_aut_eq_finrank, h.deg]
    obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : F ≃ₐ[F0] F)).mp hcard
    intro σ
    by_cases hσ : σ = 1
    · exact Or.inl hσ
    · exact Or.inr ((hy σ hσ).trans (hy c hne).symm)

theorem kumConj0 (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F] [Algebra F0 F]
    (a : F) (h : CMData F0 F a) : KumConj0 F0 F a := by
  intro k hk
  obtain ⟨hGF, cF, hcF, -, -, hcFall⟩ := conjF F0 F a h
  obtain ⟨c0, hc0⟩ := TA_conjEquiv (Kum F a k) (kumCentralConj F a h.conj h.norm k hk)
  obtain ⟨φ₀⟩ := (inferInstance : Nonempty (Kum F a k →+* ℂ))
  have inj := φ₀.injective
  have hcomm : ∀ r : F0, c0 (algebraMap F0 (Kum F a k) r) = algebraMap F0 (Kum F a k) r := by
    intro r
    apply inj
    rw [hc0, IsScalarTower.algebraMap_apply F0 F (Kum F a k)]
    exact h.real (φ₀.comp (algebraMap F (Kum F a k))) r
  let c : Kum F a k ≃ₐ[F0] Kum F a k := AlgEquiv.ofRingEquiv (f := c0) hcomm
  have hc : ∀ (x : Kum F a k) (φ : Kum F a k →+* ℂ), φ (c x) = star (φ x) := fun x φ => hc0 x φ
  have hcFK : ∀ y : F, c (algebraMap F (Kum F a k) y) = algebraMap F (Kum F a k) (cF y) := by
    intro y
    apply inj
    rw [hc]
    exact (hcF y (φ₀.comp (algebraMap F (Kum F a k)))).symm
  have hGal : IsGalois F0 (Kum F a k) := by
    have hKF : IsGalois F (Kum F a k) := kumGalois F a k hk
    apply IsGalois.of_fixedField_eq_bot
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hxF : x ∈ (⊥ : IntermediateField F (Kum F a k)) := by
      rw [IsGalois.mem_bot_iff_fixed]
      intro σ
      exact hx (σ.restrictScalars F0) (Subgroup.mem_top _)
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp hxF
    have hy : cF y = y := by
      have h1 := hx c (Subgroup.mem_top _)
      rw [hcFK] at h1
      exact (algebraMap F (Kum F a k)).injective h1
    have hyF0 : y ∈ (⊥ : IntermediateField F0 F) := by
      rw [IsGalois.mem_bot_iff_fixed]
      intro σ
      rcases hcFall σ with rfl | rfl
      · rfl
      · exact hy
    obtain ⟨z, rfl⟩ := IntermediateField.mem_bot.mp hyF0
    rw [← IsScalarTower.algebraMap_apply F0 F (Kum F a k)]
    exact IntermediateField.algebraMap_mem _ z
  refine ⟨hGal, c, hc, ?_, ?_, ?_⟩
  · intro σ
    ext x
    apply inj
    show φ₀ (σ (c x)) = φ₀ (c (σ x))
    rw [hc]
    exact hc x (φ₀.comp (σ : Kum F a k →+* Kum F a k))
  · intro h1
    have h2 : star (φ₀ (algebraMap F (Kum F a k) a)) = φ₀ (algebraMap F (Kum F a k) a) := by
      rw [← hc, h1]
      rfl
    have h3 : (algebraMap F (Kum F a k) a) ^ 2 = 1 :=
      TA_sq_eq_one φ₀ _ h2 (h.norm (φ₀.comp (algebraMap F (Kum F a k))))
    refine h.nu 2 two_ne_zero ((algebraMap F (Kum F a k)).injective ?_)
    rw [map_pow, h3, map_one]
  · intro x
    constructor
    · intro hx
      unfold MKum at hx
      induction hx using IntermediateField.adjoin_induction with
      | mem y hy =>
        apply inj
        rw [hc]
        exact hy φ₀
      | algebraMap r => exact c.commutes r
      | add u v _ _ hu hv => rw [map_add, hu, hv]
      | inv u _ hu => rw [map_inv₀, hu]
      | mul u v _ _ hu hv => rw [map_mul, hu, hv]
    · intro hx
      refine IntermediateField.subset_adjoin F0 _ ?_
      intro φ
      rw [← hc, hx]

end CMArtin

#print axioms CMArtin.conjF
#print axioms CMArtin.kumConj0
