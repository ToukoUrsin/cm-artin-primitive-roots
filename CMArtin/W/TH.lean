/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, torus form, part TH: the count of the degree-one primes of the totally real field
`M_k = MKum F0 F a k` (piece HomCountM) from the criterion (FibreMIf, FibreMOnlyIf), freeness of the
Galois action (MFree) and transitivity (CF1_transitive).
The proof of `TH_card_fibre` is adapted from `CF1_card_fibre` in CMArtin/W/FT.lean (freeness taken as
a hypothesis instead of `CF1_free`), 1 December 2026; the bookkeeping follows CMArtin/W/FC.lean.
-/
import CMArtin.InterfacesT
import CMArtin.W.FT
import CMArtin.W.FC

open Finset Polynomial NumberField
open scoped Pointwise

namespace CMArtin

/-- A non-empty fibre of degree-one primes of `L` above a degree-one prime of `F` (`L/F` Galois) on
which the Galois group acts freely has `[L : F]` elements. -/
theorem TH_card_fibre (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] (p : ℕ) (hp : p.Prime)
    (hfree : ∀ (ρ' : 𝓞 L →+* ZMod p) (g : L ≃ₐ[F] L), (∀ x : 𝓞 L, ρ' (g • x) = ρ' x) → g = 1)
    (ρ : 𝓞 F →+* ZMod p)
    (hne : Nonempty {ρ' : 𝓞 L →+* ZMod p // ρ'.comp (algebraMap (𝓞 F) (𝓞 L)) = ρ}) :
    Nat.card {ρ' : 𝓞 L →+* ZMod p // ρ'.comp (algebraMap (𝓞 F) (𝓞 L)) = ρ} =
      Module.finrank F L := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨ρ₀, hρ₀⟩⟩ := hne
  have hover : ∀ g : L ≃ₐ[F] L,
      (ρ₀.comp (MulSemiringAction.toRingHom (L ≃ₐ[F] L) (𝓞 L) g)).comp
        (algebraMap (𝓞 F) (𝓞 L)) = ρ := by
    intro g
    rw [← hρ₀]
    ext x
    simp only [RingHom.comp_apply]
    congr 1
    ext
    show g ((algebraMap (𝓞 F) (𝓞 L) x : 𝓞 L) : L) = ((algebraMap (𝓞 F) (𝓞 L) x : 𝓞 L) : L)
    have : ((algebraMap (𝓞 F) (𝓞 L) x : 𝓞 L) : L) = algebraMap F L (x : F) := rfl
    rw [this, g.commutes]
  let f : (L ≃ₐ[F] L) → {ρ' : 𝓞 L →+* ZMod p // ρ'.comp (algebraMap (𝓞 F) (𝓞 L)) = ρ} :=
    fun g => ⟨ρ₀.comp (MulSemiringAction.toRingHom (L ≃ₐ[F] L) (𝓞 L) g), hover g⟩
  have hf : Function.Bijective f := by
    constructor
    · intro g₁ g₂ h12
      have h12' : ∀ x : 𝓞 L, ρ₀ (g₁ • x) = ρ₀ (g₂ • x) := fun x =>
        congrArg (fun r => r.1 x) h12
      have : g₂⁻¹ * g₁ = 1 := by
        apply hfree (ρ₀.comp (MulSemiringAction.toRingHom (L ≃ₐ[F] L) (𝓞 L) g₂))
        intro x
        show ρ₀ (g₂ • ((g₂⁻¹ * g₁) • x)) = ρ₀ (g₂ • x)
        rw [smul_smul, mul_inv_cancel_left, h12']
      rw [inv_mul_eq_one] at this
      exact this.symm
    · rintro ⟨ρ₁, hρ₁⟩
      obtain ⟨g, hg⟩ := CF1_transitive F L ρ₀ ρ₁ (hρ₀.trans hρ₁.symm)
      refine ⟨g, Subtype.ext ?_⟩
      ext x
      exact (hg x).symm
  rw [← Nat.card_congr (Equiv.ofBijective f hf), IsGalois.card_aut_eq_finrank]

/-- `#{b // P b ∨ Q b} = #{b // P b} + #{b // Q b}` for `P`, `Q` with no common element. -/
theorem TH_card_or {β : Type*} [Finite β] (P Q : β → Prop) (h : ∀ b, P b → Q b → False) :
    Nat.card {b : β // P b ∨ Q b} = Nat.card {b : β // P b} + Nat.card {b : β // Q b} := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  simp only [Nat.card_eq_fintype_card]
  convert Fintype.card_subtype_or_disjoint P Q ?_
  intro r hrp hrq x hx
  exact h x (hrp x hx) (hrq x hx)

set_option linter.unusedVariables false in
/-- Piece HomCountM (`h : CMData` is not used; it is kept for the agreed signature): `#Hom(𝓞 M_k, 𝔽_p) = [M_k : F0] (#{split 𝔭 : k ∣ idx} + #{inert 𝔭 : k ∣ tidx})`. -/
theorem homCountM (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (h : CMData F0 F a) (hM : MKumFacts F0 F a) (B : ℕ)
    (hIf : FibreMIf F0 F a B) (hOnly : FibreMOnlyIf F0 F a B) (hFree : MFree F0 F a B)
    (hfin : HomFinite) : HomCountM F0 F a B := by
  classical
  intro k p hk hp hB hpk
  obtain ⟨hGal, -, -, -⟩ := hM k hk
  have : Finite (𝓞 F0 →+* ZMod p) := hfin F0 p hp
  have : Finite (𝓞 (MKum F0 F a k) →+* ZMod p) := hfin (MKum F0 F a k) p hp
  have : FiniteDimensional F0 (MKum F0 F a k) :=
    Module.Finite.of_restrictScalars_finite ℚ F0 (MKum F0 F a k)
  let _ : Fintype (𝓞 F0 →+* ZMod p) := Fintype.ofFinite _
  rw [CF3_card_eq_sum_fibres
    (fun ρM : 𝓞 (MKum F0 F a k) →+* ZMod p =>
      ρM.comp (algebraMap (𝓞 F0) (𝓞 (MKum F0 F a k))))]
  have h1 : ∀ ρ0 : 𝓞 F0 →+* ZMod p,
      Nat.card {ρM : 𝓞 (MKum F0 F a k) →+* ZMod p //
        ρM.comp (algebraMap (𝓞 F0) (𝓞 (MKum F0 F a k))) = ρ0} =
      if ((∃ ρ : 𝓞 F →+* ZMod p, ρ.comp (algebraMap (𝓞 F0) (𝓞 F)) = ρ0 ∧ k ∣ idx F a p ρ) ∨
          (¬ SplitsAt F0 F p ρ0 ∧ k ∣ tidx F0 F a p ρ0))
        then Module.finrank F0 (MKum F0 F a k) else 0 := by
    intro ρ0
    by_cases hc : ((∃ ρ : 𝓞 F →+* ZMod p, ρ.comp (algebraMap (𝓞 F0) (𝓞 F)) = ρ0 ∧
        k ∣ idx F a p ρ) ∨ (¬ SplitsAt F0 F p ρ0 ∧ k ∣ tidx F0 F a p ρ0))
    · rw [ite_eq_left hc]
      exact TH_card_fibre F0 (MKum F0 F a k) p hp (hFree k p hk hp hB hpk) ρ0
        (hIf k p hk hp hB hpk ρ0 hc)
    · rw [ite_eq_right hc]
      have : IsEmpty {ρM : 𝓞 (MKum F0 F a k) →+* ZMod p //
          ρM.comp (algebraMap (𝓞 F0) (𝓞 (MKum F0 F a k))) = ρ0} :=
        not_nonempty_iff.mp fun hne => hc (hOnly k p hk hp hB hpk ρ0 hne)
      exact Nat.card_of_isEmpty
  rw [Finset.sum_congr rfl fun ρ0 _ => h1 ρ0, CF3_sum_ite_const, TH_card_or]
  rintro ρ0 ⟨ρ, hρ, -⟩ ⟨hns, -⟩
  exact hns ⟨ρ, hρ⟩

end CMArtin

#print axioms CMArtin.homCountM
