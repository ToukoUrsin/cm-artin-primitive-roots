/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Part CF2, stage 2: general lemmas for `CMArtin.fibreNonempty`.
-/
import CMArtin.Interfaces

open NumberField Polynomial

namespace CMArtin

/-- A ring homomorphism out of `R` that kills the kernel of `ρ : R →+* ZMod p` factors through
`ρ`. -/
theorem CF2_factor {R T : Type*} [CommRing R] [CommRing T] {p : ℕ} [NeZero p]
    (ρ : R →+* ZMod p) (f : R →+* T) (ι : ZMod p →+* T)
    (h : RingHom.ker ρ ≤ RingHom.ker f) : f = ι.comp ρ := by
  ext x
  obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (ρ x)
  have h1 : x - (n : R) ∈ RingHom.ker ρ := by
    rw [RingHom.mem_ker, map_sub, map_natCast, hn, sub_self]
  have h2 := h h1
  rw [RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at h2
  rw [RingHom.comp_apply, ← hn, map_natCast, h2]

/-- The residue does not depend on the representation. -/
theorem CF2_res_spec (F : Type) [Field F] [NumberField F] (a : F) (p : ℕ) [Fact p.Prime]
    (ρ : 𝓞 F →+* ZMod p) (u v : 𝓞 F) (huv : (v : F) * a = (u : F)) (hv : ρ v ≠ 0) :
    res F a p ρ = ρ u * (ρ v)⁻¹ := by
  have h : ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧ ρ v ≠ 0 := ⟨u, v, huv, hv⟩
  rw [res, dif_pos h]
  have h12 := h.choose_spec.choose_spec
  generalize h.choose_spec.choose = v' at h12 ⊢
  generalize h.choose = u' at h12 ⊢
  obtain ⟨h1, h2⟩ := h12
  have e : u' * v = u * v' := by
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul] at h1 huv ⊢
    linear_combination (-(algebraMap (𝓞 F) F v)) * h1 + (algebraMap (𝓞 F) F v') * huv
  have e2 := congrArg ρ e
  rw [map_mul, map_mul] at e2
  rw [eq_mul_inv_iff_mul_eq₀ hv, mul_assoc, mul_comm _ (ρ v), ← mul_assoc, e2, mul_assoc,
    mul_inv_cancel₀ h2, mul_one]

/-- Reduction is injective on the `k`-th roots of unity if `k` is not killed. -/
theorem CF2_root_inj {S T : Type*} [CommRing S] [IsDomain S] [CommRing T] (π : S →+* T)
    (k : ℕ) (hk : π (k : S) ≠ 0) (η : S) (hη : η ^ k = 1) (h1 : π η = 1) : η = 1 := by
  by_contra hne
  obtain ⟨d, hd⟩ := sub_one_dvd_natCast_of_pow_eq_one hη hne
  apply hk
  rw [hd, map_mul, map_sub, h1, map_one, sub_self, zero_mul]

theorem CF2_pow_eq {S T : Type*} [CommRing S] [CommRing T] [IsDomain T] {p : ℕ} [Fact p.Prime]
    (π : S →+* T) (ι : ZMod p →+* T) (c k : ℕ) (hc : (c : ZMod p) ≠ 0) (W us : S)
    (r ru : ZMod p) (hK : (c : S) * W ^ k = (c : S) ^ k * us) (hus : π us = ι ru)
    (hr : ru = r * c) : π W ^ k = ι (c : ZMod p) ^ k * ι r := by
  have h := congrArg π hK
  simp only [map_mul, map_pow, map_natCast] at h
  have hc' : (c : T) ≠ 0 := by
    rw [← map_natCast ι]
    exact (map_ne_zero ι).mpr hc
  apply mul_left_cancel₀ hc'
  rw [h, hus, hr, map_mul, map_natCast]
  ring

/-- A finite domain of characteristic `p` all of whose elements satisfy `x ^ p = x` is
`ZMod p`. -/
theorem CF2_bij {T : Type*} [CommRing T] [IsDomain T] [Finite T] {p : ℕ} [Fact p.Prime]
    (ι : ZMod p →+* T) (h : ∀ t : T, t ^ p = t) : Function.Bijective ι := by
  classical
  have hp : p.Prime := Fact.out
  cases nonempty_fintype T
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨ι.injective, le_antisymm (Fintype.card_le_of_injective _ ι.injective) ?_⟩
  have hne : (X ^ p - X : T[X]) ≠ 0 := X_pow_sub_X_ne_zero hp.one_lt
  have hsub : (Finset.univ : Finset T) ⊆ (X ^ p - X : T[X]).roots.toFinset := by
    intro t _
    rw [Multiset.mem_toFinset, mem_roots hne]
    simp [h t]
  calc Fintype.card T = (Finset.univ : Finset T).card := rfl
    _ ≤ (X ^ p - X : T[X]).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card (X ^ p - X : T[X]).roots := Multiset.toFinset_card_le _
    _ ≤ (X ^ p - X : T[X]).natDegree := card_roots' _
    _ = p := natDegree_X_pow_sub_X hp.one_lt
    _ = Fintype.card (ZMod p) := (ZMod.card p).symm

/-- The Frobenius element at a prime `Q` of `𝓞 L`, `L/F` Galois, without the group action. -/
theorem CF2_frob (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (Q : Ideal (𝓞 L)) [Q.IsPrime] [Finite (𝓞 L ⧸ Q)] :
    ∃ σ : L ≃ₐ[F] L, ∀ x : 𝓞 L, ∃ y : 𝓞 L,
      algebraMap (𝓞 L) L y = σ (algebraMap (𝓞 L) L x) ∧
        y - x ^ Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) ∈ Q := by
  let := IsIntegralClosure.MulSemiringAction (𝓞 F) F L (𝓞 L)
  have := Algebra.isInvariant_of_isGalois (𝓞 F) F L (𝓞 L)
  have : SMulCommClass (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) :=
    ⟨fun g r b => map_smul (galRestrict (𝓞 F) F L (𝓞 L) g) r b⟩
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) (L ≃ₐ[F] L) Q
  exact ⟨σ, fun x => ⟨σ • x, algebraMap_galRestrict_apply (𝓞 F) σ x, hσ x⟩⟩

end CMArtin

#print axioms CMArtin.CF2_factor
#print axioms CMArtin.CF2_res_spec
#print axioms CMArtin.CF2_root_inj
#print axioms CMArtin.CF2_pow_eq
#print axioms CMArtin.CF2_bij
#print axioms CMArtin.CF2_frob
