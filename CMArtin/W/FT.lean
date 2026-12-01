/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, part CF1: the fibre of degree-one primes of the Kummer field above a degree-one prime of
the base field is a torsor under the Galois group (piece FibreTorsor).
-/
import CMArtin.Interfaces

open Polynomial NumberField
open scoped Pointwise

namespace CMArtin

/-- A ring homomorphism to ZMod p is determined by its kernel. -/
theorem CF1_hom_eq_of_ker_le {R : Type*} [Ring R] {p : ℕ} [NeZero p] (ρ₁ ρ₂ : R →+* ZMod p)
    (h : RingHom.ker ρ₁ ≤ RingHom.ker ρ₂) : ρ₁ = ρ₂ := by
  ext x
  have h1 : x - ((ρ₁ x).val : R) ∈ RingHom.ker ρ₁ := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have h2 := h h1
  rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at h2
  exact h2.symm

/-- Transitivity: two homs of 𝓞 L to ZMod p with the same restriction to 𝓞 F are conjugate. -/
theorem CF1_transitive (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] {p : ℕ} [Fact p.Prime]
    (ρ₁ ρ₂ : 𝓞 L →+* ZMod p)
    (h : ρ₁.comp (algebraMap (𝓞 F) (𝓞 L)) = ρ₂.comp (algebraMap (𝓞 F) (𝓞 L))) :
    ∃ g : L ≃ₐ[F] L, ∀ x : 𝓞 L, ρ₂ x = ρ₁ (g • x) := by
  have : (RingHom.ker ρ₁).IsPrime := RingHom.ker_isPrime ρ₁
  have : (RingHom.ker ρ₂).IsPrime := RingHom.ker_isPrime ρ₂
  have hu : (RingHom.ker ρ₁).under (𝓞 F) = (RingHom.ker ρ₂).under (𝓞 F) := by
    ext x
    simp only [Ideal.under_def, Ideal.mem_comap, RingHom.mem_ker]
    have := congrArg (fun f => f x) h
    simp only [RingHom.comp_apply] at this
    rw [this]
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 F) (𝓞 L) (L ≃ₐ[F] L)
    (RingHom.ker ρ₁) (RingHom.ker ρ₂) hu
  refine ⟨g⁻¹, fun x => ?_⟩
  have key : ρ₂ = ρ₁.comp (MulSemiringAction.toRingHom (L ≃ₐ[F] L) (𝓞 L) g⁻¹) := by
    apply CF1_hom_eq_of_ker_le
    intro y hy
    rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
    rw [RingHom.mem_ker, RingHom.comp_apply]
    exact hy
  rw [key]; rfl

/-- The reduction is injective on the k-th roots of unity (p ∤ k). -/
theorem CF1_root_inj {L : Type*} [Field L] [NumberField L] {k : ℕ} (hk : k ≠ 0) {ζ : L}
    (hζ : IsPrimitiveRoot ζ k) {p : ℕ} (hpk : (k : ZMod p) ≠ 0) (ρ' : 𝓞 L →+* ZMod p)
    (Z : 𝓞 L) (hZ : (Z : L) = ζ) (i : ℕ) (h : ρ' Z ^ i = 1) : ζ ^ i = 1 := by
  have hZp : IsPrimitiveRoot Z k := by
    apply IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 L) L) _
      RingOfIntegers.coe_injective
    show IsPrimitiveRoot (Z : L) k
    rw [hZ]; exact hζ
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hprod := congrArg ρ' hZp.prod_one_sub_pow_eq_order
  simp only [map_prod, map_sub, map_one, map_pow, map_add, map_natCast] at hprod
  have hZ1 : ρ' Z ^ (n + 1) = 1 := by rw [← map_pow, hZp.pow_eq_one, map_one]
  have hmod : ρ' Z ^ (i % (n + 1)) = 1 := by
    have := h
    rw [← Nat.div_add_mod i (n + 1), pow_add, pow_mul, hZ1, one_pow, one_mul] at this
    exact this
  rw [hζ.pow_eq_one_iff_dvd, Nat.dvd_iff_mod_eq_zero]
  by_contra hr
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hr
  have hjn : j < n := by
    have := Nat.mod_lt i (Nat.succ_pos n)
    omega
  apply hpk
  rw [Nat.cast_succ, ← hprod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hjn)
  rw [← Nat.succ_eq_add_one, ← hj, hmod, sub_self]

/-- Freeness: an automorphism fixing a hom of 𝓞 L to ZMod p (p ∤ c k) is trivial. -/
theorem CF1_free (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (a : F) (ha : a ≠ 0) (c : ℕ)
    (hca : IsIntegral ℤ ((c : F) * a)) (hca' : IsIntegral ℤ ((c : F) * a⁻¹))
    (k : ℕ) (hk : k ≠ 0) (w ζ : L) (hw : w ^ k = algebraMap F L a) (hζ : IsPrimitiveRoot ζ k)
    (htop : IntermediateField.adjoin F {w, ζ} = ⊤) (p : ℕ) [Fact p.Prime] (hpc : ¬ p ∣ c * k)
    (ρ' : 𝓞 L →+* ZMod p) (g : L ≃ₐ[F] L) (hg : ∀ x : 𝓞 L, ρ' (g • x) = ρ' x) : g = 1 := by
  have hp : p.Prime := Fact.out
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  have : NeZero k := ⟨hk⟩
  have hcp : (c : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hpc (Dvd.dvd.mul_right h k)
  have hkp : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hpc (Dvd.dvd.mul_left h c)
  have haL : algebraMap F L a ≠ 0 := by
    rw [Ne, map_eq_zero]; exact ha
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, zero_pow hk] at hw; exact haL hw.symm
  have hcpow : ((c : L)) ^ k = (c : L) ^ (k - 1) * c := by
    rw [← pow_succ, Nat.sub_add_cancel hkpos]
  have hcint : IsIntegral ℤ (c : L) := by
    have := isIntegral_algebraMap (R := ℤ) (A := L) (x := (c : ℤ))
    simpa using this
  have hWint : IsIntegral ℤ ((c : L) * w) := by
    apply IsIntegral.of_pow hkpos
    have : ((c : L) * w) ^ k = (c : L) ^ (k - 1) * algebraMap F L ((c : F) * a) := by
      rw [mul_pow, hw, hcpow, map_mul, map_natCast, mul_assoc]
    rw [this]
    exact (hcint.pow _).mul hca.algebraMap
  have hW'int : IsIntegral ℤ ((c : L) * w⁻¹) := by
    apply IsIntegral.of_pow hkpos
    have : ((c : L) * w⁻¹) ^ k = (c : L) ^ (k - 1) * algebraMap F L ((c : F) * a⁻¹) := by
      rw [mul_pow, inv_pow, hw, hcpow, map_mul, map_natCast, map_inv₀, mul_assoc]
    rw [this]
    exact (hcint.pow _).mul hca'.algebraMap
  have hζint : IsIntegral ℤ ζ := hζ.isIntegral hkpos
  set W : 𝓞 L := ⟨(c : L) * w, hWint⟩ with hW
  set W' : 𝓞 L := ⟨(c : L) * w⁻¹, hW'int⟩ with hW'
  set Z : 𝓞 L := ⟨ζ, hζint⟩ with hZ
  have hWW' : W * W' = (c : 𝓞 L) ^ 2 := by
    apply RingOfIntegers.coe_injective
    rw [map_mul, map_pow, map_natCast]
    show ((c : L) * w) * ((c : L) * w⁻¹) = (c : L) ^ 2
    field_simp
  have hρW : ρ' W ≠ 0 := by
    intro h0
    have := congrArg ρ' hWW'
    rw [map_mul, h0, zero_mul, map_pow, map_natCast] at this
    exact hcp (pow_eq_zero_iff (two_ne_zero) |>.mp this.symm)
  have hZcoe : (Z : L) = ζ := rfl
  -- g fixes w
  have hgw : g w = w := by
    have h1 : (g w * w⁻¹) ^ k = 1 := by
      rw [mul_pow, ← map_pow, hw, g.commutes, inv_pow, hw, mul_inv_cancel₀ haL]
    obtain ⟨i, -, hiw⟩ := hζ.eq_pow_of_pow_eq_one h1
    have hgw' : g w = ζ ^ i * w := by
      rw [hiw, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
    have hsm : g • W = Z ^ i * W := by
      apply RingOfIntegers.coe_injective
      rw [map_mul (algebraMap (𝓞 L) L), map_pow (algebraMap (𝓞 L) L)]
      show g ((c : L) * w) = ζ ^ i * ((c : L) * w)
      rw [map_mul, map_natCast, hgw']
      ring
    have h2 := hg W
    rw [hsm, map_mul, map_pow] at h2
    have h3 : ρ' Z ^ i = 1 := mul_right_cancel₀ hρW (h2.trans (one_mul _).symm)
    have h4 := CF1_root_inj hk hζ hkp ρ' Z hZcoe i h3
    rw [hgw', h4, one_mul]
  -- g fixes ζ
  have hgζ : g ζ = ζ := by
    have h1 : (g ζ) ^ k = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    obtain ⟨j, -, hjζ⟩ := hζ.eq_pow_of_pow_eq_one h1
    have hsm : g • Z = Z ^ j := by
      apply RingOfIntegers.coe_injective
      rw [map_pow (algebraMap (𝓞 L) L)]
      show g ζ = ζ ^ j
      rw [← hjζ]
    have h2 := hg Z
    rw [hsm, map_pow] at h2
    have hZ1 : ρ' Z ^ k = 1 := by
      have : Z ^ k = 1 := by
        apply RingOfIntegers.coe_injective
        rw [map_pow, map_one]; exact hζ.pow_eq_one
      rw [← map_pow, this, map_one]
    have h3 : ρ' Z ^ (j + (k - 1)) = 1 := by
      rw [pow_add, h2, ← pow_succ', Nat.sub_add_cancel hkpos, hZ1]
    have h4 := CF1_root_inj hk hζ hkp ρ' Z hZcoe _ h3
    rw [← hjζ]
    calc ζ ^ j = ζ ^ j * ζ ^ k := by rw [hζ.pow_eq_one, mul_one]
      _ = ζ ^ (j + (k - 1)) * ζ := by
          rw [← pow_add, ← pow_succ, add_assoc, Nat.sub_add_cancel hkpos]
      _ = ζ := by rw [h4, one_mul]
  -- so g is the identity
  ext x
  have hx : x ∈ IntermediateField.adjoin F ({w, ζ} : Set L) := by rw [htop]; trivial
  show g x = x
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact hgw
    · exact hgζ
  | algebraMap y => exact g.commutes y
  | add y z _ _ hy hz => rw [map_add, hy, hz]
  | inv y _ hy => rw [map_inv₀, hy]
  | mul y z _ _ hy hz => rw [map_mul, hy, hz]

/-- The fibre is a torsor: general form. -/
theorem CF1_card_fibre (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] (a : F) (ha : a ≠ 0) (c : ℕ)
    (hca : IsIntegral ℤ ((c : F) * a)) (hca' : IsIntegral ℤ ((c : F) * a⁻¹))
    (k : ℕ) (hk : k ≠ 0) (w ζ : L) (hw : w ^ k = algebraMap F L a) (hζ : IsPrimitiveRoot ζ k)
    (htop : IntermediateField.adjoin F {w, ζ} = ⊤) (p : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ c * k)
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
        apply CF1_free F L a ha c hca hca' k hk w ζ hw hζ htop p hpc
          (ρ₀.comp (MulSemiringAction.toRingHom (L ≃ₐ[F] L) (𝓞 L) g₂))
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

theorem fibreTorsor (F : Type) [Field F] [NumberField F] (a : F) (ha : a ≠ 0) (c : ℕ)
    (hc : Clears F a c) (hG : KumGalois F a) (hR : KumRoots F a) : FibreTorsor F a c := by
  intro k p hk hp hpc ρ hne
  have := hG k hk
  obtain ⟨w, ζ, hw, hζ, htop⟩ := hR k hk
  exact CF1_card_fibre F (Kum F a k) a ha c hc.2.1 hc.2.2 k hk w ζ hw hζ htop p hp hpc ρ hne

end CMArtin

#print axioms CMArtin.fibreTorsor
