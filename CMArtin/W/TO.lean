/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, torus form, part TO: piece SplitOrder.  At a split prime the order of the residue of
a in 𝓞 F/𝔭𝓞 F is the order of its residue at a prime of F above 𝔭: 𝓞 F/𝔭𝓞 F embeds into 𝔽_p × 𝔽_p by
(ρ, ρ ∘ c), and the image of the residue is (r, r⁻¹).
-/
import Mathlib
import CMArtin.InterfacesT
import CMArtin.W.RES
import CMArtin.W.ORD

open Polynomial NumberField

namespace CMArtin

/-- An integer of F fixed by complex conjugation comes from 𝓞 F0. -/
theorem TO_fixed (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (hG : IsGalois F0 F) (σ : F ≃ₐ[F0] F)
    (hall : ∀ τ : F ≃ₐ[F0] F, τ = 1 ∨ τ = σ) (y : 𝓞 F) (hy : σ (y : F) = (y : F)) :
    ∃ y0 : 𝓞 F0, algebraMap (𝓞 F0) (𝓞 F) y0 = y := by
  have hmem : (y : F) ∈ (⊥ : IntermediateField F0 F) := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro f
    rcases hall f with rfl | rfl
    · rfl
    · exact hy
  obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp hmem
  have hzi : IsIntegral ℤ z := by
    have h1 : IsIntegral ℤ (algebraMap F0 F z) := by
      rw [hz]; exact RingOfIntegers.isIntegral_coe y
    exact isIntegral_algebraMap_iff.mp h1
  refine ⟨⟨z, hzi⟩, ?_⟩
  apply RingOfIntegers.ext
  exact hz

/-- Complex conjugation is an involution. -/
theorem TO_sq (F0 F : Type) [Field F0] [Field F] [Algebra F0 F] (σ : F ≃ₐ[F0] F) (hσ1 : σ ≠ 1)
    (hall : ∀ τ : F ≃ₐ[F0] F, τ = 1 ∨ τ = σ) (x : F) : σ (σ x) = x := by
  rcases hall (σ * σ) with h | h
  · have h1 := congrArg (fun τ : F ≃ₐ[F0] F => τ x) h
    exact h1
  · have h1 : σ * σ = σ * 1 := by rw [mul_one]; exact h
    exact absurd (mul_left_cancel h1) hσ1

/-- A non-zero integer δ of F with c δ = -δ. -/
theorem TO_delta (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (σ : F ≃ₐ[F0] F) (hσ1 : σ ≠ 1) (hall : ∀ τ : F ≃ₐ[F0] F, τ = 1 ∨ τ = σ) :
    ∃ δ : 𝓞 F, δ ≠ 0 ∧ σ (δ : F) = -(δ : F) := by
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra hn
    push Not at hn
    exact hσ1 (AlgEquiv.ext hn)
  obtain ⟨n, hn, hint⟩ := CR_exists_nat_multiple F (x - σ x)
  refine ⟨⟨(n : F) * (x - σ x), hint⟩, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (algebraMap (𝓞 F) F) h0
    rw [map_zero] at h1
    have h2 : (n : F) * (x - σ x) = 0 := h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hn (by exact_mod_cast h3)
    · exact hx (sub_eq_zero.mp h3).symm
  · show σ ((n : F) * (x - σ x)) = -((n : F) * (x - σ x))
    rw [map_mul, map_natCast, map_sub, TO_sq F0 F σ hσ1 hall]; ring

/-- The kernel of (ρ, ρ ∘ c) is 𝔭𝓞 F. -/
theorem TO_inj (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (hG : IsGalois F0 F) (σ : F ≃ₐ[F0] F)
    (hall : ∀ τ : F ≃ₐ[F0] F, τ = 1 ∨ τ = σ) (hσσ : ∀ x : F, σ (σ x) = x)
    (cc : 𝓞 F →+* 𝓞 F) (hcoe : ∀ y : 𝓞 F, ((cc y : 𝓞 F) : F) = σ (y : F))
    (δ : 𝓞 F) (hδ : σ (δ : F) = -(δ : F))
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (ρ : 𝓞 F →+* ZMod p) (hρδ : ρ δ ≠ 0)
    (x : 𝓞 F) (hx : ρ x = 0) (hx' : ρ (cc x) = 0) :
    x ∈ (RingHom.ker (ρ.comp (algebraMap (𝓞 F0) (𝓞 F)))).map (algebraMap (𝓞 F0) (𝓞 F)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcc2 : ∀ y : 𝓞 F, cc (cc y) = y := fun y => RingOfIntegers.ext (by
    show ((cc (cc y) : 𝓞 F) : F) = (y : F)
    rw [hcoe, hcoe, hσσ])
  have hfix : ∀ y : 𝓞 F, cc y = y → ρ y = 0 →
      y ∈ (RingHom.ker (ρ.comp (algebraMap (𝓞 F0) (𝓞 F)))).map (algebraMap (𝓞 F0) (𝓞 F)) := by
    intro y hy hρy
    obtain ⟨y0, rfl⟩ := TO_fixed F0 F hG σ hall y (by rw [← hcoe, hy])
    exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hρy)
  have hs := hfix (x + cc x) (by rw [map_add, hcc2, add_comm]) (by rw [map_add, hx, hx', add_zero])
  have hccδ : cc δ = -δ := RingOfIntegers.ext (by
    show ((cc δ : 𝓞 F) : F) = algebraMap (𝓞 F) F (-δ)
    rw [hcoe, hδ, map_neg])
  have htδ := hfix ((x - cc x) * δ) (by rw [map_mul, map_sub, hcc2, hccδ]; ring)
    (by rw [map_mul, map_sub, hx, hx', sub_zero, zero_mul])
  have hd : cc (δ * δ) = δ * δ := by rw [map_mul, hccδ]; ring
  obtain ⟨d0, hd0⟩ := TO_fixed F0 F hG σ hall (δ * δ) (by rw [← hcoe, hd])
  have hρd0 : (ρ.comp (algebraMap (𝓞 F0) (𝓞 F))) d0 ≠ 0 := by
    show ρ (algebraMap (𝓞 F0) (𝓞 F) d0) ≠ 0
    rw [hd0, map_mul]; exact mul_ne_zero hρδ hρδ
  obtain ⟨d1, hd1⟩ := ZMod.ringHom_surjective (ρ.comp (algebraMap (𝓞 F0) (𝓞 F)))
    ((ρ.comp (algebraMap (𝓞 F0) (𝓞 F))) d0)⁻¹
  have hone : (1 - d0 * d1) ∈ RingHom.ker (ρ.comp (algebraMap (𝓞 F0) (𝓞 F))) := by
    rw [RingHom.mem_ker, map_sub, map_one, map_mul, hd1, mul_inv_cancel₀ hρd0, sub_self]
  have ht : x - cc x ∈
      (RingHom.ker (ρ.comp (algebraMap (𝓞 F0) (𝓞 F)))).map (algebraMap (𝓞 F0) (𝓞 F)) := by
    have h1 := Ideal.mul_mem_right (x - cc x) _
      (Ideal.mem_map_of_mem (algebraMap (𝓞 F0) (𝓞 F)) hone)
    have h2 := Ideal.mul_mem_left _ (algebraMap (𝓞 F0) (𝓞 F) d1 * δ) htδ
    have h3 : x - cc x = algebraMap (𝓞 F0) (𝓞 F) (1 - d0 * d1) * (x - cc x) +
        algebraMap (𝓞 F0) (𝓞 F) d1 * δ * ((x - cc x) * δ) := by
      rw [map_sub (algebraMap (𝓞 F0) (𝓞 F)), map_one, map_mul (algebraMap (𝓞 F0) (𝓞 F)), hd0]
      ring
    have h4 := Ideal.add_mem _ h1 h2
    rw [← h3] at h4
    exact h4
  have h2x : 2 * x ∈
      (RingHom.ker (ρ.comp (algebraMap (𝓞 F0) (𝓞 F)))).map (algebraMap (𝓞 F0) (𝓞 F)) := by
    have h3 : 2 * x = (x + cc x) + (x - cc x) := by ring
    rw [h3]; exact Ideal.add_mem _ hs ht
  have hpI : (p : 𝓞 F) ∈
      (RingHom.ker (ρ.comp (algebraMap (𝓞 F0) (𝓞 F)))).map (algebraMap (𝓞 F0) (𝓞 F)) := by
    have h3 : (p : 𝓞 F) = algebraMap (𝓞 F0) (𝓞 F) (p : 𝓞 F0) := (map_natCast _ p).symm
    rw [h3]
    exact Ideal.mem_map_of_mem _ (by rw [RingHom.mem_ker, map_natCast]; exact ZMod.natCast_self p)
  have hcop : IsCoprime ((2 : ℕ) : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
  obtain ⟨m, n, hmn⟩ := hcop
  have h5 : x = (m : 𝓞 F) * (2 * x) + (n : 𝓞 F) * x * (p : 𝓞 F) := by
    have h := congrArg (fun z : ℤ => (z : 𝓞 F)) hmn
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one,
      Nat.cast_ofNat] at h
    linear_combination (-x) * h
  rw [h5]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h2x) (Ideal.mul_mem_left _ _ hpI)

/-- The residue in 𝓞 F/𝔭𝓞 F does not depend on the representation a = u/v. -/
theorem TO_resQ_spec (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (p : ℕ) (ρ0 : 𝓞 F0 →+* ZMod p) (u v : 𝓞 F)
    (huv : (v : F) * a = (u : F))
    (hv : IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v)) :
    resQ F0 F a p ρ0 = Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u *
      Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v) := by
  have h : ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧
      IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v) :=
    ⟨u, v, huv, hv⟩
  obtain ⟨u', v', h1, h2, hr⟩ : ∃ u' v' : 𝓞 F, (v' : F) * a = (u' : F) ∧
      IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v') ∧
      resQ F0 F a p ρ0 =
        Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u' *
        Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v') := by
    rw [resQ, dif_pos h]
    exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.2, rfl⟩
  have key : u' * v = u * v' := by
    apply RingOfIntegers.coe_injective
    rw [map_mul, map_mul]
    show (u' : F) * (v : F) = (u : F) * (v' : F)
    rw [← h1, ← huv]; ring
  have key2 := congrArg (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)))) key
  rw [map_mul, map_mul] at key2
  have e1 := Ring.mul_inverse_cancel _ hv
  have e2 := Ring.mul_inverse_cancel _ h2
  rw [hr]
  linear_combination
    (-(Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u' *
      Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v'))) * e1 +
    (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u *
      Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v)) * e2 +
    Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v) *
      Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v') * key2

/-- Two elements of a commutative monoid with product 1 have the same order. -/
theorem TO_orderOf_pair {M : Type*} [CommMonoid M] (r r' : M) (h : r * r' = 1) :
    orderOf ((r, r') : M × M) = orderOf r := by
  have hord : orderOf r' = orderOf r := by
    rw [orderOf_eq_orderOf_iff]
    intro n
    have hn : r ^ n * r' ^ n = 1 := by rw [← mul_pow, h, one_pow]
    constructor
    · intro h1; rw [h1, mul_one] at hn; exact hn
    · intro h1; rw [h1, one_mul] at hn; exact hn
  rw [Prod.orderOf, hord, Nat.lcm_self]

/-- The core: for p odd, p ∤ c, ρ δ ≠ 0. -/
theorem TO_core (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (ha : a ≠ 0) (hG : IsGalois F0 F) (σ : F ≃ₐ[F0] F)
    (hall : ∀ τ : F ≃ₐ[F0] F, τ = 1 ∨ τ = σ) (hσσ : ∀ x : F, σ (σ x) = x) (hσa : σ a = a⁻¹)
    (δ : 𝓞 F) (hδ : σ (δ : F) = -(δ : F)) (c : ℕ) (hc : Clears F a c)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (hpc : ¬ p ∣ c) (ρ : 𝓞 F →+* ZMod p) (hρδ : ρ δ ≠ 0) :
    orderOf (resQ F0 F a p (ρ.comp (algebraMap (𝓞 F0) (𝓞 F)))) = orderOf (res F a p ρ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨cc, hcoe⟩ : ∃ cc : 𝓞 F →+* 𝓞 F, ∀ y : 𝓞 F, ((cc y : 𝓞 F) : F) = σ (y : F) :=
    ⟨RingOfIntegers.mapRingHom (σ : F →+* F), fun _ => rfl⟩
  have hIle : ∀ y ∈ (RingHom.ker (ρ.comp (algebraMap (𝓞 F0) (𝓞 F)))).map
      (algebraMap (𝓞 F0) (𝓞 F)), (ρ.prod (ρ.comp cc)) y = 0 := by
    have hle : (RingHom.ker (ρ.comp (algebraMap (𝓞 F0) (𝓞 F)))).map (algebraMap (𝓞 F0) (𝓞 F)) ≤
        RingHom.ker (ρ.prod (ρ.comp cc)) := by
      rw [Ideal.map_le_iff_le_comap]
      intro z hz
      have hz' : ρ (algebraMap (𝓞 F0) (𝓞 F) z) = 0 := hz
      have hfix : cc (algebraMap (𝓞 F0) (𝓞 F) z) = algebraMap (𝓞 F0) (𝓞 F) z := by
        apply RingOfIntegers.ext
        rw [hcoe]
        show σ (algebraMap F0 F (z : F0)) = algebraMap F0 F (z : F0)
        exact σ.commutes _
      rw [Ideal.mem_comap, RingHom.mem_ker]
      show (ρ (algebraMap (𝓞 F0) (𝓞 F) z), ρ (cc (algebraMap (𝓞 F0) (𝓞 F) z))) = 0
      rw [hfix, hz']; rfl
    exact fun y hy => hle hy
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (𝓞 F ⧸ (RingHom.ker (ρ.comp (algebraMap (𝓞 F0) (𝓞 F)))).map
      (algebraMap (𝓞 F0) (𝓞 F))) →+* ZMod p × ZMod p, ∀ y : 𝓞 F,
      Ψ (Ideal.Quotient.mk _ y) = (ρ y, ρ (cc y)) :=
    ⟨Ideal.Quotient.lift _ (ρ.prod (ρ.comp cc)) hIle, fun _ => rfl⟩
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [hΨ, Prod.mk_eq_zero] at hq
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (TO_inj F0 F hG σ hall hσσ cc hcoe δ hδ p hp hp2 ρ hρδ x hq.1 hq.2)
  have hpI : (p : 𝓞 F) ∈
      (RingHom.ker (ρ.comp (algebraMap (𝓞 F0) (𝓞 F)))).map (algebraMap (𝓞 F0) (𝓞 F)) := by
    have h3 : (p : 𝓞 F) = algebraMap (𝓞 F0) (𝓞 F) (p : 𝓞 F0) := (map_natCast _ p).symm
    rw [h3]
    exact Ideal.mem_map_of_mem _ (by rw [RingHom.mem_ker, map_natCast]; exact ZMod.natCast_self p)
  have hunit : IsUnit (Ideal.Quotient.mk ((RingHom.ker (ρ.comp (algebraMap (𝓞 F0) (𝓞 F)))).map
      (algebraMap (𝓞 F0) (𝓞 F))) (c : 𝓞 F)) := by
    have hcop : IsCoprime (c : ℤ) (p : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpc).symm
    obtain ⟨m, n, hmn⟩ := hcop
    have h1 := congrArg (fun z : ℤ => (Ideal.Quotient.mk ((RingHom.ker (ρ.comp
      (algebraMap (𝓞 F0) (𝓞 F)))).map (algebraMap (𝓞 F0) (𝓞 F)))) (z : 𝓞 F)) hmn
    have hp0 : Ideal.Quotient.mk ((RingHom.ker (ρ.comp (algebraMap (𝓞 F0) (𝓞 F)))).map
        (algebraMap (𝓞 F0) (𝓞 F))) (p : 𝓞 F) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpI
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, map_add, map_mul,
      map_one, hp0, mul_zero, add_zero] at h1
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ (m : 𝓞 F)) ?_
    rw [mul_comm]; exact h1
  have hcZ : (c : ZMod p) ≠ 0 := fun h0 => hpc ((ZMod.natCast_eq_zero_iff c p).mp h0)
  have hc' := hc
  obtain ⟨hc0, hca, hca'⟩ := hc
  obtain ⟨u, hu⟩ : ∃ u : 𝓞 F, (u : F) = (c : F) * a := ⟨⟨(c : F) * a, hca⟩, rfl⟩
  have hresQ := TO_resQ_spec F0 F a p (ρ.comp (algebraMap (𝓞 F0) (𝓞 F))) u (c : 𝓞 F)
    (by rw [hu]; simp) hunit
  have hresρ : res F a p ρ = ρ u * ((c : ZMod p))⁻¹ := clears_res F a c hc' p hp hpc ρ u hu
  have hcomp : Ψ (resQ F0 F a p (ρ.comp (algebraMap (𝓞 F0) (𝓞 F)))) *
      ((c : ZMod p), (c : ZMod p)) = (ρ u, ρ (cc u)) := by
    have h3 : ((c : ZMod p), (c : ZMod p)) = Ψ (Ideal.Quotient.mk _ (c : 𝓞 F)) := by
      rw [hΨ, map_natCast, map_natCast, map_natCast]
    rw [h3, ← hΨ u, hresQ, ← map_mul, mul_assoc,
      mul_comm (Ring.inverse _), Ring.mul_inverse_cancel _ hunit, mul_one]
  have hΨeq : Ψ (resQ F0 F a p (ρ.comp (algebraMap (𝓞 F0) (𝓞 F)))) =
      (ρ u * ((c : ZMod p))⁻¹, ρ (cc u) * ((c : ZMod p))⁻¹) := by
    have h1 := congrArg Prod.fst hcomp
    have h2 := congrArg Prod.snd hcomp
    simp only [Prod.fst_mul, Prod.snd_mul] at h1 h2
    apply Prod.ext
    · show _ = ρ u * ((c : ZMod p))⁻¹
      rw [← h1, mul_inv_cancel_right₀ hcZ]
    · show _ = ρ (cc u) * ((c : ZMod p))⁻¹
      rw [← h2, mul_inv_cancel_right₀ hcZ]
  have huu : u * cc u = (c : 𝓞 F) * (c : 𝓞 F) := by
    apply RingOfIntegers.ext
    show algebraMap (𝓞 F) F (u * cc u) = algebraMap (𝓞 F) F ((c : 𝓞 F) * (c : 𝓞 F))
    rw [map_mul, map_mul, map_natCast]
    show (u : F) * ((cc u : 𝓞 F) : F) = (c : F) * (c : F)
    rw [hcoe, hu, map_mul, map_natCast, hσa]
    field_simp
  have hrr : ρ u * ((c : ZMod p))⁻¹ * (ρ (cc u) * ((c : ZMod p))⁻¹) = 1 := by
    have h1 : ρ u * ρ (cc u) = (c : ZMod p) * (c : ZMod p) := by
      rw [← map_mul, huu, map_mul, map_natCast]
    rw [mul_mul_mul_comm, h1]
    field_simp
  calc orderOf (resQ F0 F a p (ρ.comp (algebraMap (𝓞 F0) (𝓞 F))))
      = orderOf (Ψ (resQ F0 F a p (ρ.comp (algebraMap (𝓞 F0) (𝓞 F))))) :=
        (orderOf_injective Ψ.toMonoidHom hinj _).symm
    _ = orderOf (ρ u * ((c : ZMod p))⁻¹) := by rw [hΨeq]; exact TO_orderOf_pair _ _ hrr
    _ = orderOf (res F a p ρ) := by rw [hresρ]

theorem splitOrder (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (h : CMData F0 F a) (hC : ConjF F0 F a) (c : ℕ) (hc : Clears F a c) :
    ∃ B₀ : ℕ, c ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B → SplitOrder F0 F a B := by
  obtain ⟨hG, σ, _, hσ1, hσa, hall⟩ := hC
  obtain ⟨δ, hδ0, hδ⟩ := TO_delta F0 F σ hσ1 hall
  have ha : a ≠ 0 := by
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    intro h0
    have h1 := h.norm φ
    rw [h0, map_zero, norm_zero] at h1
    exact zero_ne_one h1
  have hN0 : (Algebra.norm ℤ δ).natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero, Algebra.norm_ne_zero_iff]; exact hδ0
  refine ⟨max c (max 2 (Algebra.norm ℤ δ).natAbs), le_max_left _ _, ?_⟩
  intro B hB p hp hBp ρ
  have h1 : c < p := lt_of_le_of_lt ((le_max_left _ _).trans hB) hBp
  have h2 : 2 < p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans hB) hBp
  have h3 : (Algebra.norm ℤ δ).natAbs < p :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans hB) hBp
  have hpc : ¬ p ∣ c := fun hd => by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hc.1) hd; omega
  have hρδ : ρ δ ≠ 0 := by
    intro h0
    have hd := CO_dvd_norm F p ρ δ h0
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hd; omega
  exact TO_core F0 F a ha hG σ hall (TO_sq F0 F σ hσ1 hall) hσa δ hδ c hc p hp h2 hpc ρ hρδ

end CMArtin

#print axioms CMArtin.splitOrder
