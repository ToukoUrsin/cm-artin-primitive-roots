/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, part TE (1 December 2026): the residue ring `𝓞 F/𝔭𝓞 F` at a prime `𝔭` of degree one
of `F0` that does not split in `F`.
-/
import Mathlib
import CMArtin.Interfaces
import CMArtin.InterfacesT
import CMArtin.W.RES
import CMArtin.W.FT

open Polynomial NumberField

namespace CMArtin

/-- A prime of degree one has norm `p`. -/
theorem TE_absNorm_ker (K : Type) [Field K] [NumberField K] (p : ℕ)
    (ρ0 : 𝓞 K →+* ZMod p) : Ideal.absNorm (RingHom.ker ρ0) = p := by
  have hs := ZMod.ringHom_surjective ρ0
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv, Nat.card_zmod]

/-- `𝓞 F/𝔭𝓞 F` has `p ^ [F : F0]` elements. -/
theorem TE_absNorm_map (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (p : ℕ) (ρ0 : 𝓞 F0 →+* ZMod p) :
    Ideal.absNorm ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) =
      p ^ Module.finrank F0 F := by
  rw [Ideal.absNorm_algebraMap, TE_absNorm_ker, IsFractionRing.finrank_eq (𝓞 F0) F0 (𝓞 F) F]

theorem TE_card (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (h2 : Module.finrank F0 F = 2) (p : ℕ) (ρ0 : 𝓞 F0 →+* ZMod p) :
    Nat.card (Quo F0 F p ρ0) = p ^ 2 := by
  rw [← h2, ← TE_absNorm_map F0 F p ρ0, Ideal.absNorm_apply, Submodule.cardQuot_apply]

/-- At a prime that does not split, `𝔭𝓞 F` is a maximal ideal. -/
theorem TE_isMaximal (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (h2 : Module.finrank F0 F = 2) (p : ℕ) (hp : p.Prime)
    (ρ0 : 𝓞 F0 →+* ZMod p) (hns : ¬ SplitsAt F0 F p ρ0) :
    ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))).IsMaximal := by
  have : Fact p.Prime := ⟨hp⟩
  set I := (RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)) with hI
  have hN : Ideal.absNorm I = p ^ 2 := by rw [hI, TE_absNorm_map, h2]
  have hItop : I ≠ ⊤ := by
    intro h
    rw [h, Ideal.absNorm_top] at hN
    have := hp.two_le
    nlinarith
  obtain ⟨𝔪, hm, hIm⟩ := Ideal.exists_le_maximal I hItop
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hIm
  have hNJ : Ideal.absNorm 𝔪 * Ideal.absNorm J = p ^ 2 := by rw [← map_mul, ← hJ, hN]
  have hdvd : Ideal.absNorm 𝔪 ∣ p ^ 2 := ⟨_, hNJ.symm⟩
  obtain ⟨e, he, hme⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hm1 : Ideal.absNorm 𝔪 ≠ 1 := fun h => hm.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have he0 : e ≠ 0 := by rintro rfl; exact hm1 (by simpa using hme)
  rcases (by omega : e = 1 ∨ e = 2) with rfl | rfl
  · -- a prime of degree one above: contradiction
    exfalso
    rw [pow_one] at hme
    have hfin : Finite (𝓞 F ⧸ 𝔪) := by
      apply Nat.finite_of_card_ne_zero
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hme]
      exact hp.ne_zero
    let _ : Fintype (𝓞 F ⧸ 𝔪) := Fintype.ofFinite _
    have hcard : Fintype.card (𝓞 F ⧸ 𝔪) = p := by
      rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hme]
    let e := ZMod.ringEquivOfPrime (𝓞 F ⧸ 𝔪) hp hcard
    let ρ : 𝓞 F →+* ZMod p := (e.symm : (𝓞 F ⧸ 𝔪) →+* ZMod p).comp (Ideal.Quotient.mk 𝔪)
    apply hns
    refine ⟨ρ, (CF1_hom_eq_of_ker_le _ _ ?_).symm⟩
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply]
    have hxm : algebraMap (𝓞 F0) (𝓞 F) x ∈ 𝔪 := hIm (Ideal.mem_map_of_mem _ hx)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hxm, map_zero]
  · have hJ1 : Ideal.absNorm J = 1 := by
      have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
      rw [hme] at hNJ
      exact Nat.eq_of_mul_eq_mul_left hp2 (by rw [hNJ, mul_one])
    rw [Ideal.absNorm_eq_one_iff.mp hJ1, Ideal.mul_top] at hJ
    rw [hJ]; exact hm

/-- `p = 0` in `𝓞 F/𝔭𝓞 F`. -/
theorem TE_p_mem (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (p : ℕ) (ρ0 : 𝓞 F0 →+* ZMod p) :
    ((p : ℕ) : 𝓞 F) ∈ (RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)) := by
  have h : ((p : ℕ) : 𝓞 F0) ∈ RingHom.ker ρ0 := by
    rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
  have := Ideal.mem_map_of_mem (algebraMap (𝓞 F0) (𝓞 F)) h
  rwa [map_natCast] at this

theorem TE_charP (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (h2 : Module.finrank F0 F = 2) (p : ℕ) (hp : p.Prime)
    (ρ0 : 𝓞 F0 →+* ZMod p) (hns : ¬ SplitsAt F0 F p ρ0) : CharP (Quo F0 F p ρ0) p := by
  have hm := TE_isMaximal F0 F h2 p hp ρ0 hns
  have := hm.isPrime
  refine (CharP.charP_iff_prime_eq_zero hp).mpr ?_
  have := Ideal.Quotient.eq_zero_iff_mem.mpr (TE_p_mem F0 F p ρ0)
  rwa [map_natCast] at this

/-- The image of `𝓞 F0` in `𝓞 F/𝔭𝓞 F` is fixed by `t ↦ t ^ p`. -/
theorem TE_base_pow (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (p : ℕ) [Fact p.Prime] (ρ0 : 𝓞 F0 →+* ZMod p) (z : 𝓞 F0) :
    Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) (algebraMap (𝓞 F0) (𝓞 F) z) ^ p =
      Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) (algebraMap (𝓞 F0) (𝓞 F) z) := by
  have h : z ^ p - z ∈ RingHom.ker ρ0 := by
    rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  have h2 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_map_of_mem (algebraMap (𝓞 F0) (𝓞 F)) h)
  rw [map_sub, map_pow, map_sub, map_pow] at h2
  exact sub_eq_zero.mp h2

/-- An integer of `F` fixed by the conjugation comes from `𝓞 F0`. -/
theorem TE_descend (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (hG : IsGalois F0 F) (c : F ≃ₐ[F0] F)
    (hall : ∀ σ : F ≃ₐ[F0] F, σ = 1 ∨ σ = c) (t : 𝓞 F)
    (ht : c (algebraMap (𝓞 F) F t) = algebraMap (𝓞 F) F t) :
    ∃ z : 𝓞 F0, algebraMap (𝓞 F0) (𝓞 F) z = t := by
  have : FiniteDimensional F0 F := Module.Finite.of_restrictScalars_finite ℚ F0 F
  have hmem : algebraMap (𝓞 F) F t ∈ (⊥ : IntermediateField F0 F) := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro σ
    rcases hall σ with rfl | rfl
    · rfl
    · exact ht
  obtain ⟨z0, hz0⟩ := IntermediateField.mem_bot.mp hmem
  have hint : IsIntegral ℤ z0 := by
    have := t.isIntegral_coe
    rw [← hz0] at this
    exact isIntegral_algebraMap_iff.mp this
  exact ⟨⟨z0, hint⟩, RingOfIntegers.ext hz0⟩

/-- In a domain of characteristic `p` the solutions of `t ^ p = t` are the images of the natural
numbers. -/
theorem TE_nat_of_pow {Q : Type*} [CommRing Q] [IsDomain Q] (p : ℕ) [Fact p.Prime] [CharP Q p]
    (t : Q) (ht : t ^ p = t) : ∃ m : ℕ, t = (m : Q) := by
  classical
  have hp : p.Prime := Fact.out
  let ι : ZMod p →+* Q := ZMod.castHom (dvd_refl p) Q
  have hinj : Function.Injective ι := ι.injective
  let f : Q[X] := X ^ p - X
  have hf0 : f ≠ 0 := X_pow_sub_X_ne_zero hp.one_lt
  have hdeg : f.natDegree = p := natDegree_X_pow_sub_X hp.one_lt
  have hroot : ∀ s : Q, s ^ p = s → s ∈ f.roots.toFinset := by
    intro s hs
    rw [Multiset.mem_toFinset, mem_roots hf0]
    simp [f, IsRoot, hs]
  have hsub : Finset.image ι Finset.univ ⊆ f.roots.toFinset := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    exact hroot _ (by rw [← map_pow, ZMod.pow_card])
  have hcard : f.roots.toFinset.card ≤ (Finset.image ι Finset.univ).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' f).trans hdeg.le)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have := hroot t ht
  rw [← heq] at this
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp this
  exact ⟨i.val, by rw [← map_natCast ι, ZMod.natCast_zmod_val]⟩

/-- At a prime that does not split, `t ↦ t ^ p` on `𝓞 F/𝔭𝓞 F` is complex conjugation. -/
theorem TE_frob (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (h : CMData F0 F a) (hC : ConjF F0 F a) (p : ℕ)
    (hp : p.Prime) (ρ0 : 𝓞 F0 →+* ZMod p) (hns : ¬ SplitsAt F0 F p ρ0) (x y : 𝓞 F)
    (hxy : ∀ φ : F →+* ℂ, φ (y : F) = star (φ (x : F))) :
    Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) y =
      Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) x ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hG, c, hc, -, -, hall⟩ := hC
  have hm := TE_isMaximal F0 F h.deg p hp ρ0 hns
  have hchar : CharP (𝓞 F ⧸ ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)))) p :=
    TE_charP F0 F h.deg p hp ρ0 hns
  have := hm.isPrime
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hyc : algebraMap (𝓞 F) F y = c (algebraMap (𝓞 F) F x) :=
    φ.injective (by rw [hc]; exact hxy φ)
  have hcc : c (algebraMap (𝓞 F) F y) = algebraMap (𝓞 F) F x :=
    φ.injective (by rw [hc]; exact (congrArg star (hxy φ)).trans (star_star _))
  obtain ⟨s, hs⟩ := TE_descend F0 F hG c hall (x + y)
    (by rw [map_add, map_add, hcc, ← hyc, add_comm])
  obtain ⟨n, hn⟩ := TE_descend F0 F hG c hall (x * y)
    (by rw [map_mul, map_mul, hcc, ← hyc, mul_comm])
  generalize hI : ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) = I at *
  generalize hX : Ideal.Quotient.mk I x = X
  generalize hY : Ideal.Quotient.mk I y = Y
  have hS : (X + Y) ^ p = X + Y := by
    have := TE_base_pow F0 F p ρ0 s
    rwa [hs, map_add, hI, hX, hY] at this
  have hN : (X * Y) ^ p = X * Y := by
    have := TE_base_pow F0 F p ρ0 n
    rwa [hn, map_mul, hI, hX, hY] at this
  have hq : (X ^ p - X) * (X ^ p - Y) = 0 := by
    have h0 : X ^ 2 - (X + Y) * X + X * Y = 0 := by ring
    have h1 : (X ^ 2 - (X + Y) * X + X * Y) ^ p = 0 := by rw [h0, zero_pow hp.ne_zero]
    rw [add_pow_char, sub_pow_char, mul_pow, hS, hN] at h1
    linear_combination h1
  rcases mul_eq_zero.mp hq with h1 | h1
  · have hXp : X ^ p = X := sub_eq_zero.mp h1
    obtain ⟨m, hm'⟩ := TE_nat_of_pow p X hXp
    have hxm : x - (m : 𝓞 F) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_natCast, hX]
      exact sub_eq_zero.mpr hm'
    let cR : 𝓞 F →+* 𝓞 F := RingOfIntegers.mapRingHom (c : F →+* F)
    have hcomp : cR.comp (algebraMap (𝓞 F0) (𝓞 F)) = algebraMap (𝓞 F0) (𝓞 F) := by
      ext z
      exact c.commutes (algebraMap (𝓞 F0) F0 z)
    have hIc : I.map cR ≤ I := by
      rw [← hI, Ideal.map_map, hcomp]
    have hym : y - (m : 𝓞 F) ∈ I := by
      have h3 := hIc (Ideal.mem_map_of_mem cR hxm)
      have e : cR (x - (m : 𝓞 F)) = y - (m : 𝓞 F) := by
        rw [map_sub, map_natCast]
        congr 1
        exact RingOfIntegers.ext hyc.symm
      rwa [e] at h3
    have hY' : Y = (m : 𝓞 F ⧸ I) := by
      have h3 := Ideal.Quotient.eq_zero_iff_mem.mpr hym
      rw [map_sub, map_natCast, hY] at h3
      exact sub_eq_zero.mp h3
    rw [hXp, hY', hm']
  · exact (sub_eq_zero.mp h1).symm

/-- The residue of `a` in `𝓞 F/𝔭𝓞 F` does not depend on the representation `a = u / v`. -/
theorem TE_resQ_spec (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (p : ℕ) (ρ0 : 𝓞 F0 →+* ZMod p) (u v : 𝓞 F)
    (huv : (v : F) * a = (u : F))
    (hv : IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v)) :
    resQ F0 F a p ρ0 =
      Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u *
        Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v) := by
  have h : ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧
      IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v) := ⟨u, v, huv, hv⟩
  rw [resQ, dif_pos h]
  have h12 := h.choose_spec.choose_spec
  generalize h.choose_spec.choose = v' at h12 ⊢
  generalize h.choose = u' at h12 ⊢
  obtain ⟨h1, h2⟩ := h12
  have e : u' * v = u * v' := by
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul] at h1 huv ⊢
    linear_combination (-(algebraMap (𝓞 F) F v)) * h1 + (algebraMap (𝓞 F) F v') * huv
  have e2 := congrArg (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)))) e
  rw [map_mul, map_mul] at e2
  have i1 := Ring.mul_inverse_cancel _ hv
  have i2 := Ring.mul_inverse_cancel _ h2
  linear_combination
    (Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v) *
        Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v')) * e2 -
      (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u' *
        Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v')) * i1 +
      (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u *
        Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v)) * i2

/-- Piece `InertLemmas`: at a prime `𝔭` of degree one of `F0` above `p > B ≥ c` that does not split
in `F`, `𝓞 F/𝔭𝓞 F` is a field in which `t ↦ t ^ p` is complex conjugation, and the residue of `a`
has order dividing `p + 1`. -/
theorem inertLemmas (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (h : CMData F0 F a) (hC : ConjF F0 F a) (c : ℕ)
    (hc : Clears F a c) : ∀ B : ℕ, c ≤ B → InertLemmas F0 F a B := by
  intro B hcB p hp hBp ρ0 hns
  have : Fact p.Prime := ⟨hp⟩
  have hm := TE_isMaximal F0 F h.deg p hp ρ0 hns
  have hchar : CharP (Quo F0 F p ρ0) p := TE_charP F0 F h.deg p hp ρ0 hns
  have hfrob := TE_frob F0 F a h hC p hp ρ0 hns
  obtain ⟨hc0, hca, hca'⟩ := hc
  have hpc : ¬ p ∣ c := fun hd => by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hd
    omega
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
    simpa using h.norm φ
  let u : 𝓞 F := ⟨(c : F) * a, hca⟩
  let w : 𝓞 F := ⟨(c : F) * a⁻¹, hca'⟩
  have huw : u * w = (c : 𝓞 F) * (c : 𝓞 F) := by
    apply RingOfIntegers.coe_injective
    rw [map_mul, map_mul, map_natCast]
    show (c : F) * a * ((c : F) * a⁻¹) = (c : F) * (c : F)
    field_simp
  have hwu : Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) w =
      Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u ^ p := by
    refine hfrob u w (fun φ => ?_)
    obtain ⟨-, cc, hcc, -, hcca, -⟩ := hC
    show φ ((c : F) * a⁻¹) = star (φ ((c : F) * a))
    rw [map_mul, map_mul, star_mul', map_natCast, star_natCast, ← hcca, hcc]
  have hcu : IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) (c : 𝓞 F)) := by
    rw [map_natCast]
    have hz : IsUnit (c : ZMod p) := by
      rw [isUnit_iff_ne_zero]
      intro h0
      exact hpc ((ZMod.natCast_eq_zero_iff c p).mp h0)
    have := hz.map (ZMod.castHom (dvd_refl p) (Quo F0 F p ρ0))
    rwa [map_natCast] at this
  have hcp : (c : Quo F0 F p ρ0) ^ p = c := by
    have := congrArg (ZMod.castHom (dvd_refl p) (Quo F0 F p ρ0)) (ZMod.pow_card (c : ZMod p))
    rwa [map_pow, map_natCast] at this
  have hres : resQ F0 F a p ρ0 =
      Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u *
        Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) (c : 𝓞 F)) :=
    TE_resQ_spec F0 F a p ρ0 u (c : 𝓞 F) (by
      show algebraMap (𝓞 F) F (c : 𝓞 F) * a = (c : F) * a
      rw [map_natCast]) hcu
  have hpow : resQ F0 F a p ρ0 ^ (p + 1) = 1 := by
    have e1 : Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u ^ (p + 1) =
        (c : Quo F0 F p ρ0) * c := by
      rw [pow_succ, ← hwu, mul_comm, ← map_mul, huw, map_mul, map_natCast]
    have i1 := Ring.mul_inverse_cancel _ hcu
    rw [map_natCast] at i1
    rw [hres, mul_pow, e1, map_natCast]
    calc (c : Quo F0 F p ρ0) * c * Ring.inverse (c : Quo F0 F p ρ0) ^ (p + 1)
        = ((c : Quo F0 F p ρ0) * Ring.inverse (c : Quo F0 F p ρ0)) ^ (p + 1) := by
          rw [mul_pow, pow_succ (c : Quo F0 F p ρ0), hcp]
      _ = 1 := by rw [i1, one_pow]
  have hod : orderOf (resQ F0 F a p ρ0) ∣ p + 1 := orderOf_dvd_of_pow_eq_one hpow
  refine ⟨(Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hm, hfrob, hpow,
    Nat.div_dvd_of_dvd hod, fun k hk => ?_⟩
  rw [tidx, CR_dvd_div (p + 1) _ k hod (by omega) hk, orderOf_dvd_iff_pow_eq_one]

end CMArtin

#print axioms CMArtin.TE_card
#print axioms CMArtin.TE_isMaximal
#print axioms CMArtin.TE_frob
#print axioms CMArtin.TE_resQ_spec
#print axioms CMArtin.inertLemmas
