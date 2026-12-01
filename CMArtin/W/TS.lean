/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, torus form, part TS: the split primes (pieces SplitLemmas, SplitHalf).  Above a prime of
degree one of F0 that splits in F there are exactly two primes of degree one of F, ρ and ρ ∘ c
(c complex conjugation), and the index of a is the same at both.
-/
import CMArtin.InterfacesT
import CMArtin.W.RES
import CMArtin.W.ORD
import CMArtin.W.FC

open Finset Polynomial NumberField

namespace CMArtin

/-- The split lemmas from an automorphism σ of F over F0 with Gal(F/F0) = {1, σ}, σ ≠ 1,
σ a = a⁻¹. -/
theorem TS_core (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F] [Algebra F0 F]
    (a : F) (hG : IsGalois F0 F) (σ : F ≃ₐ[F0] F) (hσ1 : σ ≠ 1) (hσa : σ a = a⁻¹)
    (hall : ∀ τ : F ≃ₐ[F0] F, τ = 1 ∨ τ = σ) (c : ℕ) (hc : Clears F a c) :
    ∃ B₀ : ℕ, c ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B → SplitLemmas F0 F a B := by
  classical
  have hinv : ∀ x : F, σ (σ x) = x := by
    intro x
    have h2 : σ * σ = 1 := by
      rcases hall (σ * σ) with h | h
      · exact h
      · exact absurd (mul_left_cancel (a := σ) (b := σ) (c := 1) (by rw [h, mul_one])) hσ1
    have := congrArg (fun τ : F ≃ₐ[F0] F => τ x) h2
    simpa using this
  obtain ⟨cc, hcc⟩ : ∃ cc : 𝓞 F →+* 𝓞 F, ∀ x : 𝓞 F, ((cc x : 𝓞 F) : F) = σ (x : F) :=
    ⟨RingOfIntegers.mapRingHom (σ : F →+* F), fun x => rfl⟩
  have hext : ∀ x y : 𝓞 F, (x : F) = (y : F) → x = y := fun x y h =>
    RingOfIntegers.coe_injective h
  have hccinv : ∀ x : 𝓞 F, cc (cc x) = x := fun x =>
    hext _ _ (by rw [hcc, hcc, hinv])
  have halg : ∀ z : 𝓞 F0, ((algebraMap (𝓞 F0) (𝓞 F) z : 𝓞 F) : F) = algebraMap F0 F (z : F0) :=
    fun z => rfl
  have hccalg : ∀ z : 𝓞 F0, cc (algebraMap (𝓞 F0) (𝓞 F) z) = algebraMap (𝓞 F0) (𝓞 F) z := fun z =>
    hext _ _ (by rw [hcc, halg, σ.commutes])
  -- the elements fixed by conjugation come from 𝓞 F0
  have hfix : ∀ y : 𝓞 F, cc y = y → ∃ y0 : 𝓞 F0, algebraMap (𝓞 F0) (𝓞 F) y0 = y := by
    intro y hy
    have hy' : σ (y : F) = (y : F) := by rw [← hcc, hy]
    have hmem : (y : F) ∈ Set.range (algebraMap F0 F) := by
      rw [IsGalois.mem_range_algebraMap_iff_fixed]
      intro τ
      rcases hall τ with h | h
      · rw [h]; rfl
      · rw [h]; exact hy'
    obtain ⟨z, hz⟩ := hmem
    have hzint : IsIntegral ℤ z := by
      have h1 : IsIntegral ℤ (algebraMap F0 F z) := by
        rw [hz]; exact RingOfIntegers.isIntegral_coe y
      exact isIntegral_algebraMap_iff.1 h1
    exact ⟨⟨z, hzint⟩, hext _ _ hz⟩
  -- δ with cc δ = -δ, δ ≠ 0
  obtain ⟨y, hy⟩ : ∃ y : F, σ y ≠ y := by
    by_contra hcon
    push Not at hcon
    exact hσ1 (AlgEquiv.ext hcon)
  obtain ⟨n, hn0, hnint⟩ := CR_exists_nat_multiple F y
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 F, (x : F) = (n : F) * y := ⟨⟨_, hnint⟩, rfl⟩
  have hccx : cc x ≠ x := by
    intro h
    have h1 := congrArg (fun t : 𝓞 F => (t : F)) h
    simp only [hcc, hx, map_mul, map_natCast] at h1
    exact hy (mul_left_cancel₀ (Nat.cast_ne_zero.2 hn0) h1)
  obtain ⟨δ, hδ⟩ : ∃ δ : 𝓞 F, δ = x - cc x := ⟨_, rfl⟩
  have hδ0 : δ ≠ 0 := by rw [hδ]; exact sub_ne_zero.2 (Ne.symm hccx)
  have hccδ : cc δ = -δ := by rw [hδ, map_sub, hccinv]; ring
  have hδδ : δ + δ ≠ 0 := fun h => hδ0 (add_self_eq_zero.1 h)
  have hN0 : (Algebra.norm ℤ (δ + δ)).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hδδ)
  refine ⟨max c (Algebra.norm ℤ (δ + δ)).natAbs, le_max_left _ _, fun B hB p hp hBp ρ => ?_⟩
  have : Fact p.Prime := Fact.mk hp
  have hcB : c ≤ B := (le_max_left _ _).trans hB
  have hNB : (Algebra.norm ℤ (δ + δ)).natAbs ≤ B := (le_max_right _ _).trans hB
  refine ⟨ρ.comp cc, ?_, ?_, ?_, ?_⟩
  · -- ρ ∘ cc ≠ ρ
    intro h
    have h1 : ρ (cc δ) = ρ δ := congrArg (fun f : 𝓞 F →+* ZMod p => f δ) h
    rw [hccδ, map_neg] at h1
    have h2 : ρ (δ + δ) = 0 := by rw [map_add]; linear_combination -h1
    have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) (CO_dvd_norm F p ρ _ h2)
    omega
  · -- the same restriction to 𝓞 F0
    ext z
    simp only [RingHom.comp_apply, hccalg]
  · -- only two
    intro ρ'' hρ''
    have hres : ∀ y : 𝓞 F, cc y = y → ρ'' y = ρ y := by
      intro y hy
      obtain ⟨y0, rfl⟩ := hfix y hy
      exact congrArg (fun f : 𝓞 F0 →+* ZMod p => f y0) hρ''
    have hquad : ∀ x : 𝓞 F, ρ'' x = ρ x ∨ ρ'' x = ρ (cc x) := by
      intro x
      have hs : cc (x + cc x) = x + cc x := by rw [map_add, hccinv]; ring
      have hn : cc (x * cc x) = x * cc x := by rw [map_mul, hccinv]; ring
      have e : x * x - (x + cc x) * x + x * cc x = 0 := by ring
      have h1 := congrArg ρ'' e
      rw [map_add, map_sub, map_mul, map_mul, hres _ hs, hres _ hn, map_add, map_mul,
        map_zero] at h1
      have h2 : (ρ'' x - ρ x) * (ρ'' x - ρ (cc x)) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h2 with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (sub_eq_zero.1 h)
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx⟩ : ∃ x : 𝓞 F, ρ'' x ≠ ρ x := by
      by_contra h; push Not at h; exact hcon.1 (RingHom.ext h)
    obtain ⟨y, hy⟩ : ∃ y : 𝓞 F, ρ'' y ≠ ρ (cc y) := by
      by_contra h; push Not at h; exact hcon.2 (RingHom.ext h)
    have hx' : ρ'' x = ρ (cc x) := (hquad x).resolve_left hx
    have hy' : ρ'' y = ρ y := (hquad y).resolve_right hy
    rcases hquad (x + y) with h | h
    · rw [map_add, map_add, hy'] at h
      exact hx (add_right_cancel h)
    · rw [map_add, map_add, map_add, hx'] at h
      exact hy (add_left_cancel h)
  · -- the same index
    obtain ⟨hc0, hca, hca'⟩ := hc
    have hpc : ¬ p ∣ c := fun h => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) h
      omega
    have hcp : (c : ZMod p) ≠ 0 := fun h => hpc ((ZMod.natCast_eq_zero_iff c p).mp h)
    obtain ⟨u, hu⟩ : ∃ u : 𝓞 F, (u : F) = (c : F) * a := ⟨⟨_, hca⟩, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : 𝓞 F, (w : F) = (c : F) * a⁻¹ := ⟨⟨_, hca'⟩, rfl⟩
    have hcu : cc u = w := hext _ _ (by
      rw [hcc, hu, hw, map_mul, map_natCast, hσa])
    have r1 := clears_res F a c ⟨hc0, hca, hca'⟩ p hp hpc ρ u hu
    have r2 := clears_res F a c ⟨hc0, hca, hca'⟩ p hp hpc (ρ.comp cc) u hu
    rw [RingHom.comp_apply, hcu] at r2
    by_cases ha0 : a = 0
    · have huw0 : u = w := hext _ _ (by rw [hu, hw, ha0, inv_zero])
      unfold idx
      rw [r1, r2, huw0]
    have hcF : ((c : 𝓞 F) : F) = (c : F) := map_natCast (algebraMap (𝓞 F) F) c
    have hmulF : ∀ s t : 𝓞 F, ((s * t : 𝓞 F) : F) = (s : F) * (t : F) := fun s t =>
      map_mul (algebraMap (𝓞 F) F) s t
    have huw : u * w = (c : 𝓞 F) * (c : 𝓞 F) := hext _ _ (by
      rw [hmulF, hmulF, hcF, hu, hw]
      field_simp)
    have hρ : ρ u * ρ w = (c : ZMod p) * (c : ZMod p) := by
      rw [← map_mul, huw, map_mul, map_natCast]
    have hinvres : res F a p (ρ.comp cc) = (res F a p ρ)⁻¹ := by
      symm
      apply inv_eq_of_mul_eq_one_right
      rw [r1, r2]
      have : ρ u * (c : ZMod p)⁻¹ * (ρ w * (c : ZMod p)⁻¹) =
          (ρ u * ρ w) * ((c : ZMod p)⁻¹ * (c : ZMod p)⁻¹) := by ring
      rw [this, hρ]
      field_simp
    have hord : orderOf (res F a p ρ)⁻¹ = orderOf (res F a p ρ) := by
      rw [orderOf_eq_orderOf_iff]
      intro n
      rw [inv_pow, inv_eq_one]
    unfold idx
    rw [hinvres, hord]

set_option linter.unusedVariables false in
/-- Piece SplitLemmas. -/
theorem splitLemmas (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (h : CMData F0 F a) (hC : ConjF F0 F a) (c : ℕ) (hc : Clears F a c) :
    ∃ B₀ : ℕ, c ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B → SplitLemmas F0 F a B := by
  obtain ⟨hG, σ, -, hσ1, hσa, hall⟩ := hC
  exact TS_core F0 F a hG σ hσ1 hσa hall c hc

/-- Piece SplitHalf. -/
theorem splitHalf (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (B : ℕ) (hS : SplitLemmas F0 F a B) (hfin : HomFinite) :
    SplitHalf F0 F a B := by
  classical
  intro P p hp hBp
  have : Finite (𝓞 F →+* ZMod p) := hfin F p hp
  have : Finite (𝓞 F0 →+* ZMod p) := hfin F0 p hp
  let _ : Fintype {ρ0 : 𝓞 F0 →+* ZMod p //
      ∃ ρ : 𝓞 F →+* ZMod p, ρ.comp (algebraMap (𝓞 F0) (𝓞 F)) = ρ0 ∧ P (idx F a p ρ)} :=
    Fintype.ofFinite _
  let f : {ρ : 𝓞 F →+* ZMod p // P (idx F a p ρ)} → {ρ0 : 𝓞 F0 →+* ZMod p //
      ∃ ρ : 𝓞 F →+* ZMod p, ρ.comp (algebraMap (𝓞 F0) (𝓞 F)) = ρ0 ∧ P (idx F a p ρ)} :=
    fun ρ => ⟨ρ.1.comp (algebraMap (𝓞 F0) (𝓞 F)), ρ.1, rfl, ρ.2⟩
  have h2 : ∀ t, Nat.card {x // f x = t} = 2 := by
    rintro ⟨ρ0, ρ, hρ, hP⟩
    obtain ⟨ρ', hne, hres, honly, hidx⟩ := hS p hp hBp ρ
    rw [Nat.card_eq_two_iff]
    refine ⟨⟨⟨ρ, hP⟩, Subtype.ext hρ⟩, ⟨⟨ρ', by rw [hidx]; exact hP⟩,
      Subtype.ext (hres.trans hρ)⟩, ?_, ?_⟩
    · intro h
      exact hne (congrArg (fun x => x.1.1) h).symm
    · ext ⟨⟨ρ'', hP''⟩, hx⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      have h1 : ρ''.comp (algebraMap (𝓞 F0) (𝓞 F)) = ρ.comp (algebraMap (𝓞 F0) (𝓞 F)) := by
        rw [hρ]; exact congrArg Subtype.val hx
      rcases honly ρ'' h1 with h | h
      · left; exact Subtype.ext (Subtype.ext h)
      · right; exact Subtype.ext (Subtype.ext h)
  rw [CF3_card_eq_sum_fibres f, Finset.sum_congr rfl fun t _ => h2 t, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

end CMArtin

#print axioms CMArtin.splitLemmas
#print axioms CMArtin.splitHalf
