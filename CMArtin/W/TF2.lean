/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Part TF2, stage 3: `CMArtin.fibreMOnlyIf`.  A prime of degree one of `M_k = MKum F0 F a k` above
the prime `ρ0` of degree one of `F0` forces: `ρ0` splits in `F` and `k ∣ idx` at a prime above it, or
`ρ0` is inert in `F` and `k ∣ tidx`.
-/
import CMArtin.W.TF2A

open NumberField Polynomial

namespace CMArtin

theorem fibreMOnlyIf (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (h : CMData F0 F a) (hC : ConjF F0 F a) (hK : KumConj0 F0 F a)
    (c : ℕ) (hc : Clears F a c) (hI : ∀ B : ℕ, c ≤ B → InertLemmas F0 F a B) :
    ∃ B₀ : ℕ, c ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B → FibreMOnlyIf F0 F a B := by
  have ha : a ≠ 0 := by
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    rintro rfl
    have h0 := h.norm φ
    rw [map_zero, norm_zero] at h0
    exact zero_ne_one h0
  have : FiniteDimensional F0 F := Module.finite_of_finrank_pos (by rw [h.deg]; norm_num)
  obtain ⟨δ, d, hd, hd0, hδ⟩ := TF2_delta F0 F a hC
  refine ⟨max c (max 2 (Algebra.norm ℤ d).natAbs), le_max_left _ _, ?_⟩
  intro B hB k p hk hp hBp hpk ρ0 hne
  obtain ⟨⟨ρM, hρM⟩⟩ := hne
  have : Fact p.Prime := ⟨hp⟩
  have hcB : c ≤ B := le_trans (le_max_left _ _) hB
  have h2B : 2 ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB
  have hnB : (Algebra.norm ℤ d).natAbs ≤ B :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB
  have hpc : ¬ p ∣ c := fun hdiv => by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hc.1) hdiv
    omega
  have hpck : ¬ p ∣ c * k := fun hdiv => (hp.dvd_mul.mp hdiv).elim hpc hpk
  have hpcZ : (c : ZMod p) ≠ 0 := fun h0 => hpc ((ZMod.natCast_eq_zero_iff c p).mp h0)
  have hpkZ : (k : ZMod p) ≠ 0 := fun h0 => hpk ((ZMod.natCast_eq_zero_iff k p).mp h0)
  have hρd : ρ0 d ≠ 0 := by
    intro h0
    have hdiv := CO_dvd_norm F0 p ρ0 d h0
    have hn0 : (Algebra.norm ℤ d).natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero, Algebra.norm_ne_zero_iff]
      exact hd0
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdiv
    omega
  obtain ⟨hgalK, cK, hcK, -, -, hMK⟩ := hK k hk
  have := hgalK
  have : FiniteDimensional F0 (Kum F a k) := Module.Finite.trans F (Kum F a k)
  -- a prime of `𝓞 K` above the kernel of `ρM`
  have := RingHom.ker_isPrime ρM
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker ρM)
    (⊥ : Ideal (𝓞 (Kum F a k))) (by simp [← RingHom.ker_eq_comap_bot])
  have := hQp
  have hpQ : (p : 𝓞 (Kum F a k)) ∈ Q := by
    have h1 : (p : 𝓞 (MKum F0 F a k)) ∈ RingHom.ker ρM := by
      rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    rw [← hQ, Ideal.under_def, Ideal.mem_comap, map_natCast] at h1
    exact h1
  have hQbot : Q ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at hpQ
    exact hp.ne_zero (Nat.cast_eq_zero.mp hpQ)
  have : Finite (𝓞 (Kum F a k) ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQbot
  have hsurj : Function.Surjective ρM := fun y => by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective y
    exact ⟨n, map_natCast ρM n⟩
  have hcard : Nat.card (𝓞 (MKum F0 F a k) ⧸ Q.under (𝓞 (MKum F0 F a k))) = p := by
    rw [hQ, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv, Nat.card_zmod]
  obtain ⟨σ, hσ⟩ := CF2_frob (MKum F0 F a k) (Kum F a k) Q
  rw [hcard] at hσ
  have : CharP (𝓞 (Kum F a k) ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).2
    (by rw [← map_natCast (Ideal.Quotient.mk Q)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hpQ)
  have hπ : (Ideal.Quotient.mk Q).comp (algebraMap (𝓞 (MKum F0 F a k)) (𝓞 (Kum F a k))) =
      (ZMod.castHom (dvd_refl p) (𝓞 (Kum F a k) ⧸ Q)).comp ρM := by
    apply CF2_factor
    intro x hx
    rw [← hQ, Ideal.under_def, Ideal.mem_comap] at hx
    rw [RingHom.mem_ker, RingHom.comp_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hπ0 : (Ideal.Quotient.mk Q).comp (algebraMap (𝓞 F0) (𝓞 (Kum F a k))) =
      (ZMod.castHom (dvd_refl p) (𝓞 (Kum F a k) ⧸ Q)).comp ρ0 := by
    rw [IsScalarTower.algebraMap_eq (𝓞 F0) (𝓞 (MKum F0 F a k)) (𝓞 (Kum F a k)),
      ← RingHom.comp_assoc, hπ, RingHom.comp_assoc, hρM]
  have hσ' : ∀ x : 𝓞 (Kum F a k), ∃ y : 𝓞 (Kum F a k),
      algebraMap (𝓞 (Kum F a k)) (Kum F a k) y = σ (algebraMap (𝓞 (Kum F a k)) (Kum F a k) x) ∧
        Ideal.Quotient.mk Q y = Ideal.Quotient.mk Q x ^ p := by
    intro x
    obtain ⟨y, hy, hyQ⟩ := hσ x
    exact ⟨y, hy, by rw [← map_pow]; exact Ideal.Quotient.eq.mpr hyQ⟩
  rcases TF2_gal F0 F a k cK hcK hMK σ with h1 | h1
  · -- the Frobenius element is trivial: a prime of degree one of `K`
    left
    refine TF2_split_case F0 F a ha c hc k p hk hpck ρ0 (Ideal.Quotient.mk Q)
      Ideal.Quotient.mk_surjective (ZMod.castHom (dvd_refl p) (𝓞 (Kum F a k) ⧸ Q)) hπ0 ?_
    intro x
    obtain ⟨y, hy, hyQ⟩ := hσ' x
    rw [h1] at hy
    rw [← hyQ, IsFractionRing.injective (𝓞 (Kum F a k)) (Kum F a k) hy]
  · -- the Frobenius element is complex conjugation
    right
    have hσc : ∀ x : 𝓞 (Kum F a k), ∃ y : 𝓞 (Kum F a k),
        algebraMap (𝓞 (Kum F a k)) (Kum F a k) y =
          cK (algebraMap (𝓞 (Kum F a k)) (Kum F a k) x) ∧
          Ideal.Quotient.mk Q y = Ideal.Quotient.mk Q x ^ p := by
      intro x
      obtain ⟨y, hy, hyQ⟩ := hσ' x
      exact ⟨y, by rw [hy, h1], hyQ⟩
    have hns : ¬ SplitsAt F0 F p ρ0 :=
      TF2_not_split F0 F a k p (by omega) ρ0 (Ideal.Quotient.mk Q)
        (ZMod.castHom (dvd_refl p) (𝓞 (Kum F a k) ⧸ Q)) hπ0 cK hcK hσc δ d hd hδ hρd
    obtain ⟨hfield, -, -, -, hkt⟩ := hI B hcB p hp hBp ρ0 hns
    obtain ⟨w, ζ, hw, hζ, -⟩ := kumRoots F a ha k hk
    obtain ⟨W, Z, u, u', hWm, hZm, hZ, hu, hu', hKK⟩ :=
      CF2_setup F (Kum F a k) a c k hk hc w ζ hw hζ
    have hπk : Ideal.Quotient.mk Q (k : 𝓞 (Kum F a k)) ≠ 0 := by
      rw [map_natCast, ← map_natCast (ZMod.castHom (dvd_refl p) (𝓞 (Kum F a k) ⧸ Q))]
      exact (_root_.map_ne_zero (ZMod.castHom (dvd_refl p) (𝓞 (Kum F a k) ⧸ Q))).mpr hpkZ
    have hkp1 : k ∣ p + 1 := TF2_dvd_succ k p hk (Ideal.Quotient.mk Q) hπk cK hcK hσc Z hZ
    obtain ⟨m, hm⟩ := hkp1
    have hU := TF2_pow_u F (Kum F a k) a h.norm c k p m hk hpcZ hm (Ideal.Quotient.mk Q)
      (ZMod.castHom (dvd_refl p) (𝓞 (Kum F a k) ⧸ Q)) cK hcK hσc w hw W
      (algebraMap (𝓞 F) (𝓞 (Kum F a k)) u) hWm hKK
    have hres := TF2_resQ_pow F0 F a c k p m hpcZ ρ0 hfield (Ideal.Quotient.mk Q)
      (ZMod.castHom (dvd_refl p) (𝓞 (Kum F a k) ⧸ Q)) hπ0 u hu hU
    refine ⟨hns, (hkt k hk).mpr ⟨⟨m, hm⟩, ?_⟩⟩
    rw [hm, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hk)]
    exact hres

end CMArtin

#print axioms CMArtin.fibreMOnlyIf
