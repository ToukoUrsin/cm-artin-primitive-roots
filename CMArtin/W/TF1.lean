/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Part TF1, stage 3: `CMArtin.fibreMIf`.  A prime `ρ0` of degree one of `F0` above `p > B`, `p ∤ k`, that is split
in `F` with `k ∣ idx`, or inert with `k ∣ tidx`, has a prime of degree one of `M_k` above it.
-/
import CMArtin.W.TF1B
import CMArtin.W.FN
import CMArtin.W.KUM

open NumberField Polynomial

namespace CMArtin

theorem fibreMIf (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (h : CMData F0 F a) (hC : ConjF F0 F a) (hK : KumConj0 F0 F a)
    (c : ℕ) (hc : Clears F a c) (hI : ∀ B : ℕ, c ≤ B → InertLemmas F0 F a B) :
    ∃ B₀ : ℕ, c ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B → FibreMIf F0 F a B := by
  obtain ⟨hGal, cF, hcF, hcF1, hcFa, hcF2⟩ := hC
  have ha : a ≠ 0 := by
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    rintro rfl
    have h0 := h.norm φ
    rw [map_zero, norm_zero] at h0
    exact zero_ne_one h0
  obtain ⟨d, e, n, hn0, hd, hn⟩ := TF1_delta F0 F cF hcF hcF1
  refine ⟨max c n, le_max_left _ _, fun B hB k p hk hp hBp hpk ρ0 hcase => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hcB : c ≤ B := le_trans (le_max_left _ _) hB
  have hnB : n ≤ B := le_trans (le_max_right _ _) hB
  have hcp : ¬ p ∣ c := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hc.1) (by omega)
  have hnp : ¬ p ∣ n := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn0) (by omega)
  have hpc' : (c : ZMod p) ≠ 0 := fun h0 => hcp ((ZMod.natCast_eq_zero_iff c p).mp h0)
  have hpk' : (k : ZMod p) ≠ 0 := fun h0 => hpk ((ZMod.natCast_eq_zero_iff k p).mp h0)
  have hpn' : (n : ZMod p) ≠ 0 := fun h0 => hnp ((ZMod.natCast_eq_zero_iff n p).mp h0)
  rcases hcase with ⟨ρ, hρ, hkidx⟩ | ⟨hns, hkt⟩
  · -- split case: stage 2
    have hidx := (idxLemmas F a ha c hc p hp hcp ρ).2.2 k hk
    have hck : ¬ p ∣ c * k := fun hdv => (hp.dvd_mul.mp hdv).elim hcp hpk
    obtain ⟨⟨ρK, hρK⟩⟩ := (fibreNonempty F a ha c hc (kumGalois F a) (kumRoots F a ha) k p hk hp
      hck ρ).mpr (hidx.mp hkidx)
    refine ⟨⟨ρK.comp (algebraMap (𝓞 (MKum F0 F a k)) (𝓞 (Kum F a k))), ?_⟩⟩
    rw [← hρ, ← hρK]
    ext x
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply (𝓞 F0) (𝓞 (MKum F0 F a k)) (𝓞 (Kum F a k)),
      ← IsScalarTower.algebraMap_apply (𝓞 F0) (𝓞 F) (𝓞 (Kum F a k))]
  · -- inert case
    obtain ⟨-, hconj, -, -, hkiff⟩ := hI B hcB p hp hBp ρ0 hns
    obtain ⟨hkp1, hresm⟩ := (hkiff k hk).mp hkt
    obtain ⟨m, hm⟩ := hkp1
    rw [hm, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hk)] at hresm
    obtain ⟨hGalK, cK, hcK, -, -, hcKM⟩ := hK k hk
    obtain ⟨w, ζ, hw, hζ, htop⟩ := kumRoots F a ha k hk
    obtain ⟨W, Z, u, u', hWm, hZm, hZ, hu, hu', hKK⟩ :=
      CF2_setup F (Kum F a k) a c k hk hc w ζ hw hζ
    -- `c` is a unit modulo `𝔭𝓞 F`
    have hpQ : ((p : ℕ) : Quo F0 F p ρ0) = 0 := by
      have h1 : (p : 𝓞 F0) ∈ RingHom.ker ρ0 := by
        rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
      have h2 := Ideal.mem_map_of_mem (algebraMap (𝓞 F0) (𝓞 F)) h1
      rw [map_natCast] at h2
      rw [← map_natCast (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))))]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h2
    have hcunit : IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)))
        (c : 𝓞 F)) := by
      rw [map_natCast]
      exact TF1_unit p c hcp hpQ
    have hmul := TF1_resQ_mul F0 F a p ρ0 u (c : 𝓞 F)
      (by rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_natCast, hu])
      hcunit
    have hum : Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u ^ m =
        Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) (c : 𝓞 F) ^ m := by
      rw [← hmul, mul_pow, hresm, one_mul]
    -- complex conjugation on `K`
    have hcKF : ∀ x : F, cK (algebraMap F (Kum F a k) x) = algebraMap F (Kum F a k) (cF x) := by
      intro x
      obtain ⟨φ⟩ := (inferInstance : Nonempty (Kum F a k →+* ℂ))
      apply φ.injective
      rw [hcK]
      exact (hcF x (φ.comp (algebraMap F (Kum F a k)))).symm
    have hcKζ : cK ζ = ζ⁻¹ := TF1_conj_inv cK hcK ζ fun φ =>
      Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ.pow_eq_one, map_one]) hk
    have hcKw : cK w = w⁻¹ := TF1_conj_inv cK hcK w fun φ => by
      have h2 : ‖φ w‖ ^ k = 1 := by
        rw [← norm_pow, ← map_pow, hw]
        exact h.norm (φ.comp (algebraMap F (Kum F a k)))
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk).mp h2
    have : Normal F0 F := hGal.to_normal
    obtain ⟨ρM, hρM⟩ := TF1_inert F0 F (Kum F a k) (MKum F0 F a k) a ha c k p hk hpc' hpk' w ζ hw
      hζ htop W Z u hWm hZm hZ hKK cF hcFa hcF2 cK hcKF hcKζ hcKw (fun x hx => (hcKM x).mp hx)
      m hm ρ0
      (fun x y hxy => hconj x y fun φ => by
        rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, hxy, hcF])
      hum d e n hd hn hpn'
    exact ⟨⟨ρM, hρM⟩⟩

end CMArtin

#print axioms CMArtin.fibreMIf
