/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, torus form, part TG (stage 3): piece `MFree`.  For `p` large, `p ∤ k`, the group
`Aut(M_k/F0)` acts freely on the primes of degree one of `M_k = MKum F0 F a k` above `p`.
-/
import Mathlib
import CMArtin.InterfacesT
import CMArtin.W.KUM
import CMArtin.W.DEG
import CMArtin.W.TGA
import CMArtin.W.TGB

open NumberField Polynomial

namespace CMArtin

theorem mFree (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F] [Algebra F0 F]
    (a : F) (h : CMData F0 F a) (hC : ConjF F0 F a) (hK : KumConj0 F0 F a)
    (c : ℕ) (hc : Clears F a c) :
    ∃ B₀ : ℕ, c ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B → MFree F0 F a B := by
  have ha0 : a ≠ 0 := CG_ne_zero F a h.norm
  obtain ⟨hGalF, cF, -, -, hcFa, hcFall⟩ := hC
  have hc0 : (c : F) ≠ 0 := Nat.cast_ne_zero.mpr hc.1
  -- `δ = c a - c a⁻¹`
  obtain ⟨u, hu⟩ : ∃ u : 𝓞 F, algebraMap (𝓞 F) F u = c * a := ⟨⟨_, hc.2.1⟩, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u' : 𝓞 F, algebraMap (𝓞 F) F u' = c * a⁻¹ := ⟨⟨_, hc.2.2⟩, rfl⟩
  have hδ : cF (algebraMap (𝓞 F) F (u - u')) = - algebraMap (𝓞 F) F (u - u') := by
    rw [map_sub, hu, hu', map_sub, map_mul, map_mul, map_natCast, map_inv₀, hcFa, inv_inv]
    ring
  have hδ0 : (2 : 𝓞 F) * (u - u') ≠ 0 := by
    intro h0
    have h1 := congrArg (algebraMap (𝓞 F) F) h0
    rw [map_mul, map_sub, hu, hu', map_zero, map_ofNat] at h1
    have h2 : (2 * (c : F)) * (a - a⁻¹) = 0 := by linear_combination h1
    have h3 : a = a⁻¹ := by
      rcases mul_eq_zero.mp h2 with h4 | h4
      · exact absurd h4 (mul_ne_zero two_ne_zero hc0)
      · exact sub_eq_zero.mp h4
    apply h.nu 2 two_ne_zero
    calc a ^ 2 = a * a := sq a
      _ = a * a⁻¹ := by rw [← h3]
      _ = 1 := mul_inv_cancel₀ ha0
  have hn0 : Ideal.absNorm (Ideal.span {(2 : 𝓞 F) * (u - u')}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hδ0
  have hnmem := Ideal.absNorm_mem (Ideal.span {(2 : 𝓞 F) * (u - u')})
  refine ⟨max c (Ideal.absNorm (Ideal.span {(2 : 𝓞 F) * (u - u')})), le_max_left _ _,
    fun B hB k p hk hp hBp hpk ρM g hg => ?_⟩
  have hcB : c ≤ B := le_trans (le_max_left _ _) hB
  have hnB : Ideal.absNorm (Ideal.span {(2 : 𝓞 F) * (u - u')}) ≤ B :=
    le_trans (le_max_right _ _) hB
  have hpc : ¬ p ∣ c := fun hd => by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hc.1) hd
    omega
  have hpn : ¬ p ∣ Ideal.absNorm (Ideal.span {(2 : 𝓞 F) * (u - u')}) := fun hd => by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd
    omega
  obtain ⟨hGalK, -⟩ := hK k hk
  obtain ⟨w, ζ, hw, hζ, htop⟩ := kumRoots F a ha0 k hk
  refine TG_step2 F0 (MKum F0 F a k) (Kum F a k) p hp ?_ ρM g ?_
  · intro P hP hpP σ hσ
    have hchar : CharP (𝓞 (Kum F a k) ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).2
      (by rw [← map_natCast (Ideal.Quotient.mk P)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hpP)
    refine TG_noInertia F0 F (Kum F a k) a ha0 c hc.2.1 hc.2.2 cF hcFall (u - u') hδ _ hnmem
      k hk w ζ hw hζ htop (Ideal.Quotient.mk P) ?_ ?_ ?_ σ
      (fun x y hxy => Ideal.Quotient.eq.mpr (hσ x y hxy))
    · rw [Ne, CharP.cast_eq_zero_iff (𝓞 (Kum F a k) ⧸ P) p]; exact hpn
    · rw [Ne, CharP.cast_eq_zero_iff (𝓞 (Kum F a k) ⧸ P) p]; exact hpc
    · rw [Ne, CharP.cast_eq_zero_iff (𝓞 (Kum F a k) ⧸ P) p]; exact hpk
  · intro x y hxy
    have h1 : y = g • x := by
      apply IsFractionRing.injective (𝓞 (MKum F0 F a k)) (MKum F0 F a k)
      rw [hxy]
      rfl
    rw [h1]
    exact hg x

end CMArtin

#print axioms CMArtin.mFree
