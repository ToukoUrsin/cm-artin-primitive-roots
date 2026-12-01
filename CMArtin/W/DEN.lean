/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, part CDA: piece DenomCoprime (the denominator ideals of a and a⁻¹ are coprime).
-/
import CMArtin.Interfaces

open NumberField

namespace CMArtin

/-- The denominator ideal of a: all x in 𝓞 F with x a integral. -/
def CDA_den (F : Type) [Field F] [NumberField F] (a : F) : Ideal (𝓞 F) where
  carrier := {x | IsIntegral ℤ ((x : F) * a)}
  add_mem' := by
    intro x y hx hy
    have h : ((x + y : 𝓞 F) : F) * a = (x : F) * a + (y : F) * a := by
      rw [← add_mul]; exact congrArg (· * a) (map_add (algebraMap (𝓞 F) F) x y)
    change IsIntegral ℤ (((x + y : 𝓞 F) : F) * a)
    rw [h]; exact IsIntegral.add hx hy
  zero_mem' := by
    change IsIntegral ℤ (algebraMap (𝓞 F) F 0 * a)
    rw [map_zero, zero_mul]
    exact isIntegral_zero
  smul_mem' := by
    intro c x hx
    have h : ((c * x : 𝓞 F) : F) * a = (c : F) * ((x : F) * a) := by
      rw [← mul_assoc]; exact congrArg (· * a) (map_mul (algebraMap (𝓞 F) F) c x)
    change IsIntegral ℤ (((c * x : 𝓞 F) : F) * a)
    rw [h]; exact IsIntegral.mul (RingOfIntegers.isIntegral_coe c) hx

theorem CDA_mem_den (F : Type) [Field F] [NumberField F] (a : F) (x : 𝓞 F) :
    x ∈ CDA_den F a ↔ IsIntegral ℤ ((x : F) * a) := Iff.rfl

/-- In a Dedekind domain, for u, v and a maximal ideal P ≠ ⊥: v divides u s or u divides v s for
some s outside P (the localization at P is a valuation ring). -/
theorem CDA_val (R : Type) [CommRing R] [IsDedekindDomain R] (P : Ideal R)
    [P.IsMaximal] (hP : P ≠ ⊥) (u v : R) :
    ∃ s r : R, s ∉ P ∧ (u * r = v * s ∨ v * r = u * s) := by
  have : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hP _
  have hinj := IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  obtain ⟨c, hc⟩ := ValuationRing.cond (algebraMap R (Localization.AtPrime P) u)
    (algebraMap R (Localization.AtPrime P) v)
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective P.primeCompl c
  have hspec : c * algebraMap R (Localization.AtPrime P) s =
      algebraMap R (Localization.AtPrime P) r := by
    rw [← hrs]; exact IsLocalization.mk'_spec _ r s
  refine ⟨s, r, s.2, ?_⟩
  rcases hc with h | h
  · left
    apply hinj
    rw [map_mul, map_mul, ← hspec, ← h]; ring
  · right
    apply hinj
    rw [map_mul, map_mul, ← hspec, ← h]; ring

/-- No maximal ideal contains both denominator ideals. -/
theorem CDA_not_le (F : Type) [Field F] [NumberField F] (a : F) (ha : a ≠ 0) (P : Ideal (𝓞 F))
    [P.IsMaximal] : ¬ (CDA_den F a ⊔ CDA_den F a⁻¹ ≤ P) := by
  intro hle
  obtain ⟨u, v, hv, huv⟩ := IsFractionRing.div_surjective (A := 𝓞 F) a
  have hv0 : (v : F) ≠ 0 := by
    have := nonZeroDivisors.ne_zero hv
    exact fun h => this (RingOfIntegers.ext (h.trans (map_zero (algebraMap (𝓞 F) F)).symm))
  have hu0 : (u : F) ≠ 0 := by
    intro h
    apply ha
    rw [← huv]
    show (u : F) / (v : F) = 0
    rw [h, zero_div]
  have ha' : a = (u : F) / (v : F) := huv.symm
  by_cases hP : P = ⊥
  · have hvI : v ∈ CDA_den F a := by
      rw [CDA_mem_den]
      have : (v : F) * a = (u : F) := by rw [ha']; field_simp
      rw [this]; exact RingOfIntegers.isIntegral_coe u
    have : v ∈ P := hle (Ideal.mem_sup_left hvI)
    rw [hP, Ideal.mem_bot] at this
    exact nonZeroDivisors.ne_zero hv this
  · obtain ⟨s, r, hs, h | h⟩ := CDA_val (𝓞 F) P hP u v
    · -- u r = v s : s a⁻¹ = r
      have hF : (u : F) * (r : F) = (v : F) * (s : F) := by
        have h' := congrArg (algebraMap (𝓞 F) F) h
        rw [map_mul, map_mul] at h'
        exact h'
      have hsJ : s ∈ CDA_den F a⁻¹ := by
        rw [CDA_mem_den]
        have : (s : F) * a⁻¹ = (r : F) := by
          rw [ha', inv_div]; field_simp; linear_combination -hF
        rw [this]; exact RingOfIntegers.isIntegral_coe r
      exact hs (hle (Ideal.mem_sup_right hsJ))
    · have hF : (v : F) * (r : F) = (u : F) * (s : F) := by
        have h' := congrArg (algebraMap (𝓞 F) F) h
        rw [map_mul, map_mul] at h'
        exact h'
      have hsI : s ∈ CDA_den F a := by
        rw [CDA_mem_den]
        have : (s : F) * a = (r : F) := by
          rw [ha']; field_simp; linear_combination -hF
        rw [this]; exact RingOfIntegers.isIntegral_coe r
      exact hs (hle (Ideal.mem_sup_left hsI))

/-- The denominator ideals of a and a⁻¹ are coprime. -/
theorem denomCoprime (F : Type) [Field F] [NumberField F] (a : F) (ha : a ≠ 0) :
    DenomCoprime F a := by
  have htop : CDA_den F a ⊔ CDA_den F a⁻¹ = ⊤ := by
    by_contra hne
    obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
    exact CDA_not_le F a ha P hle
  have h1 : (1 : 𝓞 F) ∈ CDA_den F a ⊔ CDA_den F a⁻¹ := by rw [htop]; trivial
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h1
  exact ⟨x, y, hxy, hx, hy⟩

end CMArtin

#print axioms CMArtin.denomCoprime
