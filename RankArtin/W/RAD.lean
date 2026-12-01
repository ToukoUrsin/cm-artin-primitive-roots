/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
RAD: the radical fields `ℚ(ζ_k, ℓ^{1/k} : ℓ ∈ S)`: Galois, splitting criterion, degree lower bound.
-/
import Mathlib
import RankArtin.Interfaces
import RankArtin.W.RADS
import ArtinPrimitiveRoots.W.DEGASM
import ArtinPrimitiveRoots.W.NOPOW
import ArtinPrimitiveRoots.W.SQRT1

open Polynomial NumberField

namespace RankArtin

open Artin

theorem radicalGalois : RadicalGalois := by
  intro S k
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

namespace RAD

theorem radical_prod_ne_zero (S : Finset ℕ) {k : ℕ} (hk : k ≠ 0) :
    (∏ ℓ ∈ S, (X ^ k - C (ℓ : ℚ)) : ℚ[X]) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hk) _

/-- Each factor `X^k - ℓ`, `ℓ ∈ S`, splits in the radical field. -/
theorem radical_splits_factor (S : Finset ℕ) {k ℓ : ℕ} (hk : k ≠ 0) (hℓ : ℓ ∈ S) :
    ((X ^ k - C (ℓ : ℚ) : ℚ[X]).map (algebraMap ℚ (RadicalField S k))).Splits := by
  have h := SplittingField.splits (∏ ℓ ∈ S, (X ^ k - C (ℓ : ℚ)) : ℚ[X])
  exact h.of_dvd (Polynomial.map_ne_zero (radical_prod_ne_zero S hk))
    (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ hℓ))

/-- `X^k - ℓ` has exactly `k` distinct roots in the radical field (`ℓ ∈ S`, `ℓ ≠ 0`). -/
theorem radical_card_nthRootsFinset (S : Finset ℕ) {k ℓ : ℕ} (hk : k ≠ 0) (hℓ : ℓ ∈ S)
    (hℓ0 : ℓ ≠ 0) : (nthRootsFinset k (ℓ : RadicalField S k)).card = k := by
  classical
  set K := RadicalField S k
  have hℓK : (ℓ : K) ≠ 0 := by exact_mod_cast hℓ0
  have hsplit := radical_splits_factor S hk hℓ
  have hmap : (X ^ k - C (ℓ : ℚ)).map (algebraMap ℚ K) = X ^ k - C (ℓ : K) := by
    simp [Polynomial.map_sub, Polynomial.map_pow, map_X]
  rw [hmap] at hsplit
  have hcard : Multiset.card (nthRoots k (ℓ : K)) = k := by
    have := splits_iff_card_roots.mp hsplit
    rw [natDegree_X_pow_sub_C] at this
    exact this
  have hnodup : (nthRoots k (ℓ : K)).Nodup :=
    nodup_roots (separable_X_pow_sub_C _ (by exact_mod_cast hk) hℓK)
  rw [nthRootsFinset_def, Multiset.toFinset_card_of_nodup hnodup, hcard]

end RAD

theorem radicalSplitting : RadicalSplitting := by
  intro S k p hS hk hp hpk hpl
  classical
  have := radicalGalois S k
  constructor
  · intro hs
    have key : ∀ ℓ ∈ S, k ∣ p - 1 ∧ (ℓ : ZMod p) ^ ((p - 1) / k) = 1 := by
      intro ℓ hℓ
      have hℓ0 : ℓ ≠ 0 := by rintro rfl; exact hpl 0 hℓ (dvd_zero p)
      have hcard := RAD.radical_card_nthRootsFinset S hk hℓ hℓ0
      have hpkl : ¬ (p : ℤ) ∣ (k : ℤ) * ((ℓ : ℕ) : ℤ) := by
        intro h
        have h' : p ∣ k * ℓ := by exact_mod_cast h
        rcases hp.dvd_mul.mp h' with h1 | h1
        exacts [hpk h1, hpl ℓ hℓ h1]
      have := RAD.radicalSplitting_forward (K := RadicalField S k) k p (ℓ : ℤ) hk hp hpkl
        (nthRootsFinset k (ℓ : RadicalField S k)) hcard.ge
        (fun x hx => by
          rw [mem_nthRootsFinset (Nat.pos_of_ne_zero hk)] at hx
          simpa using hx) hs
      simpa using this
    obtain ⟨ℓ₀, hℓ₀⟩ := hS
    exact ⟨(key ℓ₀ hℓ₀).1, fun ℓ hℓ => (key ℓ hℓ).2⟩
  · rintro ⟨hdvd, hpow⟩
    refine RAD.radicalSplitting_reverse (K := RadicalField S k) k p hk hp hpk hdvd
      ((∏ ℓ ∈ S, (X ^ k - C (ℓ : ℚ)) : ℚ[X]).rootSet (RadicalField S k))
      (IsSplittingField.adjoin_rootSet _ _) ?_
    intro x hx
    rw [mem_rootSet] at hx
    have h2 := hx.2
    rw [map_prod, Finset.prod_eq_zero_iff] at h2
    obtain ⟨ℓ, hℓ, h3⟩ := h2
    refine ⟨(ℓ : ℤ), ?_, ?_, ?_⟩
    · simpa [sub_eq_zero] using h3
    · exact_mod_cast hpl ℓ hℓ
    · simpa using hpow ℓ hℓ

theorem radicalDegreeLower : RadicalDegreeLower := by
  intro S q hS hSp hq
  obtain ⟨ℓ, hℓ⟩ := hS
  have hℓp : ℓ.Prime := hSp ℓ hℓ
  have hℓZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓp
  -- the degree of the Kummer field
  have hdeg := kummerDegreeAssembly notPowInCyclotomic sqrtInCyclotomic (ℓ : ℤ) (ℓ : ℤ) 1 1 q
    (by ring) hℓZ.squarefree
    (fun n m hm h => not_prime_pow (by omega) (h ▸ hℓZ))
    odd_one hq.squarefree
  have hnent : ¬ entangled (ℓ : ℤ) q := by
    rintro ⟨h2, h4, hd⟩
    have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2).symm
    have hℓq : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓp hq).mp (Int.natCast_dvd_natCast.mp hd)
    subst hℓq
    subst hq2
    have := h4.dvd
    norm_num at this
  simp only [hnent, ↓reduceIte, Nat.gcd_one_right, mul_one, Nat.totient_prime hq] at hdeg
  rw [← hdeg]
  -- embed the Kummer field
  have hsp : ((X ^ q - C (((ℓ : ℤ) ^ 1 : ℤ) : ℚ) : ℚ[X]).map
      (algebraMap ℚ (RadicalField S q))).Splits := by
    have := RAD.radical_splits_factor S hq.ne_zero hℓ
    simpa using this
  let φ : KummerField ((ℓ : ℤ) ^ 1) q →ₐ[ℚ] RadicalField S q := SplittingField.lift _ hsp
  exact LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) φ.injective

end RankArtin

#print axioms RankArtin.radicalGalois
#print axioms RankArtin.radicalSplitting
#print axioms RankArtin.radicalDegreeLower
