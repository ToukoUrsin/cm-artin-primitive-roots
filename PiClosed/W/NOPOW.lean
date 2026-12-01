/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

NOPOW (part DNOPOW, 1 December 2026): `PiClosed.noOddRoot`,
`a = (m + n i)/(m - n i)` is not a `q`-th power in a cyclotomic field containing `i`, `q` an odd
prime.  Adapted from `ArtinPrimitiveRoots/W/NOPOW.lean` (`Artin.notPowInCyclotomic`): the base field
`ℚ` is replaced by `F = ℚ(i)`, the hypothesis "not a `q`-th power in `ℚ`" by "not a `q`-th power in
`F`" (proved in `NOPOWA` with the Eisenstein polynomial `auxPolyZ m n q`), and the final count
`q - 1 ∣ q` by: `ζ_q ∈ F`, hence `ζ_(4q) ∈ F` and `2 (q - 1) ∣ [F : ℚ] ≤ 2` (1 December 2026).
-/
import Mathlib
import PiArtin.Interfaces
import PiClosed.Interfaces
import PiClosed.W.NOPOWA

open Polynomial IntermediateField

namespace PiClosed

open PiArtin

/-- Kummer theory over a subfield `F ∋ I`, `I² = -1`, `[F : ℚ] ≤ 2`, inside an abelian extension `K` of `ℚ`: an element of `F` that is
not a `q`-th power in `F` (`q` an odd prime) is not a `q`-th power in `K`. -/
theorem DNOPOW_core {K : Type} [Field K] [CharZero K] [IsAbelianGalois ℚ K]
    [FiniteDimensional ℚ K] (F : IntermediateField ℚ K) (hF2 : Module.finrank ℚ F ≤ 2)
    {I0 : F} (hI0 : I0 ^ 2 = -1) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (x : F) (hx : ∀ b : F, b ^ q ≠ x) (β : K) (hβ : β ^ q = algebraMap F K x) :
    False := by
  have : Fact q.Prime := ⟨hq⟩
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have hirr : Irreducible (X ^ q - C x : F[X]) := irreducible_X_pow_sub_C_of_prime hq hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx 0 (zero_pow hq.ne_zero)
  have : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  have hβint : IsIntegral F β := IsIntegral.of_finite F β
  have hmin : minpoly F β = X ^ q - C x :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hβ])
      (monic_X_pow_sub_C _ hq.ne_zero)).symm
  set L : IntermediateField F K := F⟮β⟯ with hL
  have : FiniteDimensional F L := adjoin.finiteDimensional hβint
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have hdeg : Module.finrank F L = q := by
    rw [adjoin.finrank hβint, hmin, natDegree_X_pow_sub_C]
  have : IsGalois F L := inferInstance
  have hcard : Nat.card Gal(L/F) = q := by
    rw [IsGalois.card_aut_eq_finrank, hdeg]
  have : Nontrivial Gal(L/F) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    omega
  obtain ⟨σ, hσ⟩ := exists_ne (1 : Gal(L/F))
  set γ : L := AdjoinSimple.gen F β with hγdef
  have hγq : γ ^ q = algebraMap F L x := by
    apply Subtype.ext
    simp [hγdef, hβ]
  have hγ0 : γ ≠ 0 := by
    intro h
    rw [h, zero_pow hq.ne_zero] at hγq
    exact hx0 ((algebraMap F L).injective (by rw [← hγq, map_zero]))
  have hσγ : σ γ ≠ γ := by
    intro h
    apply hσ
    have : σ.toAlgHom = (1 : Gal(L/F)).toAlgHom := by
      apply adjoin_algHom_ext
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact h
    exact AlgEquiv.coe_toAlgHom_injective this
  set ζ : L := σ γ / γ with hζdef
  have hζq : ζ ^ q = 1 := by
    rw [hζdef, div_pow, ← map_pow, hγq, AlgEquiv.commutes, div_self]
    rw [← hγq]
    exact pow_ne_zero _ hγ0
  have hζ1 : ζ ≠ 1 := by
    rw [hζdef, Ne, div_eq_one_iff_eq hγ0]
    exact hσγ
  have hprim : IsPrimitiveRoot ζ q := orderOf_eq_prime hζq hζ1 ▸ IsPrimitiveRoot.orderOf ζ
  -- `ζ ∈ F`: its degree over `F` divides `q` and is at most `q - 1`
  have hdvd := minpoly.degree_dvd (IsIntegral.of_finite F ζ) (L := L)
  rw [hdeg] at hdvd
  have hle : (minpoly F ζ).natDegree ≤ q - 1 := by
    have hroot : aeval ζ (cyclotomic q F) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
      exact hprim.isRoot_cyclotomic hq.pos
    have := natDegree_le_of_dvd (minpoly.dvd F ζ hroot) (cyclotomic_ne_zero q F)
    rwa [natDegree_cyclotomic, Nat.totient_prime hq] at this
  have h1 : (minpoly F ζ).natDegree = 1 := by
    rcases (Nat.dvd_prime hq).mp hdvd with h | h <;> omega
  obtain ⟨z, hz⟩ := minpoly.natDegree_eq_one_iff.mp h1
  have hzprim : IsPrimitiveRoot z q :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap F L) (hz ▸ hprim)
      (algebraMap F L).injective
  -- `I ζ_q` generates the `4q`-th roots of unity, of degree `2 (q - 1)` over `ℚ`
  have hcop : Nat.Coprime 4 q :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2))
  obtain ⟨ξ, hξ⟩ : ∃ ξ : F, IsPrimitiveRoot ξ (Nat.lcm 4 q) :=
    ⟨_, (DNOPOW_prim4 hI0).pow_mul_pow_lcm hzprim (by norm_num) hq.ne_zero⟩
  rw [hcop.lcm_eq_mul] at hξ
  have h4 : Nat.totient 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
    norm_num
  have hdvd2 := minpoly.degree_dvd (IsIntegral.of_finite ℚ ξ) (L := F)
  rw [← cyclotomic_eq_minpoly_rat hξ (by omega), natDegree_cyclotomic, Nat.totient_mul hcop, h4,
    Nat.totient_prime hq] at hdvd2
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have := Nat.le_of_dvd hpos hdvd2
  omega

theorem noOddRoot (m n : ℤ) (h : PiArtin.Good m n) : NoOddRoot m n := by
  rintro q N hq hq2 hN K _ _ _ I hI ⟨y, hy⟩
  have : NeZero N := ⟨hN⟩
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {N} ℚ K
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {N} ℚ K
  have hF2 : Module.finrank ℚ ℚ⟮I⟯ ≤ 2 := DNOPOW_finrank_le hI
  have : CharZero ℚ⟮I⟯ := charZero_of_injective_algebraMap (algebraMap ℚ ℚ⟮I⟯).injective
  set I0 : ℚ⟮I⟯ := AdjoinSimple.gen ℚ I with hI0def
  have hI0 : I0 ^ 2 = -1 := by
    apply Subtype.ext
    simpa [hI0def] using hI
  have hI0K : algebraMap ℚ⟮I⟯ K I0 = I := rfl
  have hden : (m : ℚ⟮I⟯) - (n : ℚ⟮I⟯) * I0 ≠ 0 := DNOPOW_sub_ne h hI0
  have hdenK : (m : K) - (n : K) * I ≠ 0 := DNOPOW_sub_ne h hI
  refine DNOPOW_core ℚ⟮I⟯ hF2 hI0 hq hq2 (((m : ℚ⟮I⟯) + (n : ℚ⟮I⟯) * I0) / ((m : ℚ⟮I⟯) - (n : ℚ⟮I⟯) * I0))
    ?_ y ?_
  · intro b hb
    exact DNOPOW_no_root_small h hq hq2 hF2 hI0 b (by rw [hb, div_mul_cancel₀ _ hden])
  · rw [map_div₀, map_add, map_sub, map_mul, map_intCast, map_intCast, hI0K, eq_div_iff hdenK]
    exact hy

end PiClosed

#print axioms PiClosed.noOddRoot
