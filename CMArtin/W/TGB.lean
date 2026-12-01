/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, torus form, part TG (stage 3), Step 2: for a tower `K/M/F0` of number fields with `K/F0`
Galois and no inertia in `K/F0` above `p`, the group `Aut(M/F0)` acts freely on the primes of degree
one of `M` above `p`.
-/
import Mathlib
import CMArtin.InterfacesT
import CMArtin.W.FNA

open NumberField Polynomial
open scoped Pointwise

namespace CMArtin

theorem TG_step2 (F0 M K : Type) [Field F0] [Field M] [NumberField M]
    [Field K] [NumberField K] [Algebra F0 M] [Algebra M K] [Algebra F0 K] [IsScalarTower F0 M K]
    [IsGalois F0 K] (p : ℕ) (hp : p.Prime)
    (hI : ∀ P : Ideal (𝓞 K), P.IsPrime → (p : 𝓞 K) ∈ P → ∀ σ : K ≃ₐ[F0] K,
      (∀ x y : 𝓞 K, algebraMap (𝓞 K) K y = σ (algebraMap (𝓞 K) K x) → y - x ∈ P) → σ = 1)
    (ρM : 𝓞 M →+* ZMod p) (g : M ≃ₐ[F0] M)
    (hg : ∀ x y : 𝓞 M, algebraMap (𝓞 M) M y = g (algebraMap (𝓞 M) M x) → ρM y = ρM x) :
    g = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hGal : IsGalois M K := IsGalois.tower_top_of_isGalois F0 M K
  have hfd : FiniteDimensional M K := Module.Finite.of_restrictScalars_finite ℚ M K
  have hinjK : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  have hinjM : Function.Injective (algebraMap (𝓞 M) M) := IsFractionRing.injective (𝓞 M) M
  have hcomp : ∀ x : 𝓞 M, algebraMap (𝓞 K) K (algebraMap (𝓞 M) (𝓞 K) x) =
      algebraMap M K (algebraMap (𝓞 M) M x) := fun x => by
    rw [← IsScalarTower.algebraMap_apply (𝓞 M) (𝓞 K) K, IsScalarTower.algebraMap_apply (𝓞 M) M K]
  -- a prime `Q` of `𝓞 K` above the kernel of `ρM`
  have := RingHom.ker_isPrime ρM
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker ρM)
    (⊥ : Ideal (𝓞 K)) (by simp [← RingHom.ker_eq_comap_bot])
  have := hQp
  have kQ : ∀ x : 𝓞 M, algebraMap (𝓞 M) (𝓞 K) x ∈ Q ↔ ρM x = 0 := fun x => by
    rw [← RingHom.mem_ker, ← hQ, Ideal.mem_comap]
  have hpQ : (p : 𝓞 K) ∈ Q := by
    have h1 := (kQ (p : 𝓞 M)).mpr (by rw [map_natCast, ZMod.natCast_self])
    rwa [map_natCast] at h1
  have hQbot : Q ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at hpQ
    exact hp.ne_zero (Nat.cast_eq_zero.mp hpQ)
  have : Finite (𝓞 K ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQbot
  have hsurj : Function.Surjective ρM := fun y => by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective y
    exact ⟨n, map_natCast ρM n⟩
  have hcard : Nat.card (𝓞 M ⧸ Q.under (𝓞 M)) = p := by
    rw [hQ, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv,
      Nat.card_zmod]
  obtain ⟨φ, hφ⟩ := CF2_frob M K Q
  rw [hcard] at hφ
  -- the action on the integers
  let E : (K ≃ₐ[F0] K) → (𝓞 K ≃+* 𝓞 K) := fun s => RingOfIntegers.mapRingEquiv s.toRingEquiv
  have hE : ∀ (s : K ≃ₐ[F0] K) (x : 𝓞 K),
      algebraMap (𝓞 K) K (E s x) = s (algebraMap (𝓞 K) K x) := fun _ _ => rfl
  -- lift `g` to `K`
  have hlift : ∀ m : M, g.liftNormal K (algebraMap M K m) = algebraMap M K (g m) :=
    g.liftNormal_commutes K
  have hu : (Q.comap (E (g.liftNormal K) : 𝓞 K →+* 𝓞 K)).under (𝓞 M) = Q.under (𝓞 M) := by
    ext x
    simp only [Ideal.under_def, Ideal.mem_comap]
    have h1 : (E (g.liftNormal K) : 𝓞 K →+* 𝓞 K) (algebraMap (𝓞 M) (𝓞 K) x) =
        algebraMap (𝓞 M) (𝓞 K) (RingOfIntegers.mapRingEquiv g.toRingEquiv x) := by
      apply hinjK
      rw [hcomp]
      show g.liftNormal K (algebraMap (𝓞 K) K (algebraMap (𝓞 M) (𝓞 K) x)) = _
      rw [hcomp, hlift]
      rfl
    rw [h1, kQ, kQ, hg x (RingOfIntegers.mapRingEquiv g.toRingEquiv x) rfl]
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 M) (𝓞 K) (K ≃ₐ[M] K)
    (Q.comap (E (g.liftNormal K) : 𝓞 K →+* 𝓞 K)) Q hu
  -- `g'` lifts `g` and fixes `Q`
  obtain ⟨g', hg'def⟩ : ∃ g' : K ≃ₐ[F0] K, g' = g.liftNormal K * (τ⁻¹).restrictScalars F0 :=
    ⟨_, rfl⟩
  have hg'M : ∀ m : M, g' (algebraMap M K m) = algebraMap M K (g m) := fun m => by
    rw [hg'def, AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply, AlgEquiv.commutes, hlift]
  have hstab : ∀ x : 𝓞 K, E g' x ∈ Q ↔ x ∈ Q := fun x => by
    conv_rhs => rw [hτ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap]
    have h1 : E g' x = (E (g.liftNormal K) : 𝓞 K →+* 𝓞 K) (τ⁻¹ • x) := by
      apply hinjK
      rw [hg'def]
      rfl
    rw [h1]
  -- the automorphism of the residue field induced by `g'`
  have hQmap : Q = Q.map (E g' : 𝓞 K →+* 𝓞 K) := by
    rw [Ideal.map_comap_of_equiv]
    ext x
    rw [Ideal.mem_comap]
    have h1 := hstab ((E g').symm x)
    rw [RingEquiv.apply_symm_apply] at h1
    exact h1
  have hmax : Q.IsMaximal := Ideal.IsPrime.isMaximal hQp hQbot
  let : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  have hchar : CharP (𝓞 K ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).2
    (by rw [← map_natCast (Ideal.Quotient.mk Q)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hpQ)
  let : Algebra (ZMod p) (𝓞 K ⧸ Q) := ZMod.algebra _ p
  let γ : (𝓞 K ⧸ Q) ≃ₐ[ZMod p] (𝓞 K ⧸ Q) :=
    AlgEquiv.ofRingEquiv (f := Ideal.quotientEquiv Q Q (E g') hQmap) (fun x => by
      obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
      rw [map_natCast, map_natCast])
  have hγmk : ∀ x : 𝓞 K, γ (Ideal.Quotient.mk Q x) = Ideal.Quotient.mk Q (E g' x) :=
    fun _ => rfl
  obtain ⟨⟨j, hjlt⟩, hj⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) (𝓞 K ⧸ Q)).2 γ
  have hγ : ∀ t : 𝓞 K ⧸ Q, γ t = t ^ p ^ j := fun t => by
    rw [← hj]
    show (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (𝓞 K ⧸ Q) ^ j)) t = _
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
  -- the Frobenius element and its powers
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : K ≃ₐ[F0] K, ψ = φ.restrictScalars F0 := ⟨_, rfl⟩
  have hψM : ∀ (i : ℕ) (m : M), (ψ ^ i) (algebraMap M K m) = algebraMap M K m := by
    intro i
    induction i with
    | zero => intro m; rfl
    | succ i ih =>
      intro m
      rw [pow_succ, AlgEquiv.mul_apply, hψdef, AlgEquiv.restrictScalars_apply, AlgEquiv.commutes,
        ← hψdef, ih]
  have hψ1 : ∀ x : 𝓞 K, Ideal.Quotient.mk Q (E ψ x) = Ideal.Quotient.mk Q x ^ p := fun x => by
    obtain ⟨y, hy, hyQ⟩ := hφ x
    have h1 : E ψ x = y := by
      apply hinjK
      rw [hy, hE, hψdef]
      rfl
    rw [h1, ← map_pow]
    exact Ideal.Quotient.eq.mpr hyQ
  have hψpow : ∀ (i : ℕ) (x : 𝓞 K),
      Ideal.Quotient.mk Q (E (ψ ^ i) x) = Ideal.Quotient.mk Q x ^ p ^ i := by
    intro i
    induction i with
    | zero =>
      intro x
      have h1 : E (ψ ^ 0) x = x := hinjK rfl
      rw [h1, pow_zero, pow_one]
    | succ i ih =>
      intro x
      have h1 : E (ψ ^ (i + 1)) x = E (ψ ^ i) (E ψ x) := by
        apply hinjK
        rw [pow_succ]
        rfl
      rw [h1, ih, hψ1, ← pow_mul, ← pow_succ']
  -- `g'⁻¹ ψ^j` is in the inertia group
  have hσ1 : g'⁻¹ * ψ ^ j = 1 := by
    apply hI Q hQp hpQ
    intro x y hxy
    have h1 : E g' y = E (ψ ^ j) x := by
      apply hinjK
      rw [hE, hE, hxy]
      exact AlgEquiv.apply_symm_apply g' _
    have h2 : Ideal.Quotient.mk Q y ^ p ^ j = Ideal.Quotient.mk Q x ^ p ^ j := by
      rw [← hγ, hγmk, h1, hψpow]
    have h3 : (Ideal.Quotient.mk Q y - Ideal.Quotient.mk Q x) ^ p ^ j = 0 := by
      rw [sub_pow_char_pow, h2, sub_self]
    have h4 := sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero j hp.ne_zero) |>.mp h3)
    exact Ideal.Quotient.eq.mp h4
  have hg'ψ : g' = ψ ^ j := inv_mul_eq_one.mp hσ1
  ext m
  apply (algebraMap M K).injective
  rw [← hg'M, hg'ψ, hψM]
  rfl

end CMArtin

#print axioms CMArtin.TG_step2
