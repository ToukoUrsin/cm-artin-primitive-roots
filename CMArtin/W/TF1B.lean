/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Part TF1, stage 3: the inert case of `CMArtin.fibreMIf` for an abstract tower `F0 ⊂ F ⊂ K`, `K/F0` Galois,
`K = F(w, ζ)`, `M` a subfield of `K` fixed by complex conjugation.
-/
import CMArtin.W.TF1A
import CMArtin.W.FT

open NumberField Polynomial

namespace CMArtin

/-- At an inert prime `ρ0` of `F0` with `k ∣ p + 1` and `(c a)^m ≡ c^m` modulo `𝔭𝓞 F`
(`m = (p + 1)/k`): a prime of degree one of `M` above `ρ0`. -/
theorem TF1_inert (F0 F K : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F0 F] [Algebra F K] [Algebra F0 K] [IsScalarTower F0 F K]
    [FiniteDimensional F0 K] [IsGalois F0 K] [Normal F0 F]
    (M : IntermediateField F0 K) [NumberField M]
    (a : F) (ha : a ≠ 0) (c k p : ℕ) (hk : k ≠ 0) [Fact p.Prime]
    (hpc : (c : ZMod p) ≠ 0) (hpk : (k : ZMod p) ≠ 0)
    (w ζ : K) (hw : w ^ k = algebraMap F K a) (hζ : IsPrimitiveRoot ζ k)
    (htop : IntermediateField.adjoin F {w, ζ} = ⊤)
    (W Z : 𝓞 K) (u : 𝓞 F) (hWm : algebraMap (𝓞 K) K W = c * w)
    (hZm : algebraMap (𝓞 K) K Z = ζ) (hZ : IsPrimitiveRoot Z k)
    (hK : (c : 𝓞 K) * W ^ k = (c : 𝓞 K) ^ k * algebraMap (𝓞 F) (𝓞 K) u)
    (cF : F ≃ₐ[F0] F) (hcFa : cF a = a⁻¹) (hcF2 : ∀ σ : F ≃ₐ[F0] F, σ = 1 ∨ σ = cF)
    (cK : K ≃ₐ[F0] K)
    (hcKF : ∀ x : F, cK (algebraMap F K x) = algebraMap F K (cF x))
    (hcKζ : cK ζ = ζ⁻¹) (hcKw : cK w = w⁻¹) (hcKM : ∀ x : K, x ∈ M → cK x = x)
    (m : ℕ) (hm : p + 1 = k * m) (ρ0 : 𝓞 F0 →+* ZMod p)
    (hconj : ∀ x y : 𝓞 F, algebraMap (𝓞 F) F y = cF (algebraMap (𝓞 F) F x) →
      Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) y =
        Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) x ^ p)
    (hum : Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u ^ m =
      Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) (c : 𝓞 F) ^ m)
    (d e : 𝓞 F) (n : ℕ) (hd : cF (algebraMap (𝓞 F) F d) = - algebraMap (𝓞 F) F d)
    (hn : (n : 𝓞 F) = 2 * d * e) (hpn : (n : ZMod p) ≠ 0) :
    ∃ ρM : 𝓞 M →+* ZMod p, ρM.comp (algebraMap (𝓞 F0) (𝓞 M)) = ρ0 := by
  have hp : p.Prime := Fact.out
  -- a prime of `𝓞 K` above the kernel of `ρ0`
  have := RingHom.ker_isPrime ρ0
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker ρ0)
    (⊥ : Ideal (𝓞 K)) (by simp [← RingHom.ker_eq_comap_bot])
  have := hQp
  have hunder : ∀ x : 𝓞 F0, x ∈ RingHom.ker ρ0 → algebraMap (𝓞 F0) (𝓞 K) x ∈ Q := by
    intro x hx
    rw [← hQ, Ideal.under_def, Ideal.mem_comap] at hx
    exact hx
  have hpQ : (p : 𝓞 K) ∈ Q := by
    have h1 : (p : 𝓞 F0) ∈ RingHom.ker ρ0 := by
      rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    have h2 := hunder _ h1
    rwa [map_natCast] at h2
  have hQbot : Q ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at hpQ
    exact hp.ne_zero (Nat.cast_eq_zero.mp hpQ)
  have : Finite (𝓞 K ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQbot
  have hsurj : Function.Surjective ρ0 := fun y => by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective y
    exact ⟨n, map_natCast ρ0 n⟩
  have hcard : Nat.card (𝓞 F0 ⧸ Q.under (𝓞 F0)) = p := by
    rw [hQ, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv, Nat.card_zmod]
  obtain ⟨σ, hσ0⟩ := CF2_frob F0 K Q
  rw [hcard] at hσ0
  have : CharP (𝓞 K ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).2
    (by rw [← map_natCast (Ideal.Quotient.mk Q)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hpQ)
  have hσ : ∀ x : 𝓞 K, ∃ y : 𝓞 K, algebraMap (𝓞 K) K y = σ (algebraMap (𝓞 K) K x) ∧
      Ideal.Quotient.mk Q y = Ideal.Quotient.mk Q x ^ p := fun x => by
    obtain ⟨y, hy, hyQ⟩ := hσ0 x
    exact ⟨y, hy, by rw [← map_pow]; exact Ideal.Quotient.eq.mpr hyQ⟩
  have hιn : ∀ j : ℕ, (j : ZMod p) ≠ 0 → (j : 𝓞 K ⧸ Q) ≠ 0 := by
    intro j hj
    rw [← map_natCast (ZMod.castHom (dvd_refl p) (𝓞 K ⧸ Q))]
    exact (_root_.map_ne_zero _).mpr hj
  -- reduction modulo `Q` on `𝓞 F` factors through `𝓞 F/𝔭𝓞 F`
  have hIle : ∀ x ∈ (RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)),
      ((Ideal.Quotient.mk Q).comp (algebraMap (𝓞 F) (𝓞 K))) x = 0 := by
    intro x hx
    have hle : (RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)) ≤
        RingHom.ker ((Ideal.Quotient.mk Q).comp (algebraMap (𝓞 F) (𝓞 K))) := by
      rw [Ideal.map_le_iff_le_comap]
      intro z hz
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply,
        ← IsScalarTower.algebraMap_apply (𝓞 F0) (𝓞 F) (𝓞 K)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hunder z hz)
    exact RingHom.mem_ker.mp (hle hx)
  have hlam : ∀ x y : 𝓞 F,
      Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) y =
        Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) x ^ p →
      Ideal.Quotient.mk Q (algebraMap (𝓞 F) (𝓞 K) y) =
        Ideal.Quotient.mk Q (algebraMap (𝓞 F) (𝓞 K) x) ^ p := by
    intro x y hxy
    have h3 := congrArg (Ideal.Quotient.lift _ _ hIle) hxy
    rwa [map_pow, Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk] at h3
  have humT : Ideal.Quotient.mk Q (algebraMap (𝓞 F) (𝓞 K) u) ^ m = (c : 𝓞 K ⧸ Q) ^ m := by
    have h3 := congrArg (Ideal.Quotient.lift _ _ hIle) hum
    rw [map_pow, map_pow, Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk] at h3
    rw [RingHom.comp_apply, RingHom.comp_apply, map_natCast, map_natCast] at h3
    exact h3
  -- the Frobenius element restricts to complex conjugation on `F`
  have hσF : ∀ x : F, σ (algebraMap F K x) = algebraMap F K (cF x) := by
    rcases hcF2 (σ.restrictNormal F) with h1 | h1
    · exfalso
      have hfix : ∀ x : F, σ (algebraMap F K x) = algebraMap F K x := fun x => by
        rw [← AlgEquiv.restrictNormal_commutes σ F x, h1]
        rfl
      obtain ⟨y, hy, hyQ⟩ := hσ (algebraMap (𝓞 F) (𝓞 K) d)
      have hyd : y = algebraMap (𝓞 F) (𝓞 K) d := by
        apply IsFractionRing.injective (𝓞 K) K
        rw [hy, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
          IsScalarTower.algebraMap_apply (𝓞 F) F K, hfix]
      have h3 := hlam d (-d) (hconj d (-d) (by rw [map_neg, hd]))
      rw [← hyQ, hyd, map_neg, map_neg] at h3
      have h4 := congrArg (Ideal.Quotient.mk Q) (congrArg (algebraMap (𝓞 F) (𝓞 K)) hn)
      simp only [map_natCast, map_mul, map_ofNat] at h4
      apply hιn n hpn
      linear_combination h4 - Ideal.Quotient.mk Q (algebraMap (𝓞 F) (𝓞 K) e) * h3
    · intro x
      rw [← AlgEquiv.restrictNormal_commutes σ F x, h1]
  -- so it is complex conjugation
  have hσc := TF1_sigma_eq F0 F K a ha c k p hk hpc hpk w ζ hw hζ htop W Z u hWm hZm hZ hK cF hcFa
    cK σ hcKF hcKζ hcKw hσF m hm (Ideal.Quotient.mk Q) (ZMod.castHom (dvd_refl p) (𝓞 K ⧸ Q))
    humT hσ
  -- the image of `𝓞 M` is fixed by `x ↦ x ^ p`
  have hf : ∀ x : 𝓞 M, ((Ideal.Quotient.mk Q).comp (algebraMap (𝓞 M) (𝓞 K))) x ^ p =
      ((Ideal.Quotient.mk Q).comp (algebraMap (𝓞 M) (𝓞 K))) x := by
    intro x
    obtain ⟨y, hy, hyQ⟩ := hσ (algebraMap (𝓞 M) (𝓞 K) x)
    have hxM : algebraMap (𝓞 K) K (algebraMap (𝓞 M) (𝓞 K) x) ∈ M := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 M) (𝓞 K) K,
        IsScalarTower.algebraMap_apply (𝓞 M) M K]
      exact (algebraMap (𝓞 M) M x).2
    rw [hσc, hcKM _ hxM] at hy
    have hyx := IsFractionRing.injective (𝓞 K) K hy
    rw [RingHom.comp_apply, ← hyQ, hyx]
  have hqp : (RingHom.ker ((Ideal.Quotient.mk Q).comp (algebraMap (𝓞 M) (𝓞 K)))).IsPrime :=
    RingHom.ker_isPrime _
  generalize hqdef : RingHom.ker ((Ideal.Quotient.mk Q).comp (algebraMap (𝓞 M) (𝓞 K))) = q at hqp
  have hmemq : ∀ x : 𝓞 M, x ∈ q ↔ Ideal.Quotient.mk Q (algebraMap (𝓞 M) (𝓞 K) x) = 0 := by
    intro x
    rw [← hqdef, RingHom.mem_ker, RingHom.comp_apply]
  have hpq : (p : 𝓞 M) ∈ q := by
    rw [hmemq, map_natCast, map_natCast]
    exact CharP.cast_eq_zero _ p
  have hqbot : q ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at hpq
    exact hp.ne_zero (Nat.cast_eq_zero.mp hpq)
  have : Finite (𝓞 M ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hqbot
  have : CharP (𝓞 M ⧸ q) p := (CharP.charP_iff_prime_eq_zero hp).2
    (by rw [← map_natCast (Ideal.Quotient.mk q)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hpq)
  have hfrob : ∀ t : 𝓞 M ⧸ q, t ^ p = t := by
    intro t
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
    have h := hf x
    rw [RingHom.comp_apply] at h
    rw [← map_pow, Ideal.Quotient.eq, hmemq, map_sub, map_sub, map_pow, map_pow, h, sub_self]
  have hbij := CF2_bij (ZMod.castHom (dvd_refl p) (𝓞 M ⧸ q)) hfrob
  refine ⟨((RingEquiv.ofBijective _ hbij).symm : (𝓞 M ⧸ q) →+* ZMod p).comp
    (Ideal.Quotient.mk q), ?_⟩
  symm
  apply CF1_hom_eq_of_ker_le
  intro x hx
  have h0 : Ideal.Quotient.mk q (algebraMap (𝓞 F0) (𝓞 M) x) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, hmemq,
      ← IsScalarTower.algebraMap_apply (𝓞 F0) (𝓞 M) (𝓞 K)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hunder x hx)
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply, h0, map_zero]

end CMArtin

#print axioms CMArtin.TF1_inert
