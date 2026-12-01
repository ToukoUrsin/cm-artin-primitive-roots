/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Part TF2, stage 3: lemmas for `CMArtin.fibreMOnlyIf` (the Frobenius element of a prime of
`Kum F a k` above a prime of degree one of its maximal real subfield is `1` or complex conjugation).
-/
import CMArtin.InterfacesT
import CMArtin.W.FN
import CMArtin.W.RES
import CMArtin.W.KUM
import CMArtin.W.ORD

open NumberField Polynomial

namespace CMArtin

/-- `resQ` does not depend on the representation `a = u / v`, `v` a unit modulo `𝔭𝓞 F`. -/
theorem TF2_resQ_spec (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (p : ℕ) (ρ0 : 𝓞 F0 →+* ZMod p) (u v : 𝓞 F)
    (huv : (v : F) * a = (u : F))
    (hv : IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v)) :
    resQ F0 F a p ρ0 * Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v =
      Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u := by
  have h : ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧
      IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v) :=
    ⟨u, v, huv, hv⟩
  have hres : ∃ u' v' : 𝓞 F, (v' : F) * a = (u' : F) ∧
      IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v') ∧
      resQ F0 F a p ρ0 =
        Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u' *
          Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v') := by
    rw [resQ, dite_eq_left h]
    exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.2, rfl⟩
  obtain ⟨u', v', h1, h2, hr⟩ := hres
  have key : u' * v = u * v' := by
    apply RingOfIntegers.coe_injective
    rw [map_mul, map_mul]
    show (u' : F) * (v : F) = (u : F) * (v' : F)
    rw [← h1, ← huv]; ring
  have key2 := congrArg (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)))) key
  rw [map_mul, map_mul] at key2
  rw [hr, mul_right_comm, key2, mul_assoc, Ring.mul_inverse_cancel _ h2, mul_one]

/-- If complex conjugation is `cK` at every embedding and `|φ x| = n` for all `φ`, then
`cK x * x = n ^ 2`. -/
theorem TF2_conj_mul {K : Type*} [Field K] [NumberField K] (cK : K → K)
    (hcK : ∀ (x : K) (φ : K →+* ℂ), φ (cK x) = star (φ x)) (x : K) (n : ℕ)
    (hx : ∀ φ : K →+* ℂ, ‖φ x‖ = n) : cK x * x = (n : K) ^ 2 := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  apply φ.injective
  rw [map_mul, hcK, map_pow, map_natCast, Complex.star_def, Complex.conj_mul', hx]
  norm_cast

/-- An involution-type statement: `cK ∘ cK = id`. -/
theorem TF2_conj_conj {K : Type*} [Field K] [NumberField K] (cK : K → K)
    (hcK : ∀ (x : K) (φ : K →+* ℂ), φ (cK x) = star (φ x)) (x : K) : cK (cK x) = x := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  apply φ.injective
  rw [hcK, hcK, star_star]

/-- Case "Frobenius = 1": a prime of degree one of `Kum F a k`, hence the split criterion. -/
theorem TF2_split_case (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (ha : a ≠ 0) (c : ℕ) (hc : Clears F a c) (k p : ℕ) (hk : k ≠ 0)
    [Fact p.Prime] (hpck : ¬ p ∣ c * k) (ρ0 : 𝓞 F0 →+* ZMod p)
    {T : Type*} [CommRing T] [IsDomain T] [Finite T] (π : 𝓞 (Kum F a k) →+* T)
    (hπs : Function.Surjective π) (ι : ZMod p →+* T)
    (hπ0 : π.comp (algebraMap (𝓞 F0) (𝓞 (Kum F a k))) = ι.comp ρ0)
    (hfix : ∀ x : 𝓞 (Kum F a k), π x ^ p = π x) :
    ∃ ρ : 𝓞 F →+* ZMod p, ρ.comp (algebraMap (𝓞 F0) (𝓞 F)) = ρ0 ∧ k ∣ idx F a p ρ := by
  have hp : p.Prime := Fact.out
  have hfrob : ∀ t : T, t ^ p = t := by
    intro t
    obtain ⟨x, rfl⟩ := hπs t
    exact hfix x
  have hbij := CF2_bij ι hfrob
  obtain ⟨ρK, hρK⟩ : ∃ ρK : 𝓞 (Kum F a k) →+* ZMod p, ∀ x, ι (ρK x) = π x :=
    ⟨((RingEquiv.ofBijective ι hbij).symm : T →+* ZMod p).comp π, fun x =>
      (RingEquiv.ofBijective ι hbij).apply_symm_apply (π x)⟩
  have hρK0 : ρK.comp (algebraMap (𝓞 F0) (𝓞 (Kum F a k))) = ρ0 := by
    ext x
    have h := congrArg (fun f => f x) hπ0
    simp only [RingHom.comp_apply] at h
    apply ι.injective
    rw [RingHom.comp_apply, hρK, h]
  refine ⟨ρK.comp (algebraMap (𝓞 F) (𝓞 (Kum F a k))), ?_, ?_⟩
  · rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hρK0]
  · have hpc : ¬ p ∣ c := fun h => hpck (h.mul_right k)
    have h1 := (fibreNonempty F a ha c hc (kumGalois F a) (kumRoots F a ha) k p hk hp hpck
      (ρK.comp (algebraMap (𝓞 F) (𝓞 (Kum F a k))))).mp ⟨⟨ρK, rfl⟩⟩
    exact ((idxLemmas F a ha c hc p hp hpc _).2.2 k hk).mpr h1

/-- Case "Frobenius = complex conjugation", (i): the prime of `F0` does not split in `F`. -/
theorem TF2_not_split (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (k p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (ρ0 : 𝓞 F0 →+* ZMod p)
    {T : Type*} [CommRing T] [IsDomain T] (π : 𝓞 (Kum F a k) →+* T) (ι : ZMod p →+* T)
    (hπ0 : π.comp (algebraMap (𝓞 F0) (𝓞 (Kum F a k))) = ι.comp ρ0)
    (cK : Kum F a k → Kum F a k)
    (hcK : ∀ (x : Kum F a k) (φ : Kum F a k →+* ℂ), φ (cK x) = star (φ x))
    (hσ : ∀ x : 𝓞 (Kum F a k), ∃ y : 𝓞 (Kum F a k),
      algebraMap (𝓞 (Kum F a k)) (Kum F a k) y = cK (algebraMap (𝓞 (Kum F a k)) (Kum F a k) x) ∧
        π y = π x ^ p)
    (δ : 𝓞 F) (d : 𝓞 F0) (hd : algebraMap (𝓞 F0) (𝓞 F) d = δ ^ 2)
    (hδ : ∀ φ : F →+* ℂ, star (φ (δ : F)) = -φ (δ : F)) (hρd : ρ0 d ≠ 0) :
    ¬ SplitsAt F0 F p ρ0 := by
  rintro ⟨ρ, hρ⟩
  have hp : p.Prime := Fact.out
  obtain ⟨D, hD⟩ : ∃ D : 𝓞 (Kum F a k), D = algebraMap (𝓞 F) (𝓞 (Kum F a k)) δ := ⟨_, rfl⟩
  obtain ⟨y, hy, hyπ⟩ := hσ D
  have hyD : y = -D := by
    apply IsFractionRing.injective (𝓞 (Kum F a k)) (Kum F a k)
    rw [hy, map_neg]
    obtain ⟨φ⟩ := (inferInstance : Nonempty (Kum F a k →+* ℂ))
    apply φ.injective
    rw [hcK, map_neg]
    have h1 : algebraMap (𝓞 (Kum F a k)) (Kum F a k) D = algebraMap F (Kum F a k) (δ : F) := by
      rw [hD]; rfl
    rw [h1]
    exact hδ (φ.comp (algebraMap F (Kum F a k)))
  have hDp : π D ^ p = -π D := by rw [← hyπ, hyD, map_neg]
  have hD2 : π D ^ 2 = ι (ρ0 d) := by
    have h := congrArg (fun f => f d) hπ0
    simp only [RingHom.comp_apply] at h
    rw [← h, IsScalarTower.algebraMap_apply (𝓞 F0) (𝓞 F) (𝓞 (Kum F a k)), hd, map_pow, map_pow, hD]
  have ht2 : ι (ρ δ) ^ 2 = ι (ρ0 d) := by
    rw [← map_pow, ← map_pow, ← hd, ← hρ]; rfl
  have htp : ι (ρ δ) ^ p = ι (ρ δ) := by rw [← map_pow, ZMod.pow_card]
  have hpm : π D = ι (ρ δ) ∨ π D = -ι (ρ δ) := by
    have h : (π D - ι (ρ δ)) * (π D + ι (ρ δ)) = 0 := by linear_combination hD2 - ht2
    rcases mul_eq_zero.mp h with h | h
    · left; exact sub_eq_zero.mp h
    · right; exact eq_neg_of_add_eq_zero_left h
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hDp' : π D ^ p = π D := by
    rcases hpm with h | h
    · rw [h, htp]
    · rw [h, hodd.neg_pow, htp]
  have h2 : (2 : T) ≠ 0 := by
    have h20 : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have h3 := (map_ne_zero ι).mpr h20
    rwa [map_natCast, Nat.cast_ofNat] at h3
  have hD0 : π D = 0 := by
    have h : (2 : T) * π D = 0 := by linear_combination hDp - hDp'
    exact (mul_eq_zero.mp h).resolve_left h2
  rw [hD0, zero_pow two_ne_zero] at hD2
  exact hρd ((map_eq_zero ι).mp hD2.symm)

/-- Case "Frobenius = complex conjugation", (ii): `k ∣ p + 1`. -/
theorem TF2_dvd_succ {L : Type*} [Field L] [NumberField L] (k p : ℕ) (hk : k ≠ 0)
    {T : Type*} [CommRing T] (π : 𝓞 L →+* T) (hπk : π (k : 𝓞 L) ≠ 0)
    (cK : L → L) (hcK : ∀ (x : L) (φ : L →+* ℂ), φ (cK x) = star (φ x))
    (hσ : ∀ x : 𝓞 L, ∃ y : 𝓞 L,
      algebraMap (𝓞 L) L y = cK (algebraMap (𝓞 L) L x) ∧ π y = π x ^ p)
    (Z : 𝓞 L) (hZ : IsPrimitiveRoot Z k) : k ∣ p + 1 := by
  obtain ⟨y, hy, hyπ⟩ := hσ Z
  have hyZ : y * Z = 1 := by
    apply IsFractionRing.injective (𝓞 L) L
    rw [map_mul, hy, map_one]
    have h := TF2_conj_mul cK hcK (algebraMap (𝓞 L) L Z) 1 (fun φ => by
      rw [Nat.cast_one]
      apply Complex.norm_eq_one_of_pow_eq_one _ hk
      rw [← map_pow, ← map_pow, hZ.pow_eq_one, map_one, map_one])
    rw [h, Nat.cast_one, one_pow]
  have h1 : π (Z ^ (p + 1)) = 1 := by
    rw [pow_succ, map_mul, map_pow, ← hyπ, ← map_mul, hyZ, map_one]
  have h2 := CF2_root_inj π k hπk (Z ^ (p + 1))
    (by rw [← pow_mul, mul_comm, pow_mul, hZ.pow_eq_one, one_pow]) h1
  exact hZ.dvd_of_pow_eq_one _ h2

/-- Case "Frobenius = complex conjugation", (iii): the image of `(c a) ^ ((p + 1) / k)` is
`c ^ ((p + 1) / k)`. -/
theorem TF2_pow_u (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (a : F) (hna : ∀ φ : F →+* ℂ, ‖φ a‖ = 1) (c k p m : ℕ) (hk : k ≠ 0) [Fact p.Prime]
    (hpc : (c : ZMod p) ≠ 0) (hm : p + 1 = k * m)
    {T : Type*} [CommRing T] [IsDomain T] (π : 𝓞 L →+* T) (ι : ZMod p →+* T)
    (cK : L → L) (hcK : ∀ (x : L) (φ : L →+* ℂ), φ (cK x) = star (φ x))
    (hσ : ∀ x : 𝓞 L, ∃ y : 𝓞 L,
      algebraMap (𝓞 L) L y = cK (algebraMap (𝓞 L) L x) ∧ π y = π x ^ p)
    (w : L) (hw : w ^ k = algebraMap F L a) (W U : 𝓞 L) (hWm : algebraMap (𝓞 L) L W = c * w)
    (hK : (c : 𝓞 L) * W ^ k = (c : 𝓞 L) ^ k * U) :
    π U ^ m = (c : T) ^ m := by
  have hp : p.Prime := Fact.out
  have hcT : (c : T) ≠ 0 := by
    rw [← map_natCast ι]
    exact (map_ne_zero ι).mpr hpc
  have hcT1 : (c : T) ^ (p - 1) = 1 := by
    rw [← map_natCast ι, ← map_pow, ZMod.pow_card_sub_one_eq_one hpc, map_one]
  have hcT2 : (c : T) ^ (p + 1) = (c : T) ^ 2 := by
    have h : p + 1 = (p - 1) + 2 := by have := hp.two_le; omega
    rw [h, pow_add, hcT1, one_mul]
  obtain ⟨y, hy, hyπ⟩ := hσ W
  have hyW : y * W = (c : 𝓞 L) ^ 2 := by
    apply IsFractionRing.injective (𝓞 L) L
    rw [map_mul, hy, map_pow, map_natCast]
    apply TF2_conj_mul cK hcK
    intro φ
    rw [hWm, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    have h1 : ‖φ w‖ ^ k = 1 := by
      rw [← norm_pow, ← map_pow, hw]
      exact hna (φ.comp (algebraMap F L))
    rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) hk).mp h1, mul_one]
  have hWp : π W ^ (p + 1) = (c : T) ^ 2 := by
    rw [pow_succ, ← hyπ, ← map_mul, hyW, map_pow, map_natCast]
  have h := congrArg π hK
  simp only [map_mul, map_pow, map_natCast] at h
  have h3 : ((c : T) * π W ^ k) ^ m = ((c : T) ^ k * π U) ^ m := by rw [h]
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← hm, hWp, hcT2] at h3
  have h2 : (c : T) ^ 2 * π U ^ m = (c : T) ^ 2 * (c : T) ^ m := by
    linear_combination -h3
  exact mul_left_cancel₀ (pow_ne_zero 2 hcT) h2

/-- Case "Frobenius = complex conjugation", (iii) continued: transfer to `𝓞 F/𝔭𝓞 F`, a field. -/
theorem TF2_resQ_pow (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (c k p m : ℕ) [Fact p.Prime] (hpc : (c : ZMod p) ≠ 0)
    (ρ0 : 𝓞 F0 →+* ZMod p) (hfield : IsField (Quo F0 F p ρ0))
    {T : Type*} [CommRing T] [IsDomain T] (π : 𝓞 (Kum F a k) →+* T) (ι : ZMod p →+* T)
    (hπ0 : π.comp (algebraMap (𝓞 F0) (𝓞 (Kum F a k))) = ι.comp ρ0)
    (u : 𝓞 F) (hu : algebraMap (𝓞 F) F u = c * a)
    (hU : π (algebraMap (𝓞 F) (𝓞 (Kum F a k)) u) ^ m = (c : T) ^ m) :
    resQ F0 F a p ρ0 ^ m = 1 := by
  have hfI : ∀ x ∈ (RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)),
      (π.comp (algebraMap (𝓞 F) (𝓞 (Kum F a k)))) x = 0 := by
    have hle : (RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)) ≤
        RingHom.ker (π.comp (algebraMap (𝓞 F) (𝓞 (Kum F a k)))) := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply,
        ← IsScalarTower.algebraMap_apply (𝓞 F0) (𝓞 F) (𝓞 (Kum F a k))]
      have h := congrArg (fun f => f x) hπ0
      simp only [RingHom.comp_apply] at h
      rw [h, RingHom.mem_ker.mp hx, map_zero]
    exact fun x hx => RingHom.mem_ker.mp (hle hx)
  obtain ⟨g, hg⟩ : ∃ g : Quo F0 F p ρ0 →+* T, ∀ x : 𝓞 F,
      g (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) x) =
        π (algebraMap (𝓞 F) (𝓞 (Kum F a k)) x) :=
    ⟨Ideal.Quotient.lift _ _ hfI, fun x => Ideal.Quotient.lift_mk _ _ hfI⟩
  have hginj : ∀ q : Quo F0 F p ρ0, g q = 0 → q = 0 := by
    intro q hq
    by_contra hne
    obtain ⟨q', hq'⟩ := hfield.mul_inv_cancel hne
    have h := congrArg g hq'
    rw [map_mul, hq, zero_mul, map_one] at h
    exact zero_ne_one h
  have hcT : (c : T) ≠ 0 := by
    rw [← map_natCast ι]
    exact (map_ne_zero ι).mpr hpc
  have hgc : g (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) (c : 𝓞 F)) =
      (c : T) := by
    rw [hg, map_natCast, map_natCast]
  have hunit : IsUnit
      (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) (c : 𝓞 F)) := by
    have hne : Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) (c : 𝓞 F) ≠
        0 := by
      intro h
      rw [h, map_zero] at hgc
      exact hcT hgc.symm
    obtain ⟨q', hq'⟩ := hfield.mul_inv_cancel hne
    exact IsUnit.of_mul_eq_one q' hq'
  have hspec := TF2_resQ_spec F0 F a p ρ0 u (c : 𝓞 F)
    (by rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_natCast, hu])
    hunit
  have h0 := congrArg g hspec
  rw [map_mul, hgc, hg] at h0
  have h1 : (g (resQ F0 F a p ρ0) * (c : T)) ^ m = (c : T) ^ m := by rw [h0]; exact hU
  rw [mul_pow] at h1
  have h2 : g (resQ F0 F a p ρ0) ^ m = 1 :=
    mul_right_cancel₀ (pow_ne_zero m hcT) (h1.trans (one_mul _).symm)
  have h3 : g (resQ F0 F a p ρ0 ^ m - 1) = 0 := by rw [map_sub, map_pow, h2, map_one, sub_self]
  exact sub_eq_zero.mp (hginj _ h3)

/-- `δ ∈ 𝓞 F`, `δ ≠ 0`, purely imaginary at every embedding, with `δ² = d ∈ 𝓞 F0`. -/
theorem TF2_delta (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] [FiniteDimensional F0 F] (a : F) (hC : ConjF F0 F a) :
    ∃ (δ : 𝓞 F) (d : 𝓞 F0), algebraMap (𝓞 F0) (𝓞 F) d = δ ^ 2 ∧ d ≠ 0 ∧
      ∀ φ : F →+* ℂ, star (φ (δ : F)) = -φ (δ : F) := by
  obtain ⟨hgal, cF, hcF, hne, -, hall⟩ := hC
  have hx : ∃ x : F, cF x ≠ x := by
    by_contra h
    exact hne (AlgEquiv.ext fun y => by_contra fun hy => h ⟨y, hy⟩)
  obtain ⟨x, hx⟩ := hx
  have hinv : ∀ y : F, cF (cF y) = y := TF2_conj_conj cF hcF
  obtain ⟨n, hn, hint⟩ := CR_exists_nat_multiple F (x - cF x)
  obtain ⟨δ, hδ⟩ : ∃ δ : 𝓞 F, algebraMap (𝓞 F) F δ = (n : F) * (x - cF x) := ⟨⟨_, hint⟩, rfl⟩
  have hδ0 : algebraMap (𝓞 F) F δ ≠ 0 := by
    rw [hδ]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) (sub_ne_zero.mpr (Ne.symm hx))
  have hcδ : cF (algebraMap (𝓞 F) F δ) = -algebraMap (𝓞 F) F δ := by
    rw [hδ, map_mul, map_natCast, map_sub, hinv]; ring
  have hfixed : (algebraMap (𝓞 F) F δ) ^ 2 ∈ Set.range (algebraMap F0 F) := by
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    rcases hall σ with rfl | rfl
    · rfl
    · rw [map_pow, hcδ]; ring
  obtain ⟨d0, hd0⟩ := hfixed
  have hd0int : IsIntegral ℤ d0 := by
    have h : IsIntegral ℤ (algebraMap F0 F d0) := by
      rw [hd0]
      exact (RingOfIntegers.isIntegral_coe δ).pow 2
    exact isIntegral_algebraMap_iff.mp h
  obtain ⟨d, hd⟩ : ∃ d : 𝓞 F0, algebraMap (𝓞 F0) F0 d = d0 := ⟨⟨_, hd0int⟩, rfl⟩
  refine ⟨δ, d, ?_, ?_, ?_⟩
  · apply IsFractionRing.injective (𝓞 F) F
    rw [map_pow, ← hd0, ← hd]
    rfl
  · rintro rfl
    rw [map_zero] at hd
    rw [← hd, map_zero] at hd0
    exact hδ0 (pow_eq_zero_iff two_ne_zero |>.mp hd0.symm)
  · intro φ
    have h := hcF (algebraMap (𝓞 F) F δ) φ
    rw [hcδ, map_neg] at h
    exact h.symm

/-- `Gal(Kum F a k / MKum) = {1, complex conjugation}`. -/
theorem TF2_gal (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (k : ℕ) [FiniteDimensional F0 (Kum F a k)]
    (cK : Kum F a k ≃ₐ[F0] Kum F a k)
    (hcK : ∀ (x : Kum F a k) (φ : Kum F a k →+* ℂ), φ (cK x) = star (φ x))
    (hM : ∀ x : Kum F a k, x ∈ MKum F0 F a k ↔ cK x = x)
    (τ : Kum F a k ≃ₐ[MKum F0 F a k] Kum F a k) :
    (∀ x, τ x = x) ∨ (∀ x, τ x = cK x) := by
  have hsq : cK * cK = 1 := AlgEquiv.ext (TF2_conj_conj cK hcK)
  have hpow : ∀ n : ℤ, cK ^ n = 1 ∨ cK ^ n = cK := by
    intro n
    have h2 : cK ^ (2 : ℤ) = 1 := by rw [zpow_two, hsq]
    have hn : cK ^ n = cK ^ (2 * (n / 2) + n % 2) := by congr 1; omega
    rw [hn, zpow_add, zpow_mul, h2, one_zpow, one_mul]
    rcases Int.emod_two_eq_zero_or_one n with h | h
    · left; rw [h, zpow_zero]
    · right; rw [h, zpow_one]
  have hmem : τ.restrictScalars F0 ∈
      (IntermediateField.fixedField (Subgroup.zpowers cK)).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hxM := (hM x).mpr (hx cK (Subgroup.mem_zpowers cK))
    exact τ.commutes ⟨x, hxM⟩
  rw [IntermediateField.fixingSubgroup_fixedField, Subgroup.mem_zpowers_iff] at hmem
  obtain ⟨n, hn⟩ := hmem
  rcases hpow n with h | h
  · left
    intro x
    have h' := congrArg (fun f : Kum F a k ≃ₐ[F0] Kum F a k => f x) (hn.symm.trans h)
    exact h'
  · right
    intro x
    have h' := congrArg (fun f : Kum F a k ≃ₐ[F0] Kum F a k => f x) (hn.symm.trans h)
    exact h'

end CMArtin

#print axioms CMArtin.TF2_resQ_spec
#print axioms CMArtin.TF2_split_case
#print axioms CMArtin.TF2_not_split
#print axioms CMArtin.TF2_dvd_succ
#print axioms CMArtin.TF2_pow_u
#print axioms CMArtin.TF2_resQ_pow
#print axioms CMArtin.TF2_delta
#print axioms CMArtin.TF2_gal
