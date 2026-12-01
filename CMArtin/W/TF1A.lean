/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Part TF1, stage 3: general lemmas for `CMArtin.fibreMIf` (the Frobenius element at an inert prime is complex
conjugation).
-/
import CMArtin.InterfacesT
import CMArtin.W.FNB
import CMArtin.W.RES

open NumberField Polynomial

namespace CMArtin

/-- An integer prime to `p` is a unit in a ring in which `p = 0`. -/
theorem TF1_unit {R : Type*} [CommRing R] (p c : ℕ) [Fact p.Prime] (hpc : ¬ p ∣ c)
    (hpR : (p : R) = 0) : IsUnit (c : R) := by
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime c p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpc).symm
  obtain ⟨d, -, hd⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
  have h := Nat.div_add_mod (c * d) p
  rw [hd] at h
  have h2 := congrArg (Nat.cast : ℕ → R) h
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hpR, zero_mul, zero_add, Nat.cast_one] at h2
  exact IsUnit.of_mul_eq_one _ h2.symm

/-- `resQ · v = u` for any representation `a = u/v` with `v` a unit modulo `𝔭𝓞 F`. -/
theorem TF1_resQ_mul (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (p : ℕ) (ρ0 : 𝓞 F0 →+* ZMod p) (u v : 𝓞 F)
    (huv : (v : F) * a = (u : F))
    (hv : IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v)) :
    resQ F0 F a p ρ0 * Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v =
      Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u := by
  have h : ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧
      IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v) :=
    ⟨u, v, huv, hv⟩
  rw [resQ, dif_pos h]
  have h12 := h.choose_spec.choose_spec
  generalize h.choose_spec.choose = v' at h12 ⊢
  generalize h.choose = u' at h12 ⊢
  obtain ⟨h1, h2⟩ := h12
  have e : u' * v = u * v' := by
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul] at h1 huv ⊢
    linear_combination (-(algebraMap (𝓞 F) F v)) * h1 + (algebraMap (𝓞 F) F v') * huv
  have e2 := congrArg (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)))) e
  rw [map_mul, map_mul] at e2
  rw [mul_right_comm, e2, mul_assoc, Ring.mul_inverse_cancel _ h2, mul_one]

/-- An element of absolute value `1` at every embedding is inverted by complex conjugation. -/
theorem TF1_conj_inv {K : Type*} [Field K] [NumberField K] (cK : K → K)
    (hcK : ∀ (x : K) (φ : K →+* ℂ), φ (cK x) = star (φ x)) (x : K)
    (hx : ∀ φ : K →+* ℂ, ‖φ x‖ = 1) : cK x = x⁻¹ := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  apply φ.injective
  rw [hcK, map_inv₀, Complex.inv_eq_conj (hx φ)]
  rfl

/-- An integer `d ≠ 0` of `F` with `c d = -d`, and a non-zero natural number `n ∈ 2 d 𝓞 F`. -/
theorem TF1_delta (F0 F : Type) [Field F0] [Field F] [NumberField F] [Algebra F0 F]
    (cF : F ≃ₐ[F0] F) (hcF : ∀ (x : F) (φ : F →+* ℂ), φ (cF x) = star (φ x)) (hne : cF ≠ 1) :
    ∃ (d e : 𝓞 F) (n : ℕ), n ≠ 0 ∧
      cF (algebraMap (𝓞 F) F d) = - algebraMap (𝓞 F) F d ∧ (n : 𝓞 F) = 2 * d * e := by
  have hinv : ∀ x, cF (cF x) = x := by
    intro x
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    apply φ.injective
    rw [hcF, hcF, star_star]
  obtain ⟨x, hx⟩ : ∃ x, cF x ≠ x := by
    by_contra hall
    exact hne (AlgEquiv.ext fun x => not_not.mp fun hx => hall ⟨x, hx⟩)
  obtain ⟨n0, hn0, hint⟩ := CR_exists_nat_multiple F (x - cF x)
  let d : 𝓞 F := ⟨(n0 : F) * (x - cF x), hint⟩
  have hdv : algebraMap (𝓞 F) F d = (n0 : F) * (x - cF x) := rfl
  have hd0 : d ≠ 0 := by
    intro h0
    have h1 := congrArg (algebraMap (𝓞 F) F) h0
    rw [map_zero, hdv] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact hn0 (Nat.cast_eq_zero.mp h)
    · exact hx (sub_eq_zero.mp h).symm
  have h2d : (2 * d : 𝓞 F) ≠ 0 := mul_ne_zero two_ne_zero hd0
  have hmem := Ideal.absNorm_mem (Ideal.span {2 * d})
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hmem
  refine ⟨d, e, Ideal.absNorm (Ideal.span {2 * d}), ?_, ?_, ?_⟩
  · rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact h2d
  · rw [hdv, map_mul, map_natCast, map_sub, hinv]
    ring
  · rw [← he]
    ring

/-- The Frobenius element `σ` at a prime above an inert prime is complex conjugation `cK`:
`K = F(w, ζ)`, `σ` and `cK` agree on `F`, `k ∣ p + 1` and `(c a)^m ≡ c^m` for `m = (p + 1)/k`. -/
theorem TF1_sigma_eq (F0 F K : Type) [Field F0] [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F0 F] [Algebra F K] [Algebra F0 K]
    (a : F) (ha : a ≠ 0) (c k p : ℕ) (hk : k ≠ 0) [Fact p.Prime]
    (hpc : (c : ZMod p) ≠ 0) (hpk : (k : ZMod p) ≠ 0)
    (w ζ : K) (hw : w ^ k = algebraMap F K a) (hζ : IsPrimitiveRoot ζ k)
    (htop : IntermediateField.adjoin F {w, ζ} = ⊤)
    (W Z : 𝓞 K) (u : 𝓞 F) (hWm : algebraMap (𝓞 K) K W = c * w)
    (hZm : algebraMap (𝓞 K) K Z = ζ) (hZ : IsPrimitiveRoot Z k)
    (hK : (c : 𝓞 K) * W ^ k = (c : 𝓞 K) ^ k * algebraMap (𝓞 F) (𝓞 K) u)
    (cF : F ≃ₐ[F0] F) (hcFa : cF a = a⁻¹) (cK σ : K ≃ₐ[F0] K)
    (hcKF : ∀ x : F, cK (algebraMap F K x) = algebraMap F K (cF x))
    (hcKζ : cK ζ = ζ⁻¹) (hcKw : cK w = w⁻¹)
    (hσF : ∀ x : F, σ (algebraMap F K x) = algebraMap F K (cF x))
    (m : ℕ) (hm : p + 1 = k * m)
    {T : Type*} [CommRing T] [IsDomain T] (π : 𝓞 K →+* T) (ι : ZMod p →+* T)
    (hum : π (algebraMap (𝓞 F) (𝓞 K) u) ^ m = (c : T) ^ m)
    (hσ : ∀ x : 𝓞 K, ∃ y : 𝓞 K,
      algebraMap (𝓞 K) K y = σ (algebraMap (𝓞 K) K x) ∧ π y = π x ^ p) :
    ∀ x : K, σ x = cK x := by
  have hp : p.Prime := Fact.out
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  have hπk : π (k : 𝓞 K) ≠ 0 := by
    rw [map_natCast, ← map_natCast ι]
    exact (map_ne_zero ι).mpr hpk
  have hcT : (c : T) ≠ 0 := by
    rw [← map_natCast ι]
    exact (map_ne_zero ι).mpr hpc
  have hcT1 : (c : T) ^ (p - 1) = 1 := by
    rw [← map_natCast ι, ← map_pow, ZMod.pow_card_sub_one_eq_one hpc, map_one]
  have hWk : (c : T) * π W ^ k = (c : T) ^ k * π (algebraMap (𝓞 F) (𝓞 K) u) := by
    have h := congrArg π hK
    simpa only [map_mul, map_pow, map_natCast] using h
  have hWp1 : π W ^ (p + 1) = (c : T) ^ 2 := by
    have h1 : (c : T) ^ m * π W ^ (k * m) = (c : T) ^ m * (c : T) ^ (k * m) := by
      calc (c : T) ^ m * π W ^ (k * m) = ((c : T) * π W ^ k) ^ m := by ring
        _ = ((c : T) ^ k * π (algebraMap (𝓞 F) (𝓞 K) u)) ^ m := by rw [hWk]
        _ = ((c : T) ^ k) ^ m * π (algebraMap (𝓞 F) (𝓞 K) u) ^ m := by ring
        _ = (c : T) ^ m * (c : T) ^ (k * m) := by rw [hum]; ring
    have h2 := mul_left_cancel₀ (pow_ne_zero m hcT) h1
    rw [hm, h2, ← hm]
    have h3 : p + 1 = (p - 1) + 2 := by have := hp.one_le; omega
    rw [h3, pow_add, hcT1, one_mul]
  have : NeZero k := ⟨hk⟩
  -- the Frobenius element inverts ζ
  have hσζ : σ ζ = ζ⁻¹ := by
    obtain ⟨y, hy, hyQ⟩ := hσ Z
    have hyk : y ^ k = 1 := by
      apply hinj
      rw [map_pow, hy, ← map_pow, ← map_pow, hZ.pow_eq_one, map_one, map_one]
    have h1 : y * Z = 1 := by
      apply CF2_root_inj π k hπk
      · rw [mul_pow, hyk, hZ.pow_eq_one, one_mul]
      · rw [map_mul, hyQ, ← pow_succ, ← map_pow, hm, pow_mul, hZ.pow_eq_one, one_pow, map_one]
    have h2 := congrArg (algebraMap (𝓞 K) K) h1
    rw [map_mul, hy, hZm, map_one] at h2
    exact eq_inv_of_mul_eq_one_left h2
  -- the Frobenius element inverts w
  have hσw : σ w = w⁻¹ := by
    obtain ⟨y, hy, hyQ⟩ := hσ W
    have hr : (σ w * w) ^ k = 1 := by
      rw [mul_pow, ← map_pow, hw, hσF, hcFa, ← map_mul, inv_mul_cancel₀ ha, map_one]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hr
    have hyW : y * W = (c : 𝓞 K) ^ 2 * Z ^ i := by
      apply hinj
      simp only [map_mul, map_pow, map_natCast]
      rw [hy, hWm, hZm, hi, map_mul, map_natCast]
      ring
    have h1 : π (Z ^ i) = 1 := by
      have h := congrArg π hyW
      rw [map_mul, hyQ, ← pow_succ, hWp1, map_mul, map_pow, map_natCast] at h
      have h' : (c : T) ^ 2 * π (Z ^ i) = (c : T) ^ 2 * 1 := by rw [← h, mul_one]
      exact mul_left_cancel₀ (pow_ne_zero 2 hcT) h'
    have h2 : Z ^ i = 1 := CF2_root_inj π k hπk _
      (by rw [← pow_mul, mul_comm, pow_mul, hZ.pow_eq_one, one_pow]) h1
    have h3 : ζ ^ i = 1 := by rw [← hZm, ← map_pow, h2, map_one]
    rw [h3] at hi
    exact eq_inv_of_mul_eq_one_left hi.symm
  intro x
  have hx : x ∈ IntermediateField.adjoin F {w, ζ} := htop ▸ IntermediateField.mem_top
  refine IntermediateField.adjoin_induction F (motive := fun x _ => σ x = cK x) ?_ ?_ ?_ ?_ ?_ hx
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [hσw, hcKw]
    · rw [hσζ, hcKζ]
  · intro x
    rw [hσF, hcKF]
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy]
  · intro x _ hx
    rw [map_inv₀, map_inv₀, hx]
  · intro x y _ _ hx hy
    rw [map_mul, map_mul, hx, hy]

end CMArtin

#print axioms CMArtin.TF1_unit
#print axioms CMArtin.TF1_resQ_mul
#print axioms CMArtin.TF1_conj_inv
#print axioms CMArtin.TF1_delta
#print axioms CMArtin.TF1_sigma_eq
