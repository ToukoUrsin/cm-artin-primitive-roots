/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Part CF2, stage 2: the two directions of `CMArtin.fibreNonempty` for a Galois extension `L/F` of
number fields with `L = F(w, ζ)`, `w ^ k = a`, `ζ` a primitive `k`-th root of unity.
-/
import CMArtin.W.FNA

open NumberField Polynomial

namespace CMArtin

/-- The integral elements `W = c w`, `Z = ζ` of `L` and `u = c a`, `u' = c a⁻¹` of `F`. -/
theorem CF2_setup (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (a : F) (c k : ℕ) (hk : k ≠ 0) (hc : Clears F a c) (w ζ : L)
    (hw : w ^ k = algebraMap F L a) (hζ : IsPrimitiveRoot ζ k) :
    ∃ (W Z : 𝓞 L) (u u' : 𝓞 F), algebraMap (𝓞 L) L W = c * w ∧ algebraMap (𝓞 L) L Z = ζ ∧
      IsPrimitiveRoot Z k ∧ algebraMap (𝓞 F) F u = c * a ∧ algebraMap (𝓞 F) F u' = c * a⁻¹ ∧
      (c : 𝓞 L) * W ^ k = (c : 𝓞 L) ^ k * algebraMap (𝓞 F) (𝓞 L) u := by
  have hWint : IsIntegral ℤ ((c : L) * w) := by
    apply IsIntegral.of_pow (Nat.pos_of_ne_zero hk)
    have h : ((c : L) * w) ^ k = (c : L) ^ (k - 1) * algebraMap F L ((c : F) * a) := by
      rw [mul_pow, hw, map_mul, map_natCast, ← mul_assoc, ← pow_succ,
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)]
    rw [h]
    exact ((isIntegral_natCast c).pow _).mul (map_isIntegral_int _ hc.2.1)
  have hZint : IsIntegral ℤ ζ := hζ.isIntegral (Nat.pos_of_ne_zero hk)
  obtain ⟨W, hW⟩ : ∃ W : 𝓞 L, algebraMap (𝓞 L) L W = c * w := ⟨⟨_, hWint⟩, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : 𝓞 L, algebraMap (𝓞 L) L Z = ζ := ⟨⟨_, hZint⟩, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : 𝓞 F, algebraMap (𝓞 F) F u = c * a := ⟨⟨_, hc.2.1⟩, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u' : 𝓞 F, algebraMap (𝓞 F) F u' = c * a⁻¹ := ⟨⟨_, hc.2.2⟩, rfl⟩
  refine ⟨W, Z, u, u', hW, hZ, ?_, hu, hu', ?_⟩
  · rw [← hZ] at hζ
    exact IsPrimitiveRoot.of_map_of_injective hζ (IsFractionRing.injective (𝓞 L) L)
  · apply IsFractionRing.injective (𝓞 L) L
    simp only [map_mul, map_pow, map_natCast, hW]
    rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 F) F L,
      hu, map_mul, map_natCast, mul_pow, hw]
    ring

theorem CF2_res_u (F : Type) [Field F] [NumberField F] (a : F) (c p : ℕ) [Fact p.Prime]
    (hpc : (c : ZMod p) ≠ 0) (ρ : 𝓞 F →+* ZMod p) (u : 𝓞 F)
    (hu : algebraMap (𝓞 F) F u = c * a) : ρ u = res F a p ρ * c := by
  have hv : ρ (c : 𝓞 F) ≠ 0 := by rwa [map_natCast]
  rw [CF2_res_spec F a p ρ u (c : 𝓞 F)
    (by rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_natCast, hu])
    hv, map_natCast, mul_assoc, inv_mul_cancel₀ hpc, mul_one]

/-- (⇒) A point of the fibre gives `k ∣ p - 1` and the residue is a `k`-th power. -/
theorem CF2_forward (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (a : F) (ha : a ≠ 0) (c k p : ℕ) (hk : k ≠ 0) [Fact p.Prime] (hpc : (c : ZMod p) ≠ 0)
    (hpk : (k : ZMod p) ≠ 0) (ρ : 𝓞 F →+* ZMod p) (ρ' : 𝓞 L →+* ZMod p)
    (hρ : ρ'.comp (algebraMap (𝓞 F) (𝓞 L)) = ρ) (W Z : 𝓞 L) (u u' : 𝓞 F)
    (hZ : IsPrimitiveRoot Z k) (hu : algebraMap (𝓞 F) F u = c * a)
    (hu' : algebraMap (𝓞 F) F u' = c * a⁻¹)
    (hK : (c : 𝓞 L) * W ^ k = (c : 𝓞 L) ^ k * algebraMap (𝓞 F) (𝓞 L) u) :
    k ∣ p - 1 ∧ res F a p ρ ^ ((p - 1) / k) = 1 := by
  have hru := CF2_res_u F a c p hpc ρ u hu
  have hpow : ρ' W ^ k = (c : ZMod p) ^ k * res F a p ρ := by
    have h := CF2_pow_eq ρ' (RingHom.id _) c k hpc W (algebraMap (𝓞 F) (𝓞 L) u) (res F a p ρ)
      (ρ u) hK (by rw [← hρ]; rfl) hru
    simpa using h
  have huu : u * u' = (c : 𝓞 F) ^ 2 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [map_mul, map_pow, map_natCast, hu, hu', mul_mul_mul_comm, mul_inv_cancel₀ ha, mul_one, sq]
  have hρu : ρ u ≠ 0 := by
    intro h0
    have h := congrArg ρ huu
    rw [map_mul, h0, zero_mul, map_pow, map_natCast] at h
    exact hpc ((pow_eq_zero_iff two_ne_zero).mp h.symm)
  have hres : res F a p ρ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hru
    exact hρu hru
  have hW : ρ' W ≠ 0 := by
    intro h0
    rw [h0, zero_pow hk] at hpow
    exact (mul_ne_zero (pow_ne_zero k hpc) hres) hpow.symm
  have hprim : IsPrimitiveRoot (ρ' Z) k := by
    refine ⟨by rw [← map_pow, hZ.pow_eq_one, map_one], fun l hl => ?_⟩
    rw [← map_pow] at hl
    have h1 := CF2_root_inj ρ' k (by rwa [map_natCast]) (Z ^ l)
      (by rw [← pow_mul, mul_comm, pow_mul, hZ.pow_eq_one, one_pow]) hl
    exact hZ.dvd_of_pow_eq_one l h1
  have hZ0 : ρ' Z ≠ 0 := by
    intro h0
    have h := hprim.pow_eq_one
    rw [h0, zero_pow hk] at h
    exact zero_ne_one h
  have hdvd : k ∣ p - 1 := hprim.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one hZ0)
  refine ⟨hdvd, ?_⟩
  obtain ⟨m, hm⟩ := hdvd
  have hres2 : res F a p ρ = (ρ' W * (c : ZMod p)⁻¹) ^ k := by
    rw [mul_pow, hpow, inv_pow, mul_comm ((c : ZMod p) ^ k), mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero k hpc), mul_one]
  rw [hm, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hk), hres2, ← pow_mul, ← hm]
  exact ZMod.pow_card_sub_one_eq_one (mul_ne_zero hW (inv_ne_zero hpc))

/-- (⇐), the part after the choice of the prime and of the Frobenius element: `π` is the
reduction modulo the prime, `σ` acts as `x ↦ x ^ p` after `π`. -/
theorem CF2_back_core (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (a : F) (ha : a ≠ 0) (c k p : ℕ) (hk : k ≠ 0) [Fact p.Prime]
    (hpc : (c : ZMod p) ≠ 0) (hpk : (k : ZMod p) ≠ 0)
    (ρ : 𝓞 F →+* ZMod p) (w ζ : L) (hw : w ^ k = algebraMap F L a) (hζ : IsPrimitiveRoot ζ k)
    (htop : IntermediateField.adjoin F {w, ζ} = ⊤)
    (W Z : 𝓞 L) (u : 𝓞 F) (hWm : algebraMap (𝓞 L) L W = c * w)
    (hZm : algebraMap (𝓞 L) L Z = ζ) (hZ : IsPrimitiveRoot Z k)
    (hu : algebraMap (𝓞 F) F u = c * a)
    (hK : (c : 𝓞 L) * W ^ k = (c : 𝓞 L) ^ k * algebraMap (𝓞 F) (𝓞 L) u)
    (m : ℕ) (hm : p - 1 = k * m) (hres : res F a p ρ ^ m = 1)
    {T : Type*} [CommRing T] [IsDomain T] [Finite T] (π : 𝓞 L →+* T)
    (hπs : Function.Surjective π) (ι : ZMod p →+* T)
    (hπ : π.comp (algebraMap (𝓞 F) (𝓞 L)) = ι.comp ρ) (σ : L ≃ₐ[F] L)
    (hσ : ∀ x : 𝓞 L, ∃ y : 𝓞 L,
      algebraMap (𝓞 L) L y = σ (algebraMap (𝓞 L) L x) ∧ π y = π x ^ p) :
    ∃ ρ' : 𝓞 L →+* ZMod p, ρ'.comp (algebraMap (𝓞 F) (𝓞 L)) = ρ := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)
  have hinj : Function.Injective (algebraMap (𝓞 L) L) := IsFractionRing.injective (𝓞 L) L
  have hπk : π (k : 𝓞 L) ≠ 0 := by
    rw [map_natCast, ← map_natCast ι]
    exact (map_ne_zero ι).mpr hpk
  have hru := CF2_res_u F a c p hpc ρ u hu
  have hpow : π W ^ k = ι (c : ZMod p) ^ k * ι (res F a p ρ) :=
    CF2_pow_eq π ι c k hpc W _ _ (ρ u) hK (by rw [← RingHom.comp_apply, hπ]; rfl) hru
  have hW1 : π W ^ (p - 1) = 1 := by
    rw [hm, pow_mul, hpow, ← map_pow, ← map_mul, ← map_pow, mul_pow, hres, mul_one, ← pow_mul, ← hm,
      ZMod.pow_card_sub_one_eq_one hpc, map_one]
  have hW0 : π W ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hW1
    exact zero_ne_one hW1
  have hWp : π W ^ p = π W := by
    have h : π W ^ (p - 1 + 1) = π W := by rw [pow_succ, hW1, one_mul]
    rwa [Nat.sub_add_cancel hp.one_le] at h
  have hZp : Z ^ p = Z := by
    have h : Z ^ (k * m + 1) = Z := by rw [pow_succ, pow_mul, hZ.pow_eq_one, one_pow, one_mul]
    rwa [← hm, Nat.sub_add_cancel hp.one_le] at h
  have : NeZero k := ⟨hk⟩
  -- the Frobenius element fixes ζ
  have hσζ : σ ζ = ζ := by
    obtain ⟨y, hy, hyQ⟩ := hσ Z
    have hyk : y ^ k = 1 := by
      apply hinj
      rw [map_pow, hy, ← map_pow, ← map_pow, hZ.pow_eq_one, map_one, map_one]
    obtain ⟨j, -, rfl⟩ := hZ.eq_pow_of_pow_eq_one hyk
    have hπy : π (Z ^ j) = π Z := by rw [hyQ, ← map_pow, hZp]
    have h1 : Z ^ j * Z ^ (k - 1) = 1 := by
      apply CF2_root_inj π k hπk
      · rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm (k - 1), pow_mul, pow_mul,
          hZ.pow_eq_one, one_pow, one_pow, one_mul]
      · rw [map_mul, hπy, ← map_mul, ← pow_succ', hk1, hZ.pow_eq_one, map_one]
    have h2 : Z ^ j = Z := by
      have h := congrArg (· * Z) h1
      simp only [mul_assoc, ← pow_succ, hk1, hZ.pow_eq_one, mul_one, one_mul] at h
      exact h
    rw [← hZm, ← hy, h2]
  -- the Frobenius element fixes w
  have hσw : σ w = w := by
    obtain ⟨y, hy, hyQ⟩ := hσ W
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, zero_pow hk] at hw
      exact ha ((map_eq_zero _).mp hw.symm)
    have hr : (σ w / w) ^ k = 1 := by
      rw [div_pow, ← map_pow, hw, AlgEquiv.commutes, ← hw, div_self (pow_ne_zero k hw0)]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hr
    have hi' : σ w = ζ ^ i * w := by rw [hi, div_mul_cancel₀ _ hw0]
    have hyW : y = Z ^ i * W := by
      apply hinj
      calc algebraMap (𝓞 L) L y = σ (algebraMap (𝓞 L) L W) := hy
        _ = σ ((c : L) * w) := by rw [hWm]
        _ = (c : L) * σ w := by rw [map_mul, map_natCast]
        _ = ζ ^ i * ((c : L) * w) := by rw [hi']; ring
        _ = algebraMap (𝓞 L) L (Z ^ i * W) := by rw [map_mul, map_pow, hZm, hWm]
    have hπy : π (Z ^ i) * π W = 1 * π W := by rw [← map_mul, ← hyW, hyQ, hWp, one_mul]
    have h1 : π (Z ^ i) = 1 := mul_right_cancel₀ hW0 hπy
    have h2 : Z ^ i = 1 := CF2_root_inj π k hπk _
      (by rw [← pow_mul, mul_comm, pow_mul, hZ.pow_eq_one, one_pow]) h1
    have h3 : ζ ^ i = 1 := by rw [← hZm, ← map_pow, h2, map_one]
    rw [h3, one_mul] at hi'
    exact hi'
  -- so it is the identity
  have hσ1 : ∀ x : L, σ x = x := by
    intro x
    have hx : x ∈ IntermediateField.adjoin F {w, ζ} := htop ▸ IntermediateField.mem_top
    refine IntermediateField.adjoin_induction F (motive := fun x _ => σ x = x) ?_ ?_ ?_ ?_ ?_ hx
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hσw
      · exact hσζ
    · intro x
      exact σ.commutes x
    · intro x y _ _ hx hy
      rw [map_add, hx, hy]
    · intro x _ hx
      rw [map_inv₀, hx]
    · intro x y _ _ hx hy
      rw [map_mul, hx, hy]
  have hfrob : ∀ t : T, t ^ p = t := by
    intro t
    obtain ⟨x, rfl⟩ := hπs t
    obtain ⟨y, hy, hyQ⟩ := hσ x
    rw [hσ1] at hy
    rw [← hyQ, hinj hy]
  have hbij := CF2_bij ι hfrob
  refine ⟨((RingEquiv.ofBijective ι hbij).symm : T →+* ZMod p).comp π, ?_⟩
  ext x
  have h := congrArg (fun f => f x) hπ
  simp only [RingHom.comp_apply] at h
  rw [RingHom.comp_apply, RingHom.comp_apply, h]
  exact (RingEquiv.ofBijective ι hbij).symm_apply_apply (ρ x)

/-- (⇐) If `k ∣ p - 1` and the residue is a `k`-th power, the fibre has a point. -/
theorem CF2_backward (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (a : F) (ha : a ≠ 0) (c k p : ℕ) (hk : k ≠ 0) [Fact p.Prime]
    (hpc : (c : ZMod p) ≠ 0) (hpk : (k : ZMod p) ≠ 0)
    (ρ : 𝓞 F →+* ZMod p) (w ζ : L) (hw : w ^ k = algebraMap F L a) (hζ : IsPrimitiveRoot ζ k)
    (htop : IntermediateField.adjoin F {w, ζ} = ⊤)
    (W Z : 𝓞 L) (u : 𝓞 F) (hWm : algebraMap (𝓞 L) L W = c * w)
    (hZm : algebraMap (𝓞 L) L Z = ζ) (hZ : IsPrimitiveRoot Z k)
    (hu : algebraMap (𝓞 F) F u = c * a)
    (hK : (c : 𝓞 L) * W ^ k = (c : 𝓞 L) ^ k * algebraMap (𝓞 F) (𝓞 L) u)
    (hkp : k ∣ p - 1) (hres : res F a p ρ ^ ((p - 1) / k) = 1) :
    ∃ ρ' : 𝓞 L →+* ZMod p, ρ'.comp (algebraMap (𝓞 F) (𝓞 L)) = ρ := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := hkp
  rw [hm, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hk)] at hres
  -- a prime of `𝓞 L` above the kernel of `ρ`
  have := RingHom.ker_isPrime ρ
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker ρ)
    (⊥ : Ideal (𝓞 L)) (by simp [← RingHom.ker_eq_comap_bot])
  have := hQp
  have hpQ : (p : 𝓞 L) ∈ Q := by
    have h1 : (p : 𝓞 F) ∈ RingHom.ker ρ := by
      rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    rw [← hQ, Ideal.under_def, Ideal.mem_comap, map_natCast] at h1
    exact h1
  have hQbot : Q ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at hpQ
    exact hp.ne_zero (Nat.cast_eq_zero.mp hpQ)
  have : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQbot
  have hsurj : Function.Surjective ρ := fun y => by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective y
    exact ⟨n, map_natCast ρ n⟩
  have hcard : Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) = p := by
    rw [hQ, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv, Nat.card_zmod]
  obtain ⟨σ, hσ⟩ := CF2_frob F L Q
  rw [hcard] at hσ
  have : CharP (𝓞 L ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).2
    (by rw [← map_natCast (Ideal.Quotient.mk Q)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hpQ)
  have hπ : (Ideal.Quotient.mk Q).comp (algebraMap (𝓞 F) (𝓞 L)) =
      (ZMod.castHom (dvd_refl p) (𝓞 L ⧸ Q)).comp ρ := by
    apply CF2_factor
    intro x hx
    rw [← hQ, Ideal.under_def, Ideal.mem_comap] at hx
    rw [RingHom.mem_ker, RingHom.comp_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  refine CF2_back_core F L a ha c k p hk hpc hpk ρ w ζ hw hζ htop W Z u hWm hZm hZ hu hK m hm hres
    (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective (ZMod.castHom (dvd_refl p) (𝓞 L ⧸ Q)) hπ σ
    fun x => ?_
  obtain ⟨y, hy, hyQ⟩ := hσ x
  exact ⟨y, hy, by rw [← map_pow]; exact Ideal.Quotient.eq.mpr hyQ⟩

end CMArtin

#print axioms CMArtin.CF2_setup
#print axioms CMArtin.CF2_forward
#print axioms CMArtin.CF2_back_core
#print axioms CMArtin.CF2_backward
