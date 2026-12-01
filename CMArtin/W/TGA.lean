/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, torus form, part TG (stage 3): no inertia in `F(w, ζ)/F0` at primes not dividing `c k n`.
`TG_free_core` is adapted from `CF1_free` (CMArtin/W/FT.lean) and `CF2_back_core` (CMArtin/W/FNB.lean):
the target `ZMod p` is replaced by an arbitrary domain `T` (1 Dec 2026).
-/
import Mathlib
import CMArtin.InterfacesT
import CMArtin.W.FNA

open NumberField Polynomial

namespace CMArtin

/-- An automorphism of `L = F(w, ζ)` over `F` that is the identity after a ring homomorphism
`π : 𝓞 L →+* T` to a domain in which `c` and `k` are not zero is the identity. -/
theorem TG_free_core (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (a : F) (ha : a ≠ 0) (c : ℕ)
    (hca : IsIntegral ℤ ((c : F) * a)) (hca' : IsIntegral ℤ ((c : F) * a⁻¹))
    (k : ℕ) (hk : k ≠ 0) (w ζ : L) (hw : w ^ k = algebraMap F L a) (hζ : IsPrimitiveRoot ζ k)
    (htop : IntermediateField.adjoin F {w, ζ} = ⊤)
    {T : Type*} [CommRing T] [IsDomain T] (π : 𝓞 L →+* T) (hcT : (c : T) ≠ 0)
    (hkT : (k : T) ≠ 0) (g : L ≃ₐ[F] L)
    (hg : ∀ x y : 𝓞 L, algebraMap (𝓞 L) L y = g (algebraMap (𝓞 L) L x) → π y = π x) :
    g = 1 := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
  have : NeZero k := ⟨hk⟩
  have hinj : Function.Injective (algebraMap (𝓞 L) L) := IsFractionRing.injective (𝓞 L) L
  have haL : algebraMap F L a ≠ 0 := by
    rw [Ne, map_eq_zero]; exact ha
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, zero_pow hk] at hw; exact haL hw.symm
  have hcpow : ((c : L)) ^ k = (c : L) ^ (k - 1) * c := by
    rw [← pow_succ, Nat.sub_add_cancel hkpos]
  have hcint : IsIntegral ℤ (c : L) := by
    have := isIntegral_algebraMap (R := ℤ) (A := L) (x := (c : ℤ))
    simpa using this
  have hWint : IsIntegral ℤ ((c : L) * w) := by
    apply IsIntegral.of_pow hkpos
    have : ((c : L) * w) ^ k = (c : L) ^ (k - 1) * algebraMap F L ((c : F) * a) := by
      rw [mul_pow, hw, hcpow, map_mul, map_natCast, mul_assoc]
    rw [this]
    exact (hcint.pow _).mul hca.algebraMap
  have hW'int : IsIntegral ℤ ((c : L) * w⁻¹) := by
    apply IsIntegral.of_pow hkpos
    have : ((c : L) * w⁻¹) ^ k = (c : L) ^ (k - 1) * algebraMap F L ((c : F) * a⁻¹) := by
      rw [mul_pow, inv_pow, hw, hcpow, map_mul, map_natCast, map_inv₀, mul_assoc]
    rw [this]
    exact (hcint.pow _).mul hca'.algebraMap
  have hζint : IsIntegral ℤ ζ := hζ.isIntegral hkpos
  obtain ⟨W, hW⟩ : ∃ W : 𝓞 L, algebraMap (𝓞 L) L W = c * w := ⟨⟨_, hWint⟩, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W' : 𝓞 L, algebraMap (𝓞 L) L W' = c * w⁻¹ := ⟨⟨_, hW'int⟩, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : 𝓞 L, algebraMap (𝓞 L) L Z = ζ := ⟨⟨_, hζint⟩, rfl⟩
  have hWW' : W * W' = (c : 𝓞 L) ^ 2 := by
    apply hinj
    rw [map_mul, map_pow, map_natCast, hW, hW']
    field_simp
  have hρW : π W ≠ 0 := by
    intro h0
    have := congrArg π hWW'
    rw [map_mul, h0, zero_mul, map_pow, map_natCast] at this
    exact hcT (pow_eq_zero_iff (two_ne_zero) |>.mp this.symm)
  have hπk : π (k : 𝓞 L) ≠ 0 := by rwa [map_natCast]
  have hZk : Z ^ k = 1 := by
    apply hinj
    rw [map_pow, map_one, hZ]; exact hζ.pow_eq_one
  -- g fixes w
  have hgw : g w = w := by
    have h1 : (g w * w⁻¹) ^ k = 1 := by
      rw [mul_pow, ← map_pow, hw, g.commutes, inv_pow, hw, mul_inv_cancel₀ haL]
    obtain ⟨i, -, hiw⟩ := hζ.eq_pow_of_pow_eq_one h1
    have hgw' : g w = ζ ^ i * w := by
      rw [hiw, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
    have hco : algebraMap (𝓞 L) L (Z ^ i * W) = g (algebraMap (𝓞 L) L W) := by
      rw [map_mul, map_pow, hZ, hW, map_mul, map_natCast, hgw']
      ring
    have h2 := hg W (Z ^ i * W) hco
    rw [map_mul] at h2
    have h3 : π (Z ^ i) = 1 := mul_right_cancel₀ hρW (h2.trans (one_mul _).symm)
    have h4 : Z ^ i = 1 := CF2_root_inj π k hπk (Z ^ i)
      (by rw [← pow_mul, mul_comm, pow_mul, hZk, one_pow]) h3
    have h5 : ζ ^ i = 1 := by
      have := congrArg (algebraMap (𝓞 L) L) h4
      rwa [map_pow, map_one, hZ] at this
    rw [hgw', h5, one_mul]
  -- g fixes ζ
  have hgζ : g ζ = ζ := by
    have h1 : (g ζ) ^ k = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    obtain ⟨j, -, hjζ⟩ := hζ.eq_pow_of_pow_eq_one h1
    have hco : algebraMap (𝓞 L) L (Z ^ j) = g (algebraMap (𝓞 L) L Z) := by
      rw [map_pow, hZ]; exact hjζ
    have h2 := hg Z (Z ^ j) hco
    have h3 : Z ^ j * Z ^ (k - 1) = 1 := by
      apply CF2_root_inj π k hπk
      · rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm (k - 1), pow_mul, pow_mul,
          hZk, one_pow, one_pow, one_mul]
      · rw [map_mul, h2, ← map_mul, ← pow_succ', hk1, hZk, map_one]
    have h4 : Z ^ j = Z := by
      have h := congrArg (· * Z) h3
      simp only [mul_assoc, ← pow_succ, hk1, hZk, mul_one, one_mul] at h
      exact h
    have h5 := congrArg (algebraMap (𝓞 L) L) h4
    rw [map_pow, hZ] at h5
    rw [← hjζ, h5]
  -- so g is the identity
  ext x
  have hx : x ∈ IntermediateField.adjoin F ({w, ζ} : Set L) := by rw [htop]; trivial
  show g x = x
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact hgw
    · exact hgζ
  | algebraMap y => exact g.commutes y
  | add y z _ _ hy hz => rw [map_add, hy, hz]
  | inv y _ hy => rw [map_inv₀, hy]
  | mul y z _ _ hy hz => rw [map_mul, hy, hz]

/-- Step 1: no inertia in `L/F0`, `L = F(w, ζ)`, `F/F0` with group `{1, cF}`, `cF δ = -δ`,
`n ∈ (2δ)`: an automorphism of `L` over `F0` that is the identity after `π : 𝓞 L →+* T` (`T` a
domain in which `n`, `c`, `k` are not zero) is the identity. -/
theorem TG_noInertia (F0 F L : Type*) [Field F0] [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F0 F] [Algebra F L] [Algebra F0 L] [IsScalarTower F0 F L]
    [Normal F0 F] (a : F) (ha : a ≠ 0) (c : ℕ)
    (hca : IsIntegral ℤ ((c : F) * a)) (hca' : IsIntegral ℤ ((c : F) * a⁻¹))
    (cF : F ≃ₐ[F0] F) (hcF : ∀ σ : F ≃ₐ[F0] F, σ = 1 ∨ σ = cF)
    (δ : 𝓞 F) (hδ : cF (algebraMap (𝓞 F) F δ) = - algebraMap (𝓞 F) F δ)
    (n : ℕ) (hn : (n : 𝓞 F) ∈ Ideal.span {2 * δ})
    (k : ℕ) (hk : k ≠ 0) (w ζ : L) (hw : w ^ k = algebraMap F L a) (hζ : IsPrimitiveRoot ζ k)
    (htop : IntermediateField.adjoin F {w, ζ} = ⊤)
    {T : Type*} [CommRing T] [IsDomain T] (π : 𝓞 L →+* T) (hnT : (n : T) ≠ 0)
    (hcT : (c : T) ≠ 0) (hkT : (k : T) ≠ 0) (σ : L ≃ₐ[F0] L)
    (hσ : ∀ x y : 𝓞 L, algebraMap (𝓞 L) L y = σ (algebraMap (𝓞 L) L x) → π y = π x) :
    σ = 1 := by
  have hres : ∀ x : F, σ (algebraMap F L x) = algebraMap F L (σ.restrictNormal F x) :=
    fun x => (AlgEquiv.restrictNormal_commutes σ F x).symm
  rcases hcF (σ.restrictNormal F) with h1 | h1
  · rw [h1] at hres
    let σF : L ≃ₐ[F] L := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun x => by
      have := hres x
      rw [AlgEquiv.one_apply] at this
      exact this)
    have h2 : σF = 1 := TG_free_core F L a ha c hca hca' k hk w ζ hw hζ htop π hcT hkT σF
      (fun x y h => hσ x y h)
    ext x
    exact congrArg (fun f : L ≃ₐ[F] L => f x) h2
  · exfalso
    rw [h1] at hres
    have hx : algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) δ) =
        algebraMap F L (algebraMap (𝓞 F) F δ) := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L,
        IsScalarTower.algebraMap_apply (𝓞 F) F L]
    have h2 := hσ (algebraMap (𝓞 F) (𝓞 L) δ) (-(algebraMap (𝓞 F) (𝓞 L) δ))
      (by rw [map_neg, hx, hres, hδ, map_neg])
    have h3 : π (algebraMap (𝓞 F) (𝓞 L) (2 * δ)) = 0 := by
      rw [map_neg] at h2
      rw [map_mul, map_ofNat, map_mul, map_ofNat]
      linear_combination -h2
    have h4 : Ideal.span {2 * δ} ≤ RingHom.ker (π.comp (algebraMap (𝓞 F) (𝓞 L))) := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact h3
    have h5 := h4 hn
    rw [RingHom.mem_ker, RingHom.comp_apply, map_natCast, map_natCast] at h5
    exact hnT h5

end CMArtin

#print axioms CMArtin.TG_free_core
#print axioms CMArtin.TG_noInertia
