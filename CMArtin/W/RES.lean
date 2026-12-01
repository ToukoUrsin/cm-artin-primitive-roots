/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, part CR: residues and indices (pieces ResSpec, ClearsExists, IdxLemmas), the convenience
form `clears_res` and `finrank_kum_one`.
-/
import CMArtin.Interfaces

open Polynomial NumberField

namespace CMArtin

/-- The residue does not depend on the representation `a = u / v`. -/
theorem resSpec (F : Type) [Field F] [NumberField F] (a : F) : ResSpec F a := by
  intro p hp ρ u v huv hv
  have : Fact p.Prime := Fact.mk hp
  have h : ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧ ρ v ≠ 0 := ⟨u, v, huv, hv⟩
  have hres : ∃ u' v' : 𝓞 F, (v' : F) * a = (u' : F) ∧ ρ v' ≠ 0 ∧
      res F a p ρ = ρ u' * (ρ v')⁻¹ := by
    rw [res, dif_pos h]
    exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.2, rfl⟩
  obtain ⟨u', v', h1, h2, hr⟩ := hres
  have key : u' * v = u * v' := by
    apply RingOfIntegers.coe_injective
    rw [map_mul, map_mul]
    show (u' : F) * (v : F) = (u : F) * (v' : F)
    rw [← h1, ← huv]; ring
  have key2 : ρ u' * ρ v = ρ u * ρ v' := by
    rw [← map_mul, key, map_mul]
  rw [hr, eq_mul_inv_iff_mul_eq₀ hv, mul_right_comm, key2, mul_inv_cancel_right₀ h2]

/-- A positive integer multiple of `x` is integral. -/
theorem CR_exists_nat_multiple (F : Type) [Field F] [NumberField F] (x : F) :
    ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ ((n : F) * x) := by
  obtain ⟨y, hy, hint⟩ := exists_integral_multiples ℤ ℚ ({x} : Finset F)
  have hx : IsIntegral ℤ ((y : F) * x) := by
    have := hint x (Finset.mem_singleton_self x)
    rwa [zsmul_eq_mul] at this
  refine ⟨y.natAbs, Int.natAbs_ne_zero.mpr hy, ?_⟩
  have hcast : ((y.natAbs : ℕ) : F) = (((y.natAbs : ℕ) : ℤ) : F) := (Int.cast_natCast _).symm
  rcases Int.natAbs_eq y with h | h
  · have h' : ((y.natAbs : ℕ) : ℤ) = y := by omega
    rw [hcast, h']; exact hx
  · have h' : ((y.natAbs : ℕ) : ℤ) = -y := by omega
    rw [hcast, h', Int.cast_neg, neg_mul]; exact hx.neg

/-- Natural numbers are integral. -/
theorem CR_isIntegral_natCast (F : Type) [Field F] [NumberField F] (n : ℕ) :
    IsIntegral ℤ (n : F) := by
  have := isIntegral_algebraMap (R := ℤ) (A := F) (x := (n : ℤ))
  simpa using this

theorem clearsExists (F : Type) [Field F] [NumberField F] (a : F) : ClearsExists F a := by
  intro _
  obtain ⟨m, hm, hma⟩ := CR_exists_nat_multiple F a
  obtain ⟨n, hn, hna⟩ := CR_exists_nat_multiple F a⁻¹
  refine ⟨m * n, Nat.mul_ne_zero hm hn, ?_, ?_⟩
  · have h : ((m * n : ℕ) : F) * a = (n : F) * ((m : F) * a) := by push_cast; ring
    rw [h]; exact (CR_isIntegral_natCast F n).mul hma
  · have h : ((m * n : ℕ) : F) * a⁻¹ = (m : F) * ((n : F) * a⁻¹) := by push_cast; ring
    rw [h]; exact (CR_isIntegral_natCast F m).mul hna

/-- The residue of `a` from a clearing integer: `res = ρ(c a) / c`. -/
theorem clears_res (F : Type) [Field F] [NumberField F] (a : F) (c : ℕ) (_hc : Clears F a c)
    (p : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ c) (ρ : 𝓞 F →+* ZMod p) (u : 𝓞 F)
    (hu : (u : F) = (c : F) * a) : res F a p ρ = ρ u * ((c : ZMod p))⁻¹ := by
  have hv : ρ (c : 𝓞 F) ≠ 0 := by
    rw [map_natCast]; intro h; exact hpc ((ZMod.natCast_eq_zero_iff c p).mp h)
  have h := resSpec F a p hp ρ u (c : 𝓞 F) (by rw [hu]; simp) hv
  rwa [map_natCast] at h

/-- Arithmetic: for `o ∣ n`, `n ≠ 0`, `k ≠ 0`: `k ∣ n / o ↔ k ∣ n ∧ o ∣ n / k`. -/
theorem CR_dvd_div (n o k : ℕ) (ho : o ∣ n) (hn : n ≠ 0) (hk : k ≠ 0) :
    k ∣ n / o ↔ k ∣ n ∧ o ∣ n / k := by
  have ho0 : o ≠ 0 := by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd ho)
  constructor
  · rintro ⟨t, ht⟩
    have hn' : n = o * (k * t) := by rw [← ht]; exact (Nat.mul_div_cancel' ho).symm
    refine ⟨⟨o * t, by rw [hn']; ring⟩, ⟨t, ?_⟩⟩
    exact Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero hk) (by rw [hn']; ring)
  · rintro ⟨hk', t, ht⟩
    have hn' : n = k * (o * t) := by rw [← ht]; exact (Nat.mul_div_cancel' hk').symm
    exact ⟨t, Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero ho0) (by rw [hn']; ring)⟩

theorem idxLemmas (F : Type) [Field F] [NumberField F] (a : F) (ha : a ≠ 0) (c : ℕ)
    (hc : Clears F a c) : IdxLemmas F a c := by
  intro p hp hpc ρ
  have : Fact p.Prime := Fact.mk hp
  obtain ⟨hc0, hca, hca'⟩ := hc
  have hcp : (c : ZMod p) ≠ 0 := fun h => hpc ((ZMod.natCast_eq_zero_iff c p).mp h)
  let u : 𝓞 F := ⟨(c : F) * a, hca⟩
  let w : 𝓞 F := ⟨(c : F) * a⁻¹, hca'⟩
  have huw : u * w = (c : 𝓞 F) * (c : 𝓞 F) := by
    apply RingOfIntegers.coe_injective
    rw [map_mul, map_mul, map_natCast]
    show (c : F) * a * ((c : F) * a⁻¹) = (c : F) * (c : F)
    field_simp
  have hρ : ρ u * ρ w = (c : ZMod p) * (c : ZMod p) := by
    rw [← map_mul, huw, map_mul, map_natCast]
  have hρu : ρ u ≠ 0 := by
    intro h; rw [h, zero_mul] at hρ; exact mul_ne_zero hcp hcp hρ.symm
  have hres : res F a p ρ = ρ u * ((c : ZMod p))⁻¹ :=
    clears_res F a c ⟨hc0, hca, hca'⟩ p hp hpc ρ u rfl
  have hr0 : res F a p ρ ≠ 0 := by rw [hres]; exact mul_ne_zero hρu (inv_ne_zero hcp)
  have hpow : res F a p ρ ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr0
  have hod : orderOf (res F a p ρ) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow
  have hn : p - 1 ≠ 0 := by have := hp.two_le; omega
  refine ⟨hr0, Nat.div_dvd_of_dvd hod, fun k hk => ?_⟩
  rw [idx, CR_dvd_div (p - 1) _ k hod hn hk, orderOf_dvd_iff_pow_eq_one]

/-- `F(ζ_1, a^(1/1)) = F`. -/
theorem finrank_kum_one (F : Type) [Field F] [NumberField F] (a : F) :
    Module.finrank F (Kum F a 1) = 1 := by
  have hs : (X ^ 1 - C a : F[X]).Splits := by rw [pow_one]; exact Splits.X_sub_C a
  have h := (IsSplittingField.splits_iff (Kum F a 1) (X ^ 1 - C a : F[X])).mp hs
  exact Subalgebra.bot_eq_top_iff_finrank_eq_one.mp h.symm

end CMArtin

#print axioms CMArtin.resSpec
#print axioms CMArtin.clearsExists
#print axioms CMArtin.idxLemmas
#print axioms CMArtin.clears_res
#print axioms CMArtin.finrank_kum_one
