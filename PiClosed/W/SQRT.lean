/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

SQRT (part DSQRT, 1 December 2026): `PiClosed.sqrtIff`.  For `ℓ = m² + n²` an odd prime and squarefree
`k`, `a = (m + n i)/(m - n i)` is a square in `ℚ(i, ζ_k) = ℚ(ζ_lcm(4,k))` iff `ℓ ∣ k`.

* `y² (m - n i) = m + n i` is solvable iff `z² = ℓ` is (`z = y (m - n i)`, `y = z/(m - n i)`).
* `lcm(4,k) = 4k'`, `k'` odd squarefree; `K' = ℚ(ζ^4) = ℚ(ζ_k')`, `[K : K'] = 2`, `i ∉ K'`, so `1, i` is a
  basis of `K` over `K'`; `(u + v i)² = s` gives `uv = 0`, so `u² = s` or `v² = -s` in `K'`, and
  `Artin.sqrtInCyclotomic` (conductor `k'`) decides both.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces
import ArtinPrimitiveRoots.W.SQRT1
import PiArtin.Interfaces
import PiArtin.W.DEGA
import PiClosed.Interfaces

open Polynomial

namespace PiClosed

open PiArtin

/-- An odd prime that is a sum of two squares is `1 mod 4`. -/
theorem DSQRT_ell_mod4 (m n : ℤ) (h : PiArtin.Good m n) : ell m n ≡ 1 [ZMOD 4] := by
  have hodd : ¬ (2 : ℤ) ∣ m ^ 2 + n ^ 2 := by
    intro h2
    have h2' : (2 : ℕ) ∣ (m ^ 2 + n ^ 2).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr h2
      simpa using this
    have h3 : (m ^ 2 + n ^ 2).natAbs = 2 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two h.1).mp h2').symm
    have h4 : 0 ≤ m ^ 2 + n ^ 2 := by positivity
    have h5 : (((m ^ 2 + n ^ 2).natAbs : ℕ) : ℤ) = m ^ 2 + n ^ 2 := Int.natAbs_of_nonneg h4
    rw [h3] at h5
    exact h.2 (by exact_mod_cast h5.symm)
  unfold ell
  rcases Int.even_or_odd' m with ⟨a, rfl | rfl⟩ <;> rcases Int.even_or_odd' n with ⟨b, rfl | rfl⟩
  · exact absurd ⟨2 * a ^ 2 + 2 * b ^ 2, by ring⟩ hodd
  · exact Int.modEq_iff_dvd.mpr ⟨-(a ^ 2 + b ^ 2 + b), by ring⟩
  · exact Int.modEq_iff_dvd.mpr ⟨-(a ^ 2 + a + b ^ 2), by ring⟩
  · exact absurd ⟨2 * a ^ 2 + 2 * a + 2 * b ^ 2 + 2 * b + 1, by ring⟩ hodd

/-- `lcm(4, k) = 4 k'` with `k'` the odd part of the squarefree `k`. -/
theorem DSQRT_oddpart (k : ℕ) (hk : Squarefree k) :
    ∃ k' : ℕ, Odd k' ∧ Squarefree k' ∧ Nat.lcm 4 k = 4 * k' ∧ (k = k' ∨ k = 2 * k') := by
  rcases Nat.even_or_odd' k with ⟨c, rfl | rfl⟩
  · have hc : Odd c := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨d, rfl⟩
      have h2 : IsUnit 2 := hk 2 ⟨d, by ring⟩
      exact absurd (Nat.isUnit_iff.mp h2) (by norm_num)
    refine ⟨c, hc, hk.squarefree_of_dvd ⟨2, by ring⟩, ?_, Or.inr rfl⟩
    have h := Nat.lcm_mul_left 2 2 c
    rw [(Nat.coprime_two_left.mpr hc).lcm_eq_mul] at h
    calc Nat.lcm 4 (2 * c) = Nat.lcm (2 * 2) (2 * c) := rfl
      _ = 2 * (2 * c) := h
      _ = 4 * c := by ring
  · refine ⟨2 * c + 1, ⟨c, rfl⟩, hk, ?_, Or.inl rfl⟩
    have h1 : Nat.Coprime (2 ^ 2) (2 * c + 1) :=
      Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr ⟨c, rfl⟩)
    exact Nat.Coprime.lcm_eq_mul h1

/-- `a = π/π̄` is a square iff `ℓ = π π̄` is. -/
theorem DSQRT_norm (m n : ℤ) (h : PiArtin.Good m n) {K : Type*} [Field K] [CharZero K] (I : K)
    (hI : I ^ 2 = -1) :
    (∃ y : K, y ^ 2 * ((m : K) - (n : K) * I) = (m : K) + (n : K) * I) ↔
      ∃ z : K, z ^ 2 = ((ell m n : ℤ) : K) := by
  have hl : ((ell m n : ℤ) : K) = ((m : K) + (n : K) * I) * ((m : K) - (n : K) * I) := by
    unfold ell; push_cast; linear_combination (n : K) ^ 2 * hI
  have hl0 : ((ell m n : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (PDEG_ell_ne_zero m n h)
  have hb : (m : K) - (n : K) * I ≠ 0 := fun h0 => hl0 (by rw [hl, h0, mul_zero])
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y * ((m : K) - (n : K) * I), by rw [hl, ← hy]; ring⟩
  · rintro ⟨z, hz⟩
    refine ⟨z / ((m : K) - (n : K) * I), ?_⟩
    rw [div_pow, hz, hl, sq, mul_div_mul_right _ _ hb, div_mul_cancel₀ _ hb]

/-- `√s ∈ ℚ(ζ_lcm(4,k))` iff `s ∣ k`, for squarefree `s ≡ 1 mod 4`, `s ≠ 1`, and squarefree `k`. -/
theorem DSQRT_sqrt_four (s : ℤ) (hs : Squarefree s) (hs1 : s ≠ 1) (hs4 : s ≡ 1 [ZMOD 4])
    (k : ℕ) (hk : Squarefree k) (K : Type) [Field K] [CharZero K]
    [IsCyclotomicExtension {Nat.lcm 4 k} ℚ K] (I : K) (hI : I ^ 2 = -1) :
    (∃ z : K, z ^ 2 = (s : K)) ↔ s ∣ (k : ℤ) := by
  obtain ⟨k', hodd, hk', hlcm, hkk'⟩ := DSQRT_oddpart k hk
  have hs4' : s % 4 = 1 % 4 := hs4
  have hns1 : -s ≠ 1 := by omega
  have hdvd : s ∣ (k : ℤ) ↔ s ∣ (k' : ℤ) := by
    rcases hkk' with h | h
    · rw [h]
    · have hcop : IsCoprime s 2 := by
        obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hs4
        exact ⟨1, 2 * c, by linarith⟩
      rw [h]; push_cast
      exact ⟨fun h' => hcop.dvd_of_dvd_mul_left h', fun h' => Dvd.dvd.mul_left h' 2⟩
  have hk'0 : k' ≠ 0 := hk'.ne_zero
  have : NeZero k' := ⟨hk'0⟩
  have hN0 : Nat.lcm 4 k ≠ 0 := by rw [hlcm]; omega
  have : NeZero (Nat.lcm 4 k) := ⟨hN0⟩
  have hζ := IsCyclotomicExtension.zeta_spec (Nat.lcm 4 k) ℚ K
  have hξ : IsPrimitiveRoot (IsCyclotomicExtension.zeta (Nat.lcm 4 k) ℚ K ^ 4) k' :=
    hζ.pow (Nat.pos_of_ne_zero hN0) hlcm
  set K' : IntermediateField ℚ K :=
    IntermediateField.adjoin ℚ {IsCyclotomicExtension.zeta (Nat.lcm 4 k) ℚ K ^ 4} with hK'def
  have hcyc : IsCyclotomicExtension {k'} ℚ K' :=
    hξ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap ℚ K').injective
  have hfrK : Module.finrank ℚ K = 2 * k'.totient := by
    rw [IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hN0)), hlcm,
      Nat.totient_mul (Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hodd) : Nat.Coprime (2 ^ 2) k')]
    rfl
  have hfrK' : Module.finrank ℚ K' = k'.totient :=
    IsCyclotomicExtension.finrank K' (cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hk'0))
  have hfr : Module.finrank K' K = 2 := by
    have h3 := Module.finrank_mul_finrank ℚ K' K
    rw [hfrK, hfrK'] at h3
    have hpos : 0 < k'.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hk'0)
    exact Nat.eq_of_mul_eq_mul_left hpos (by rw [h3, mul_comm])
  have hS := fun (t : ℤ) (ht : Squarefree t) (ht1 : t ≠ 1) =>
    Artin.sqrtInCyclotomic t k' ht ht1 hk' K'
  have hsm : ∀ (a : K') (x : K), a • x = (a : K) * x := fun a x => rfl
  -- i is not in K'
  have hnoI : ∀ x : K', x ^ 2 ≠ -1 := by
    intro x hx
    have h1 := ((hS (-1) (Int.isUnit_iff.mpr (Or.inr rfl)).squarefree (by decide)).mp
      ⟨x, by rw [hx]; push_cast; rfl⟩).1
    exact absurd h1 (by decide)
  have hli : LinearIndependent K' ![(1 : K), I] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    rw [hsm, hsm, mul_one] at hab
    by_cases hb : b = 0
    · subst hb
      have ha : (a : K) = 0 := by simpa using hab
      exact ⟨by exact_mod_cast ha, rfl⟩
    · exfalso
      have h2 : (a : K) ^ 2 = -(b : K) ^ 2 := by
        linear_combination ((a : K) - (b : K) * I) * hab + (b : K) ^ 2 * hI
      have h2' : a ^ 2 = -b ^ 2 := by exact_mod_cast h2
      refine hnoI (a / b) ?_
      rw [div_pow, h2', neg_div, div_self (pow_ne_zero 2 hb)]
  constructor
  · rintro ⟨z, hz⟩
    rw [hdvd]
    let B := basisOfLinearIndependentOfCardEqFinrank hli (by rw [hfr]; rfl)
    have hzr := B.sum_repr z
    rw [Fin.sum_univ_two, coe_basisOfLinearIndependentOfCardEqFinrank] at hzr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsm, mul_one] at hzr
    generalize B.repr z 0 = u at hzr
    generalize B.repr z 1 = v at hzr
    have hexp : ((u ^ 2 - v ^ 2 - (s : K') : K') : K) * 1 + ((u * v + u * v : K') : K) * I = 0 := by
      push_cast
      rw [← hzr] at hz
      linear_combination hz - (v : K) ^ 2 * hI
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp hli _ _ (by rw [hsm, hsm]; exact hexp)
    have huv : u = 0 ∨ v = 0 :=
      mul_eq_zero.mp (by linear_combination (1 / 2 : K') * h2)
    rcases huv with hu | hv
    · exfalso
      have hv2 : v ^ 2 = ((-s : ℤ) : K') := by
        push_cast; rw [hu] at h1; linear_combination -h1
      have h4 := ((hS (-s) (by rwa [← Int.squarefree_natAbs, Int.natAbs_neg,
        Int.squarefree_natAbs]) hns1).mp ⟨v, hv2⟩).1
      have h4' : (-s) % 4 = 1 % 4 := h4
      omega
    · have hu2 : u ^ 2 = (s : K') := by rw [hv] at h1; linear_combination h1
      exact ((hS s hs hs1).mp ⟨u, hu2⟩).2
  · intro hd
    rw [hdvd] at hd
    obtain ⟨y, hy⟩ := (hS s hs hs1).mpr ⟨hs4, hd⟩
    exact ⟨(y : K), by exact_mod_cast congrArg (fun x : K' => (x : K)) hy⟩

theorem sqrtIff (m n : ℤ) (h : PiArtin.Good m n) : SqrtIff m n := by
  intro k hk K _ _ _ I hI
  rw [DSQRT_norm m n h I hI]
  have hp := PDEG_ell_prime m n h
  exact DSQRT_sqrt_four (ell m n) hp.squarefree hp.ne_one (DSQRT_ell_mod4 m n h) k hk K I hI

end PiClosed

#print axioms PiClosed.sqrtIff
