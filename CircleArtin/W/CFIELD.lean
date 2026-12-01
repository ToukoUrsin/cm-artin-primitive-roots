/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
CFIELD: the circle division fields `M_k` (splitting field of `D_k(X, 25) - 6·5^(k-1)`) are Galois over
`ℚ` and totally real.
-/
import Mathlib
import CircleArtin.Interfaces

open Polynomial NumberField

namespace CircleArtin

theorem circleGalois : CircleGalois := by
  intro k
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Dickson identity: `D_n(u + v, u v) = u^n + v^n`. -/
theorem CFIELD_dickson_add {R : Type*} [CommRing R] (c u v : R) (h : u * v = c) :
    ∀ n : ℕ, (dickson 1 c n).eval (u + v) = u ^ n + v ^ n
  | 0 => by
    simp only [pow_zero, dickson_zero]; norm_num
  | 1 => by simp only [eval_X, dickson_one, pow_one]
  | n + 2 => by
    simp only [eval_sub, eval_mul, CFIELD_dickson_add c u v h _, eval_X, dickson_add_two, eval_C]
    subst h
    ring

/-- Every complex root of `D_k(X, 25) - 6·5^(k-1)`, `k ≠ 0`, is real. -/
theorem CFIELD_root_real (k : ℕ) (hk : k ≠ 0) (x : ℂ)
    (hx : (dickson 1 (25 : ℂ) k - C ((6 : ℂ) * 5 ^ (k - 1))).eval x = 0) :
    (starRingEnd ℂ) x = x := by
  obtain ⟨u, v, huv, rfl⟩ : ∃ u v : ℂ, u * v = 25 ∧ x = u + v := by
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = x ^ 2 - 100 := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
    exact ⟨(x + s) / 2, (x - s) / 2, by linear_combination (-1 / 4 : ℂ) * hs, by ring⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero hk
  rw [eval_sub, eval_C, CFIELD_dickson_add (25 : ℂ) u v huv, Nat.add_sub_cancel] at hx
  have hsum : u ^ (m + 1) + v ^ (m + 1) = 6 * 5 ^ m := by linear_combination hx
  have h5 : (5 : ℂ) ≠ 0 := by norm_num
  have hab : (u / 5) * (v / 5) = 1 := by linear_combination (1 / 25 : ℂ) * huv
  have hsum' : (u / 5) ^ (m + 1) + (v / 5) ^ (m + 1) = 6 / 5 := by
    rw [div_pow, div_pow, ← add_div, hsum, pow_succ,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero _ h5) h5) h5]
    ring
  have hprod : (u / 5) ^ (m + 1) * (v / 5) ^ (m + 1) = 1 := by
    rw [← mul_pow, hab, one_pow]
  -- `s = (u/5)^k` satisfies `s + s⁻¹ = 6/5`, so `s = (3 ± 4i)/5` and `|s| = 1`
  have hns : Complex.normSq ((u / 5) ^ (m + 1)) = 1 := by
    have hfac : ((u / 5) ^ (m + 1) - (((3 / 5 : ℝ) : ℂ) + ((4 / 5 : ℝ) : ℂ) * Complex.I)) *
        ((u / 5) ^ (m + 1) - (((3 / 5 : ℝ) : ℂ) + ((-4 / 5 : ℝ) : ℂ) * Complex.I)) = 0 := by
      push_cast
      linear_combination (u / 5) ^ (m + 1) * hsum' - hprod - (16 / 25 : ℂ) * Complex.I_sq
    rcases mul_eq_zero.mp hfac with h | h
    · rw [sub_eq_zero.mp h, Complex.normSq_add_mul_I]; norm_num
    · rw [sub_eq_zero.mp h, Complex.normSq_add_mul_I]; norm_num
  have hna : Complex.normSq (u / 5) = 1 := by
    rw [map_pow] at hns
    exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) (Nat.succ_ne_zero m)).mp hns
  have hca : (starRingEnd ℂ) (u / 5) = v / 5 := by
    have h1 : (u / 5) * (starRingEnd ℂ) (u / 5) = 1 := by
      rw [Complex.mul_conj, hna]; norm_num
    calc (starRingEnd ℂ) (u / 5) = ((u / 5) * (v / 5)) * (starRingEnd ℂ) (u / 5) := by
          rw [hab, one_mul]
      _ = (v / 5) * ((u / 5) * (starRingEnd ℂ) (u / 5)) := by ring
      _ = v / 5 := by rw [h1, mul_one]
  have hcu : (starRingEnd ℂ) u = v := by
    rw [map_div₀, map_ofNat] at hca
    linear_combination (5 : ℂ) * hca
  have hcv : (starRingEnd ℂ) v = u := by rw [← hcu, Complex.conj_conj]
  rw [map_add, hcu, hcv, add_comm]

/-- The value of `divPoly k` at a point of a `ℚ`-algebra. -/
theorem CFIELD_aeval_divPoly {L : Type*} [Field L] [Algebra ℚ L] (k : ℕ) (y : L) :
    aeval y (divPoly k) = (dickson 1 (25 : L) k - C ((6 : L) * 5 ^ (k - 1))).eval y := by
  have h1 : aeval y (divPoly k) = aeval y (divPolyZ k) := by
    rw [divPoly, ← algebraMap_int_eq, aeval_map_algebraMap]
  rw [h1, divPolyZ, aeval_def, eval₂_eq_eval_map, Polynomial.map_sub, map_dickson, Polynomial.map_C]
  simp

theorem circleTotallyReal : CircleTotallyReal := by
  intro k hk
  refine ⟨fun w => ?_⟩
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  set φ : CircleField k →+* ℂ := w.embedding
  have hfg : (ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet (divPoly k)) ?_
    intro x hx
    have hx0 : aeval x (divPoly k) = 0 := by
      classical
      exact (mem_rootSet'.mp hx).2
    have hφ : aeval (φ.toRatAlgHom x) (divPoly k) = 0 := by
      rw [aeval_algHom_apply, hx0, map_zero]
    rw [CFIELD_aeval_divPoly] at hφ
    exact CFIELD_root_real k hk _ hφ
  ext x
  have := congrArg (fun f : CircleField k →ₐ[ℚ] ℂ => f x) hfg
  simpa using this

end CircleArtin

#print axioms CircleArtin.circleGalois
#print axioms CircleArtin.circleTotallyReal
