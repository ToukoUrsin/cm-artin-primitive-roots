/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
Adapted from ArtinPrimitiveRoots/W/MID.lean and W/MID2.lean on 30 November 2026: the exponent 1/2 of the window is
replaced by 1 - θ ∈ (0, 1/2], and p - 1 by n p ∈ {p - 1, p + 1} (both Brun–Titchmarsh bounds are used).
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces2
import ArtinPrimitiveRoots.W.RECIP
import ArtinPrimitiveRoots.W.MID
import RankArtin.Sieve5

/-!
# CBTM: the middle range (N^(1-θ)/log⁵N, N^(1-θ) log N] from the two weak Brun–Titchmarsh bounds

`CBT_primeRecipWindow`: ∑ 1/q over the primes of the window ≤ (136 log 4 / c) log log N / log N for the
exponent c = 1 - θ > 0 (dyadic blocks, `Artin.recip_dyadic`); then the union bound.
-/

open Filter Finset
open scoped Topology
open Artin

namespace RankArtin

open scoped Classical

/-- Union bound: a prime p < N such that n p ∈ {p - 1, p + 1} has a prime factor q in (a, b] is
counted in the progression 1 mod q or -1 mod q, and q ≤ p + 1 ≤ N. -/
lemma CBT_mid_card_le (N : ℕ) (a b : ℝ) (n : ℕ → ℕ) (hn : ∀ p : ℕ, n p = p - 1 ∨ n p = p + 1) :
    (#{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ a < q ∧ (q : ℝ) ≤ b ∧ q ∣ n p} : ℝ) ≤
      ∑ q ∈ {q ∈ (N + 1).primesBelow | a < ((q : ℕ) : ℝ) ∧ ((q : ℕ) : ℝ) ≤ b},
        ((#{p ∈ N.primesBelow | q ∣ p - 1} : ℝ) + (#{p ∈ N.primesBelow | q ∣ p + 1} : ℝ)) := by
  have h : {p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ a < q ∧ (q : ℝ) ≤ b ∧ q ∣ n p} ⊆
      ({q ∈ (N + 1).primesBelow | a < ((q : ℕ) : ℝ) ∧ ((q : ℕ) : ℝ) ≤ b}).biUnion
        (fun q => {p ∈ N.primesBelow | q ∣ p - 1} ∪ {p ∈ N.primesBelow | q ∣ p + 1}) := by
    intro p hp
    simp only [mem_filter, Nat.mem_primesBelow] at hp
    obtain ⟨⟨hpN, hp⟩, q, hq, haq, hqb, hqp⟩ := hp
    have hp2 := hp.two_le
    simp only [mem_biUnion, mem_filter, mem_union, Nat.mem_primesBelow]
    rcases hn p with h1 | h1
    · rw [h1] at hqp
      have hqle : q ≤ p - 1 := Nat.le_of_dvd (by omega) hqp
      exact ⟨q, ⟨⟨by omega, hq⟩, haq, hqb⟩, Or.inl ⟨⟨hpN, hp⟩, hqp⟩⟩
    · rw [h1] at hqp
      have hqle : q ≤ p + 1 := Nat.le_of_dvd (by omega) hqp
      exact ⟨q, ⟨⟨by omega, hq⟩, haq, hqb⟩, Or.inr ⟨⟨hpN, hp⟩, hqp⟩⟩
  have h2 : #{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ a < q ∧ (q : ℝ) ≤ b ∧ q ∣ n p} ≤
      ∑ q ∈ {q ∈ (N + 1).primesBelow | a < ((q : ℕ) : ℝ) ∧ ((q : ℕ) : ℝ) ≤ b},
        (#{p ∈ N.primesBelow | q ∣ p - 1} + #{p ∈ N.primesBelow | q ∣ p + 1}) :=
    (card_le_card h).trans (card_biUnion_le.trans (sum_le_sum fun q _ => card_union_le _ _))
  exact_mod_cast h2

/-- ∑ 1/q over the primes q of the window (N^c / log⁵ N, N^c log N], for a fixed exponent c > 0. -/
theorem CBT_primeRecipWindow (c : ℝ) (hc : 0 < c) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ M : ℕ,
    ∑ q ∈ {q ∈ M.primesBelow | (N : ℝ) ^ c / Real.log N ^ 5 < ((q : ℕ) : ℝ) ∧
        ((q : ℕ) : ℝ) ≤ (N : ℝ) ^ c * Real.log N},
      (1 / (q : ℝ)) ≤ 136 * Real.log 4 / c * Real.log (Real.log N) / Real.log N := by
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have e1 : ∀ᶠ x : ℝ in atTop, 8 * Real.log 2 / c ≤ x := eventually_ge_atTop _
  have e2 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ c / 40 * x := by
    have := Real.isLittleO_log_id_atTop.bound (c := c / 40) (by positivity)
    filter_upwards [this, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    simp only [Real.norm_eq_abs, id] at hx
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at hx
    linarith [le_abs_self (Real.log x)]
  have e3 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hL.eventually (e1.and (e2.and e3)))
  refine ⟨N₀, fun N hN M => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hN₀ N hN
  set L := Real.log (N : ℝ) with hLdef
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have c1' : 8 * Real.log 2 ≤ c * L := by
    rw [div_le_iff₀ hc] at c1
    linarith
  have hLpos : 0 < L := by
    by_contra hneg
    have : c * L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.mp hneg)
    linarith
  have hNpos : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hLdef; linarith
    · exact_mod_cast h
  have hNc : 0 < (N : ℝ) ^ c := Real.rpow_pos_of_pos hNpos _
  set A := (N : ℝ) ^ c / L ^ 5 with hA
  have hApos : 0 < A := div_pos hNc (pow_pos hLpos 5)
  have hlogA2 : Real.log (A / 2) = c * L - 5 * Real.log L - Real.log 2 := by
    rw [hA, Real.log_div hApos.ne' (by norm_num), Real.log_div hNc.ne' (pow_pos hLpos 5).ne',
      Real.log_rpow hNpos, Real.log_pow, ← hLdef]
    push_cast; ring
  have hlogA2' : c * L / 4 ≤ Real.log (A / 2) := by rw [hlogA2]; linarith
  have hA4 : 4 ≤ A := by
    have h1 : Real.log 2 ≤ Real.log (A / 2) := by linarith
    have := (Real.log_le_log_iff (by norm_num) (by positivity)).mp h1
    linarith
  set a := ⌊A⌋₊ with ha
  have ha4 : 4 ≤ a := Nat.le_floor (by exact_mod_cast hA4)
  have haA : (a : ℝ) ≤ A := Nat.floor_le hApos.le
  have haA2 : A / 2 < a := by
    have := Nat.lt_floor_add_one A
    linarith
  have hloga : c * L / 4 ≤ Real.log a := hlogA2'.trans (Real.log_le_log (by positivity) haA2.le)
  have hlogapos : 0 < Real.log a := by linarith
  set J := ⌈8 * Real.log L / Real.log 2⌉₊ with hJ
  have hJ1 : 8 * Real.log L / Real.log 2 ≤ J := Nat.le_ceil _
  have hJ2 : (J : ℝ) < 8 * Real.log L / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) (by linarith))
  have hJ13 : (J : ℝ) ≤ 17 * Real.log L := by
    have : 8 * Real.log L / Real.log 2 ≤ 16 * Real.log L := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hlog2.le (by linarith : (0 : ℝ) ≤ Real.log L)]
    linarith
  have hpow : 2 * L ^ 6 ≤ (2 : ℝ) ^ J := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    have : 8 * Real.log L ≤ J * Real.log 2 := by rwa [div_le_iff₀ (by linarith)] at hJ1
    push_cast
    linarith
  have hB : (N : ℝ) ^ c * L < ((a * 2 ^ J : ℕ) : ℝ) := by
    push_cast
    have h1 : (N : ℝ) ^ c * L = A / 2 * (2 * L ^ 6) := by
      rw [hA]; field_simp
    rw [h1]
    calc A / 2 * (2 * L ^ 6) ≤ A / 2 * 2 ^ J := mul_le_mul_of_nonneg_left hpow (by linarith)
      _ < a * 2 ^ J := mul_lt_mul_of_pos_right haA2 (by positivity)
  refine le_trans (b := ∑ q ∈ Ico a (a * 2 ^ J), (if q.Prime then 1 / (q : ℝ) else 0)) ?_ ?_
  · rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      rw [mem_filter] at hq ⊢
      obtain ⟨hqN, hq1, hq2⟩ := hq
      refine ⟨mem_Ico.mpr ⟨?_, ?_⟩, Nat.prime_of_mem_primesBelow hqN⟩
      · have : (a : ℝ) < q := lt_of_le_of_lt haA hq1
        exact_mod_cast this.le
      · have : (q : ℝ) < ((a * 2 ^ J : ℕ) : ℝ) := lt_of_le_of_lt hq2 hB
        exact_mod_cast this
    · intro i _ _; positivity
  · calc ∑ q ∈ Ico a (a * 2 ^ J), (if q.Prime then 1 / (q : ℝ) else 0)
          ≤ J * (2 * Real.log 4 / Real.log a) := recip_dyadic a (by omega) J
      _ ≤ (17 * Real.log L) * (2 * Real.log 4 / (c * L / 4)) := by
          apply mul_le_mul hJ13 _ (div_pos (by positivity) hlogapos).le (by linarith)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hloga
      _ = 136 * Real.log 4 / c * Real.log L / L := by
          first | (field_simp; done) | (field_simp; ring)

theorem middleFromBT5 : MiddleFromBT5 := by
  unfold MiddleFromBT5 MiddleRange WeakBrunTitchmarsh WeakBrunTitchmarshNeg
  rintro ⟨C1, N₁, hC1⟩ ⟨C2, N₂, hC2⟩ θ hθ1 hθ2 n hn
  obtain ⟨N₃, hW⟩ := CBT_primeRecipWindow (1 - θ) (by linarith)
  have hbound : ∀ᶠ N : ℕ in atTop,
      (#{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ (N : ℝ) ^ (1 - θ) / Real.log N ^ 5 < q ∧
        (q : ℝ) ≤ (N : ℝ) ^ (1 - θ) * Real.log N ∧ q ∣ n p} : ℝ) / (Nat.primeCounting' N : ℝ) ≤
        2 * (2 * max (max C1 C2) 0) * (136 * Real.log 4 / (1 - θ)) / Real.log 2 *
          (Real.log (Real.log N) / Real.log N ^ (1 / 4 : ℝ)) := by
    filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop N₂, eventually_ge_atTop N₃,
      eventually_ge_atTop 5] with N hN₁ hN₂ hN₃ hN5
    have hN : (5 : ℝ) ≤ N := by exact_mod_cast hN5
    have hLpos : 0 < Real.log N := Real.log_pos (by linarith)
    have hL4 : 0 < Real.log N ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have hrpow : (N : ℝ) ^ (1 - θ) ≤ √(N : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hC0 : (0 : ℝ) ≤ max (max C1 C2) 0 := le_max_right _ _
    have hA1 : (#{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ (N : ℝ) ^ (1 - θ) / Real.log N ^ 5 < q ∧
        (q : ℝ) ≤ (N : ℝ) ^ (1 - θ) * Real.log N ∧ q ∣ n p} : ℝ) ≤
        2 * max (max C1 C2) 0 * N / Real.log N ^ (1 / 4 : ℝ) *
          ∑ q ∈ {q ∈ (N + 1).primesBelow | (N : ℝ) ^ (1 - θ) / Real.log N ^ 5 < ((q : ℕ) : ℝ) ∧
            ((q : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - θ) * Real.log N}, (1 / (q : ℝ)) := by
      refine (CBT_mid_card_le N _ _ n hn).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      simp only [mem_filter] at hq
      have hqp := Nat.prime_of_mem_primesBelow hq.1
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
      have hqs : (q : ℝ) ≤ √(N : ℝ) * Real.log N :=
        hq.2.2.trans (mul_le_mul_of_nonneg_right hrpow hLpos.le)
      have b1 := hC1 N hN₁ q hqp hqs
      have b2 := hC2 N hN₂ q hqp hqs
      have hpos : (0 : ℝ) < q * Real.log N ^ (1 / 4 : ℝ) := mul_pos hq0 hL4
      have m1 : C1 * N / (q * Real.log N ^ (1 / 4 : ℝ)) ≤
          max (max C1 C2) 0 * N / (q * Real.log N ^ (1 / 4 : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_left C1 C2).trans (le_max_left _ _)) (Nat.cast_nonneg _)) hpos.le
      have m2 : C2 * N / (q * Real.log N ^ (1 / 4 : ℝ)) ≤
          max (max C1 C2) 0 * N / (q * Real.log N ^ (1 / 4 : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_right C1 C2).trans (le_max_left _ _)) (Nat.cast_nonneg _)) hpos.le
      have e : 2 * max (max C1 C2) 0 * N / Real.log N ^ (1 / 4 : ℝ) * (1 / (q : ℝ)) =
          max (max C1 C2) 0 * N / (q * Real.log N ^ (1 / 4 : ℝ)) +
            max (max C1 C2) 0 * N / (q * Real.log N ^ (1 / 4 : ℝ)) := by
        field_simp
        ring
      rw [e]
      linarith
    have hS := hW N hN₃ (N + 1)
    exact mid_arith (Nat.cast_nonneg _) (by positivity) (by linarith) hLpos
      hL4 hA1 hS (mid_pi_lower N hN5)
  have hlim : Tendsto (fun N : ℕ =>
      2 * (2 * max (max C1 C2) 0) * (136 * Real.log 4 / (1 - θ)) / Real.log 2 *
      (Real.log (Real.log N) / Real.log N ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have := (h1.comp h2).const_mul
      (2 * (2 * max (max C1 C2) 0) * (136 * Real.log 4 / (1 - θ)) / Real.log 2)
    rw [mul_zero] at this
    exact this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hbound

end RankArtin

#print axioms RankArtin.middleFromBT5
