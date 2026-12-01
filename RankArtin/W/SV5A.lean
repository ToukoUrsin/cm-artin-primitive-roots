/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
Adapted from RankArtin/W/SV3A.lean for `IndexSieve5` (general group order `n p`, borderline
exponent `θ ρ ≤ 1`, large range cut at `N^(1-θ) log N`), 30 November 2026.
-/
import Mathlib
import RankArtin.Sieve5
import ArtinPrimitiveRoots.W.SWHOLEA
import ArtinPrimitiveRoots.W.SWHOLEL
import RankArtin.W.SV3A

/-! SV5, part A: exponents, analytic helpers, the level step and the large range
`q > N^(1-θ) log N` for `IndexSieve5` (adapted from RankArtin/W/SV3A). -/

open Filter Finset Real
open scoped Topology
open Artin

namespace RankArtin
namespace SV5

noncomputable section
open scoped Classical

theorem rho_pos (S : IndexSieve5) : 0 < S.ρ := zero_lt_one.trans S.one_lt_ρ

theorem theta_lt_one (S : IndexSieve5) : S.θ < 1 := by
  have h1 := S.θ_pos
  have h2 := S.one_lt_ρ
  have h3 := S.θ_mul_ρ
  nlinarith

theorem c_nonneg (S : IndexSieve5) : 0 ≤ S.c := by
  have h := (Nat.cast_nonneg _).trans (S.ord 1 0)
  rw [Nat.cast_one, Real.one_rpow] at h
  linarith

/-- If `|g N| ≤ K N / log^s N + K'` eventually, with `s > 1`, then `g N / π'(N) → 0`. -/
theorem tendsto_div_pi'_of_le_rpow {g : ℕ → ℝ} {K K' s : ℝ} (hs : 1 < s)
    (h : ∀ᶠ N : ℕ in atTop, |g N| ≤ K * ((N : ℝ) / Real.log N ^ s) + K') :
    Tendsto (fun N : ℕ => g N / (Nat.primeCounting' N : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have t0 : Tendsto (fun N : ℕ => Real.log N ^ (-(s - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.2 hs)).comp hlog
  have t1 := t0.const_mul (|K| * (2 / Real.log 2))
  rw [mul_zero] at t1
  have t2 : Tendsto (fun N : ℕ => |K'| / (Nat.primeCounting' N : ℝ)) atTop (𝓝 0) := by
    apply SWHOLE.tendsto_div_pi'_of_le (K := |K'| * 4)
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [abs_abs, mul_assoc]
    exact le_mul_of_one_le_right (abs_nonneg _) (SWHOLE.one_le_div_log_sq hN)
  have t3 := t1.add t2
  rw [add_zero] at t3
  refine squeeze_zero_norm' ?_ t3
  filter_upwards [h, eventually_ge_atTop 5] with N hN h5
  have hpp := SWHOLE.pi'_pos h5
  have hlN := SWHOLE.one_le_log (by omega : 3 ≤ N)
  have hl : 0 < Real.log N := by linarith
  have hNl := SV3.div_log_le h5
  have hr0 : 0 ≤ Real.log N ^ (-(s - 1)) := Real.rpow_nonneg hl.le _
  have hsplit : (N : ℝ) / Real.log N ^ s = (N : ℝ) / Real.log N * Real.log N ^ (-(s - 1)) := by
    have e : Real.log N ^ s = Real.log N * Real.log N ^ (s - 1) := by
      conv_lhs => rw [show s = 1 + (s - 1) by ring, Real.rpow_add hl, Real.rpow_one]
    have hp : 0 < Real.log N ^ (s - 1) := Real.rpow_pos_of_pos hl _
    rw [e, Real.rpow_neg hl.le]
    field_simp
  have h1 : K * ((N : ℝ) / Real.log N ^ s) ≤ |K| * ((N : ℝ) / Real.log N ^ s) :=
    mul_le_mul_of_nonneg_right (le_abs_self K)
      (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hl.le _))
  have h2 : |K| * ((N : ℝ) / Real.log N ^ s) ≤
      |K| * (2 / Real.log 2) * Real.log N ^ (-(s - 1)) * (Nat.primeCounting' N : ℝ) := by
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNl hr0) (abs_nonneg K)
    linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpp, div_le_iff₀ hpp, add_mul,
    div_mul_cancel₀ _ hpp.ne']
  linarith [le_abs_self K']

/-- The single-prime bound divided by `log N`. -/
theorem single_le (S : IndexSieve5) {N : ℕ} (hN₀ : S.N₀ ≤ N) (hN3 : 3 ≤ N) {q : ℕ} (hq : q.Prime) :
    (#{p ∈ N.primesBelow | q ∣ S.i p} : ℝ) ≤
      |S.A| * ((N : ℝ) / Real.log N) * S.u q + |S.C| * ((N : ℝ) ^ S.θ * Real.log N ^ 2) := by
  have hlN := SWHOLE.one_le_log hN3
  have hl : 0 < Real.log N := by linarith
  have h := S.single N hN₀ q hq
  have hu := S.u_nonneg q
  have e1 : S.A * N * S.u q ≤ |S.A| * N * S.u q := by
    apply mul_le_mul_of_nonneg_right _ hu
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
  have e2 : S.C * (N : ℝ) ^ S.θ * Real.log N ^ 3 ≤ |S.C| * (N : ℝ) ^ S.θ * Real.log N ^ 3 := by
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hl.le 3)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hd : (N : ℝ) / Real.log N * Real.log N = N := div_mul_cancel₀ _ hl.ne'
  have heq : |S.A| * ((N : ℝ) / Real.log N) * S.u q + |S.C| * ((N : ℝ) ^ S.θ * Real.log N ^ 2) =
      (|S.A| * N * S.u q + |S.C| * (N : ℝ) ^ S.θ * Real.log N ^ 3) / Real.log N := by
    rw [eq_div_iff hl.ne']
    linear_combination |S.A| * S.u q * hd
  rw [heq, le_div_iff₀ hl]
  linarith

/-- Fixed level: the primes with no prime factor below `y` in `i p` have density `level y`. -/
theorem level_tendsto (S : IndexSieve5) (y : ℕ) :
    Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | ∀ q ∈ y.primesBelow, ¬ q ∣ S.i p} : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (S.level y)) := by
  have hAp : ∀ T ∈ y.primesBelow.powerset, ∀ q ∈ T, q.Prime := fun T hT q hq =>
    (Nat.mem_primesBelow.1 (mem_powerset.1 hT hq)).2
  have h : Tendsto (fun N : ℕ => ∑ T ∈ y.primesBelow.powerset, (-1 : ℝ) ^ #T *
      ((#{p ∈ N.primesBelow | ∀ q ∈ T, q ∣ S.i p} : ℝ) / (Nat.primeCounting' N : ℝ))) atTop
      (𝓝 (S.level y)) := by
    rw [IndexSieve5.level]
    exact tendsto_finsetSum _ fun T hT => (S.dens T (hAp T hT)).const_mul _
  refine h.congr fun N => ?_
  have h' : (#{p ∈ N.primesBelow | ∀ q ∈ y.primesBelow, ¬ q ∣ S.i p} : ℝ) =
      ∑ T ∈ y.primesBelow.powerset, (-1 : ℝ) ^ #T * (#{p ∈ N.primesBelow | ∀ q ∈ T, q ∣ S.i p} : ℝ) := by
    exact_mod_cast SWHOLE.incl_excl N.primesBelow y.primesBelow S.i
  rw [h', sum_div]
  exact sum_congr rfl fun T _ => by ring

/-- Large range `q > N^(1-θ) log N` via the order bound: with `z = ⌈N^θ / log N⌉` the count is
`≤ c (z^ρ + 1) ≤ c 2^ρ N / log^ρ N + c (2^ρ + 1)`. -/
theorem large (S : IndexSieve5) : Tendsto (fun N : ℕ =>
    (#{p ∈ N.primesBelow | S.B < p ∧ ∃ q : ℕ, q.Prime ∧
      (N : ℝ) ^ (1 - S.θ) * Real.log N < q ∧ q ∣ S.i p} : ℝ) / (Nat.primeCounting' N : ℝ))
    atTop (𝓝 0) := by
  have hc := c_nonneg S
  have hρ0 : 0 ≤ S.ρ := (rho_pos S).le
  apply tendsto_div_pi'_of_le_rpow S.one_lt_ρ (K := S.c * (2 : ℝ) ^ S.ρ)
    (K' := S.c * ((2 : ℝ) ^ S.ρ + 1))
  filter_upwards [eventually_ge_atTop 3] with N hN
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have hlN := SWHOLE.one_le_log hN
  have hl : 0 < Real.log N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hNθ0 : 0 ≤ (N : ℝ) ^ S.θ := Real.rpow_nonneg hNpos.le _
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (N : ℝ) ^ S.θ / Real.log N := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact div_nonneg hNθ0 hl.le
  obtain ⟨z, hz⟩ : ∃ z : ℕ, z = ⌈a⌉₊ := ⟨_, rfl⟩
  have hzR : a ≤ z := by rw [hz]; exact Nat.le_ceil _
  have hξ0 : 0 ≤ (N : ℝ) ^ (1 - S.θ) * Real.log N :=
    mul_nonneg (Real.rpow_nonneg hNpos.le _) hl.le
  have hprod : a * ((N : ℝ) ^ (1 - S.θ) * Real.log N) = N := by
    have h1 : (N : ℝ) ^ S.θ * (N : ℝ) ^ (1 - S.θ) = N := by
      rw [← Real.rpow_add hNpos, add_sub_cancel, Real.rpow_one]
    have h2 : (N : ℝ) ^ S.θ / Real.log N * Real.log N = (N : ℝ) ^ S.θ :=
      div_mul_cancel₀ _ hl.ne'
    calc a * ((N : ℝ) ^ (1 - S.θ) * Real.log N)
        = ((N : ℝ) ^ S.θ / Real.log N * Real.log N) * (N : ℝ) ^ (1 - S.θ) := by rw [ha]; ring
      _ = N := by rw [h2, h1]
  have hsub : {p ∈ N.primesBelow | S.B < p ∧ ∃ q : ℕ, q.Prime ∧
      (N : ℝ) ^ (1 - S.θ) * Real.log N < q ∧ q ∣ S.i p} ⊆
      {p ∈ N.primesBelow | S.B < p ∧ S.n p ≤ z * S.i p} := by
    intro p hp
    rw [mem_filter] at hp ⊢
    obtain ⟨hpN, hB, q, hq, hqY, hqd⟩ := hp
    refine ⟨hpN, hB, ?_⟩
    have hpp := (Nat.mem_primesBelow.1 hpN).2
    have hpN' := (Nat.mem_primesBelow.1 hpN).1
    have hn0 := S.n_pos p hpp hB
    have hi0 : 0 < S.i p := Nat.pos_of_dvd_of_pos (S.i_dvd p hpp hB) hn0
    have hqi : q ≤ S.i p := Nat.le_of_dvd hi0 hqd
    have hiR : (N : ℝ) ^ (1 - S.θ) * Real.log N < (S.i p : ℝ) :=
      hqY.trans_le (by exact_mod_cast hqi)
    have hnle := S.n_le p
    have h1 : (S.n p : ℝ) ≤ N := by exact_mod_cast (by omega : S.n p ≤ N)
    have h3 : a * ((N : ℝ) ^ (1 - S.θ) * Real.log N) ≤ (z : ℝ) * (S.i p : ℝ) :=
      mul_le_mul hzR hiR.le hξ0 (Nat.cast_nonneg _)
    have h4 : (S.n p : ℝ) ≤ ((z * S.i p : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      linarith
    exact_mod_cast h4
  have hz1 : (z : ℝ) ≤ a + 1 := by rw [hz]; exact (Nat.ceil_lt_add_one ha0).le
  have haρ : a ^ S.ρ ≤ (N : ℝ) / Real.log N ^ S.ρ := by
    rw [ha, Real.div_rpow hNθ0 hl.le, ← Real.rpow_mul hNpos.le]
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hl.le _)
    calc (N : ℝ) ^ (S.θ * S.ρ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 S.θ_mul_ρ
      _ = N := Real.rpow_one _
  have h2ρ : 0 ≤ (2 : ℝ) ^ S.ρ := Real.rpow_nonneg (by norm_num) _
  have hzρ : (z : ℝ) ^ S.ρ ≤ (2 : ℝ) ^ S.ρ * (a ^ S.ρ + 1) := by
    have hm0 : 0 ≤ max a 1 := le_max_of_le_right zero_le_one
    have hm : (z : ℝ) ≤ 2 * max a 1 := by
      have h1 := le_max_left a 1
      have h2 := le_max_right a 1
      linarith
    calc (z : ℝ) ^ S.ρ ≤ (2 * max a 1) ^ S.ρ := Real.rpow_le_rpow (Nat.cast_nonneg _) hm hρ0
      _ = (2 : ℝ) ^ S.ρ * (max a 1) ^ S.ρ := Real.mul_rpow (by norm_num) hm0
      _ ≤ (2 : ℝ) ^ S.ρ * (a ^ S.ρ + 1) := by
          apply mul_le_mul_of_nonneg_left _ h2ρ
          rcases le_total a 1 with h | h
          · rw [max_eq_right h, Real.one_rpow]
            linarith [Real.rpow_nonneg ha0 S.ρ]
          · rw [max_eq_left h]
            linarith
  have hfin : (z : ℝ) ^ S.ρ + 1 ≤ (2 : ℝ) ^ S.ρ * ((N : ℝ) / Real.log N ^ S.ρ + 1) + 1 := by
    have := mul_le_mul_of_nonneg_left (add_le_add_right haρ 1) h2ρ
    linarith
  calc _ ≤ (#{p ∈ N.primesBelow | S.B < p ∧ S.n p ≤ z * S.i p} : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ S.c * ((z : ℝ) ^ S.ρ + 1) := S.ord z N
    _ ≤ S.c * ((2 : ℝ) ^ S.ρ * ((N : ℝ) / Real.log N ^ S.ρ + 1) + 1) :=
        mul_le_mul_of_nonneg_left hfin hc
    _ = S.c * (2 : ℝ) ^ S.ρ * ((N : ℝ) / Real.log N ^ S.ρ) + S.c * ((2 : ℝ) ^ S.ρ + 1) := by
        ring

end

end SV5
end RankArtin
