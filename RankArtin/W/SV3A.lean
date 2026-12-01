/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import RankArtin.Interfaces
import ArtinPrimitiveRoots.W.SWHOLEA
import ArtinPrimitiveRoots.W.SWHOLEL

/-! SV3, part A: exponents, analytic helpers, the level step and the large range for
`IndexSieve3` (adapted from ArtinPrimitiveRoots/W/SV2A). -/

open Filter Finset Real
open scoped Topology
open Artin

namespace RankArtin
namespace SV3

noncomputable section
open scoped Classical

/-- The cut exponent `τ = θ + ε` with `ε = (1 - θρ) / (2ρ)`: the small range is `q ≤ N^{1-τ}`. -/
def tau (S : IndexSieve3) : ℝ := (1 + S.θ * S.ρ) / (2 * S.ρ)

theorem rho_pos (S : IndexSieve3) : 0 < S.ρ := lt_of_lt_of_le one_pos S.one_le_ρ

theorem tau_mul_rho (S : IndexSieve3) : tau S * S.ρ = (1 + S.θ * S.ρ) / 2 := by
  have h := (rho_pos S).ne'
  unfold tau
  field_simp

theorem tau_mul_rho_lt (S : IndexSieve3) : tau S * S.ρ < 1 := by
  rw [tau_mul_rho]
  linarith [S.θ_mul_ρ]

theorem tau_pos (S : IndexSieve3) : 0 < tau S := by
  have h := rho_pos S
  have h2 := mul_pos S.θ_pos h
  unfold tau
  positivity

theorem tau_lt_one (S : IndexSieve3) : tau S < 1 := by
  have h1 := tau_mul_rho_lt S
  have h2 := tau_pos S
  nlinarith [S.one_le_ρ]

theorem theta_lt_tau (S : IndexSieve3) : S.θ < tau S := by
  have h := rho_pos S
  unfold tau
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [S.θ_mul_ρ]

theorem theta_lt_one (S : IndexSieve3) : S.θ < 1 := (theta_lt_tau S).trans (tau_lt_one S)

theorem c_nonneg3 (S : IndexSieve3) : 0 ≤ S.c := by
  have h := (Nat.cast_nonneg _).trans (S.ord 1 0)
  rw [Nat.cast_one, Real.one_rpow] at h
  linarith

/-- `log^k N ≤ (k/δ)^k N^δ`. -/
theorem log_pow_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (hk : 0 < k) {N : ℕ} (hN : 1 ≤ N) :
    Real.log N ^ k ≤ ((k : ℝ) / δ) ^ k * (N : ℝ) ^ δ := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : Real.log N ≤ (N : ℝ) ^ (δ / k) / (δ / k) :=
    Real.log_le_rpow_div (by positivity) (by positivity)
  have h0 : 0 ≤ Real.log N := Real.log_nonneg hNr
  have h2 : ((N : ℝ) ^ (δ / k)) ^ k = (N : ℝ) ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hk'.ne']
  calc Real.log N ^ k ≤ ((N : ℝ) ^ (δ / k) / (δ / k)) ^ k := pow_le_pow_left₀ h0 h1 k
    _ = ((k : ℝ) / δ) ^ k * ((N : ℝ) ^ (δ / k)) ^ k := by
        rw [div_pow, div_pow, div_pow]
        field_simp
    _ = _ := by rw [h2]

/-- `N^{1-δ} log² N ≤ (4/δ)⁴ N / log² N`. -/
theorem rpow_mul_log_sq_le {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ (1 - δ) * Real.log N ^ 2 ≤ (4 / δ) ^ 4 * ((N : ℝ) / Real.log N ^ 2) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  have h4 := log_pow_le hδ 4 (by norm_num) (N := N) (by omega)
  rw [Nat.cast_ofNat] at h4
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hN1 : (N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ = N := by
    rw [← Real.rpow_add hN0, sub_add_cancel, Real.rpow_one]
  calc (N : ℝ) ^ (1 - δ) * Real.log N ^ 2 * Real.log N ^ 2
      = (N : ℝ) ^ (1 - δ) * Real.log N ^ 4 := by ring
    _ ≤ (N : ℝ) ^ (1 - δ) * ((4 / δ) ^ 4 * (N : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (4 / δ) ^ 4 * N := by linear_combination (4 / δ) ^ 4 * hN1

/-- `N / log N ≤ (2 / log 2) π'(N)` (Chebyshev). -/
theorem div_log_le {N : ℕ} (h5 : 5 ≤ N) :
    (N : ℝ) / Real.log N ≤ (2 / Real.log 2) * (Nat.primeCounting' N : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2l : (2 / Real.log 2) * (Real.log 2 / 2) = 1 := by
    rw [div_mul_div_comm, mul_comm (2 : ℝ) (Real.log 2), div_self (mul_pos hlog2 two_pos).ne']
  have hpi := SWHOLE.pi'_ge h5
  have e : (N : ℝ) * (Real.log 2 / 2) / Real.log N = (Real.log 2 / 2) * ((N : ℝ) / Real.log N) := by
    ring
  rw [e] at hpi
  have := mul_le_mul_of_nonneg_left hpi (div_pos two_pos hlog2).le
  rw [← mul_assoc, h2l, one_mul] at this
  exact this

/-- The single-prime bound divided by `log N`. -/
theorem single_le (S : IndexSieve3) {N : ℕ} (hN₀ : S.N₀ ≤ N) (hN3 : 3 ≤ N) {q : ℕ} (hq : q.Prime) :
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
theorem level_tendsto (S : IndexSieve3) (y : ℕ) :
    Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | ∀ q ∈ y.primesBelow, ¬ q ∣ S.i p} : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (S.level y)) := by
  have hAp : ∀ T ∈ y.primesBelow.powerset, ∀ q ∈ T, q.Prime := fun T hT q hq =>
    (Nat.mem_primesBelow.1 (mem_powerset.1 hT hq)).2
  have h : Tendsto (fun N : ℕ => ∑ T ∈ y.primesBelow.powerset, (-1 : ℝ) ^ #T *
      ((#{p ∈ N.primesBelow | ∀ q ∈ T, q ∣ S.i p} : ℝ) / (Nat.primeCounting' N : ℝ))) atTop
      (𝓝 (S.level y)) := by
    rw [IndexSieve3.level]
    exact tendsto_finsetSum _ fun T hT => (S.dens T (hAp T hT)).const_mul _
  refine h.congr fun N => ?_
  have h' : (#{p ∈ N.primesBelow | ∀ q ∈ y.primesBelow, ¬ q ∣ S.i p} : ℝ) =
      ∑ T ∈ y.primesBelow.powerset, (-1 : ℝ) ^ #T * (#{p ∈ N.primesBelow | ∀ q ∈ T, q ∣ S.i p} : ℝ) := by
    exact_mod_cast SWHOLE.incl_excl N.primesBelow y.primesBelow S.i
  rw [h', sum_div]
  exact sum_congr rfl fun T _ => by ring

/-- Large range `q > N^{1-τ}` via the order bound. -/
theorem large (S : IndexSieve3) : Tendsto (fun N : ℕ =>
    (#{p ∈ N.primesBelow | S.B < p ∧ ∃ q : ℕ, q.Prime ∧ (N : ℝ) ^ (1 - tau S) < q ∧
      q ∣ S.i p} : ℝ) / (Nat.primeCounting' N : ℝ)) atTop (𝓝 0) := by
  have hc := c_nonneg3 S
  have hδ : 0 < 1 - tau S * S.ρ := sub_pos.2 (tau_mul_rho_lt S)
  have hτ0 := tau_pos S
  have hρ0 : 0 ≤ S.ρ := (rho_pos S).le
  apply SWHOLE.tendsto_div_pi'_of_le
    (K := S.c * ((2 : ℝ) ^ S.ρ + 1) * (4 / (1 - tau S * S.ρ)) ^ 4)
  filter_upwards [eventually_ge_atTop 3] with N hN
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have hlN := SWHOLE.one_le_log hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨z, hz⟩ : ∃ z : ℕ, z = ⌈(N : ℝ) ^ tau S⌉₊ := ⟨_, rfl⟩
  have hzR : (N : ℝ) ^ tau S ≤ z := by rw [hz]; exact Nat.le_ceil _
  have hprod : (N : ℝ) ^ tau S * (N : ℝ) ^ (1 - tau S) = N := by
    rw [← Real.rpow_add hNpos, add_sub_cancel, Real.rpow_one]
  have hsub : {p ∈ N.primesBelow | S.B < p ∧ ∃ q : ℕ, q.Prime ∧ (N : ℝ) ^ (1 - tau S) < q ∧
      q ∣ S.i p} ⊆ {p ∈ N.primesBelow | S.B < p ∧ p - 1 ≤ z * S.i p} := by
    intro p hp
    rw [mem_filter] at hp ⊢
    obtain ⟨hpN, hB, q, hq, hqY, hqd⟩ := hp
    refine ⟨hpN, hB, ?_⟩
    have hpp := (Nat.mem_primesBelow.1 hpN).2
    have hpN' := (Nat.mem_primesBelow.1 hpN).1
    obtain ⟨m, hm⟩ := S.i_dvd p hpp hB
    have h2 := hpp.two_le
    have hi0 : S.i p ≠ 0 := by
      rintro h
      rw [h, zero_mul] at hm
      omega
    have hqi : q ≤ S.i p := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hqd
    have hiR : (N : ℝ) ^ (1 - tau S) < (S.i p : ℝ) := hqY.trans_le (by exact_mod_cast hqi)
    have h1 : ((p - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : p - 1 ≤ N)
    have h3 : (N : ℝ) ^ tau S * (N : ℝ) ^ (1 - tau S) ≤ (z : ℝ) * (S.i p : ℝ) :=
      mul_le_mul hzR hiR.le (by positivity) (by positivity)
    have h4 : ((p - 1 : ℕ) : ℝ) ≤ ((z * S.i p : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      linarith
    exact_mod_cast h4
  have hNτ1 : 1 ≤ (N : ℝ) ^ tau S := Real.one_le_rpow hN1 hτ0.le
  have hz1 : (z : ℝ) ≤ 2 * (N : ℝ) ^ tau S := by
    have : (z : ℝ) ≤ (N : ℝ) ^ tau S + 1 := by
      rw [hz]; exact (Nat.ceil_lt_add_one (by positivity)).le
    linarith
  have hzρ : (z : ℝ) ^ S.ρ ≤ (2 : ℝ) ^ S.ρ * (N : ℝ) ^ (tau S * S.ρ) := by
    calc (z : ℝ) ^ S.ρ ≤ (2 * (N : ℝ) ^ tau S) ^ S.ρ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hz1 hρ0
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNpos.le]
  have hNτρ1 : 1 ≤ (N : ℝ) ^ (tau S * S.ρ) := Real.one_le_rpow hN1 (by positivity)
  have h2ρ : 0 ≤ (2 : ℝ) ^ S.ρ := by positivity
  have hfin : (N : ℝ) ^ (tau S * S.ρ) ≤
      (4 / (1 - tau S * S.ρ)) ^ 4 * ((N : ℝ) / Real.log N ^ 2) := by
    have h := rpow_mul_log_sq_le hδ (N := N) (by omega)
    rw [sub_sub_cancel] at h
    refine le_trans ?_ h
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlN)
  calc _ ≤ (#{p ∈ N.primesBelow | S.B < p ∧ p - 1 ≤ z * S.i p} : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ S.c * ((z : ℝ) ^ S.ρ + 1) := S.ord z N
    _ ≤ S.c * (((2 : ℝ) ^ S.ρ + 1) * (N : ℝ) ^ (tau S * S.ρ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hc
    _ ≤ S.c * (((2 : ℝ) ^ S.ρ + 1) *
          ((4 / (1 - tau S * S.ρ)) ^ 4 * ((N : ℝ) / Real.log N ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfin (by positivity)) hc
    _ = S.c * ((2 : ℝ) ^ S.ρ + 1) * (4 / (1 - tau S * S.ρ)) ^ 4 *
          ((N : ℝ) / Real.log N ^ 2) := by ring

end

end SV3
end RankArtin
