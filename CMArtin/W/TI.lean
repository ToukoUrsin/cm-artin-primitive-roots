/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
TI (part TI): CMArtin.inertBridgeDensity.

From the prime ideal theorem for the prime ideals of degree one (HomThetaAsymp) of the totally real
field M_k = MKum F0 F a k (zero-free by CentralConjZeroFree and the third clause of MKumFacts),
HomCountM (the primes of degree one of M_k count the split primes of F0 with k ∣ idx and the inert
ones with k ∣ tidx), SplitHalf (two primes of F above each split prime of F0) and PairDensity (the
split part) to InertDensity: the inert primes of degree one of F0 with k ∣ tidx have density
1/(2 [Kum F a k : F]).

The proof follows CMArtin/W/BD.lean (part CBD, pairBridgeDensity), whose lemmas CBD_squeeze and
CBD_primeCounting are used; bad primes here are the p ∣ k * B!.
-/
import Mathlib
import CMArtin.InterfacesT
import CMArtin.W.BD

open Filter Finset Polynomial NumberField
open scoped Topology
open Artin

namespace CMArtin

noncomputable section
open scoped Classical

/-- A prime not dividing `k * B!` is larger than `B` and does not divide `k`. -/
lemma TI_good (k B p : ℕ) (hp : p.Prime) (h : ¬ p ∣ k * B.factorial) : B < p ∧ ¬ p ∣ k := by
  constructor
  · by_contra hle
    exact h (Dvd.dvd.mul_left (Nat.dvd_factorial hp.pos (not_lt.mp hle)) k)
  · exact fun hd => h (Dvd.dvd.mul_right hd _)

/-- `π'(N) ≠ 0` for `N ≥ 3`. -/
lemma TI_primeCounting_ne_zero (N : ℕ) (hN : 3 ≤ N) : (Nat.primeCounting' N : ℝ) ≠ 0 := by
  have h2 : 2 ∈ N.primesBelow := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
  have h3 : 0 < #N.primesBelow := Finset.card_pos.mpr ⟨2, h2⟩
  rw [Nat.primesBelow_card_eq_primeCounting'] at h3
  exact_mod_cast h3.ne'

theorem inertBridgeDensity (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (B : ℕ) : InertBridgeDensity F0 F a B := by
  intro hAsymp hFin hcard hZF hMF hCount hHalf hPD k hk
  have hk0 : k ≠ 0 := hk.ne_zero
  obtain ⟨-, hdeg, hconj, -⟩ := hMF k hk0
  have hLN := ABD1.tendsto_log_div_self
  have hP := CBD_primeCounting hAsymp hZF
  have hG0 := hPD k hk
  have hT := hAsymp (MKum F0 F a k) (hZF (MKum F0 F a k) hconj)
  set hh : ℕ → ℝ := fun p => (Nat.card (𝓞 (MKum F0 F a k) →+* ZMod p) : ℝ) with hhh
  set ss : ℕ → ℝ := fun p => (Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
      ∃ ρ : 𝓞 F →+* ZMod p, ρ.comp (algebraMap (𝓞 F0) (𝓞 F)) = ρ0 ∧ k ∣ idx F a p ρ} : ℝ) with hss
  set ii : ℕ → ℝ := fun p => (Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
      ¬ SplitsAt F0 F p ρ0 ∧ k ∣ tidx F0 F a p ρ0} : ℝ) with hii
  set gg : ℕ → ℝ := fun p => (Nat.card {ρ : 𝓞 F →+* ZMod p // k ∣ idx F a p ρ} : ℝ) with hgg
  set n : ℝ := (Module.finrank F (Kum F a k) : ℝ) with hn
  set dM : ℝ := (Module.finrank ℚ (MKum F0 F a k) : ℝ) with hdM
  set dF : ℝ := (Module.finrank ℚ F : ℝ) with hdF
  set dF0 : ℝ := (Module.finrank ℚ F0 : ℝ) with hdF0
  have hn0 : n ≠ 0 := by
    rw [hn]; exact_mod_cast (Module.finrank_pos (R := F) (M := Kum F a k)).ne'
  have hnn : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  have hS : Tendsto (fun N : ℕ => (∑ p ∈ N.primesBelow, hh p) * (Real.log N / N)) atTop (𝓝 1) :=
    CBD_squeeze hh dM (fun p => Nat.cast_nonneg _)
      (fun p hp => Nat.cast_le.mpr (hcard (MKum F0 F a k) p hp)) 1 hT
  -- bounds at every prime
  have hh0 : ∀ p, 0 ≤ hh p := fun p => Nat.cast_nonneg _
  have hg0 : ∀ p, 0 ≤ gg p := fun p => Nat.cast_nonneg _
  have hi0 : ∀ p, 0 ≤ ii p := fun p => Nat.cast_nonneg _
  have hhd : ∀ p : ℕ, p.Prime → hh p ≤ dM := fun p hp =>
    Nat.cast_le.mpr (hcard (MKum F0 F a k) p hp)
  have hgd : ∀ p : ℕ, p.Prime → gg p ≤ dF := fun p hp => by
    have : Finite (𝓞 F →+* ZMod p) := hFin F p hp
    have h1 : Nat.card {ρ : 𝓞 F →+* ZMod p // k ∣ idx F a p ρ} ≤ Module.finrank ℚ F :=
      (Finite.card_subtype_le _).trans (hcard F p hp)
    exact Nat.cast_le.mpr h1
  have hid : ∀ p : ℕ, p.Prime → ii p ≤ dF0 := fun p hp => by
    have : Finite (𝓞 F0 →+* ZMod p) := hFin F0 p hp
    have h1 : Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
        ¬ SplitsAt F0 F p ρ0 ∧ k ∣ tidx F0 F a p ρ0} ≤ Module.finrank ℚ F0 :=
      (Finite.card_subtype_le _).trans (hcard F0 p hp)
    exact Nat.cast_le.mpr h1
  -- good primes
  set M : ℕ := k * B.factorial with hM
  have hM0 : M ≠ 0 := Nat.mul_ne_zero hk0 (Nat.factorial_ne_zero B)
  have hgood : ∀ p : ℕ, p.Prime → ¬ p ∣ M → hh p - n * (gg p / 2 + ii p) = 0 := by
    intro p hp hnd
    obtain ⟨hBp, hpk⟩ := TI_good k B p hp hnd
    have e1 := hCount k p hk0 hp hBp hpk
    rw [hdeg] at e1
    have e1' := congrArg (Nat.cast : ℕ → ℝ) e1
    push_cast at e1'
    have h1 : hh p = n * (ss p + ii p) := e1'
    have e2 := hHalf (fun i => k ∣ i) p hp hBp
    have e2' := congrArg (Nat.cast : ℕ → ℝ) e2
    push_cast at e2'
    have h2 : 2 * ss p = gg p := e2'
    rw [h1, ← h2]
    ring
  set E : ℝ := dM + n * (dF / 2 + dF0) with hE
  have hbadp : ∀ p : ℕ, p.Prime → |hh p - n * (gg p / 2 + ii p)| ≤ E := by
    intro p hp
    have h1 := hh0 p
    have h2 := hhd p hp
    have h5 : 0 ≤ gg p / 2 + ii p := by have := hg0 p; have := hi0 p; linarith
    have h6 : gg p / 2 + ii p ≤ dF / 2 + dF0 := by have := hgd p hp; have := hid p hp; linarith
    have h3 : 0 ≤ n * (gg p / 2 + ii p) := mul_nonneg hnn h5
    have h4 : n * (gg p / 2 + ii p) ≤ n * (dF / 2 + dF0) := mul_le_mul_of_nonneg_left h6 hnn
    rw [abs_le]; constructor <;> linarith
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hbadp 2 Nat.prime_two)
  have hbad : ∀ N : ℕ, #(N.primesBelow.filter (fun p : ℕ => p ∣ M)) ≤ #M.primeFactors := by
    intro N
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_of_mem_primesBelow hp.1, hp.2, hM0⟩
  have hDiff : ∀ N : ℕ, |(∑ p ∈ N.primesBelow, hh p) -
      n * ((∑ p ∈ N.primesBelow, gg p) / 2 + ∑ p ∈ N.primesBelow, ii p)| ≤
      (#M.primeFactors : ℝ) * E := by
    intro N
    rw [Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ p ∈ N.primesBelow, (hh p - n * (gg p / 2 + ii p))|
        ≤ ∑ p ∈ N.primesBelow, |hh p - n * (gg p / 2 + ii p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ N.primesBelow, (if p ∣ M then E else 0) := by
          apply Finset.sum_le_sum
          intro p hp
          have hpp := Nat.prime_of_mem_primesBelow hp
          by_cases hpm : p ∣ M
          · simpa only [hpm, ↓reduceIte] using hbadp p hpp
          · simp only [hpm, ↓reduceIte, hgood p hpp hpm, abs_zero, le_refl]
      _ = (#(N.primesBelow.filter (fun p : ℕ => p ∣ M)) : ℝ) * E := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (#M.primeFactors : ℝ) * E :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hbad N) hE0
  have hD : Tendsto (fun N : ℕ =>
      ((∑ p ∈ N.primesBelow, hh p) -
        n * ((∑ p ∈ N.primesBelow, gg p) / 2 + ∑ p ∈ N.primesBelow, ii p)) *
        (Real.log N / N)) atTop (𝓝 0) := by
    have hB : Tendsto (fun N : ℕ => ((#M.primeFactors : ℝ) * E) * (Real.log N / N))
        atTop (𝓝 0) := by
      simpa using hLN.const_mul ((#M.primeFactors : ℝ) * E)
    refine squeeze_zero_norm (fun N => ?_) hB
    have h0 : 0 ≤ Real.log N / N := div_nonneg (Real.log_natCast_nonneg N) (Nat.cast_nonneg N)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (hDiff N) h0
  -- the split part, from PairDensity
  have hpc : ∀ N : ℕ, (pairCount F a (fun _ i => k ∣ i) N : ℝ) = ∑ p ∈ N.primesBelow, gg p := by
    intro N
    unfold pairCount
    push_cast
    rfl
  have hG : Tendsto (fun N : ℕ => (∑ p ∈ N.primesBelow, gg p) * (Real.log N / N))
      atTop (𝓝 n⁻¹) := by
    have h1 := hG0.mul hP
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hne := TI_primeCounting_ne_zero N hN
    rw [hpc N]
    field_simp
  -- the inert part
  have hI : Tendsto (fun N : ℕ => (∑ p ∈ N.primesBelow, ii p) * (Real.log N / N))
      atTop (𝓝 (1 / (2 * n))) := by
    have h1 := ((hS.sub hD).const_mul n⁻¹).sub (hG.div_const 2)
    have e : n⁻¹ * (1 - 0) - n⁻¹ / 2 = 1 / (2 * n) := by
      field_simp
      ring
    rw [e] at h1
    refine h1.congr (fun N => ?_)
    field_simp
    ring
  -- divide
  have hQ := hI.div hP one_ne_zero
  rw [div_one] at hQ
  refine hQ.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hne' : Real.log N / N ≠ 0 := div_ne_zero (Real.log_pos hN1).ne' (by positivity)
  have hic : (inertCount F0 F a (fun _ i => k ∣ i) N : ℝ) = ∑ p ∈ N.primesBelow, ii p := by
    unfold inertCount
    push_cast
    rfl
  rw [hic]
  exact mul_div_mul_right _ _ hne'

end

end CMArtin

#print axioms CMArtin.inertBridgeDensity
