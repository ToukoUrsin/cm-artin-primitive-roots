/-
BD (part CBD): CMArtin.pairBridgeDensity.

From the prime ideal theorem for the prime ideals of degree one (HomThetaAsymp) of the Kummer field
Kum F a k (zero-free by CentralConjZeroFree) and of ℚ, the weighted elementary squeeze
CBD_squeeze gives (∑_{p<N} #Hom(𝓞 K, 𝔽_p)) · log N / N → 1 and π'(N) log N / N → 1;
HomCountKum F a c turns the first sum into [K : F] · pairCount up to the primes dividing c k.

The squeeze is adapted from ArtinPrimitiveRoots/W/ABD1A.lean (ABD1.squeeze) and the main proof
from LucasArtin/W/GBD.lean (which follows ArtinPrimitiveRoots/W/ABD1.lean,
Copyright 2026 Touko Ursin, released under the Apache License, Version 2.0; see the LICENSE file).
Changed 1 December 2026 (part CBD): the count of split primes is replaced by a sum of weights
h p ∈ [0, d] (the number of ring homomorphisms 𝓞 K →+* ZMod p), the field need not be Galois
over ℚ, the prime counting comes from K = ℚ itself, bad primes p ∣ c * k.
-/
import Mathlib
import CMArtin.Interfaces
import CircleArtin.W.GBD
import ArtinPrimitiveRoots.W.ABD1A

open Filter Finset Polynomial NumberField
open scoped Topology
open Artin

namespace CMArtin

noncomputable section
open scoped Classical

/-- Weighted elementary squeeze: if 0 ≤ h p ≤ d and (∑_{p<N} h p log p)/N → c then
(∑_{p<N} h p) log N / N → c. -/
lemma CBD_squeeze (h : ℕ → ℝ) (d : ℝ) (h0 : ∀ p, 0 ≤ h p) (hd : ∀ p : ℕ, p.Prime → h p ≤ d) (c : ℝ)
    (hT : Tendsto (fun N : ℕ => (∑ p ∈ N.primesBelow, h p * Real.log p) / N) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (∑ p ∈ N.primesBelow, h p) * (Real.log N / N)) atTop (𝓝 c) := by
  set t : ℕ → ℝ := fun N => Real.log (Real.log N) / Real.log N with ht_def
  have ht : Tendsto t atTop (𝓝 0) := ABD1.tendsto_loglog_div_log
  have hd0 : 0 ≤ d := (h0 2).trans (hd 2 Nat.prime_two)
  -- lower bound
  have lower : ∀ N : ℕ, (∑ p ∈ N.primesBelow, h p * Real.log p) / N ≤
      (∑ p ∈ N.primesBelow, h p) * (Real.log N / N) := by
    intro N
    rw [← mul_div_assoc]
    gcongr
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := Nat.prime_of_mem_primesBelow hp
    have hlt := Nat.lt_of_mem_primesBelow hp
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast hlt.le)) (h0 p)
  -- upper bound
  have key : ∀ N : ℕ, 3 ≤ N → t N < 1 / 4 →
      (∑ p ∈ N.primesBelow, h p) * (Real.log N / N) ≤
        (∑ p ∈ N.primesBelow, h p * Real.log p) / N * (1 - 2 * t N)⁻¹ +
          d * ((Real.log N)⁻¹ + Real.log N / N) := by
    intro N hN htN
    set θ : ℝ := ∑ p ∈ N.primesBelow, h p * Real.log p with hθ
    set L : ℝ := Real.log N with hL
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have hL1 : 1 < L := by
      rw [hL, Real.lt_log_iff_exp_lt hN0]
      have := Real.exp_one_lt_d9
      linarith
    have hL0 : 0 < L := by linarith
    set x : ℝ := N / L ^ 2 with hx
    have hx0 : 0 < x := by positivity
    have htN' : t N = Real.log L / L := rfl
    have hlogx : Real.log x = L * (1 - 2 * t N) := by
      rw [hx, Real.log_div hN0.ne' (by positivity), Real.log_pow, htN']
      field_simp
      push_cast
      ring
    have h12 : 1 / 2 < 1 - 2 * t N := by linarith
    have hu0 : 0 < 1 - 2 * t N := by linarith
    have hlam0 : 0 < Real.log x := by rw [hlogx]; positivity
    set S := N.primesBelow with hS
    have hsplit : (∑ p ∈ S, h p) = (∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) < x), h p) +
        (∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) < x), h p) :=
      (Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℝ) < x) h).symm
    have hA : (∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) < x), h p) ≤ d * (x + 1) := by
      have h1 : S.filter (fun p : ℕ => (p : ℝ) < x) ⊆ range ⌈x⌉₊ := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_range]
        exact Nat.lt_ceil.mpr hp.2
      have h2 := Finset.card_le_card h1
      rw [Finset.card_range] at h2
      have h3 := Nat.ceil_lt_add_one hx0.le
      have h4 : (#(S.filter (fun p : ℕ => (p : ℝ) < x)) : ℝ) ≤ (⌈x⌉₊ : ℝ) := by
        exact_mod_cast h2
      calc (∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) < x), h p)
          ≤ ∑ _p ∈ S.filter (fun p : ℕ => (p : ℝ) < x), d := by
            apply Finset.sum_le_sum
            intro p hp
            exact hd p (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1)
        _ = d * (#(S.filter (fun p : ℕ => (p : ℝ) < x)) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ d * (x + 1) := mul_le_mul_of_nonneg_left (by linarith) hd0
    have hB : Real.log x * (∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) < x), h p) ≤ θ := by
      calc Real.log x * (∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) < x), h p)
          = ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) < x), h p * Real.log x := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)
        _ ≤ ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) < x), h p * Real.log p := by
            apply Finset.sum_le_sum
            intro p hp
            rw [Finset.mem_filter] at hp
            exact mul_le_mul_of_nonneg_left (Real.log_le_log hx0 (not_lt.mp hp.2)) (h0 p)
        _ ≤ θ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun p _ _ => mul_nonneg (h0 p) (Real.log_natCast_nonneg p))
    have hB' : (∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) < x), h p) ≤ θ / Real.log x := by
      rw [le_div_iff₀ hlam0]; linarith
    have hLN0 : 0 ≤ L / N := by positivity
    have e1 : d * (x + 1) * (L / N) = d * (L⁻¹ + L / N) := by
      rw [hx]; field_simp
    have e2 : θ / Real.log x * (L / N) = θ / N * (1 - 2 * t N)⁻¹ := by
      rw [hlogx]; field_simp
    rw [hsplit, add_mul]
    have i1 := mul_le_mul_of_nonneg_right hA hLN0
    have i2 := mul_le_mul_of_nonneg_right hB' hLN0
    rw [e1] at i1
    rw [e2] at i2
    linarith
  -- limits
  have hr : Tendsto (fun N : ℕ => (1 - 2 * t N)⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => 1 - 2 * t N) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.const_mul 2)
    simpa using h1.inv₀ one_ne_zero
  have hinv : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ABD1.tendsto_log_nat
  have hU := (hT.mul hr).add ((hinv.add ABD1.tendsto_log_div_self).const_mul d)
  rw [mul_one, add_zero, mul_zero, add_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hT hU (Eventually.of_forall lower) ?_
  have hev : ∀ᶠ N : ℕ in atTop, t N < 1 / 4 :=
    ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [eventually_ge_atTop 3, hev] with N hN htN
  exact key N hN htN

/-- There is exactly one ring homomorphism 𝓞 ℚ →+* ZMod p. -/
lemma CBD_card_rat (p : ℕ) : Nat.card (𝓞 ℚ →+* ZMod p) = 1 := by
  have e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun f g => ?_⟩, ⟨(Int.castRingHom (ZMod p)).comp e.toRingHom⟩⟩
  have h1 := RingHom.ext_int (f.comp e.symm.toRingHom) (g.comp e.symm.toRingHom)
  refine RingHom.ext fun x => ?_
  have h2 : (f.comp e.symm.toRingHom) (e x) = (g.comp e.symm.toRingHom) (e x) := by rw [h1]
  have h3 : e.symm.toRingHom (e x) = x := e.symm_apply_apply x
  rwa [RingHom.comp_apply, RingHom.comp_apply, h3] at h2

/-- The prime number theorem in the form π'(N) log N / N → 1, from HomThetaAsymp at ℚ. -/
lemma CBD_primeCounting (hAsymp : HomThetaAsymp) (hZF : CircleArtin.CentralConjZeroFree) :
    Tendsto (fun N : ℕ => (Nat.primeCounting' N : ℝ) * (Real.log N / N)) atTop (𝓝 1) := by
  have hT := hAsymp ℚ (hZF ℚ
    (CircleArtin.GBRIDGE_centralConj_of_finrank_one ℚ (Module.finrank_self ℚ)))
  have hS := CBD_squeeze (fun p => (Nat.card (𝓞 ℚ →+* ZMod p) : ℝ)) 1
    (fun p => Nat.cast_nonneg _) (fun p _ => by rw [CBD_card_rat p, Nat.cast_one]) 1 hT
  refine hS.congr (fun N => ?_)
  rw [Finset.sum_congr rfl (fun p _ => by rw [CBD_card_rat p, Nat.cast_one]),
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.primesBelow_card_eq_primeCounting']

/-- PairBridgeDensity F a c for c ≠ 0 (for c = 0 the hypothesis HomCountKum F a 0 is empty). -/
theorem pairBridgeDensity (F : Type) [Field F] [NumberField F] (a : F) (c : ℕ) (hc : c ≠ 0)
    (hcard : HomCardLe) : PairBridgeDensity F a c := by
  intro hAsymp hFin hZF hConj hCount k hk
  have hk0 : k ≠ 0 := hk.ne_zero
  have hLN := ABD1.tendsto_log_div_self
  have hP := CBD_primeCounting hAsymp hZF
  -- the field K
  have hT := hAsymp (Kum F a k) (hZF (Kum F a k) (hConj k hk0))
  set hh : ℕ → ℝ := fun p => (Nat.card (𝓞 (Kum F a k) →+* ZMod p) : ℝ) with hhh
  set gg : ℕ → ℝ := fun p => (Nat.card {ρ : 𝓞 F →+* ZMod p // k ∣ idx F a p ρ} : ℝ) with hgg
  set n : ℝ := (Module.finrank F (Kum F a k) : ℝ) with hn
  set dK : ℝ := (Module.finrank ℚ (Kum F a k) : ℝ) with hdK
  set dF : ℝ := (Module.finrank ℚ F : ℝ) with hdF
  have hn0 : n ≠ 0 := by
    rw [hn]; exact_mod_cast (Module.finrank_pos (R := F) (M := Kum F a k)).ne'
  have hnn : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  have hS : Tendsto (fun N : ℕ => (∑ p ∈ N.primesBelow, hh p) * (Real.log N / N)) atTop (𝓝 1) :=
    CBD_squeeze hh dK (fun p => Nat.cast_nonneg _)
      (fun p hp => Nat.cast_le.mpr (hcard (Kum F a k) p hp)) 1 hT
  -- bounds at every prime
  have hh0 : ∀ p, 0 ≤ hh p := fun p => Nat.cast_nonneg _
  have hg0 : ∀ p, 0 ≤ gg p := fun p => Nat.cast_nonneg _
  have hhd : ∀ p : ℕ, p.Prime → hh p ≤ dK := fun p hp =>
    Nat.cast_le.mpr (hcard (Kum F a k) p hp)
  have hgd : ∀ p : ℕ, p.Prime → gg p ≤ dF := fun p hp => by
    have : Finite (𝓞 F →+* ZMod p) := hFin F p hp
    have h1 : Nat.card {ρ : 𝓞 F →+* ZMod p // k ∣ idx F a p ρ} ≤ Module.finrank ℚ F :=
      (Finite.card_subtype_le _).trans (hcard F p hp)
    exact Nat.cast_le.mpr h1
  -- good primes
  set M : ℕ := c * k with hM
  have hM0 : M ≠ 0 := Nat.mul_ne_zero hc hk0
  have hgood : ∀ p : ℕ, p.Prime → ¬ p ∣ M → hh p - n * gg p = 0 := by
    intro p hp hnd
    rw [hhh, hgg, hn]
    simp only
    rw [hCount k p hk0 hp hnd]
    push_cast
    ring
  set E : ℝ := dK + n * dF with hE
  have hbadp : ∀ p : ℕ, p.Prime → |hh p - n * gg p| ≤ E := by
    intro p hp
    have h1 := hh0 p
    have h2 := hhd p hp
    have h3 : 0 ≤ n * gg p := mul_nonneg hnn (hg0 p)
    have h4 : n * gg p ≤ n * dF := mul_le_mul_of_nonneg_left (hgd p hp) hnn
    rw [abs_le]; constructor <;> linarith
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hbadp 2 Nat.prime_two)
  have hbad : ∀ N : ℕ, #(N.primesBelow.filter (fun p : ℕ => p ∣ M)) ≤ #M.primeFactors := by
    intro N
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_of_mem_primesBelow hp.1, hp.2, hM0⟩
  have hDiff : ∀ N : ℕ, |(∑ p ∈ N.primesBelow, hh p) - n * (∑ p ∈ N.primesBelow, gg p)| ≤
      (#M.primeFactors : ℝ) * E := by
    intro N
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ p ∈ N.primesBelow, (hh p - n * gg p)|
        ≤ ∑ p ∈ N.primesBelow, |hh p - n * gg p| := Finset.abs_sum_le_sum_abs _ _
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
      ((∑ p ∈ N.primesBelow, hh p) - n * (∑ p ∈ N.primesBelow, gg p)) *
        (Real.log N / N)) atTop (𝓝 0) := by
    have hB : Tendsto (fun N : ℕ => ((#M.primeFactors : ℝ) * E) * (Real.log N / N))
        atTop (𝓝 0) := by
      simpa using hLN.const_mul ((#M.primeFactors : ℝ) * E)
    refine squeeze_zero_norm (fun N => ?_) hB
    have h0 : 0 ≤ Real.log N / N := div_nonneg (Real.log_natCast_nonneg N) (Nat.cast_nonneg N)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (hDiff N) h0
  have hK : Tendsto (fun N : ℕ => (∑ p ∈ N.primesBelow, gg p) * (Real.log N / N))
      atTop (𝓝 n⁻¹) := by
    have h1 := (hS.sub hD).const_mul n⁻¹
    rw [sub_zero, mul_one] at h1
    refine h1.congr (fun N => ?_)
    field_simp
    ring
  -- divide
  have hQ := hK.div hP one_ne_zero
  rw [div_one] at hQ
  refine hQ.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hne' : Real.log N / N ≠ 0 := div_ne_zero (Real.log_pos hN1).ne' (by positivity)
  have hpc : (pairCount F a (fun _ i => k ∣ i) N : ℝ) = ∑ p ∈ N.primesBelow, gg p := by
    unfold pairCount
    push_cast
    rfl
  rw [hpc]
  exact mul_div_mul_right _ _ hne'

/-- The same with the set-up hypothesis `Clears F a c` in place of `c ≠ 0`. -/
theorem CBD_pairBridgeDensity_of_clears (F : Type) [Field F] [NumberField F] (a : F) (c : ℕ)
    (hcl : Clears F a c) (hcard : HomCardLe) : PairBridgeDensity F a c :=
  pairBridgeDensity F a c hcl.1 hcard

end

end CMArtin

#print axioms CMArtin.pairBridgeDensity
#print axioms CMArtin.CBD_pairBridgeDensity_of_clears
