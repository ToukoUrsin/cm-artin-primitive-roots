/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Piece `PrimeSeriesBound`: `∑_q 1 / (q (q - 1)) ≤ 11/12` over all primes `q`.
Telescoping over all naturals `n ≥ 2` gives `1`; the term `n = 4` (`= 1/12`) is not a prime.
-/
import Mathlib
import RankArtin.Main

namespace RankArtin

/-- Telescoping: `∑_{1 < n ≤ M} 1 / (n (n - 1)) = 1 - 1 / M` for `M ≥ 1`. -/
theorem primeSeriesBound_tele (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Ioc 1 M, 1 / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_Ioc_succ_top hM, ih]
    have h1 : (M : ℝ) ≠ 0 := by
      have : (0 : ℝ) < M := by exact_mod_cast hM
      exact this.ne'
    have h2 : (M : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [show (M : ℝ) + 1 - 1 = M by ring]
    field_simp
    ring

/-- Every finite partial sum over primes is at most `11/12`. -/
theorem primeSeriesBound_finite (F : Finset Nat.Primes) :
    ∑ q ∈ F, 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)) ≤ 11 / 12 := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun n : ℕ => 1 / ((n : ℝ) * ((n : ℝ) - 1)) := ⟨_, rfl⟩
  have hgnn : ∀ n : ℕ, 0 ≤ g n := by
    intro n
    rw [hg]
    show (0 : ℝ) ≤ 1 / ((n : ℝ) * ((n : ℝ) - 1))
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
      exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, s = F.image (fun q : Nat.Primes => (q : ℕ)) := ⟨_, rfl⟩
  have h1 : ∑ q ∈ F, g (q : ℕ) = ∑ n ∈ s, g n := by
    rw [hs, Finset.sum_image]
    intro a _ b _ h
    exact Nat.Primes.coe_nat_injective h
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = max (s.sup id) 4 := ⟨_, rfl⟩
  have hM4 : 4 ≤ M := hMdef ▸ le_max_right _ _
  have hsub : s ⊆ (Finset.Ioc 1 M).erase 4 := by
    intro n hn
    have hn' := hn
    rw [hs] at hn'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn'
    rw [Finset.mem_erase, Finset.mem_Ioc]
    refine ⟨?_, q.2.one_lt, ?_⟩
    · intro h4
      have hp : (q : ℕ).Prime := q.2
      rw [h4] at hp
      exact absurd hp (by norm_num)
    · rw [hMdef]
      exact le_trans (Finset.le_sup (f := id) hn) (le_max_left _ _)
  have h2 : ∑ n ∈ s, g n ≤ ∑ n ∈ (Finset.Ioc 1 M).erase 4, g n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hgnn n)
  have h4mem : 4 ∈ Finset.Ioc 1 M := Finset.mem_Ioc.mpr ⟨by norm_num, hM4⟩
  have h3 : ∑ n ∈ (Finset.Ioc 1 M).erase 4, g n + g 4 = ∑ n ∈ Finset.Ioc 1 M, g n :=
    Finset.sum_erase_add _ _ h4mem
  have h5 : ∑ n ∈ Finset.Ioc 1 M, g n = 1 - 1 / (M : ℝ) := by
    rw [hg]
    exact primeSeriesBound_tele M (by omega)
  have h6 : g 4 = 1 / 12 := by rw [hg]; norm_num
  have h7 : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  have h8 : ∑ q ∈ F, 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)) = ∑ q ∈ F, g (q : ℕ) := by rw [hg]
  rw [h8]
  linarith

theorem primeSeriesBound : PrimeSeriesBound := by
  have hnn : (0 : Nat.Primes → ℝ) ≤
      fun q : Nat.Primes => 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)) := by
    intro q
    have h1 : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_le
    exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
  exact ⟨summable_of_sum_le hnn primeSeriesBound_finite,
    Real.tsum_le_of_sum_le hnn primeSeriesBound_finite⟩

end RankArtin

#print axioms RankArtin.primeSeriesBound
