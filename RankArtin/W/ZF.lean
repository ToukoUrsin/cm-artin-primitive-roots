/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
ZF: `RankArtin.zeroFreeAll : ZeroFreeAll (31/32)` from the upstream zero-free half-plane
(`RankArtin.Upstream.dedekindZeta_ne_zero`) and the identity theorem on `ℂ \\ {1}`.
This is the only file where the upstream axiom is used.
-/
import RankArtin.Upstream
import RankArtin.Interfaces

open Filter
open scoped Topology
open ArtinPrimitiveRootsConjecture

namespace RankArtin

/-- Two Dedekind zeta functions of `K` (holomorphic on `{1}ᶜ`, equal to the series on `Re s > 1`)
agree on `{1}ᶜ`. -/
theorem ZF_eqOn (K : Type*) [Field K] [NumberField K] {Z f : ℂ → ℂ}
    (hZ : IsDedekindZeta K Z) (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hfeq : ∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) :
    Set.EqOn Z f ({1}ᶜ : Set ℂ) := by
  refine (hZ.1.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (hf.analyticOnNhd isOpen_compl_singleton)
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
    (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num) ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by change (1 : ℝ) < (2 : ℂ).re; norm_num)] with z hz
  rw [hZ.2 z hz, hfeq z hz]

theorem zeroFreeAll : ZeroFreeAll (31 / 32) := by
  intro K _ _ Z hZ s hs hs1
  obtain ⟨f, hf, hfeq, hfne⟩ := Upstream.dedekindZeta_ne_zero K
  rw [ZF_eqOn K hZ hf hfeq (show s ∈ ({1}ᶜ : Set ℂ) from hs1)]
  exact hfne s hs hs1

end RankArtin

#print axioms RankArtin.zeroFreeAll
