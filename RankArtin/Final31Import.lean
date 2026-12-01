/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
The rank-`31` theorem with the upstream theorem imported instead of assumed.

`RankArtin/Final31.lean` assumes the Cureton–Thorner zero-free half-plane as the axiom
`RankArtin.Upstream.dedekindZeta_ne_zero`.  This file imports AxiomMath/DedekindZetaZeroFree
(1.3 million lines; a from-source build takes hours, which is why the default target does not include
this file) and uses its theorem `DedekindZetaZeroFree.dedekindZeta_ne_zero` directly.  It also
checks, by the kernel, that the axiom of `RankArtin/Upstream.lean` has the type of that theorem.

Build: `lake build RankArtin.Final31Import`.
-/
import DedekindZetaZeroFree.Main
import RankArtin.Final31

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace RankArtin

noncomputable section
open scoped Classical

/-- The axiom of `RankArtin/Upstream.lean` is the upstream theorem (same type). -/
example : @Upstream.dedekindZeta_ne_zero = @DedekindZetaZeroFree.dedekindZeta_ne_zero := rfl

theorem zeroFreeAll_import : ZeroFreeAll (31 / 32) := by
  intro K _ _ Z hZ s hs hs1
  obtain ⟨f, hf, hfeq, hfne⟩ := DedekindZetaZeroFree.dedekindZeta_ne_zero K
  rw [ZF_eqOn K hZ hf hfeq (show s ∈ ({1}ᶜ : Set ℂ) from hs1)]
  exact hfne s hs hs1

/-- **Rank-`31` Artin, with no axiom beyond Lean's three.**  For every finite set `S` of at least
`31` primes, the primes `p` such that `S` generates `(ℤ/p)^×` have the natural density
`δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [ℚ(ζ_k, S^{1/k}) : ℚ]` (`k = ∏ T`) in the primes, and
`δ ≥ 1/12`. -/
theorem artin_rank31_unconditional (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (hr : 31 ≤ S.card) :
    ∃ δ : ℝ, 1 / 12 ≤ δ ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (RadicalField S (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      (GenSet S).HasDensity δ {p | p.Prime} :=
  artin_rank31_of_pieces pieces31 zeroFreeAll_import S hS hr

end

end RankArtin

#print axioms DedekindZetaZeroFree.dedekindZeta_ne_zero
#print axioms RankArtin.artin_rank31_unconditional
