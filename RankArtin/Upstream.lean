/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
The single assumption of the rank-r Artin theorem: the Cureton–Thorner zero-free half-plane
`Re s > 31/32` for every Dedekind zeta function.

The statement below is copied token for token from the theorem
`DedekindZetaZeroFree.dedekindZeta_ne_zero` (file `DedekindZetaZeroFree/Main.lean`) of
AxiomMath/DedekindZetaZeroFree at commit 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4, where it is
proved in Lean with no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
It is an axiom here only because building that repository from source (5,528 files, 1.3 million
lines) takes hours; no other axiom is used.  `RankArtin/Final31Import.lean` imports the upstream
theorem instead, checks that this axiom has its type, and proves the rank-31 theorem with no axiom
(`lake build RankArtin.Final31Import`; not part of the default target).
-/
import Mathlib

namespace RankArtin.Upstream

axiom dedekindZeta_ne_zero
    (K : Type) [Field K] [NumberField K] :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 31 / 32 < s.re → s ≠ 1 → f s ≠ 0

end RankArtin.Upstream
