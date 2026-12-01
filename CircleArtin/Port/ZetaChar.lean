/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.

This file is copied from `Odlyzko/Sanity.lean` of https://github.com/ToukoUrsin/brauer-siegel (same copyright and
licence as above). Changed by Touko Ursin on 30 November 2026: only the three lemmas
`san_one_char_apply`, `normRayClassChar_one_isPrincipal` and
`tsum_normRayClassChar_one_eq_dedekindZeta` are kept (renamed with the prefix `TRRH_`, in the
namespace `CircleArtin`); the imports are replaced by `CircleArtin.Upstream` and
`DedekindZetaZeroFree.LFunctions.Dedekind.IdealNormSeries`; in the third lemma the reference to
`DedekindZetaZeroFree.AbelianQuotient.dedekindZeta_hasSum_nonzeroIdeals` (module
`WeightedIdealEulerProducts`, not available here) is replaced by the lemma it is proved from,
`DedekindZetaZeroFree.Odlyzko.hasSum_nonzeroIdeal_inverseNormPower`. The third-party lemmas
adapted in `Odlyzko/Sanity.lean` (`san_zetaGammaReciprocal_*`) are not copied.
-/
import CircleArtin.Upstream
import DedekindZetaZeroFree.LFunctions.Dedekind.IdealNormSeries

/-!
# The trivial norm character and the Dedekind zeta series

`New.normRayClassChar K 1` (trivial Dirichlet character of modulus `1`) is principal, and its
ideal series is `NumberField.dedekindZeta K s` for `Re s > 1`.
-/

namespace CircleArtin

open NumberField

variable (K : Type) [Field K] [NumberField K]

lemma TRRH_one_char_apply (x : ZMod 1) : (1 : DirichletCharacter ℂ 1) x = 1 :=
  MulChar.one_apply (isUnit_of_subsingleton x)

/-- The norm character attached to the trivial character of modulus `1` is principal. -/
theorem TRRH_normRayClassChar_one_isPrincipal :
    (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)).IsPrincipal := by
  rw [New.normRayClassChar_isPrincipal_iff]
  intro I _ _
  exact TRRH_one_char_apply _

/-- The ideal series of the trivial norm character is the Dedekind zeta function. -/
theorem TRRH_tsum_normRayClassChar_one_eq_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    (∑' I : Ideal (𝓞 K), New.normRayClassChar K (1 : DirichletCharacter ℂ 1) I *
      (I.absNorm : ℂ) ^ (-s)) = dedekindZeta K s := by
  have h : HasSum (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} => (I.1.absNorm : ℂ) ^ (-s))
      (dedekindZeta K s) :=
    DedekindZetaZeroFree.Odlyzko.hasSum_nonzeroIdeal_inverseNormPower K hs
  rw [New.tsum_rayClassChar_eq_tsum_ne_bot, ← h.tsum_eq]
  refine tsum_congr fun I => ?_
  rw [New.normRayClassChar_apply, ite_eq_right I.2, TRRH_one_char_apply, one_mul]

end CircleArtin
