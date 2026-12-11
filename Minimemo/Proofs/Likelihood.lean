/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Minimemo.Likelihood
public import Minimemo.Proofs.Transfer

/-!
# The likelihood of a dataset in two fields of numbers, and under two models

This file proves two results about the likelihood of a dataset under a model. First, the
likelihood in a second field of numbers is the image of the likelihood in the first, when the
interpretations are compatible: the likelihood that Lean computes with rational numbers is the
likelihood with real numbers. Second, two models with the same array give every dataset the same
likelihood, so no dataset is evidence for one of the two models over the other.

## Main results

* `Memo.likelihood_map`: the likelihood under the image of an array.
* `Memo.Model.likelihood_map`: the likelihood under a model, in two compatible interpretations.
* `Memo.Model.likelihood_eq_of_rows_eq`: models with the same array give every dataset the same
  likelihood.
-/

@[expose] public section

universe u

namespace Memo

/-- The likelihood of a dataset under the image of an array along a homomorphism is the image of
its likelihood under the array. -/
theorem likelihood_map {K L : Type*} [Monoid K] [Monoid L] (φ : K →* L) (rows : List (List K))
    (counts : List (List ℕ)) :
    likelihood (rows.map (List.map φ)) counts = φ (likelihood rows counts) := by
  have row (r : List K) (c : List ℕ) :
      (List.zipWith (· ^ ·) (r.map φ) c).prod = φ (List.zipWith (· ^ ·) r c).prod := by
    induction r generalizing c with
    | nil => simp
    | cons x r ih => cases c <;> simp [ih, map_pow]
  simp only [likelihood]
  induction rows generalizing counts with
  | nil => simp
  | cons r rows ih => cases counts <;> simp [ih, row]

variable {A N D : Type u} {F : ℕ → Type u} [DecidableEq A] [DecidableEq N] [DecidableEq D]
  {K L : Type u} [Semifield K] [LinearOrder K] [Semifield L] [LinearOrder L]
  {I : Interp D F K} {J : Interp D F L}

/-- The likelihood of a dataset under a model in two compatible interpretations: the likelihood in
the second is the image of the likelihood in the first. -/
theorem Model.likelihood_map {φ : K →+* L} (hφ : StrictMono φ) (h : Interp.Compat φ I J)
    (M : Model A N D F) (counts : List (List ℕ)) :
    Model.likelihood J M counts = (Model.likelihood I M counts).map φ := by
  rw [Model.likelihood, Model.likelihood, Model.rows_map hφ h, Option.map_map, Option.map_map]
  congr 1
  funext rows
  exact Memo.likelihood_map (φ : K →* L) rows counts

/-- **Models with the same array give every dataset the same likelihood.** -/
theorem Model.likelihood_eq_of_rows_eq {M₁ M₂ : Model A N D F}
    (h : Model.rows I M₁ = Model.rows I M₂) (counts : List (List ℕ)) :
    Model.likelihood I M₁ counts = Model.likelihood I M₂ counts := by
  rw [Model.likelihood, Model.likelihood, h]

end Memo
