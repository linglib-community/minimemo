/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Minimemo.Model
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The likelihood of a dataset

This file defines the likelihood of a dataset under a model.

The array of a model has a row for each condition and, along its last axis, an entry for each
response: the probability of the response in the condition. A dataset is an array of counts with
the same rows: the number of times that each response was observed in each condition. The
likelihood of the dataset is the product, over the conditions and the responses, of the
probability raised to the count.

For example, under a model with the rows `[[2/3, 1/3]]`, the dataset `[[3, 1]]`, in which the
first response was observed three times and the second once, has the likelihood
`(2/3)^3 * (1/3)^1`.

## Main definitions

* `Memo.likelihood rows counts`: the likelihood of the counts under the rows of an array.
* `Memo.Model.likelihood I M counts`: the likelihood of the counts under the model `M`.
* `Memo.logLikelihood rows counts`: the logarithm of the likelihood, in floating point.

## Implementation notes

The likelihood has no multinomial coefficient: it is the probability of the observations in a
given order. The coefficient depends on the counts alone, so the ratio of the likelihoods of one
dataset under two models is the same with the coefficient and without it.

A count with no entry in the array, and an entry with no count, are left out of the product.
-/

@[expose] public section

universe u

namespace Memo

/-- The **likelihood** of a dataset under the rows of an array: the product, over the conditions
and the responses, of the probability raised to the count. -/
def likelihood {K : Type*} [Monoid K] (rows : List (List K)) (counts : List (List ℕ)) : K :=
  (List.zipWith (fun row count ↦ (List.zipWith (· ^ ·) row count).prod) rows counts).prod

variable {A N D : Type u} {F : ℕ → Type u} [DecidableEq A] [DecidableEq N] [DecidableEq D]
  {K : Type u} [Semifield K] [LinearOrder K]

/-- The **likelihood of a dataset under a model**: the likelihood of the counts under the rows of
the array of the model. -/
def Model.likelihood (I : Interp D F K) (M : Model A N D F) (counts : List (List ℕ)) : Option K :=
  (Model.rows I M).map (Memo.likelihood · counts)

/-- The logarithm of the likelihood of a dataset under the rows of an array, in floating point:
the sum, over the conditions and the responses, of the count times the logarithm of the
probability. A response that was not observed adds nothing. -/
def logLikelihood (rows : List (List Float)) (counts : List (List ℕ)) : Float :=
  (List.zipWith (fun row count ↦
    (List.zipWith (fun p n ↦ if n = 0 then 0 else n.toFloat * p.log) row count).sum) rows
    counts).sum

end Memo
