/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Minimemo.Likelihood
public import Minimemo.Float
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Participants who differ in how often they choose a reading

This file writes, as a memo model, the hypothesis that each participant has a propensity for one
reading of an ambiguous sentence, and fits the distribution of the propensities to a dataset.

A participant chooses a propensity `t` among the eleven values 0, 1/10, …, 1, with weight
`prior`, and then gives `m` judgments, each of which is 1 with probability `t`. The model returns
the probability of each number of judgments that are 1. The hypotheses `trait` and `state` of
`Examples/Scope.lean` are cases of this model: under `state` one propensity has all the weight,
and under `trait` two propensities have all the weight.

The weights of the propensities are fitted to the counts of a dataset by expectation and
maximisation. A step of the fit uses the array of the model for each propensity, which the model
computes in floating point.

## Main definitions

* `Memo.ScopeGraded.model m`: the model with `m` judgments.
* `Memo.ScopeGraded.interp m w`: the interpretation with rational numbers, with the weights `w`.
* `Memo.ScopeGraded.interpFloat m w`: the interpretation in floating point.
* `Memo.ScopeGraded.fit m counts steps`: the weights after `steps` steps of the fit.
* `Memo.ScopeGraded.firstEight`: the counts of the dataset.

## Main results

* `Memo.ScopeGraded.rows_half`: with two judgments and the propensity one half, the numbers of
  judgments that are 1 have the probabilities 1/4, 1/2 and 1/4.

## Implementation notes

The fit is run by `lake exe scopefit`, which is compiled. No result about the fitted weights is
proved: Lean evaluates the model too slowly, in the kernel, for a proof by computation with eight
judgments.

The dataset `firstEight` has the first eight judgments of each of the 190 participants of
Experiment 1 of Slim, Lauwers and Hartsuiker, as `Examples/ScopeData.lean` describes. The counts
are computed by `scripts/slim_counts.py`. Lean does not check the counts against the file of the
authors.
-/

@[expose] public section

namespace Memo.ScopeGraded

/-- The agent of the model. -/
inductive Agent
  | participant
  deriving DecidableEq

/-- The names of the choices: the axis `k`, the propensity `t`, and the judgments. -/
inductive Name
  | k | t | a (i : ℕ)
  deriving DecidableEq

/-- The names of the domains: the propensities, the judgments, and the numbers of judgments. -/
inductive Dom
  | T | J | C
  deriving DecidableEq

/-- The outside functions: the weight of a propensity, and the weight of a judgment for a
propensity. -/
inductive Fn : ℕ → Type
  | prior : Fn 1
  | link : Fn 2
  deriving DecidableEq

/-- The statements of the model with `m` judgments:
```
participant: chooses(t in T, wpp=prior(t))
participant: chooses(a_0 in J, wpp=link(t, a_0))
…
```
-/
def body (m : ℕ) : Stmt Agent Name Dom Fn :=
  .chooses .participant .t .T (.call .prior ![.choice .t]) ;;
  (List.range m).foldr
    (fun i s ↦ .chooses .participant (.a i) .J (.call .link ![.choice .t, .choice (.a i)]) ;; s)
    .pass

/-- The number of the `m` judgments that are 1. -/
def total (m : ℕ) : Expr Agent Name Dom Fn :=
  (List.range m).foldr (fun i e ↦ .prim .add ![.query .participant (.choice (.a i)), e]) (.lit 0)

/-- The model with `m` judgments, which returns the probability that `k` of them are 1:
`return Pr[participant.a_0 + … == k]`. -/
def model (m : ℕ) : Model Agent Name Dom Fn :=
  { axes := [(.k, .C)], body := body m, ret := .expect (.prim .eq ![total m, .choice .k]) }

/-- The interpretation with rational numbers: the propensity at the position `i` is `i / 10` and
has the weight at the position `i` of `w`, and a judgment is 1 with the probability of the
propensity. -/
def interp (m : ℕ) (w : List ℚ) : Interp Dom Fn ℚ :=
  .ofField (fun
      | .T => ⟨11, fun j ↦ j / 10⟩
      | .J => ⟨2, fun j ↦ j⟩
      | .C => ⟨m + 1, fun j ↦ j⟩) fun
    | .prior, v => w.getD (v 0 * 10).num.toNat 0
    | .link, v => if v 1 = 1 then v 0 else 1 - v 0

/-- The interpretation in floating point, with the weights `w`. -/
def interpFloat (m : ℕ) (w : Array Float) : Interp Dom Fn Float :=
  .ofFloat (fun
      | .T => ⟨11, fun j ↦ j.toFloat / 10⟩
      | .J => ⟨2, fun j ↦ j.toFloat⟩
      | .C => ⟨m + 1, fun j ↦ j.toFloat⟩) fun
    | .prior, v => w.getD (v 0 * 10).round.toUInt64.toNat 0
    | .link, v => if v 1 == 1 then v 0 else 1 - v 0

/-- With two judgments and the propensity one half, no judgment is 1 with probability 1/4, one
with probability 1/2, and both with probability 1/4. -/
theorem rows_half :
    Model.rows (interp 2 [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]) (model 2) =
      some [[1/4, 1/2, 1/4]] := by
  decide +kernel

/-! ### The fit -/

/-- The array of the model for each propensity: the entry at `i` and `k` is the probability that
`k` judgments are 1, for a participant with the propensity at the position `i`. -/
def classRows (m : ℕ) : Array (Array Float) :=
  (Array.range 11).map fun i ↦
    (((Model.rows (interpFloat m ((Array.replicate 11 0).set! i 1)) (model m)).getD []).headD
      []).toArray

/-- One step of the fit. The new weight of a propensity is the mean, over the participants, of the
probability that a participant with the observed number of judgments has that propensity, under
the weights `w`. The array `A` is that of `classRows`, and `c` has the number of participants at
each number of judgments. -/
def step (A : Array (Array Float)) (c : Array Float) (w : Array Float) : Array Float :=
  let n := c.foldl (· + ·) 0
  let den := (Array.range c.size).map fun k ↦
    (Array.range w.size).foldl (fun acc i ↦ acc + w[i]! * (A[i]!)[k]!) 0
  (Array.range w.size).map fun i ↦
    w[i]! * (Array.range c.size).foldl (fun acc k ↦ acc + c[k]! * (A[i]!)[k]! / den[k]!) 0 / n

/-- The weights of the propensities after `steps` steps of the fit to the counts `c`, from equal
weights. -/
def fit (m : ℕ) (c : List ℕ) (steps : ℕ) : Array Float :=
  let A := classRows m
  let c := (c.map Nat.toFloat).toArray
  (List.range steps).foldl (fun w _ ↦ step A c w) (Array.replicate 11 (1 / 11))

/-- The first eight judgments of each participant: the entry at `k` is the number of participants
who choose the universal-wide picture `k` times. -/
def firstEight : List ℕ := [1, 1, 1, 6, 3, 15, 29, 30, 104]

end Memo.ScopeGraded
