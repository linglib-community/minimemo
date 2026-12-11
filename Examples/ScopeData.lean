/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Examples.Scope
public import Mathlib.Analysis.MeanInequalities

/-!
# The two hypotheses about an ambiguous sentence, on a dataset

This file compares the hypotheses `trait` and `state` of `Examples/Scope.lean` on the judgments
that participants gave in a published experiment.

In Experiment 1 of Slim, Lauwers and Hartsuiker, a participant reads a Dutch sentence such as
*Elke cowboy knuppelde een zwemmer*, "every cowboy clubbed a swimmer", and chooses one of two
pictures: one in which the universal-wide reading is true, and one in which the existential-wide
reading is true. A participant gives about fifty such judgments. The dataset `firstTwo` has, for
the 190 participants who remain after the exclusions of the authors, the first two judgments of
each participant: 149 participants choose the universal-wide picture twice, 9 choose the
existential-wide picture twice, and 32 choose one picture of each kind.

The file proves one result. For every prior over the readings and every link from a reading to a
judgment, with weights that are not negative and not all zero, the likelihood of `firstTwo` under
`state` is less than 1/160 of its likelihood under `trait` with one particular prior and link. So
the comparison does not depend on how well the parameters of `state` are fitted.

## Main definitions

* `Memo.Scope.firstTwo`: the counts of the pairs of judgments.
* `Memo.Scope.traitLikelihood`: the likelihood of `firstTwo` under `trait`, when the
  universal-wide reading has the probability 191/200 and a judgment differs from the reading with
  probability 19/200.

## Main results

* `Memo.Scope.likelihood_state_le`: the likelihood of `firstTwo` under `state` is at most
  `(5 / 38) ^ 50 * (33 / 38) ^ 330`, for every prior and every link.
* `Memo.Scope.likelihood_state_lt`: 160 times the likelihood of `firstTwo` under `state` is less
  than `traitLikelihood`, for every prior and every link.

## Implementation notes

The counts are computed from the file that the authors share, by `scripts/slim_counts.py`. Lean
does not check the counts against that file.

The two judgments of a participant follow primes, which the experiment varies. The models here
have no primes, so the result is about the first two judgments as two presentations of a sentence
of one kind. A participant gives many more judgments than two; a model of all of them needs a
design with more than two judgments.

The parameters of `trait` were found by a search over a grid outside Lean. The result does not
depend on how they were found: Lean computes `traitLikelihood` at those parameters with rational
numbers.

## References

* M. S. Slim, P. Lauwers and R. J. Hartsuiker, *Revisiting the logic in language: The scope of
  each and every universal quantifier is alike after all*, Journal of Memory and Language (2025).
  The data are at <https://osf.io/s84bv/>. The reference is from the record of the data, and was
  not checked against print.
-/

@[expose] public section

namespace Memo.Scope

/-- The first two judgments of each participant: the entry at `j` and `k` is the number of
participants whose first judgment is `j` and whose second is `k`. The judgment 1 is the choice of
the universal-wide picture, and the judgment 0 the choice of the existential-wide picture. -/
def firstTwo : List (List ℕ) := [[9, 13], [19, 149]]

/-- For all real numbers `x` and `y` that are not negative and have the sum one,
`x ^ 50 * y ^ 330 ≤ (5 / 38) ^ 50 * (33 / 38) ^ 330`: a product of powers is greatest where each
number is its share of the exponents. -/
theorem pow_mul_pow_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 1) :
    x ^ 50 * y ^ 330 ≤ (5 / 38) ^ 50 * (33 / 38) ^ 330 := by
  obtain ⟨a, rfl⟩ : ∃ a, x = 5 / 38 * a := ⟨x / (5 / 38), by field_simp⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = 33 / 38 * b := ⟨y / (33 / 38), by field_simp⟩
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have key := Real.geom_mean_le_arith_mean2_weighted (w₁ := 5 / 38) (w₂ := 33 / 38)
    (by norm_num) (by norm_num) ha hb (by norm_num)
  rw [h] at key
  have h380 := Real.rpow_le_rpow (by positivity) key (by norm_num : (0 : ℝ) ≤ 380)
  rw [Real.one_rpow, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha,
    ← Real.rpow_mul hb, show (5 / 38 : ℝ) * 380 = (50 : ℕ) by norm_num,
    show (33 / 38 : ℝ) * 380 = (330 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast] at h380
  rw [mul_pow, mul_pow, mul_mul_mul_comm]
  exact mul_le_of_le_one_right (by positivity) h380

private theorem pairs_eq (a b : ℝ) :
    (a * a) ^ 9 * (a * b) ^ 13 * ((b * a) ^ 19 * (b * b) ^ 149) = a ^ 50 * b ^ 330 := by
  rw [← pow_two, ← pow_two, ← pow_mul, ← pow_mul, mul_pow, mul_pow,
    show a ^ 50 = a ^ (2 * 9) * a ^ 13 * a ^ 19 by rw [← pow_add, ← pow_add],
    show b ^ 330 = b ^ 13 * b ^ 19 * b ^ (2 * 149) by rw [← pow_add, ← pow_add]]
  generalize a ^ (2 * 9) = p₁
  generalize a ^ 13 = p₂
  generalize a ^ 19 = p₃
  generalize b ^ 13 = q₁
  generalize b ^ 19 = q₂
  generalize b ^ (2 * 149) = q₃
  ring

variable {π : ℝ → ℝ} {L : ℝ → ℝ → ℝ}

/-- The probability of a judgment in one trial is not negative, when the weights are not
negative. -/
theorem marginal_nonneg (hπ : ∀ s : ℕ, 0 ≤ π s) (hL : ∀ s j : ℕ, 0 ≤ L s j) (j : ℕ) (hj : j < 2) :
    0 ≤ marginal π L j := by
  have a0 := hπ 0
  have a1 := hπ 1
  have b00 := hL 0 0
  have b01 := hL 0 1
  have b10 := hL 1 0
  have b11 := hL 1 1
  simp only [Nat.cast_zero, Nat.cast_one] at a0 a1 b00 b01 b10 b11
  interval_cases j <;>
    simp only [marginal, reading, judges, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.cast_zero, Nat.cast_one] <;> positivity

/-- The probabilities of the two judgments in one trial have the sum one, when the weights of a
choice are not all zero. -/
theorem marginal_add (hπ : π 0 + π 1 ≠ 0) (hL : ∀ s : ℕ, L s 0 + L s 1 ≠ 0) :
    marginal π L 0 + marginal π L 1 = 1 := by
  have h0 := hL 0
  have h1 := hL 1
  simp only [Nat.cast_zero, Nat.cast_one] at h0 h1
  simp only [marginal, reading, judges, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.cast_zero, Nat.cast_one]
  field_simp
  ring

/-- The likelihood of `firstTwo` under `state`: the 50 choices of the existential-wide picture
and the 330 choices of the universal-wide picture are independent. -/
theorem likelihood_state_eq (π : ℝ → ℝ) (L : ℝ → ℝ → ℝ) :
    (Model.likelihood (interp π L) (two state) firstTwo).getD 0 =
      marginal π L 0 ^ 50 * marginal π L 1 ^ 330 := by
  have e := likelihood_twoState π L fun j k ↦ (firstTwo.getD j []).getD k 0
  simp only [firstTwo, List.getD_cons_zero, List.getD_cons_succ] at e
  rw [firstTwo, e, Option.getD_some, pairs_eq]

/-- **The greatest likelihood under `state`.** For every prior `π` and every link `L` with weights
that are not negative and not all zero, the likelihood of `firstTwo` under `state` is at most
`(5 / 38) ^ 50 * (33 / 38) ^ 330`. -/
theorem likelihood_state_le (hπ : π 0 + π 1 ≠ 0) (hL : ∀ s : ℕ, L s 0 + L s 1 ≠ 0)
    (hπ' : ∀ s : ℕ, 0 ≤ π s) (hL' : ∀ s j : ℕ, 0 ≤ L s j) :
    (Model.likelihood (interp π L) (two state) firstTwo).getD 0 ≤
      (5 / 38) ^ 50 * (33 / 38) ^ 330 := by
  rw [likelihood_state_eq]
  exact pow_mul_pow_le (marginal_nonneg hπ' hL' 0 (by norm_num))
    (marginal_nonneg hπ' hL' 1 (by norm_num)) (marginal_add hπ hL)

/-- The likelihood of `firstTwo` under `trait`, when the universal-wide reading has the
probability 191/200 and a judgment differs from the reading with probability 19/200. -/
def traitLikelihood : ℚ :=
  (Model.likelihood (noisy (191/200) (19/200)) (two trait) firstTwo).getD 0

/-- The comparison of the two likelihoods, with rational numbers. -/
theorem lt_traitLikelihood : 160 * ((5 / 38 : ℚ) ^ 50 * (33 / 38) ^ 330) < traitLikelihood := by
  decide +kernel

set_option maxRecDepth 20000 in
/-- **The data favour `trait` over every `state`.** For every prior `π` and every link `L` with
weights that are not negative and not all zero, 160 times the likelihood of `firstTwo` under
`state` is less than its likelihood under `trait` at the parameters of `traitLikelihood`. -/
theorem likelihood_state_lt (hπ : π 0 + π 1 ≠ 0) (hL : ∀ s : ℕ, L s 0 + L s 1 ≠ 0)
    (hπ' : ∀ s : ℕ, 0 ≤ π s) (hL' : ∀ s j : ℕ, 0 ≤ L s j) :
    160 * (Model.likelihood (interp π L) (two state) firstTwo).getD 0 < (traitLikelihood : ℝ) := by
  have n : (160 : ℝ) * ((5 / 38) ^ 50 * (33 / 38) ^ 330) < (traitLikelihood : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).2 lt_traitLikelihood
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow] at this
    convert this using 3 <;> norm_num
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (likelihood_state_le hπ hL hπ' hL')
    (by norm_num)) n

end Memo.Scope
