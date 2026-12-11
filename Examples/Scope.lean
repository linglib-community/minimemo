/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Minimemo.Proofs.Unfold
public import Minimemo.Proofs.Likelihood
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Two hypotheses about an ambiguous sentence, and the designs that distinguish them

A participant judges a sentence that has two readings, such as *Every girl read a book*, in a
situation in which one reading is true and the other is false. This file writes two hypotheses
about the participant as memo models, and proves which experimental designs distinguish the two
hypotheses.

Under the hypothesis `trait`, a participant chooses one reading and judges every presentation of
the sentence by that reading. Under the hypothesis `state`, a participant chooses a reading anew
at each presentation. In both, a reading is chosen with weight `prior`, and a judgment is chosen
with weight `link` of the reading and the judgment. The functions `prior` and `link` are outside
functions, so every result holds for every prior over the readings and for every assumption about
how a reading leads to a judgment.

The design `one` collects one judgment from each participant, and the design `two` collects two
judgments. The file proves three results. First, under the design `one` the two hypotheses return
the same array, and therefore every dataset has the same likelihood under both. Second, under the
design `two` the arrays of the two hypotheses differ, at each pair of judgments, by the product of
the probabilities of the two readings and of the differences that the reading makes to the
probability of each judgment. Third, under the design `two` the two hypotheses return the same
array iff one reading has probability zero or the reading makes no difference to the probability
of a judgment.

## Main definitions

* `Memo.Scope.trait`, `Memo.Scope.state`: the two hypotheses, as memo statements.
* `Memo.Scope.one`, `Memo.Scope.two`: the designs with one and with two judgments.
* `Memo.Scope.reading π s`: the probability of the reading `s`.
* `Memo.Scope.noisy θ ε`: the interpretation with rational numbers in which the first reading has
  the probability `θ` and a judgment differs from the truth value of the reading with probability
  `ε`.
* `Memo.Scope.judges L s j`: the probability of the judgment `j` under the reading `s`.

## Main results

* `Memo.Scope.rows_one`: under the design `one`, the two hypotheses return the same array.
* `Memo.Scope.likelihood_one`: under the design `one`, every dataset has the same likelihood under
  the two hypotheses.
* `Memo.Scope.joint_sub`: the difference between the arrays of the two hypotheses under the
  design `two`.
* `Memo.Scope.rows_two_eq_iff`: under the design `two`, the condition under which the two
  hypotheses return the same array.
* `Memo.Scope.rows_one_noisy`, `Memo.Scope.rows_two_trait_noisy`,
  `Memo.Scope.rows_two_state_noisy`: the arrays when the two readings are equally likely and one
  judgment in ten is an error.

## Implementation notes

The results are proved on the meaning of the program of each model, which `memo_unfold` turns into
equations. The hypotheses `π 0 + π 1 ≠ 0` and `L s 0 + L s 1 ≠ 0` say that the weights of a
choice are not all zero. They are needed because memo gives a choice whose weights are all zero the
probability zero at every value.

The example comes from A. S. White, in a discussion of how a theory is compared with a dataset.
-/

@[expose] public section

namespace Memo.Scope

/-- The agent of the models. -/
inductive Agent
  | participant
  deriving DecidableEq

/-- The names of the choices. The first two are the axes: the judgments that are recorded. -/
inductive Name
  | j₁ | j₂ | s | s₁ | s₂ | a | b
  deriving DecidableEq

/-- The names of the domains: the readings and the judgments. -/
inductive Dom
  | S | J
  deriving DecidableEq

/-- The outside functions: the weight of a reading, and the weight of a judgment under a
reading. -/
inductive Fn : ℕ → Type
  | prior : Fn 1
  | link : Fn 2
  deriving DecidableEq

/-- The test that the participant's judgment `x` is the recorded judgment `y`. -/
def judged (x y : Name) : Expr Agent Name Dom Fn :=
  .prim .eq ![.query .participant (.choice x), .choice y]

/-- The hypothesis that a participant has one reading, and judges both presentations by it:
```
participant: chooses(s in S, wpp=prior(s))
participant: chooses(a in J, wpp=link(s, a))
participant: chooses(b in J, wpp=link(s, b))
```
-/
def trait : Stmt Agent Name Dom Fn :=
  .chooses .participant .s .S (.call .prior ![.choice .s]) ;;
  .chooses .participant .a .J (.call .link ![.choice .s, .choice .a]) ;;
  .chooses .participant .b .J (.call .link ![.choice .s, .choice .b])

/-- The hypothesis that a participant chooses a reading anew at each presentation:
```
participant: chooses(s1 in S, wpp=prior(s1))
participant: chooses(s2 in S, wpp=prior(s2))
participant: chooses(a in J, wpp=link(s1, a))
participant: chooses(b in J, wpp=link(s2, b))
```
-/
def state : Stmt Agent Name Dom Fn :=
  .chooses .participant .s₁ .S (.call .prior ![.choice .s₁]) ;;
  .chooses .participant .s₂ .S (.call .prior ![.choice .s₂]) ;;
  .chooses .participant .a .J (.call .link ![.choice .s₁, .choice .a]) ;;
  .chooses .participant .b .J (.call .link ![.choice .s₂, .choice .b])

/-- The design with one judgment for each participant: the model returns the probability of the
first judgment, `return Pr[participant.a == j1]`. -/
def one (body : Stmt Agent Name Dom Fn) : Model Agent Name Dom Fn :=
  { axes := [(.j₁, .J)], body, ret := .expect (judged .a .j₁) }

/-- The design with two judgments for each participant: the model returns the probability of the
pair of judgments, `return Pr[participant.a == j1 and participant.b == j2]`. -/
def two (body : Stmt Agent Name Dom Fn) : Model Agent Name Dom Fn :=
  { axes := [(.j₁, .J), (.j₂, .J)], body,
    ret := .expect (.prim .both ![judged .a .j₁, judged .b .j₂]) }

variable {K : Type} [Field K] [LinearOrder K]

/-- There are two readings and two judgments, each with the values 0 and 1. -/
def dom : Dom → Domain K := fun _ ↦ ⟨2, fun j ↦ j⟩

/-- The meaning of the outside functions: `π` is the weight of a reading, and `L` is the weight of
a judgment under a reading. -/
def call (π : K → K) (L : K → K → K) : {k : ℕ} → Fn k → (Fin k → K) → K
  | _, .prior, v => π (v 0)
  | _, .link, v => L (v 0) (v 1)

/-- The interpretation of the models in an ordered field. -/
abbrev interp (π : K → K) (L : K → K → K) : Interp Dom Fn K := .ofField dom (call π L)

/-- The probability of the reading at position `s`. -/
def reading (π : K → K) (s : ℕ) : K := π s / (π 0 + π 1)
/-- The probability of the judgment at position `j` under the reading at position `s`. -/
def judges (L : K → K → K) (s j : ℕ) : K := L s j / (L s 0 + L s 1)

/-- The term for the weight of the reading that is the choice `i`. -/
def priorTerm (i : ℕ) : Term Dom Fn := .rename [] (.app (.inr .prior) [.val i .S])
/-- The term for the weight of the judgment `j` under the reading `i`. -/
def linkTerm (i j : ℕ) : Term Dom Fn :=
  .rename [] (.app (.inr .link) [.val i .S, .val j .J])
/-- The term for the test that the judgment `i` is the recorded judgment `j`. -/
def isTerm (i j : ℕ) : Term Dom Fn :=
  .app (.inl .eq) [.rename [] (.val i .J), .val j .J]

/-- The program of the hypothesis `trait` under the design `one`. -/
def oneTrait : Program Dom Fn :=
  ⟨[.J, .S, .J, .J],
   [priorTerm 1, Term.chooses 0 [1] (.ref 1), linkTerm 1 2, Term.chooses 2 [2] (.ref 3),
    linkTerm 1 3, Term.chooses 4 [3] (.ref 5)],
   Term.expect 6 [3, 2, 1] (isTerm 2 0), [0]⟩
/-- The program of the hypothesis `state` under the design `one`. -/
def oneState : Program Dom Fn :=
  ⟨[.J, .S, .S, .J, .J],
   [priorTerm 1, Term.chooses 0 [1] (.ref 1), priorTerm 2, Term.chooses 2 [2] (.ref 3),
    linkTerm 1 3, Term.chooses 4 [3] (.ref 5), linkTerm 2 4, Term.chooses 6 [4] (.ref 7)],
   Term.expect 8 [4, 3, 2, 1] (isTerm 3 0), [0]⟩
/-- The program of the hypothesis `trait` under the design `two`. -/
def twoTrait : Program Dom Fn :=
  ⟨[.J, .J, .S, .J, .J],
   [priorTerm 2, Term.chooses 0 [2] (.ref 1), linkTerm 2 3, Term.chooses 2 [3] (.ref 3),
    linkTerm 2 4, Term.chooses 4 [4] (.ref 5)],
   Term.expect 6 [4, 3, 2] (.app (.inl .both) [isTerm 3 0, isTerm 4 1]), [0, 1]⟩
/-- The program of the hypothesis `state` under the design `two`. -/
def twoState : Program Dom Fn :=
  ⟨[.J, .J, .S, .S, .J, .J],
   [priorTerm 2, Term.chooses 0 [2] (.ref 1), priorTerm 3, Term.chooses 2 [3] (.ref 3),
    linkTerm 2 4, Term.chooses 4 [4] (.ref 5), linkTerm 3 5, Term.chooses 6 [5] (.ref 7)],
   Term.expect 8 [5, 4, 3, 2] (.app (.inl .both) [isTerm 4 0, isTerm 5 1]), [0, 1]⟩

theorem program_oneTrait : Model.program (one trait) = .ok oneTrait := rfl
theorem program_oneState : Model.program (one state) = .ok oneState := rfl
theorem program_twoTrait : Model.program (two trait) = .ok twoTrait := rfl
theorem program_twoState : Model.program (two state) = .ok twoState := rfl

/-- The sizes of the choices of a program with `n` choices: every choice has two values. -/
def size (n i : ℕ) : ℕ := if i < n then 2 else 1

variable (π : K → K) (L : K → K → K)

/-- The meaning of the program of `trait` under the design `two`: one reading serves both
judgments. -/
theorem denote_twoTrait (σ : ℕ → ℕ) (h₀ : σ 0 < 2) (h₁ : σ 1 < 2) :
    twoTrait.term.denote (interp π L) (size 5) [fun _ ↦ 1] σ =
      ∑ s ∈ Finset.range 2, reading π s * judges L s (σ 0) * judges L s (σ 1) := by
  memo_unfold [twoTrait, priorTerm, linkTerm, isTerm, call, dom, sumList_cons]
    with f₁ e₁, f₂ e₂, f₃ e₃, f₄ e₄, f₅ e₅, f₆ e₆
  simp only [e₆, e₅, e₄, e₃, e₂, e₁, size, Function.update, reading, judges]
  interval_cases h : σ 0 <;> interval_cases h' : σ 1 <;> simp [Finset.sum_range_succ]

/-- The meaning of the program of `state` under the design `two`: the two judgments are
independent. -/
theorem denote_twoState (σ : ℕ → ℕ) (h₀ : σ 0 < 2) (h₁ : σ 1 < 2) :
    twoState.term.denote (interp π L) (size 6) [fun _ ↦ 1] σ =
      (∑ s ∈ Finset.range 2, reading π s * judges L s (σ 0)) *
        ∑ s ∈ Finset.range 2, reading π s * judges L s (σ 1) := by
  memo_unfold [twoState, priorTerm, linkTerm, isTerm, call, dom, sumList_cons]
    with f₁ e₁, f₂ e₂, f₃ e₃, f₄ e₄, f₅ e₅, f₆ e₆, f₇ e₇, f₈ e₈
  simp only [e₈, e₇, e₆, e₅, e₄, e₃, e₂, e₁, size, Function.update, reading, judges]
  interval_cases h : σ 0 <;> interval_cases h' : σ 1 <;> simp [Finset.sum_range_succ] <;> ring

variable {π L} (hπ : π 0 + π 1 ≠ 0) (hL : ∀ s : ℕ, L s 0 + L s 1 ≠ 0)
include hπ hL

/-- The meaning of the program of `trait` under the design `one`. -/
theorem denote_oneTrait (σ : ℕ → ℕ) (h₀ : σ 0 < 2) :
    oneTrait.term.denote (interp π L) (size 4) [fun _ ↦ 1] σ =
      ∑ s ∈ Finset.range 2, reading π s * judges L s (σ 0) := by
  memo_unfold [oneTrait, priorTerm, linkTerm, isTerm, call, dom, sumList_cons]
    with f₁ e₁, f₂ e₂, f₃ e₃, f₄ e₄, f₅ e₅, f₆ e₆
  simp only [e₆, e₅, e₄, e₃, e₂, e₁, size, Function.update, reading, judges]
  have h0 := hL 0
  have h1 := hL 1
  simp only [Nat.cast_zero, Nat.cast_one] at h0 h1
  interval_cases h : σ 0 <;> simp [Finset.sum_range_succ] <;> field_simp

/-- The meaning of the program of `state` under the design `one`. -/
theorem denote_oneState (σ : ℕ → ℕ) (h₀ : σ 0 < 2) :
    oneState.term.denote (interp π L) (size 5) [fun _ ↦ 1] σ =
      ∑ s ∈ Finset.range 2, reading π s * judges L s (σ 0) := by
  memo_unfold [oneState, priorTerm, linkTerm, isTerm, call, dom, sumList_cons]
    with f₁ e₁, f₂ e₂, f₃ e₃, f₄ e₄, f₅ e₅, f₆ e₆, f₇ e₇, f₈ e₈
  simp only [e₈, e₇, e₆, e₅, e₄, e₃, e₂, e₁, size, Function.update, reading, judges]
  have h0 := hL 0
  have h1 := hL 1
  simp only [Nat.cast_zero, Nat.cast_one] at h0 h1
  interval_cases h : σ 0 <;> simp [Finset.sum_range_succ] <;> field_simp

omit hπ hL

/-- The probability of the judgment at position `j` in one trial. -/
def marginal (π : K → K) (L : K → K → K) (j : ℕ) : K :=
  ∑ s ∈ Finset.range 2, reading π s * judges L s j

/-- The sizes of the choices of a program with `n` choices. -/
theorem size_program (p : Program Dom Fn) (n : ℕ) (h : p.doms.length = n) :
    p.size (interp π L) = size n := by
  funext i
  simp only [Program.size, size]
  by_cases hi : i < n
  · rw [List.getElem?_eq_getElem (h ▸ hi)]
    simp only [Option.map_some, Option.getD_some, hi, ite_true]
    rfl
  · rw [List.getElem?_eq_none (by omega)]; simp [hi]

/-- An assignment of positions below two to the axes is in range. -/
theorem inRange (n : ℕ) (vars js : List ℕ) (h : ∀ i, Table.assign vars js i < 2)
    (hn : ∀ i ∈ vars, i < n) :
    InRange (size n) (Table.assign vars js) := fun i ↦ by
  unfold size
  split_ifs with hi
  · exact h i
  · have : Table.assign vars js i = 0 := by
      unfold Table.assign
      rw [List.lookup_eq_none_iff.2 ?_]; rfl
      intro p hp; have := (List.of_mem_zip hp).1
      simp; rintro rfl; exact hi (hn _ this)
    omega
private theorem assign_lt_one (j : ℕ) (hj : j < 2) :
    ∀ i, Table.assign [0] [j] i < 2 := fun i ↦ by
  match i with
  | 0 => exact hj
  | i + 1 => exact Nat.zero_lt_two

private theorem assign_lt_two (j k : ℕ) (hj : j < 2) (hk : k < 2) :
    ∀ i, Table.assign [0, 1] [j, k] i < 2 := fun i ↦ by
  match i with
  | 0 => exact hj
  | 1 => exact hk
  | i + 2 => exact Nat.zero_lt_two

section
variable (hπ : π 0 + π 1 ≠ 0) (hL : ∀ s : ℕ, L s 0 + L s 1 ≠ 0)
include hπ hL

/-- The array of `trait` under the design `one`: the probability of each judgment. -/
theorem rows_oneTrait :
    Model.rows (interp π L) (one trait) = some [[marginal π L 0, marginal π L 1]] := by
  have g (j : ℕ) (hj : j < 2) :
      (oneTrait.term.eval (interp π L) (size 4) #[.const 1]).get (size 4) (Table.assign [0] [j]) =
        marginal π L j :=
    (Term.get_eval _ _ _ Env.one _ (inRange 4 _ _ (assign_lt_one j hj) (by simp))).trans
      (denote_oneTrait hπ hL _ hj)
  rw [← g 0 (by norm_num), ← g 1 (by norm_num), Model.rows, program_oneTrait]
  show some (oneTrait.rows _) = _
  rw [Program.rows, Program.table, size_program (π := π) (L := L) _ 4 rfl]
  rfl

/-- The array of `state` under the design `one`: the probability of each judgment. -/
theorem rows_oneState :
    Model.rows (interp π L) (one state) = some [[marginal π L 0, marginal π L 1]] := by
  have g (j : ℕ) (hj : j < 2) :
      (oneState.term.eval (interp π L) (size 5) #[.const 1]).get (size 5) (Table.assign [0] [j]) =
        marginal π L j :=
    (Term.get_eval _ _ _ Env.one _ (inRange 5 _ _ (assign_lt_one j hj) (by simp))).trans
      (denote_oneState hπ hL _ hj)
  rw [← g 0 (by norm_num), ← g 1 (by norm_num), Model.rows, program_oneState]
  show some (oneState.rows _) = _
  rw [Program.rows, Program.table, size_program (π := π) (L := L) _ 5 rfl]
  rfl

/-- **One judgment does not distinguish the hypotheses.** Under the design `one`, the hypotheses
`trait` and `state` return the same array, for every prior `π` and every link `L` whose weights
are not all zero. -/
theorem rows_one : Model.rows (interp π L) (one trait) = Model.rows (interp π L) (one state) := by
  rw [rows_oneTrait hπ hL, rows_oneState hπ hL]
end

/-- The probability of the judgments at `j` and `k` when one reading serves both. -/
def joint (π : K → K) (L : K → K → K) (j k : ℕ) : K :=
  ∑ s ∈ Finset.range 2, reading π s * judges L s j * judges L s k

/-- The array of `trait` under the design `two`. -/
theorem rows_twoTrait :
    Model.rows (interp π L) (two trait) =
      some [[joint π L 0 0, joint π L 0 1], [joint π L 1 0, joint π L 1 1]] := by
  have g (j k : ℕ) (hj : j < 2) (hk : k < 2) :
      (twoTrait.term.eval (interp π L) (size 5) #[.const 1]).get (size 5)
        (Table.assign [0, 1] [j, k]) = joint π L j k :=
    (Term.get_eval _ _ _ Env.one _ (inRange 5 _ _ (assign_lt_two j k hj hk) (by simp))).trans
      (denote_twoTrait π L _ hj hk)
  rw [← g 0 0 (by norm_num) (by norm_num), ← g 0 1 (by norm_num) (by norm_num),
    ← g 1 0 (by norm_num) (by norm_num), ← g 1 1 (by norm_num) (by norm_num), Model.rows,
    program_twoTrait]
  show some (twoTrait.rows _) = _
  rw [Program.rows, Program.table, size_program (π := π) (L := L) _ 5 rfl]
  rfl

/-- The array of `state` under the design `two`: the product of the probabilities of the two
judgments. -/
theorem rows_twoState :
    Model.rows (interp π L) (two state) =
      some [[marginal π L 0 * marginal π L 0, marginal π L 0 * marginal π L 1],
        [marginal π L 1 * marginal π L 0, marginal π L 1 * marginal π L 1]] := by
  have g (j k : ℕ) (hj : j < 2) (hk : k < 2) :
      (twoState.term.eval (interp π L) (size 6) #[.const 1]).get (size 6)
        (Table.assign [0, 1] [j, k]) = marginal π L j * marginal π L k :=
    (Term.get_eval _ _ _ Env.one _ (inRange 6 _ _ (assign_lt_two j k hj hk) (by simp))).trans
      (denote_twoState π L _ hj hk)
  rw [← g 0 0 (by norm_num) (by norm_num), ← g 0 1 (by norm_num) (by norm_num),
    ← g 1 0 (by norm_num) (by norm_num), ← g 1 1 (by norm_num) (by norm_num), Model.rows,
    program_twoState]
  show some (twoState.rows _) = _
  rw [Program.rows, Program.table, size_program (π := π) (L := L) _ 6 rfl]
  rfl

omit [LinearOrder K] in
/-- **The difference that two judgments show.** At the judgments `j` and `k`, the probability under
`trait` minus the probability under `state` is the product of the probabilities of the two
readings and of the differences that the reading makes to the probability of `j` and of `k`. -/
theorem joint_sub (hπ : π 0 + π 1 ≠ 0) (j k : ℕ) :
    joint π L j k - marginal π L j * marginal π L k =
      reading π 0 * reading π 1 * (judges L 0 j - judges L 1 j) *
        (judges L 0 k - judges L 1 k) := by
  have h : reading π 0 + reading π 1 = 1 := by
    simp only [reading, Nat.cast_zero, Nat.cast_one]; field_simp
  have h' : reading π 1 = 1 - reading π 0 := by linear_combination h
  simp only [joint, marginal, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h']
  ring

/-- **Two judgments distinguish the hypotheses iff the sentence is ambiguous and the reading
matters.** Under the design `two`, the hypotheses `trait` and `state` return the same array iff a
reading has probability zero or each judgment has the same probability under both readings. -/
theorem rows_two_eq_iff (hπ : π 0 + π 1 ≠ 0) :
    Model.rows (interp π L) (two trait) = Model.rows (interp π L) (two state) ↔
      reading π 0 = 0 ∨ reading π 1 = 0 ∨
        judges L 0 0 = judges L 1 0 ∧ judges L 0 1 = judges L 1 1 := by
  rw [rows_twoTrait, rows_twoState]
  have e := joint_sub (L := L) hπ
  constructor
  · intro h
    simp only [Option.some.injEq, List.cons.injEq, and_true] at h
    obtain ⟨⟨h00, -⟩, -, h11⟩ := h
    have a := e 0 0
    have b := e 1 1
    rw [h00, sub_self] at a
    rw [h11, sub_self] at b
    by_contra hc
    push Not at hc
    obtain ⟨h0, h1, h2⟩ := hc
    have a' : judges L 0 0 = judges L 1 0 := by
      have := a.symm
      simp only [mul_eq_zero, h0, h1, false_or, or_self, sub_eq_zero] at this
      exact this
    have b' : judges L 0 1 = judges L 1 1 := by
      have := b.symm
      simp only [mul_eq_zero, h0, h1, false_or, or_self, sub_eq_zero] at this
      exact this
    exact h2 a' b'
  · intro h
    have z (j k : ℕ) (hj : j < 2) (hk : k < 2) :
        joint π L j k = marginal π L j * marginal π L k := by
      have := e j k
      rcases h with h | h | ⟨h, h'⟩
      · rw [h] at this; linear_combination this
      · rw [h] at this; linear_combination this
      · interval_cases j <;> interval_cases k <;> simp only [h, h', sub_self] at this <;>
          linear_combination this
    rw [z 0 0 (by norm_num) (by norm_num), z 0 1 (by norm_num) (by norm_num),
      z 1 0 (by norm_num) (by norm_num), z 1 1 (by norm_num) (by norm_num)]
/-- **No dataset with one judgment for each participant is evidence for either hypothesis.** Under
the design `one`, every dataset has the same likelihood under `trait` and under `state`, for every
prior `π` and every link `L` whose weights are not all zero. -/
theorem likelihood_one {K : Type} [Field K] [LinearOrder K] {π : K → K} {L : K → K → K}
    (hπ : π 0 + π 1 ≠ 0) (hL : ∀ s : ℕ, L s 0 + L s 1 ≠ 0) (counts : List (List ℕ)) :
    Model.likelihood (interp π L) (one trait) counts =
      Model.likelihood (interp π L) (one state) counts :=
  Model.likelihood_eq_of_rows_eq (rows_one hπ hL) counts

/-- The likelihood, under `trait`, of a dataset with two judgments for each participant, in which
`n j k` participants gave the judgments `j` and `k`. -/
theorem likelihood_twoTrait {K : Type} [Field K] [LinearOrder K] (π : K → K) (L : K → K → K)
    (n : ℕ → ℕ → ℕ) :
    Model.likelihood (interp π L) (two trait) [[n 0 0, n 0 1], [n 1 0, n 1 1]] =
      some (joint π L 0 0 ^ n 0 0 * joint π L 0 1 ^ n 0 1 *
        (joint π L 1 0 ^ n 1 0 * joint π L 1 1 ^ n 1 1)) := by
  simp [Model.likelihood, rows_twoTrait, likelihood]

/-- The likelihood, under `state`, of a dataset with two judgments for each participant, in which
`n j k` participants gave the judgments `j` and `k`. -/
theorem likelihood_twoState {K : Type} [Field K] [LinearOrder K] (π : K → K) (L : K → K → K)
    (n : ℕ → ℕ → ℕ) :
    Model.likelihood (interp π L) (two state) [[n 0 0, n 0 1], [n 1 0, n 1 1]] =
      some ((marginal π L 0 * marginal π L 0) ^ n 0 0 *
        (marginal π L 0 * marginal π L 1) ^ n 0 1 *
        ((marginal π L 1 * marginal π L 0) ^ n 1 0 *
          (marginal π L 1 * marginal π L 1) ^ n 1 1)) := by
  simp [Model.likelihood, rows_twoState, likelihood]

/-! ### An instance with rational numbers

The models are run with rational numbers when the prior and the link are given. Here the first
reading is true in the situation and the second is false. -/

/-- The interpretation with rational numbers in which the first reading has the probability `θ`,
and a judgment has the truth value of the reading except with probability `ε`. The reading 0 is
true, so under the reading 0 the judgment 1, *true*, has the weight `1 - ε`. -/
def noisy (θ ε : ℚ) : Interp Dom Fn ℚ :=
  interp (fun s ↦ if s = 0 then θ else 1 - θ) fun s j ↦ if s + j = 1 then 1 - ε else ε

/-- With one judgment for each participant, equally likely readings and one judgment in ten an
error, both hypotheses return the array in which each judgment has the probability one half. -/
theorem rows_one_noisy :
    Model.rows (noisy (1/2) (1/10)) (one trait) = some [[1/2, 1/2]] ∧
      Model.rows (noisy (1/2) (1/10)) (one state) = some [[1/2, 1/2]] := by
  decide +kernel

/-- With two judgments for each participant, the hypothesis `trait` gives two equal judgments the
probability 41/100 and two different judgments the probability 9/100. -/
theorem rows_two_trait_noisy :
    Model.rows (noisy (1/2) (1/10)) (two trait) = some [[41/100, 9/100], [9/100, 41/100]] := by
  decide +kernel

/-- With two judgments for each participant, the hypothesis `state` gives every pair of judgments
the probability one quarter. -/
theorem rows_two_state_noisy :
    Model.rows (noisy (1/2) (1/10)) (two state) = some [[1/4, 1/4], [1/4, 1/4]] := by
  decide +kernel

end Memo.Scope
