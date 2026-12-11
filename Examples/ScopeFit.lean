module

public import Examples.ScopeGraded

/-!
# The fit of the propensities, as a program

`lake exe scopefit` prints the fitted weight of each propensity for the dataset
`Memo.ScopeGraded.firstEight`, and the logarithm of the likelihood of the dataset at the fitted
weights.
-/

open Memo Memo.ScopeGraded

public def main : IO Unit := do
  let w := fit 8 firstEight 5000
  IO.println "propensity  weight"
  for i in [0:11] do
    IO.println s!"{i.toFloat / 10}    {(w[i]! * 1000).round / 1000}"
  let rows := (Model.rows (interpFloat 8 w) (model 8)).getD []
  IO.println s!"log-likelihood  {logLikelihood rows [firstEight]}"
