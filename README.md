minimemo
========

[memo](https://github.com/kach/memo) in [Lean 4](https://lean-lang.org)

Installation:

    git clone https://github.com/linglib-community/minimemo.git
    cd minimemo
    lake exe cache get
    lake build

Run a model:

    echo 'import Examples.ReferenceGame.Basic
    open Memo Memo.NaiveListener
    #eval Model.rows interp model' | lake env lean --stdin

Run tests:

    lake test
    pytest

Translate a memo model (requires memo):

    python scripts/examples.py
