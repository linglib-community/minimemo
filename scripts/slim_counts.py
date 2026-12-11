"""The counts of judgments in `Examples/ScopeData.lean` and `Examples/ScopeGraded.lean`.

The data are those of Experiment 1 of Slim, Lauwers and Hartsuiker, "Revisiting the logic in
language: The scope of each and every universal quantifier is alike after all", which the authors
share at https://osf.io/s84bv/ in the file `SLH2_Exp1_results.csv`. The exclusions of trials and
of participants are those of the authors' script `SLH2_Exp1_Analyses.Rmd`.

    curl -L -o SLH2_Exp1_results.csv https://osf.io/download/3dkvp/
    python scripts/slim_counts.py SLH2_Exp1_results.csv

A judgment has the position 1 when the participant chooses the picture of the universal-wide
reading, and 0 when the participant chooses the picture of the existential-wide reading.
"""
import csv, sys, collections
path = sys.argv[1]
rows = list(csv.DictReader(open(path, newline='', encoding='utf-8')))
# trial exclusion, as in the Rmd: a wrong filler, a wrong prime ("foil"), and the row after a foil
excl = [False] * len(rows)
for i, r in enumerate(rows):
    if r["Response"] == "foil":
        excl[i] = True
        if i + 1 < len(rows): excl[i + 1] = True
    if r["Response"] == "wrong":
        excl[i] = True
aware = set("""NL6283056 NL7654332 NL8195206 NL5120028 NL9882747 NL11063848 NL5632655 NL7505266 NL789453
NL7678713 NL3059562 NL4355675 NL4304703 NL6004404 NL7075625 NL9562707 NL8640074 NL75171 NL7000601 NL9525985
NL5174209 NL6806999 NL9673965 NL8359009 NL3560410 NL2496960 NL2302413""".split())
filler_mistakes = collections.Counter(r["Subject"] for r, e in zip(rows, excl)
                                      if e and r["StimulusType"] == "Filler")
bad = aware | {s for s, n in filler_mistakes.items() if n > 15}
by = collections.defaultdict(list)
for r, e in zip(rows, excl):
    if r["Subject"] in bad or e or r["StimulusType"] != "Target": continue
    assert r["Response"] in ("TRUE", "FALSE"), r["Response"]
    by[r["Subject"]].append(1 if r["Response"] == "TRUE" else 0)
print("participants", len(by), "targets", sum(map(len, by.values())))
print("targets per participant", sorted(collections.Counter(map(len, by.values())).items()))
tot = sum(map(len, by.values())); uw = sum(v.count(1) for v in by.values())
print("universal-wide", uw, "of", tot, uw / tot)
pair = [[0, 0], [0, 0]]
for v in by.values():
    if len(v) >= 2: pair[v[0]][v[1]] += 1
print("first two targets", pair)
eight = [0] * 9
for v in by.values():
    eight[sum(v[:8])] += 1
print("universal-wide among the first eight targets", eight)
print("proportion universal-wide per participant:",
      sorted(collections.Counter(round(v.count(1) / len(v), 1) for v in by.values()).items()))
