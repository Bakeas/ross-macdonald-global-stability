# The Lean proof in the format of the Left to Solve platform

These four files contain the proof of `../RossMacdonaldMain.lean` in the form that the checker of
[lefttosolve-bio/left-to-solve-biology](https://github.com/lefttosolve-bio/left-to-solve-biology) requires. Each file proves one formal statement of the problem
`ross-macdonald-waning-immunity-global-stability` that somebody proposed there in a pull request.

| Pull request | What the statement says (for R0 > 1) | Proof | Output of the checker | SHA-256 of the proof (with LF line ends) |
|---|---|---|---|---|
| [38](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/38) by theopavlove | exactly one endemic equilibrium, and it is Lyapunov stable and attracts every solution that stays positive | `proof_38.lean` | `verdict_38.json` | `8c6a4a2f732df548bc95cf093c3ebfd0dd5b7c52f8989297ec0b9d1ae067ff93` |
| [79](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/79) by gabriellignelli | every positive solution converges to the endemic equilibrium | `proof_79.lean` | `verdict_79.json` | `4b651deb41a7d3ccdc1867d516698ad7a75b9bef7abb547c20793955ff877715` |
| [251](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/251) by rhadbangto | every positive solution converges to the endemic equilibrium | `proof_251.lean` | `verdict_251.json` | `15b4d4ada48a5899cb0deba1da5319b944a7d3680809d94d47bedf725a1cc30f` |
| [1168](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1168) by bigdegenenergy | global asymptotic stability for all admissible parameters, with the existence of solutions, or a counterexample; the first alternative is proved | `proof_1168.lean` | `verdict_1168.json` | `1043a043419840213e1151daf869b7de5715feb25de4d19ccaf7aaf9b3a6c5e9` |

**Status.** On 22 December 2026 the unchanged checker `tools/guard.py` (commit `40df138` of the platform's repository, Lean v4.33.1, Mathlib v4.33.1) accepted all four files
on the author's PC. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. The platform has not reviewed or accepted any of the four statements, so no proof can be
accepted there yet. These files were not submitted to the platform. Not refereed.

**Credit.** The formal statements are by the authors named in the table. The first complete proof of the statement of pull request 38 that we know of is by
[bigdog69-lab](https://github.com/bigdog69-lab/left-to-solve-biology/tree/f14d39f1029710486298b1963403b5fb30a009ab/verification/ross-macdonald) (16 December 2026); it is a different proof, and nothing in these files is taken from it.

**How the files differ from `../RossMacdonaldMain.lean`.** The definitions and the statements `statement_T1`, `statement_T2`, `statement_T3` are word for word the same. The commands `variable`,
`include` and `omit`, which the checker refuses, are replaced by explicit hypotheses. The proofs of 16 lemmas were changed for the older Lean version, and one instance is written by hand instead of derived.
The last part of each file ("bridge to the statement") is new. It is the only part in which the four files differ.

## How to check a file

This needs git, Python 3 and [elan](https://github.com/leanprover/elan). Example for pull request 1168, in a Unix shell; `PROOFS` is the path of this folder:

    git clone https://github.com/lefttosolve-bio/left-to-solve-biology.git
    cd left-to-solve-biology
    git checkout 40df138ebc9826807c54e5fa3d291dab0bddc7f5
    git fetch origin refs/pull/1168/head
    ID=ross-macdonald-waning-immunity-global-stability
    git show 58501680fd2e9218122e86e29efde7bb89d7cd2d:Statements/$ID.lean > Statements/$ID.lean
    cp "$PROOFS/proof_1168.lean" proofs/$ID.lean
    lake exe cache get
    lake build Statements
    python3 -I tools/guard.py proofs/$ID.lean

For the other statements, use the commits `7ba6c07108` (38), `b4eb7e506a` (79), `e355e21faf` (251). Build the statement again each time: the checker does not do it.
On Windows, `python -I -X utf8` is needed instead of `python3 -I`.

Licence: MIT, like the other code in this repository.
