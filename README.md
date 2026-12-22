# Global stability of the endemic equilibrium of a Ross-Macdonald model with waning immunity and disease-induced death

Author: Vasileios Bakeas (Department of Mechanical Engineering, University of Thessaly, Volos, Greece),
ORCID [0009-0002-9714-9372](https://orcid.org/0009-0002-9714-9372), bakeasb@gmail.com

**Read the note: [main.pdf](main.pdf)** (version 3.2.0, 22 December 2026)

## Result

For the model

    S' = Lh - beta Z S - mu S + r2 R        X' = Lv - beta_h X I - mu_v X
    I' = beta Z S - (mu + delta + r1) I     Z' = beta_h X I - mu_v Z
    R' = r1 I - (mu + r2) R

let `Lh, Lv, beta, beta_h, mu, mu_v > 0` and `delta, r1, r2 >= 0`, and let

    R0^2 = beta beta_h Lh Lv / (mu mu_v^2 (mu + delta + r1)) > 1.

**Theorem.** There is exactly one endemic equilibrium, and it is globally asymptotically stable: it is Lyapunov stable and attracts
every solution with nonnegative initial values and `I(0) + Z(0) > 0`.

There is no other condition on the parameters. This answers a question left open by Djaoué, Damakoa, Perasso and Richard
([arXiv:2603.15201](https://arxiv.org/abs/2603.15201)) for this system of five ordinary differential equations. Their more
general age-structured model is not treated.

**This is not the first proof.** A complete Lean proof for `r1, r2 > 0`, `delta >= 0` and solutions with positive components was published by the GitHub user
[bigdog69-lab](https://github.com/bigdog69-lab/left-to-solve-biology/tree/f14d39f1029710486298b1963403b5fb30a009ab/verification/ross-macdonald) on 16 December 2026
([announcement](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/38#issuecomment-7760586728)), one day before our first version for all parameters (3.0.0). It is a different and much shorter proof,
and we did not know it when we made ours. Versions 3.0.0 and 3.1.0 did not mention it. Version 3.2.0 corrects this. What this repository adds is a second proof, the cases `r1 = 0` and `r2 = 0`, initial values on the boundary, and the
existence and uniqueness of solutions, all in Lean. Section 2 of the note compares the two proofs.

The proof is on paper. It uses an explicit Lyapunov function: the classical logarithmic terms plus a function of the two variables
`S + I + (1 + delta/r1) R` and `R`.

**The whole theorem is proved in Lean 4 (since version 3.1.0).** The file `lean/RossMacdonaldMain.lean` proves the theorem above,
from the five differential equations to convergence and stability, and also that solutions exist and are unique. It has no `sorry`,
and `#print axioms` shows only the three standard axioms `propext`, `Classical.choice`, `Quot.sound`. It also proves the formal statement
of the problem proposed in pull request 38 of [lefttosolve-bio/left-to-solve-biology](https://github.com/lefttosolve-bio/left-to-solve-biology).

**New in version 3.2.0: the same Lean proof in the format of the Left to Solve platform** (folder [`lean/left-to-solve`](lean/left-to-solve)). The platform's checker, run on the author's PC,
accepted proofs of the formal statements proposed in pull requests 38, 79, 251 and 1168. We know of no other proof of the statement of pull request 1168. The platform has not reviewed these statements,
and nothing was submitted there.

**Status:** not refereed, and not checked by a specialist yet (the Lean proof is checked by computer). The work was done with substantial help from AI models (see below).

## Versions

- version 1.0.0 (16 December 2026): https://doi.org/10.5281/zenodo.25263941 - partial result: fast mosquitoes
- version 1.1.0 (16 December 2026): https://doi.org/10.5281/zenodo.25286997 - adds computer-assisted certificates for fifteen parameter sets
- version 2.0.0 (17 December 2026): https://doi.org/10.5281/zenodo.25312296 - adds a region of host parameters, computer-assisted
- version 3.0.0 (17 December 2026): all parameters, with a new and shorter proof ([release on GitHub](https://github.com/Bakeas/ross-macdonald-global-stability/releases/tag/v3.0.0) only, not on Zenodo)
- version 3.1.0 (18 December 2026): https://doi.org/10.5281/zenodo.25362395 - the same theorem, now completely proved in Lean 4
- version 3.2.0 (22 December 2026): the same theorem and proof. Adds the missing credit to bigdog69-lab and to pull request 1168, the Lean proof in the format of the Left to Solve platform, and a paragraph on related malaria models, and corrects one word in Section 9 of the note
  (the Lean proof uses lower, not upper, right Dini derivatives). The Zenodo pages above link to the newest version.

The theorem of versions 3.0.0 to 3.2.0 contains all results of the earlier versions. The note has been rewritten; the text with the earlier
proofs is in the archived versions.

## Files of versions 3.1.0 and 3.2.0

- `main.tex`, `main.pdf`: the note with the complete proof (version 3.2.0).
- `lean/left-to-solve/` (new in 3.2.0): the Lean proof in the format of the Left to Solve platform, for four formal statements, with the outputs of the checker and a README.
- `checks/check_other_proof.py` (new in 3.2.0): exact check of the algebraic identities in the proof of bigdog69-lab, with its output in `checks/outputs/`.
- `lean/RossMacdonaldMain.lean` (new in 3.1.0): the whole theorem in Lean 4 with Mathlib, one file of about 9200 lines that imports only Mathlib.
  `lean/RossMacdonaldMain_output.txt` is the output of its compilation, with the `#print axioms` lines at the end. Main theorems
  (namespace `RossMacdonaldMain`):

  | Lean name | what it says |
  |---|---|
  | `statement_T2` | the theorem above (`delta, r1, r2 >= 0`, nonnegative initial values) |
  | `statement_T3` | for every nonnegative initial value there is exactly one solution for all `t >= 0`, and it stays nonnegative |
  | `statement_T1` | the formal statement of pull request 38 on Left to Solve (`r1, r2 > 0`, solutions in the open orthant) |

  The definitions these statements use (the vector field, `R0`, solutions, stability, convergence) are at the start of the part `Defs`
  of the file, about 60 lines. Section 9 of the note explains them and lists where the Lean proof differs from the written one.

## Files of version 3.0.0 (still valid)

- `lean/RossMacdonaldAllParams.lean`: the key inequality for all parameters and the formula for the derivative of the Lyapunov function, in
  Lean 4 with Mathlib, without `sorry`. The arguments about solutions of the differential equations are not formalised; Section 9 of the note lists
  exactly what is and what is not. `lean/axioms.txt` is the output of `#print axioms`.
- `checks/`: exact symbolic checks and numerical tests, with their outputs.

| program | what it does | kind |
|---|---|---|
| `checks/check_identities.py` | 84 checks of the identities as printed in the note | exact |
| `checks/check_theorem.py` | search for states where the Lyapunov function does not decrease, positive controls, simulations | numerical only |
| `checks/second/sym_derive.py`, `sym_pieces.py`, `sym_boundary.py` | separately written checks of the main identities | exact |
| `checks/second/attack_search.py` | second, separately written search (uses only the definition of the Lyapunov function) | numerical only |
| `checks/second/attack_selftest.py` | tests of `attack_lib.py`, the library used by the search | numerical only |
| `checks/second/near_eq.py` | derivative near the equilibrium with 60 digits | numerical only |
| `checks/second/ode_runs.py` | simulations at extreme parameters | numerical only |

The proof does not depend on any of these programs.

## How to run

    pip install -r requirements.txt
    cd checks
    python check_identities.py
    python check_theorem.py
    cd second
    python sym_derive.py
    python sym_pieces.py
    python sym_boundary.py
    python attack_selftest.py
    python near_eq.py
    python ode_runs.py
    python attack_search.py new special
    python attack_search.py old special
    python attack_search.py new all
    python attack_search.py ctrl_N2 ctrl
    python attack_search.py ctrl_T1 ctrl

Each program takes at most about a minute, except the last three, which take up to 90 minutes of processor time.

The outputs of the last three programs (`attack_search_new_all.txt`, `attack_search_ctrl_N2.txt`, `attack_search_ctrl_T1.txt`) were produced on the
author's PC. After that run, only comments, the number of processes and the saving of a data file were changed in the program. The other outputs in `checks/` were produced
with Python 3.13, SymPy 1.14, NumPy 2.5, SciPy 1.18 and mpmath 1.3.

For the Lean files, copy them into a Lean project with Mathlib (Lean v4.37.0-rc2, Mathlib commit `0c200c9b54fe`) and run, for example,
`lake env lean RossMacdonaldMain.lean` (about one minute). The files `RossMacdonaldMain.lean` and `RossMacdonaldAllParams.lean` were compiled with these versions on the author's PC. The compilation of
`RossMacdonaldAllParams.lean` was run before its comment at the top was edited.

## Files of versions 1.0.0 to 2.0.0

These files belong to the earlier results and are unchanged. They are not needed for version 3.0.0, and the numbers of equations and appendices in them refer to the note of
[version 2.0.0](https://doi.org/10.5281/zenodo.25312296).

- `scripts/`, `outputs/`, `lean/RossMacdonaldFast.lean`: fast mosquitoes (version 1.0.0).
- `certificates/`: certificates for fifteen parameter sets (version 1.1.0).
- `region/`: the region of host parameters (version 2.0.0).

Their README is part of the [release v2.0.0](https://github.com/Bakeas/ross-macdonald-global-stability/tree/v2.0.0).

## Credits

The first complete proof that we know of is by bigdog69-lab (16 December 2026, see above). It uses the statement of PR 38 by theopavlove and the equilibrium calculation of PR 220 by Sy-Zhang.

Partial results on the same problem were posted earlier by Sy-Zhang, MTarekM and ThePrecipice in
[lefttosolve-bio/left-to-solve-biology](https://github.com/lefttosolve-bio/left-to-solve-biology). The note describes each of them. The quantity
`S + I + (1 + delta/r1) R` is from PR 220 by Sy-Zhang, and the logarithmic part of the Lyapunov function is the one used in PR 402 by MTarekM, who has also
collected his results in a [draft paper](https://github.com/MTarekM/left-to-solve-biology/tree/rm-paper).

## Use of AI

The author started the project, planned and directed the work, decided at each stage how to continue, and ran the computations on his own PC. The proof, code, checks and text were
produced with substantial help from AI models (Claude, Anthropic). The section "Use of AI" of the note says who did what. Corrections are very welcome: please open an issue.

## Licence

Code: MIT (`LICENSE`). Text: CC BY 4.0 (`LICENSE-TEXT.md`). To cite, use `CITATION.cff`.
