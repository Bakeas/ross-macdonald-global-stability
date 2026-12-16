# Global stability in a Ross-Macdonald model with waning immunity and disease death, for fast mosquitoes

Author: Vasileios Bakeas (Department of Mechanical Engineering, University of Thessaly, Volos, Greece),
ORCID [0009-0002-9714-9372](https://orcid.org/0009-0002-9714-9372), bakeasb@gmail.com

**Read the note: [main.pdf](main.pdf)**

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25263941.svg)](https://doi.org/10.5281/zenodo.25263941)

Archived version 1.0.0 (16 December 2026): https://doi.org/10.5281/zenodo.25263941

**New in version 1.1.0:** Appendix A of the note and the folder `certificates/`. The main theorem and its proof are unchanged.

## Main result

For the model

    S' = Lh - beta Z S - mu S + r2 R        X' = Lv - beta_h X I - mu_v X
    I' = beta Z S - (mu + delta + r1) I     Z' = beta_h X I - mu_v Z
    R' = r1 I - (mu + r2) R

put `a = mu + delta + r1`, `N = Lh/mu`, `M = Lv/mu_v`, `b = beta_h/mu_v`, `K = beta b M`, `D = K + a b` and
`Rq = K N/a = R0^2`. If `Rq > 1` and

    mu_v/a >= 1 + Rq (2/27 + Lambda),
    Lambda = (1/2) sqrt( psi(bN) (1 + (K/D)(delta/mu + r1/(mu + r2))) ),
    psi(x) = 1 for x <= 2,   psi(x) = 4(1+x)^3/(27 x^2) for x >= 2,

then the endemic equilibrium is globally asymptotically stable. This holds for all `delta >= 0` and `r2 >= 0`.

**This is a partial result.** It covers mosquitoes that are fast compared with the host infectious period. Global
stability for all parameters, the question left open by Djaoue, Richard, Perasso and Damakoa
([arXiv:2603.15201](https://arxiv.org/abs/2603.15201)), remains open. Most realistic malaria parameters are not covered by
this condition.

## Second result (new in version 1.1.0, computer-assisted)

Fix the host parameters, `M` and `b = beta_h/mu_v`, and let the mosquito death rate `mu_v` be **any** positive number. For
fifteen explicit sets of the fixed parameters, three of them realistic for malaria, the endemic equilibrium is globally
asymptotically stable for every `mu_v > 0`. The same holds for all nearby sets, but the size of the neighbourhood is not
known. The same programs also proved this for 100 of 100 random sets (50 with comparable rates, 50 malaria-like).

The Lyapunov function is a quadratic form in the deviations of `N = S+I+R`, `R` and `I` plus logarithmic terms of `S`, `I`,
`N`, `X` and `Z`. Its derivative does not depend on the mosquito speed. The key inequality is proved by a computer program
in exact rational arithmetic and in floating-point arithmetic with outward rounding.

**This is also a partial result.** It covers explicit parameter sets, and there is no formula for the coefficients.

## Files

- `main.tex`, `main.pdf`: the note with the complete proof.
- `lean/RossMacdonaldFast.lean`: the algebraic core in Lean 4 with Mathlib, without `sorry`. The differential-equation
  part and the case `delta = 0` are not formalised; the note lists exactly what is.
- `scripts/`: the checks of the main result. `outputs/`: their outputs. (Unchanged since version 1.0.0.)
- `certificates/`: the programs, exact data and outputs of the second result.

| script | what it does | proof or test |
|---|---|---|
| `check_paper_identities.py` | 52 exact checks of the identities as printed in the note | exact |
| `sym_check_m2.py` | 40 exact symbolic checks, written separately | exact |
| `exact_m2.py` | tests of the inequalities in rational arithmetic | exact, at sampled points |
| `attack_m2.py` | optimiser search for violations, with a positive control | numerical, exact re-check |
| `recheck_vd_delta0.py` | exact re-check of the `delta = 0` candidates | exact, at sampled points |
| `coverage_m2.py` | coverage scan and worked example | numerical only |

## How to run

    pip install -r requirements.txt
    python scripts/check_paper_identities.py
    python scripts/sym_check_m2.py
    python scripts/exact_m2.py 140 150 2027
    python scripts/attack_m2.py
    python scripts/recheck_vd_delta0.py
    python scripts/coverage_m2.py

For the Lean file, copy it into a Lean project with Mathlib and run `lake env lean RossMacdonaldFast.lean`.

## The certificates (second result)

| file in `certificates/` | what it does | proof or test |
|---|---|---|
| `certify_all_speeds.py` | proves the inequalities for every record of a data file | computer-assisted proof |
| `certified_hosts.json` | the fifteen parameter sets (exact rationals) and coefficients (exact, float hex) | data |
| `random_comparable.json`, `random_malaria.json` | the 100 random sets and their coefficients | data |
| `check_all_speeds.py` | separate tests: derivative at random states, simulations, positive controls | numerical only |
| `find_coefficients.py` | how the coefficients were found (linear program) | not needed for the proof |

Run from inside `certificates/`:

    python certify_all_speeds.py certified_hosts.json
    python check_all_speeds.py certified_hosts.json
    python certify_all_speeds.py random_malaria.json
    python certify_all_speeds.py random_comparable.json

The first command takes about half a minute and needs only Python and NumPy. Each of the others takes a few minutes. The
outputs in `certificates/outputs/` were produced with Python 3.13, NumPy 2.5 and SciPy 1.18.

## Credits

The function `V0` in the proof is the Lyapunov function of Lahrouz, Omari and Kiouach (2011) for the SIRS model with
saturated incidence. Partial results on the same problem were posted earlier by Sy-Zhang, MTarekM and ThePrecipice in
[lefttosolve-bio/left-to-solve-biology](https://github.com/lefttosolve-bio/left-to-solve-biology). The note describes
each of them. M. Tarek (MTarekM) has also collected his results in a
[draft paper](https://github.com/MTarekM/left-to-solve-biology/tree/rm-paper) with code. Certificates at given parameters
were introduced for this problem in his PR 402; Section A.8 of the note compares the results.

## Status and use of AI

Not refereed, and not checked by a specialist yet. The author started the project, planned and directed the work,
decided at each stage how to continue, and ran the computations on his own PC. The proof, code, checks and text were
produced with substantial help from AI models (Claude, Anthropic). The section "Use of AI" of the note says who did
what. Corrections are very welcome: please open an issue.

## Licence

Code: MIT (`LICENSE`). Text: CC BY 4.0 (`LICENSE-TEXT.md`). To cite, use `CITATION.cff`.
