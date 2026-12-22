# Telescoping $k$-Box Complement Bounds and Potential-Guided $r$-Partite Nikiforov Graph-Blowup Extraction

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization of the $\beta(s) \le 1/3$ exponent ceiling, telescoping $k$-box fractional complement inequality, $\delta^{1/3}$ coefficient scaling, and $r\cdot t$-step potential-guided equipartite blowup induction for $r$-vertex graphs $H$.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`NikiforovGeneralBlowup.beta_ceiling_one_third`** — `2(s - 2)/(s(s - 1)) ≤ 1/3` for all `s ≥ 2`, attained at `s = 3, 4`.
2. **`NikiforovGeneralBlowup.k_box_failure_telescope_and_complement`** — exact `k`-box failure telescope and fractional complement bound.
3. **`NikiforovGeneralBlowup.coefficient_pos_and_scaling`** — positivity and logarithmic step-budget identity for `coefficient r δ`.
4. **`NikiforovGeneralBlowup.potential_growth_extracts_blowup`** — `r·t`-step potential induction producing `HasEquipartiteBlowup H G t`.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `NikiforovGeneralBlowup/Defs.lean` — shared transparent definitions matching `Challenge.lean` definitionally.
- `NikiforovGeneralBlowup/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `NikiforovGeneralBlowup.lean` — top-level bridge connecting `NikiforovGeneralBlowup/Core.lean` to the `Challenge.lean` surface.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
