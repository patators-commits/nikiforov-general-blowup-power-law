# Unconditional `r`-Partite Nikiforov Graph-Blowup Power-Law Extraction: Double-Orientation Exposure, Operational Box-Cleaning Policy, and `δ^(1/3) log N` Equipartite Blowups

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25634401.svg)](https://doi.org/10.5281/zenodo.25634401)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization of logarithmic equipartite `H[t]` and `K_r[t]` graph-blowup extraction for general `r`-vertex target graphs `H : SimpleGraph (Fin r)` (`r ≥ 3`) inside `G : SimpleGraph (Fin N)`.

## Main Formalized Theorems (`Challenge.lean` / `Solution.lean`)

1. **`NikiforovGeneralBlowup.double_orientation_marginal_degree_product`** — Double-orientation complementary prefix-exposure inequality on `H`-embedding product boxes `T H G A`: in any `(1 - 1/m)`-stable candidate box `A` (`m > 1`) with `M H G A > 0` and nonempty active set `U`, some active part `i ∈ U` and `H`-embedding `x ∈ T H G A` satisfy `D H G A U i (x i) ^ (1 - 1/m) ≥ (M H G A / V A) ^ (2 / |U|)`.
2. **`NikiforovGeneralBlowup.nikiforov_equipartite_blowup_from_embedding_density`** — Unconditional general-`H` logarithmic blowup extraction theorem and operational `r * t`-step policy guarantee: whenever `δ * N^r ≤ injectiveCopies H G` (`r ≥ 3`, `N ≥ 1`, `0 < δ ≤ 1`) and `t ≤ coefficient r δ * log N` with `coefficient r δ = (δ/4)^(1/3) / (12 r log(2/δ) (1 + log(4r/δ)))`, `TerminalPolicyRun H G t δ` admits at least one terminal execution, **every** terminal execution outputs a vertex-disjoint equipartite `t`-blowup, and `HasEquipartiteBlowup H G t` holds unconditionally.
3. **`NikiforovGeneralBlowup.nikiforov_clique_blowup_corollary`** — Unconditional `r`-clique density power-law corollary: whenever `γ * N^r ≤ |G.cliqueFinset r|` (`r! * γ ≤ 1`) and `t ≤ coefficient r (r! * γ) * log N`, `r! * |G.cliqueFinset r| ≤ injectiveCopies ⊤ G` and `G` contains an equipartite clique blowup `K_r[t]` (`HasEquipartiteBlowup ⊤ G t`).

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
