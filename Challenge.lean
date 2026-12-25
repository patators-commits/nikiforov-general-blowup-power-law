module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical BigOperators

namespace NikiforovGeneralBlowup

/-!
# Unconditional `r`-Partite Nikiforov Graph-Blowup Power-Law Extraction: Double-Orientation Complementary Exposure, Operational Box-Cleaning Policy, and `δ^(1/3) log N` Equipartite Blowups

Standalone unconditional formalization of logarithmic `H[t]` graph-blowup extraction for arbitrary
`r`-vertex target graphs `H : SimpleGraph (Fin r)` (`r ≥ 3`) inside `N`-vertex host graphs
`G : SimpleGraph (Fin N)`:
1. Double-orientation complementary prefix-exposure inequality on actual `H`-embedding product
   boxes `T H G A = {x ∈ Emb(H, G) | ∀ i, x_i ∈ A_i}`: in any `(1 - 1/m)`-stable box `A` with
   `M(A) > 0` and nonempty active coordinate set `U`, some active coordinate `i ∈ U` and copy
   `x ∈ T H G A` achieve relative active neighborhood degree product
   `D(A, U, i, x_i)^(1 - 1/m) ≥ (M(A) / V(A))^(2 / |U|)`;
2. Unconditional `r`-partite Nikiforov/Fox–Wigderson–Zhou logarithmic blowup theorem and
   operational `r * t`-step policy guarantee: whenever `δ * N^r ≤ injectiveCopies H G` (`r ≥ 3`,
   `N ≥ 1`, `0 < δ ≤ 1`) and `t ≤ coefficient r δ * log N` with
   `coefficient r δ = (δ/4)^(1/3) / (12 r log(2/δ) (1 + log(4r/δ)))`, the explicit box-cleaning
   and one-vertex insertion policy `TerminalPolicyRun H G t δ` admits at least one terminal run,
   **every** terminal run outputs an equipartite compatible `t`-blowup, and `HasEquipartiteBlowup H G t`
   holds unconditionally;
3. Unconditional `K_r[t]` clique-blowup power-law corollary: whenever `γ * N^r ≤ |G.cliqueFinset r|`
   (`r! * γ ≤ 1`) and `t ≤ coefficient r (r! * γ) * log N`, `r! * |G.cliqueFinset r| ≤ injectiveCopies ⊤ G`
   and `G` contains a vertex-disjoint equipartite clique blowup `K_r[t]`.
-/

/-- `r`-tuple of candidate or selected vertex subsets inside `Fin N`. -/
abbrev Parts (r N : ℕ) := Fin r → Finset (Fin N)

/-- Labeled injective graph homomorphism from `H : SimpleGraph (Fin r)` into `G : SimpleGraph (Fin N)`. -/
def IsEmbedding {r N : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin N)) (x : Fin r → Fin N) : Prop :=
  Function.Injective x ∧ ∀ i j, H.Adj i j → G.Adj (x i) (x j)

/-- Number of labeled injective copies of `H` inside `G`. -/
def injectiveCopies {r N : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin N)) : ℕ :=
  (Finset.univ.filter (IsEmbedding H G)).card

/-- Pairwise disjointness and cross-part adjacency compatibility of `S : Parts r N` for a blowup of `H` in `G`. -/
def Compatible {r N : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin N)) (S : Parts r N) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j,
    x ≠ y ∧ (H.Adj i j → G.Adj x y)

/-- Existence of a vertex-disjoint equipartite `t`-blowup `H[t]` inside `G`. -/
def HasEquipartiteBlowup {r N : ℕ} (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin N)) (t : ℕ) : Prop :=
  ∃ S : Parts r N, (∀ i, (S i).card = t) ∧ Compatible H G S

/-- Explicit `δ^(1/3)` logarithmic blowup size coefficient
`(δ / 4)^(1/3) / (12 r log(2/δ) (1 + log(4r/δ)))`. -/
def coefficient (r : ℕ) (δ : ℝ) : ℝ :=
  (δ / 4) ^ ((1 : ℝ) / 3) /
    (12 * (r : ℝ) * Real.log (2 / δ) *
      (1 + Real.log (4 * (r : ℝ) / δ)))

/-- Real-valued cardinality `X.card` of a finite set `X`. -/
def sz {α : Type*} (X : Finset α) : ℝ := X.card

/-- Labeled `H`-embeddings in `G` whose coordinates lie in the product box `∏_i A_i`. -/
def T {r N : ℕ} (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N))
    (A : Parts r N) : Finset (Fin r → Fin N) :=
  univ.filter fun x => IsEmbedding H G x ∧ ∀ i, x i ∈ A i

/-- Product-box volume `∏_i |A_i|`. -/
def V {r N : ℕ} (A : Parts r N) : ℝ := ∏ i, sz (A i)

/-- Embedding mass `|T(H, G, A)|` inside product box `A`. -/
def M {r N : ℕ} (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N))
    (A : Parts r N) : ℝ := sz (T H G A)

/-- Fractional-volume potential `M(A) / V(A)^lam`. -/
def score {r N : ℕ} (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N))
    (lam : ℝ) (A : Parts r N) : ℝ := M H G A / V A ^ lam

/-- Subbox maximality (`Φ`-cleaning stability): no subbox `B ≤ A` strictly improves `score`. -/
def Stable {r N : ℕ} (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N))
    (lam : ℝ) (A : Parts r N) : Prop :=
  ∀ B : Parts r N, B ≤ A → score H G lam B ≤ score H G lam A

/-- Coordinate relative survival ratio `|C_j| / |A_j|`. -/
def frac {r N : ℕ} (A C : Parts r N) (j : Fin r) : ℝ := sz (C j) / sz (A j)

/-- Active-coordinate neighborhood restriction of box `A` induced by placing vertex `v` in part `i`. -/
def nbr {r N : ℕ} (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N))
    (A : Parts r N) (U : Finset (Fin r)) (i : Fin r) (v : Fin N) :
    Parts r N :=
  fun j => if i ∈ U ∧ j ∈ U ∧ i ≠ j then
    (A j).filter fun w => v ≠ w ∧ (H.Adj i j → G.Adj v w)
  else A j

/-- Product of relative active neighborhood degrees `∏_j |nbr_j(i, v)| / |A_j|`. -/
def D {r N : ℕ} (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N))
    (A : Parts r N) (U : Finset (Fin r)) (i : Fin r) (v : Fin N) : ℝ :=
  ∏ j, frac A (nbr H G A U i v) j

/-- Set of currently underfilled parts `{i : Fin r | |S_i| < t}`. -/
def Active {r N : ℕ} (S : Parts r N) (t : ℕ) : Finset (Fin r) :=
  univ.filter fun i => (S i).card < t

/-- Inserts vertex `v` into part `i` of `S`. -/
def insertPart {r N : ℕ} (S : Parts r N) (i : Fin r) (v : Fin N) : Parts r N :=
  fun j => if j = i then insert v (S j) else S j

/-- Candidate-box update after inserting `v` into active part `i`: removes `v` from `A_i` and
filters all other active parts by `nbr`. -/
def advance {r N : ℕ} (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N))
    (A : Parts r N) (U : Finset (Fin r)) (i : Fin r) (v : Fin N) : Parts r N :=
  fun j => if j = i then (A j).erase v else nbr H G A U i v j

/-- Step-wise potential retention slack `1 / (2 r t)`. -/
def eps (r t : ℕ) : ℝ := 1 / (2 * (r : ℝ) * t)

/-- Fractional-volume exponent `η(r, t, δ) = (δ / 4)^(1/3) / (8 r t (1 + log(4r/δ)))`. -/
def eta (r t : ℕ) (δ : ℝ) : ℝ :=
  (δ / 4) ^ ((1 : ℝ) / 3) /
    (8 * (r : ℝ) * t * (1 + Real.log (4 * (r : ℝ) / δ)))

/-- Operational `n`-step box-cleaning and one-vertex-at-a-time blowup extraction policy run. -/
inductive PolicyRun {r N : ℕ} (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N))
    (t : ℕ) (δ : ℝ) : ℕ → Parts r N → Parts r N → Prop
  | start : PolicyRun H G t δ 0 (fun _ => ∅) (fun _ => univ)
  | step {n : ℕ} {S A B : Parts r N} {i : Fin r} {v : Fin N}
      (prev : PolicyRun H G t δ n S A)
      (sub : B ≤ A)
      (clean : Stable H G (1 - eta r t δ) B)
      (improve : score H G (1 - eta r t δ) A ≤ score H G (1 - eta r t δ) B)
      (active : i ∈ Active S t)
      (candidate : v ∈ B i)
      (budget : (1 - eps r t) * score H G (1 - eta r t δ) B ≤
        score H G (1 - eta r t δ) (advance H G B (Active S t) i v)) :
      PolicyRun H G t δ (n + 1) (insertPart S i v) (advance H G B (Active S t) i v)

/-- Terminal `r * t`-step execution of the operational blowup extraction policy. -/
def TerminalPolicyRun {r N : ℕ} (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N))
    (t : ℕ) (δ : ℝ) (S : Parts r N) : Prop :=
  ∃ A, PolicyRun H G t δ (r * t) S A

/-- **Double-Orientation Complementary-Exposure Marginal Degree Product on `H`-Embedding Boxes**:
in any `(1 - 1/m)`-stable candidate product box `A : Parts r N` (`m > 1`) with positive `H`-embedding
mass `0 < M H G A` and nonempty active coordinate set `U : Finset (Fin r)`, there exist an active
part `i ∈ U` and an `H`-embedding `x ∈ T H G A` whose relative active neighborhood degree product
satisfies `D H G A U i (x i) ^ (1 - 1 / m) ≥ (M H G A / V A) ^ (2 / |U|)`. -/
theorem double_orientation_marginal_degree_product
    {r N : ℕ} {H : SimpleGraph (Fin r)} {G : SimpleGraph (Fin N)}
    (A : Parts r N) (U : Finset (Fin r)) (m : ℝ)
    (hm : 1 < m) (hU : U.Nonempty) (hM : 0 < M H G A)
    (hs : Stable H G (1 - 1 / m) A) :
    ∃ i ∈ U, ∃ x ∈ T H G A,
      D H G A U i (x i) ^ (1 - 1 / m) ≥
      (M H G A / V A) ^ (2 / (U.card : ℝ)) := by
  sorry

/-- **Unconditional `δ^(1/3) log N` Equipartite `H[t]` Blowup Extraction & Operational Policy Guarantee**:
for every `r ≥ 3`, `N ≥ 1`, target graph `H : SimpleGraph (Fin r)`, host graph `G : SimpleGraph (Fin N)`,
density `0 < δ ≤ 1`, and target part size `t : ℕ`, if `δ * N^r ≤ injectiveCopies H G` and
`t ≤ coefficient r δ * log N`, then:
(1) the operational `r * t`-step box-cleaning and vertex-insertion policy admits a terminal run
`∃ S, TerminalPolicyRun H G t δ S`;
(2) **every** terminal run `TerminalPolicyRun H G t δ S` outputs a vertex-disjoint equipartite
`t`-blowup (`(∀ i, |S_i| = t) ∧ Compatible H G S`); and
(3) `HasEquipartiteBlowup H G t` holds unconditionally. -/
theorem nikiforov_equipartite_blowup_from_embedding_density
    {r N : ℕ} (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N))
    (t : ℕ) (δ : ℝ)
    (hr : 3 ≤ r) (hN : 1 ≤ N) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hdens : δ * (N : ℝ) ^ r ≤ (injectiveCopies H G : ℝ))
    (ht : (t : ℝ) ≤ coefficient r δ * Real.log (N : ℝ)) :
    (∃ S : Parts r N, TerminalPolicyRun H G t δ S) ∧
    (∀ S : Parts r N, TerminalPolicyRun H G t δ S →
      (∀ i, (S i).card = t) ∧ Compatible H G S) ∧
    HasEquipartiteBlowup H G t := by
  sorry

/-- **Unconditional `r`-Clique Density Power-Law Blowup Corollary (`K_r[t]` inside `G`)**:
for every `r ≥ 3`, `N ≥ 1`, host graph `G : SimpleGraph (Fin N)`, clique density `0 < γ` with
`r! * γ ≤ 1`, and `t : ℕ`, if `γ * N^r ≤ |G.cliqueFinset r|` and
`t ≤ coefficient r (r! * γ) * log N`, then `r! * |G.cliqueFinset r| ≤ injectiveCopies ⊤ G` and
`G` contains a vertex-disjoint equipartite clique blowup `HasEquipartiteBlowup ⊤ G t`. -/
theorem nikiforov_clique_blowup_corollary
    {r N : ℕ} (G : SimpleGraph (Fin N))
    (t : ℕ) (γ : ℝ)
    (hr : 3 ≤ r) (hN : 1 ≤ N) (hγ : 0 < γ)
    (hγ1 : (Nat.factorial r : ℝ) * γ ≤ 1)
    (hdens : γ * (N : ℝ) ^ r ≤ ((G.cliqueFinset r).card : ℝ))
    (ht : (t : ℝ) ≤ coefficient r ((Nat.factorial r : ℝ) * γ) * Real.log (N : ℝ)) :
    Nat.factorial r * (G.cliqueFinset r).card ≤ injectiveCopies (⊤ : SimpleGraph (Fin r)) G ∧
    HasEquipartiteBlowup (⊤ : SimpleGraph (Fin r)) G t := by
  sorry

end NikiforovGeneralBlowup

end
