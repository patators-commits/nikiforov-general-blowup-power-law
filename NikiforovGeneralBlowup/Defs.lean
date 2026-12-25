module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical BigOperators

namespace NikiforovGeneralBlowup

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

end NikiforovGeneralBlowup

end
