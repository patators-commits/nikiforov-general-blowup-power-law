module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

namespace NikiforovGeneralBlowup

open Finset Real
open scoped BigOperators Classical

noncomputable def beta (s : ℕ) : ℝ :=
  2 * ((s : ℝ) - 2) / ((s : ℝ) * ((s : ℝ) - 1))

def failures : ℝ → List ℝ → List ℝ
  | _, [] => []
  | p, x :: xs => p * (1 - x) :: failures (p * x) xs

abbrev Parts (r N : ℕ) := Fin r → Finset (Fin N)

def Compatible {r N : ℕ} (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N)) (S : Parts r N) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, x ≠ y ∧ (H.Adj i j → G.Adj x y)

def HasEquipartiteBlowup {r N : ℕ} (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N)) (t : ℕ) : Prop :=
  ∃ S : Parts r N, (∀ i, (S i).card = t) ∧ Compatible H G S

def push {r N : ℕ} (S : Parts r N) (i : Fin r) (v : Fin N) : Parts r N :=
  fun j => if j = i then insert v (S j) else S j

def mass {r N : ℕ} (S : Parts r N) : ℕ := ∑ i : Fin r, (S i).card

def CanAdd {r N : ℕ} (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N))
    (S : Parts r N) (i : Fin r) (v : Fin N) : Prop :=
  v ∉ S i ∧ ∀ j, i ≠ j → ∀ y ∈ S j, v ≠ y ∧ (H.Adj i j → G.Adj v y)

noncomputable def coefficient (r : ℕ) (δ : ℝ) : ℝ :=
  (δ / 4) ^ ((1 : ℝ) / 3) /
    (12 * (r : ℝ) * Real.log (2 / δ) * (1 + Real.log (4 * (r : ℝ) / δ)))

end NikiforovGeneralBlowup
