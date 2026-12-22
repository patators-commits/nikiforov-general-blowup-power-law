module

public import NikiforovGeneralBlowup.Defs
public import NikiforovGeneralBlowup.Core

@[expose] public section

namespace NikiforovGeneralBlowup

open Finset Real

private lemma failures_eq_core (p : ℝ) (xs : List ℝ) : failures p xs = Core.failures p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [failures, Core.failures, ih]

theorem beta_ceiling_one_third :
    (∀ s : ℕ, 2 ≤ s → beta s ≤ (1 : ℝ) / 3) ∧
    beta 3 = (1 : ℝ) / 3 ∧
    beta 4 = (1 : ℝ) / 3 :=
  ⟨Core.beta_le_third, Core.beta_three, Core.beta_four⟩

theorem k_box_failure_telescope_and_complement (p η μ : ℝ) (xs : List ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 < η) (he1 : η < 1)
    (hx : ∀ x ∈ xs, 0 < x ∧ x ≤ 1)
    (hstrip : (1 - η) * p ≤ μ + ((failures p xs).map (fun x => x ^ (1 - η))).sum) :
    p * xs.prod + (failures p xs).sum = p ∧
    1 - μ / ((p * xs.prod) ^ (1 - η)) ≤
      (((xs.length : ℝ) + 1) ^ η - (1 - η) * p ^ η) / (xs.prod ^ (1 - η)) := by
  rw [failures_eq_core] at hstrip ⊢
  exact ⟨Core.failures_telescope p xs,
         Core.box_complement p η μ xs hp hp1 he he1 hx hstrip⟩

theorem coefficient_pos_and_scaling (r : ℕ) (δ M : ℝ)
    (hr : 3 ≤ r) (hd : 0 < δ) (hd1 : δ < 1) (hM : 1 < M) :
    0 < coefficient r δ ∧
    1 / (6 * (r : ℝ) *
      ((2 * Real.log (2 / δ) / Real.log M) * (1 + Real.log ((r : ℝ) / (δ / 4))) /
        (δ / 4) ^ ((1 : ℝ) / 3))) =
      coefficient r δ * Real.log M :=
  ⟨Core.coefficient_pos r δ hr hd hd1,
   Core.coefficient_identity r δ M hr hd hd1 hM⟩

theorem potential_growth_extracts_blowup {r N : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N))
    (t : ℕ) (δ h : ℝ) (hd : 0 < δ) (hh : 0 ≤ h) (hsmall : 3 * h ≤ 1)
    (hbudget : 3 * h * ((r * t : ℕ) : ℝ) ≤ 1 / 2)
    (potential : Parts r N → ℝ)
    (hinit : δ ≤ potential (fun _ => ∅))
    (hadv : ∀ S : Parts r N, Compatible H G S → (∀ i, (S i).card ≤ t) →
      mass S < r * t → δ / 2 ≤ potential S →
      ∃ i : Fin r, ∃ v : Fin N, (S i).card < t ∧ CanAdd H G S i v ∧
        (1 - 3 * h) * potential S ≤ potential (push S i v)) :
    HasEquipartiteBlowup H G t := by
  let A : Core.FiniteGrowth H G t δ h := ⟨potential, hinit, hadv⟩
  exact Core.growth_induction H G t δ h hd hh hsmall hbudget A

end NikiforovGeneralBlowup
