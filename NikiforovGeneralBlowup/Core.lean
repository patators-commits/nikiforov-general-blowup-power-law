module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Finset Real
open scoped BigOperators Classical

namespace NikiforovGeneralBlowup.Core
/-!
Finite algebraic and combinatorial core of the blow-up argument.
-/

/- ================================================================
   I. Elementary finite-product identities
   ================================================================ -/

theorem log_finset_prod
    {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    Real.log (∏ i ∈ s, f i) =
      ∑ i ∈ s, Real.log (f i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      have hi' : 0 < f i :=
        hf i (Finset.mem_insert_self i s)
      have hs : ∀ j ∈ s, 0 < f j := by
        intro j hj
        exact hf j (Finset.mem_insert.mpr (Or.inr hj))
      have hp : 0 < ∏ j ∈ s, f j :=
        Finset.prod_pos hs
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        Real.log_mul hi'.ne' hp.ne', ih hs]

theorem exists_ge_average
    {ι : Type} (s : Finset ι)
    (hs : s.Nonempty) (f : ι → ℝ) (a : ℝ)
    (h : (s.card : ℝ) * a ≤ ∑ i ∈ s, f i) :
    ∃ i ∈ s, a ≤ f i := by
  by_contra hn
  have hstrict : ∀ i ∈ s, f i < a := by
    intro i hi
    exact lt_of_not_ge (fun hia => hn ⟨i, hi, hia⟩)
  have hlt :
      (∑ i ∈ s, f i) < ∑ _i ∈ s, a := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact (hstrict i hi).le
    · obtain ⟨i, hi⟩ := hs
      exact ⟨i, hi, hstrict i hi⟩
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge h) hlt

/- ================================================================
   II. Marginals and the product-of-degrees lemma
   ================================================================ -/

section Marginals

variable {Ω E : Type} [Fintype Ω] [Fintype E]

/--
C is the finite set of copies inside the ambient product Ω.
f is a normalized pair marginal.
p is the relative neighborhood size in one orientation.

Transfer is the finite change-of-measure identity.
Capacity expresses support inclusion against nonnegative weights.
-/
structure Marginal
    (C : Finset Ω) (d : ℝ) (f p : Ω → ℝ) : Prop where
  f_nonneg : ∀ x, 0 ≤ f x
  p_nonneg : ∀ x, 0 ≤ p x
  f_pos : ∀ x ∈ C, 0 < f x
  p_pos : ∀ x ∈ C, 0 < p x
  transfer :
    ∀ g : ℝ → ℝ → ℝ,
      (∑ x ∈ C, g (f x) (p x)) =
        d * ∑ x : Ω, f x * g (f x) (p x)
  capacity :
    ∀ w : ℝ → ℝ, (∀ y, 0 ≤ w y) →
      (∑ x : Ω, if 0 < f x then w (p x) else 0) ≤
        ∑ x : Ω, p x * w (p x)

/--
The inverse marginal has expectation at most one under
the uniform distribution on C.
-/
theorem inverse_marginal_sum
    {C : Finset Ω} {d : ℝ} {f p : Ω → ℝ}
    (hd : 0 < d)
    (hn : d * (Fintype.card Ω : ℝ) = (C.card : ℝ))
    (H : Marginal C d f p) :
    (∑ x ∈ C, (f x)⁻¹ * (p x)⁻¹) ≤
      (C.card : ℝ) := by
  let w : ℝ → ℝ := fun y => |y⁻¹|
  have hw : ∀ y, 0 ≤ w y := by
    intro y
    exact abs_nonneg _
  have heq : ∀ x, w (p x) = (p x)⁻¹ := by
    intro x
    exact abs_of_nonneg (inv_nonneg.mpr (H.p_nonneg x))
  have hcap := H.capacity w hw
  have htotal :
      (∑ x : Ω, p x * w (p x)) ≤
        (Fintype.card Ω : ℝ) := by
    calc
      _ ≤ ∑ _x : Ω, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        rw [heq x]
        by_cases hp : p x = 0
        · simp [hp]
        · rw [mul_inv_cancel₀ hp]
      _ = _ := by simp
  have hpoint :
      ∀ x : Ω,
        f x * ((f x)⁻¹ * (p x)⁻¹) =
          if 0 < f x then w (p x) else 0 := by
    intro x
    by_cases h : 0 < f x
    · rw [if_pos h, heq x, ← mul_assoc,
        mul_inv_cancel₀ h.ne', one_mul]
    · have hf : f x = 0 :=
        le_antisymm (le_of_not_gt h) (H.f_nonneg x)
      simp [hf]
  have hsum :
      (∑ x : Ω, f x * ((f x)⁻¹ * (p x)⁻¹)) =
        ∑ x : Ω, (if 0 < f x then w (p x) else 0) := by
    apply Finset.sum_congr rfl
    intro x _
    exact hpoint x
  calc
    _ = d * ∑ x : Ω,
          f x * ((f x)⁻¹ * (p x)⁻¹) :=
      H.transfer (fun u v => u⁻¹ * v⁻¹)
    _ = d * ∑ x : Ω,
          (if 0 < f x then w (p x) else 0) := by
      rw [hsum]
    _ ≤ d * (Fintype.card Ω : ℝ) :=
      mul_le_mul_of_nonneg_left (hcap.trans htotal) hd.le
    _ = _ := hn

def marginalWeight (f : E → Ω → ℝ) (x : Ω) : ℝ :=
  ∏ e : E, f e x

def degreeProduct (p : E → Ω → ℝ) (x : Ω) : ℝ :=
  ∏ e : E, p e x

/--
One orientation of the logarithmic AM–GM argument.
The two orientations are combined in marginal_product.
-/
theorem marginal_side
    (C : Finset Ω)
    (d T : ℝ)
    (f p : E → Ω → ℝ)
    (hd : 0 < d) (hT : 0 < T)
    (hn : d * (Fintype.card Ω : ℝ) = (C.card : ℝ))
    (ht : (∑ x : Ω, marginalWeight f x) =
      T * (Fintype.card Ω : ℝ))
    (H : ∀ e, Marginal C d (f e) (p e)) :
    (∑ x ∈ C,
      (Real.log (d / T) - Real.log (degreeProduct p x))) ≤ 0 := by
  let z : Ω → ℝ := fun x => (d / T) * marginalWeight f x
  let R : E → Ω → ℝ :=
    fun e x => (f e x)⁻¹ * (p e x)⁻¹
  have hF : ∀ x, 0 ≤ marginalWeight f x := by
    intro x
    unfold marginalWeight
    apply Finset.prod_nonneg
    intro e _
    exact (H e).f_nonneg x
  have hsub :
      (∑ x ∈ C, marginalWeight f x) ≤
        ∑ x : Ω, marginalWeight f x := by
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ C)
      (fun x _ _ => hF x)
  have hz :
      (∑ x ∈ C, (z x - 1)) ≤ 0 := by
    have hsum : (∑ x ∈ C, z x) ≤ (C.card : ℝ) := by
      dsimp only [z]
      rw [← Finset.mul_sum]
      calc
        _ ≤ (d / T) * ∑ x : Ω, marginalWeight f x :=
          mul_le_mul_of_nonneg_left hsub
            (div_nonneg hd.le hT.le)
        _ = (C.card : ℝ) := by
          rw [ht, ← mul_assoc, div_mul_cancel₀ _ hT.ne']
          exact hn
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact sub_nonpos.mpr hsum
  have hr :
      (∑ x ∈ C, ∑ e : E, (R e x - 1)) ≤ 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_nonpos
    intro e _
    have hh := inverse_marginal_sum hd hn (H e)
    dsimp only [R]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact sub_nonpos.mpr hh
  have hpoint :
      ∀ x ∈ C,
        Real.log (d / T) - Real.log (degreeProduct p x) ≤
          (z x - 1) + ∑ e : E, (R e x - 1) := by
    intro x hx
    have hf : ∀ e ∈ (Finset.univ : Finset E), 0 < f e x :=
      fun e _ => (H e).f_pos x hx
    have hp : ∀ e ∈ (Finset.univ : Finset E), 0 < p e x :=
      fun e _ => (H e).p_pos x hx
    have hfp : 0 < marginalWeight f x := by
      unfold marginalWeight
      exact Finset.prod_pos hf
    have hzp : 0 < z x :=
      mul_pos (div_pos hd hT) hfp
    have hlogF :
        Real.log (marginalWeight f x) =
          ∑ e : E, Real.log (f e x) :=
      log_finset_prod Finset.univ (fun e => f e x) hf
    have hlogP :
        Real.log (degreeProduct p x) =
          ∑ e : E, Real.log (p e x) :=
      log_finset_prod Finset.univ (fun e => p e x) hp
    have hzl :
        Real.log (d / T) + (∑ e : E, Real.log (f e x)) ≤
          z x - 1 := by
      have hh := Real.log_le_sub_one_of_pos hzp
      change Real.log ((d / T) * marginalWeight f x) ≤
        z x - 1 at hh
      rw [Real.log_mul (div_pos hd hT).ne' hfp.ne',
        hlogF] at hh
      exact hh
    have hrl :
        (∑ e : E, (-Real.log (f e x) - Real.log (p e x))) ≤
          ∑ e : E, (R e x - 1) := by
      apply Finset.sum_le_sum
      intro e _
      have hfe := (H e).f_pos x hx
      have hpe := (H e).p_pos x hx
      have hpos : 0 < R e x :=
        mul_pos (inv_pos.mpr hfe) (inv_pos.mpr hpe)
      have hlog := Real.log_le_sub_one_of_pos hpos
      change Real.log ((f e x)⁻¹ * (p e x)⁻¹) ≤
        R e x - 1 at hlog
      rw [Real.log_mul (inv_ne_zero hfe.ne')
        (inv_ne_zero hpe.ne'),
        Real.log_inv, Real.log_inv] at hlog
      simpa only [sub_eq_add_neg] using hlog
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hrl
    rw [hlogP]
    calc
      _ = (Real.log (d / T) + ∑ e : E, Real.log (f e x)) +
          (-(∑ e : E, Real.log (f e x)) -
            ∑ e : E, Real.log (p e x)) := by
        ring
      _ ≤ _ := add_le_add hzl hrl
  calc
    _ ≤ ∑ x ∈ C,
          ((z x - 1) + ∑ e : E, (R e x - 1)) :=
      Finset.sum_le_sum hpoint
    _ ≤ 0 := by
      rw [Finset.sum_add_distrib]
      exact add_nonpos hz hr

/--
Formula (3*). The same copy works for both orientations.
-/
theorem marginal_product
    (C : Finset Ω) (hC : C.Nonempty)
    (d T : ℝ)
    (f p p' : E → Ω → ℝ)
    (hd : 0 < d) (hT : 0 < T)
    (hn : d * (Fintype.card Ω : ℝ) = (C.card : ℝ))
    (ht : (∑ x : Ω, marginalWeight f x) =
      T * (Fintype.card Ω : ℝ))
    (H : ∀ e, Marginal C d (f e) (p e))
    (H' : ∀ e, Marginal C d (f e) (p' e)) :
    ∃ x ∈ C,
      (d / T)^2 ≤ degreeProduct p x * degreeProduct p' x := by
  have h₁ := marginal_side C d T f p hd hT hn ht H
  have h₂ := marginal_side C d T f p' hd hT hn ht H'
  by_contra hbad
  have hpos :
      0 < ∑ x ∈ C,
        ((Real.log (d / T) - Real.log (degreeProduct p x)) +
          (Real.log (d / T) - Real.log (degreeProduct p' x))) := by
    apply Finset.sum_pos _ hC
    intro x hx
    have hp : 0 < degreeProduct p x := by
      unfold degreeProduct
      apply Finset.prod_pos
      intro e _
      exact (H e).p_pos x hx
    have hp' : 0 < degreeProduct p' x := by
      unfold degreeProduct
      apply Finset.prod_pos
      intro e _
      exact (H' e).p_pos x hx
    have hstrict :
        degreeProduct p x * degreeProduct p' x < (d / T)^2 :=
      lt_of_not_ge (fun h => hbad ⟨x, hx, h⟩)
    have hlt := Real.log_lt_log (mul_pos hp hp') hstrict
    rw [pow_two, Real.log_mul hp.ne' hp'.ne',
      Real.log_mul (div_pos hd hT).ne'
        (div_pos hd hT).ne'] at hlt
    linarith only [hlt]
  rw [Finset.sum_add_distrib] at hpos
  exact (not_lt_of_ge (add_nonpos h₁ h₂)) hpos

end Marginals

/- ================================================================
   III. The exponent and the simultaneous vertex witness
   ================================================================ -/

def beta (s : ℕ) : ℝ :=
  2 * ((s : ℝ) - 2) / ((s : ℝ) * ((s : ℝ) - 1))

theorem exponent_arithmetic (s : ℕ) (hs : 2 ≤ s) :
    6 * ((s : ℝ) - 2) ≤ (s : ℝ) * ((s : ℝ) - 1) := by
  by_cases h : 4 ≤ s
  · have h4 : (4 : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast h
    have hfactor :
        0 ≤ ((s : ℝ) - 3) * ((s : ℝ) - 4) :=
      mul_nonneg
        (by linarith only [h4])
        (by linarith only [h4])
    linear_combination hfactor
  · have hcases : s = 2 ∨ s = 3 := by omega
    rcases hcases with rfl | rfl <;> norm_num

theorem beta_le_third (s : ℕ) (hs : 2 ≤ s) :
    beta s ≤ (1 : ℝ) / 3 := by
  have hs' : (2 : ℝ) ≤ (s : ℝ) := by
    exact_mod_cast hs
  have hden : 0 < (s : ℝ) * ((s : ℝ) - 1) :=
    mul_pos
      (by linarith only [hs'])
      (by linarith only [hs'])
  unfold beta
  apply (div_le_iff₀ hden).2
  linarith only [exponent_arithmetic s hs]

theorem beta_three : beta 3 = (1 : ℝ) / 3 := by
  norm_num [beta]

theorem beta_four : beta 4 = (1 : ℝ) / 3 := by
  norm_num [beta]

/--
Logarithmic core of the cheap-coordinate argument.
s is the number of active parts, k = s - 1.
B = log b, Q = log q, L = log p_min.
-/
theorem cheap_log_core
    (s : ℕ) (hs : 2 ≤ s)
    (B Q L : ℝ)
    (hB : B ≤ 0)
    (havg : 2 * B ≤ (s : ℝ) * Q)
    (hmin : ((s : ℝ) - 1) * L ≤ Q) :
    B ≤ Q ∧ B ≤ 3 * (Q - L) := by
  have hs' : (2 : ℝ) ≤ (s : ℝ) := by
    exact_mod_cast hs
  have hs0 : 0 < (s : ℝ) := by
    linarith only [hs']
  have hk0 : 0 < (s : ℝ) - 1 := by
    linarith only [hs']
  have hs2 : 0 ≤ (s : ℝ) - 2 := sub_nonneg.mpr hs'
  have hq : B ≤ Q := by
    apply le_of_mul_le_mul_left _ hs0
    have h := mul_nonpos_of_nonneg_of_nonpos hs2 hB
    linear_combination h + havg
  refine ⟨hq, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hmin hs0.le
  have h2 := mul_le_mul_of_nonneg_left havg hs2
  have h3 := mul_le_mul_of_nonpos_right
    (exponent_arithmetic s hs) hB
  apply le_of_mul_le_mul_left _ (mul_pos hs0 hk0)
  linear_combination 3 * h1 + 3 * h2 + h3

/--
Missing edges are represented by factors equal to one.
This gives precisely s - 1 factors for each active part.

The selected i and the selected j belong to the same row.
-/
theorem cheap_coordinate
    {I J : Type} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J]
    (w : I → J → ℝ)
    (hs : 2 ≤ Fintype.card I)
    (hk : Fintype.card J + 1 = Fintype.card I)
    (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    (hw : ∀ i j, 0 < w i j)
    (hw1 : ∀ i j, w i j ≤ 1)
    (hprod :
      b^2 ≤ ∏ i : I, ∏ j : J, w i j) :
    ∃ i : I, ∃ j : J,
      (∀ l : J, w i j ≤ w i l) ∧
      b ≤ (∏ l : J, w i l) ∧
      b ≤ w i j ∧
      b ^ ((1 : ℝ) / 3) ≤
        ∏ l ∈ (Finset.univ : Finset J).erase j, w i l := by
  let q : I → ℝ := fun i => ∏ j : J, w i j
  have hqpos : ∀ i, 0 < q i := by
    intro i
    dsimp only [q]
    apply Finset.prod_pos
    intro j _
    exact hw i j
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image
      (Finset.univ : Finset I)
      (fun a => Real.log (q a)) Finset.univ_nonempty
  obtain ⟨j, hj, hjmin⟩ :=
    Finset.exists_min_image
      (Finset.univ : Finset J)
      (w i) Finset.univ_nonempty
  have hmin : ∀ l : J, w i j ≤ w i l :=
    fun l => hjmin l (Finset.mem_univ l)
  have hlogprod :
      2 * Real.log b ≤ ∑ a : I, Real.log (q a) := by
    have hh := Real.log_le_log (pow_pos hb 2) hprod
    change Real.log (b^2) ≤ Real.log (∏ a : I, q a) at hh
    rw [pow_two, Real.log_mul hb.ne' hb.ne',
      log_finset_prod Finset.univ q (fun a _ => hqpos a)] at hh
    rw [two_mul]
    exact hh
  have havg :
      2 * Real.log b ≤
        (Fintype.card I : ℝ) * Real.log (q i) := by
    calc
      _ ≤ ∑ a : I, Real.log (q a) := hlogprod
      _ ≤ ∑ _a : I, Real.log (q i) := by
        apply Finset.sum_le_sum
        intro a ha
        exact hi a ha
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard :
      (Fintype.card J : ℝ) = (Fintype.card I : ℝ) - 1 := by
    have hcast :
        (Fintype.card J : ℝ) + 1 = (Fintype.card I : ℝ) := by
      exact_mod_cast hk
    exact eq_sub_iff_add_eq.mpr hcast
  have hminlog :
      ((Fintype.card I : ℝ) - 1) * Real.log (w i j) ≤
        Real.log (q i) := by
    rw [← hcard]
    dsimp only [q]
    rw [log_finset_prod Finset.univ (w i)
      (fun l _ => hw i l)]
    calc
      _ = ∑ _l : J, Real.log (w i j) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro l _
        exact Real.log_le_log (hw i j) (hmin l)
  obtain ⟨hqlog, hPlog⟩ :=
    cheap_log_core (Fintype.card I) hs
      (Real.log b) (Real.log (q i)) (Real.log (w i j))
      (Real.log_nonpos hb.le hb1) havg hminlog
  have hbq : b ≤ q i :=
    (Real.log_le_log_iff hb (hqpos i)).mp hqlog
  let P : ℝ :=
    ∏ l ∈ (Finset.univ : Finset J).erase j, w i l
  have hP : 0 < P := by
    dsimp only [P]
    apply Finset.prod_pos
    intro l _
    exact hw i l
  have hP1 : P ≤ 1 := by
    dsimp only [P]
    have haux : ∀ s : Finset J, 0 ≤ (∏ l ∈ s, w i l) ∧ (∏ l ∈ s, w i l) ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          refine ⟨mul_nonneg (hw i a).le ih.1, ?_⟩
          calc
            w i a * (∏ l ∈ s, w i l) ≤ 1 * 1 :=
              mul_le_mul (hw1 i a) ih.2 ih.1 zero_le_one
            _ = 1 := one_mul 1
    exact (haux _).2
  have hsplit : P * w i j = q i := by
    dsimp only [P, q]
    exact Finset.prod_erase_mul
      (Finset.univ : Finset J) (w i) hj
  have hsmall : b ≤ w i j := by
    calc
      b ≤ q i := hbq
      _ = P * w i j := hsplit.symm
      _ ≤ 1 * w i j :=
        mul_le_mul_of_nonneg_right hP1 (hw i j).le
      _ = w i j := one_mul _
  have hPbound : b ^ ((1 : ℝ) / 3) ≤ P := by
    apply (Real.log_le_log_iff
      (Real.rpow_pos_of_pos hb ((1 : ℝ) / 3)) hP).mp
    rw [Real.log_rpow hb]
    rw [← hsplit, Real.log_mul hP.ne' (hw i j).ne'] at hPlog
    linarith only [hPlog]
  exact ⟨i, j, hmin, hbq, hsmall, hPbound⟩

/- ================================================================
   IV. Ordered complements and the exact k-box formula
   ================================================================ -/

/--
Starting from the first successful strip of mass p,
record the successive first-failure masses.
-/
def failures : ℝ → List ℝ → List ℝ
  | _, [] => []
  | p, x :: xs => p * (1 - x) :: failures (p * x) xs

theorem failures_length (p : ℝ) (xs : List ℝ) :
    (failures p xs).length = xs.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
      simp only [failures, List.length_cons, ih]

theorem failures_telescope (p : ℝ) (xs : List ℝ) :
    p * xs.prod + (failures p xs).sum = p := by
  induction xs generalizing p with
  | nil =>
      simp [failures]
  | cons x xs ih =>
      simp only [List.prod_cons, failures, List.sum_cons]
      calc
        _ = ((p * x) * xs.prod + (failures (p * x) xs).sum) +
            p * (1 - x) := by ring
        _ = p * x + p * (1 - x) := by rw [ih]
        _ = p := by ring

theorem failures_nonneg
    (p : ℝ) (xs : List ℝ)
    (hp : 0 ≤ p)
    (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    ∀ u ∈ failures p xs, 0 ≤ u := by
  induction xs generalizing p with
  | nil =>
      simp [failures]
  | cons x xs ih =>
      have hxx := hx x (List.mem_cons.mpr (Or.inl rfl))
      have htail : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 1 := by
        intro y hy
        exact hx y (List.mem_cons.mpr (Or.inr hy))
      intro u hu
      rw [failures, List.mem_cons] at hu
      rcases hu with hu | hu
      · rw [hu]
        exact mul_nonneg hp (sub_nonneg.mpr hxx.2)
      · exact ih (p * x) (mul_nonneg hp hxx.1) htail u hu

theorem list_prod_pos
    (xs : List ℝ)
    (hx : ∀ x ∈ xs, 0 < x) :
    0 < xs.prod := by
  induction xs with
  | nil =>
      simp
  | cons x xs ih =>
      rw [List.prod_cons]
      apply mul_pos (hx x (List.mem_cons.mpr (Or.inl rfl)))
      apply ih
      intro y hy
      exact hx y (List.mem_cons.mpr (Or.inr hy))

theorem list_prod_le_one
    (xs : List ℝ)
    (hx : ∀ x ∈ xs, 0 < x ∧ x ≤ 1) :
    xs.prod ≤ 1 := by
  induction xs with
  | nil =>
      simp
  | cons x xs ih =>
      have hxx := hx x (List.mem_cons.mpr (Or.inl rfl))
      have htail : ∀ y ∈ xs, 0 < y ∧ y ≤ 1 := by
        intro y hy
        exact hx y (List.mem_cons.mpr (Or.inr hy))
      rw [List.prod_cons]
      calc
        _ ≤ x * 1 :=
          mul_le_mul_of_nonneg_left (ih htail) hxx.1.le
        _ = x := mul_one _
        _ ≤ 1 := hxx.2

/--
The tangent inequality for x ↦ x^(1-η).
Derived directly from log u ≤ u - 1.
-/
theorem power_tangent
    (x η : ℝ) (hx : 0 ≤ x)
    (he : 0 < η) (he1 : η < 1) :
    x ^ (1 - η) ≤ (1 - η) * x + η := by
  have ha : 0 < 1 - η := sub_pos.mpr he1
  by_cases hx0 : x = 0
  · rw [hx0, Real.zero_rpow ha.ne', mul_zero, zero_add]
    exact he.le
  have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  let y : ℝ := (1 - η) * x + η
  have hy : 0 < y := add_pos (mul_pos ha hxp) he
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hxp hy)
  have h₂ := Real.log_le_sub_one_of_pos
    (div_pos (show (0 : ℝ) < 1 from zero_lt_one) hy)
  rw [Real.log_div hxp.ne' hy.ne'] at h₁
  rw [Real.log_div one_ne_zero hy.ne', Real.log_one] at h₂
  have h₁' := mul_le_mul_of_nonneg_left h₁ ha.le
  have h₂' := mul_le_mul_of_nonneg_left h₂ he.le
  have hcancel :
      (1 - η) * (x / y - 1) + η * (1 / y - 1) = 0 := by
    calc
      _ = ((1 - η) * x + η) / y - 1 := by ring
      _ = y / y - 1 := by rfl
      _ = 0 := by rw [div_self hy.ne', sub_self]
  have hcomb := add_le_add h₁' h₂'
  rw [hcancel] at hcomb
  change x ^ (1 - η) ≤ y
  apply (Real.log_le_log_iff
    (Real.rpow_pos_of_pos hxp (1 - η)) hy).mp
  rw [Real.log_rpow hxp]
  linear_combination hcomb

theorem power_tangent_scaled
    (x z η : ℝ)
    (hx : 0 ≤ x) (hz : 0 < z)
    (he : 0 < η) (he1 : η < 1) :
    x ^ (1 - η) ≤
      z ^ (1 - η) * ((1 - η) * (x / z) + η) := by
  have h := power_tangent (x / z) η
    (div_nonneg hx hz.le) he he1
  rw [Real.div_rpow hx hz.le] at h
  have hz' := Real.rpow_pos_of_pos hz (1 - η)
  rw [mul_comm (z ^ (1 - η))]
  exact (div_le_iff₀ hz').mp h

theorem power_sum_tangent
    (xs : List ℝ) (z η : ℝ)
    (hx : ∀ x ∈ xs, 0 ≤ x)
    (hz : 0 < z)
    (he : 0 < η) (he1 : η < 1) :
    (xs.map (fun x => x ^ (1 - η))).sum ≤
      z ^ (1 - η) *
        ((1 - η) * (xs.sum / z) + (xs.length : ℝ) * η) := by
  induction xs with
  | nil =>
      simp
  | cons x xs ih =>
      have hxx := hx x (List.mem_cons.mpr (Or.inl rfl))
      have htail : ∀ y ∈ xs, 0 ≤ y := by
        intro y hy
        exact hx y (List.mem_cons.mpr (Or.inr hy))
      have h₁ := power_tangent_scaled x z η hxx hz he he1
      have h₂ := ih htail
      have hlen :
          ((x :: xs).length : ℝ) = (xs.length : ℝ) + 1 := by
        exact Nat.cast_succ xs.length
      rw [hlen, List.map_cons, List.sum_cons, List.sum_cons]
      calc
        _ ≤ z ^ (1 - η) * ((1 - η) * (x / z) + η) +
            z ^ (1 - η) *
              ((1 - η) * (xs.sum / z) +
                (xs.length : ℝ) * η) :=
          add_le_add h₁ h₂
        _ = _ := by ring

/--
Finite power-mean inequality, including zero entries.
-/
theorem power_sum_bound
    (xs : List ℝ) (p k η : ℝ)
    (hx : ∀ x ∈ xs, 0 ≤ x)
    (hs : xs.sum = p)
    (hl : (xs.length : ℝ) = k)
    (hp : 0 < p) (hk : 0 < k)
    (he : 0 < η) (he1 : η < 1) :
    (xs.map (fun x => x ^ (1 - η))).sum ≤
      k ^ η * p ^ (1 - η) := by
  have h := power_sum_tangent xs (p / k) η hx
    (div_pos hp hk) he he1
  rw [hs, hl] at h
  have hdiv : p / (p / k) = k := by
    apply (div_eq_iff (div_pos hp hk).ne').2
    rw [mul_comm k (p / k), div_mul_cancel₀ _ hk.ne']
  have hsum : (1 - η) * k + k * η = k := by ring
  rw [hdiv, hsum, Real.div_rpow hp.le hk.le] at h
  have hsplit : k ^ (1 - η) * k ^ η = k := by
    rw [← Real.rpow_add hk, sub_add_cancel, Real.rpow_one]
  have hk' : 0 < k ^ (1 - η) :=
    Real.rpow_pos_of_pos hk _
  calc
    _ ≤ (p ^ (1 - η) / k ^ (1 - η)) * k := h
    _ = (p ^ (1 - η) / k ^ (1 - η)) *
          (k ^ (1 - η) * k ^ η) := by
      rw [hsplit]
    _ = p ^ (1 - η) * k ^ η := by
      rw [← mul_assoc, div_mul_cancel₀ _ hk'.ne']
    _ = k ^ η * p ^ (1 - η) := mul_comm _ _

/--
Formula (5).

p is the density of the first strip.
xs contains the remaining k - 1 densities.
μ is the mass of simultaneous success.

hstrip follows from the lower strip bound and the upper
rectangle bounds for the disjoint first failures.
-/
theorem box_complement
    (p η μ : ℝ) (xs : List ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1)
    (he : 0 < η) (he1 : η < 1)
    (hx : ∀ x ∈ xs, 0 < x ∧ x ≤ 1)
    (hstrip :
      (1 - η) * p ≤
        μ + ((failures p xs).map (fun x => x ^ (1 - η))).sum) :
    1 - μ / ((p * xs.prod) ^ (1 - η)) ≤
      (((xs.length : ℝ) + 1) ^ η - (1 - η) * p ^ η) /
        (xs.prod ^ (1 - η)) := by
  let k : ℝ := (xs.length : ℝ) + 1
  let q : ℝ := p * xs.prod
  let us := failures p xs
  have hk1 : 1 ≤ k := by
    dsimp only [k]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hk : 0 < k :=
    hp.trans_le (hp1.trans hk1)
  have hP : 0 < xs.prod :=
    list_prod_pos xs (fun x h => (hx x h).1)
  have hq : 0 < q := mul_pos hp hP
  have hu : ∀ u ∈ us, 0 ≤ u :=
    failures_nonneg p xs hp.le
      (fun x h => ⟨(hx x h).1.le, (hx x h).2⟩)
  have hentries : ∀ x ∈ q :: us, 0 ≤ x := by
    intro x h
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      exact hq.le
    · exact hu x h
  have hsum : (q :: us).sum = p := by
    rw [List.sum_cons]
    exact failures_telescope p xs
  have hlen : ((q :: us).length : ℝ) = k := by
    simp [us, k, failures_length]
  have hj := power_sum_bound (q :: us) p k η
    hentries hsum hlen hp hk he he1
  simp only [List.map_cons, List.sum_cons] at hj
  have hcore :
      q ^ (1 - η) - μ ≤
        k ^ η * p ^ (1 - η) - (1 - η) * p := by
    change (1 - η) * p ≤
      μ + (us.map (fun x => x ^ (1 - η))).sum at hstrip
    linarith only [hj, hstrip]
  have hsplit : p ^ (1 - η) * p ^ η = p := by
    rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  have hqsplit :
      q ^ (1 - η) = p ^ (1 - η) * xs.prod ^ (1 - η) := by
    dsimp only [q]
    rw [Real.mul_rpow hp.le hP.le]
  have hqpow : 0 < q ^ (1 - η) :=
    Real.rpow_pos_of_pos hq _
  have hPpow : 0 < xs.prod ^ (1 - η) :=
    Real.rpow_pos_of_pos hP _
  change 1 - μ / (q ^ (1 - η)) ≤
    (k ^ η - (1 - η) * p ^ η) / (xs.prod ^ (1 - η))
  apply le_of_mul_le_mul_right _ hqpow
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hqpow.ne']
  calc
    _ ≤ k ^ η * p ^ (1 - η) - (1 - η) * p := hcore
    _ = (k ^ η - (1 - η) * p ^ η) * p ^ (1 - η) := by
      calc
        _ = k ^ η * p ^ (1 - η) -
            (1 - η) * (p ^ (1 - η) * p ^ η) := by
          rw [hsplit]
        _ = _ := by ring
    _ = ((k ^ η - (1 - η) * p ^ η) /
          (xs.prod ^ (1 - η))) * q ^ (1 - η) := by
      rw [hqsplit]
      rw [mul_comm (p ^ (1 - η)) (xs.prod ^ (1 - η))]
      rw [← mul_assoc, div_mul_cancel₀ _ hPpow.ne']

/- ================================================================
   V. Logarithmic loss
   ================================================================ -/

theorem power_numerator_bound
    (p k η : ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1)
    (hk : 1 ≤ k)
    (he : 0 < η)
    (hkpow : k ^ η ≤ 2) :
    k ^ η - (1 - η) * p ^ η ≤
      2 * η * (1 + Real.log (k / p)) := by
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hkp := Real.rpow_pos_of_pos hk0 η
  have hpp := Real.rpow_pos_of_pos hp η
  have hlk : 0 ≤ Real.log k := Real.log_nonneg hk
  have hlp : Real.log p ≤ 0 := Real.log_nonpos hp.le hp1
  have hpwr : p ^ η ≤ 1 := by
    apply (Real.log_le_log_iff hpp zero_lt_one).mp
    rw [Real.log_rpow hp, Real.log_one]
    exact mul_nonpos_of_nonneg_of_nonpos he.le hlp
  have ha := Real.log_le_sub_one_of_pos hpp
  rw [Real.log_rpow hp] at ha
  have hb := Real.log_le_sub_one_of_pos (inv_pos.mpr hkp)
  rw [Real.log_inv, Real.log_rpow hk0] at hb
  have hb' := mul_le_mul_of_nonneg_right hb hkp.le
  rw [sub_mul, inv_mul_cancel₀ hkp.ne', one_mul] at hb'
  have hc := mul_le_mul_of_nonneg_left hkpow
    (mul_nonneg he.le hlk)
  have hd := mul_le_mul_of_nonneg_left hpwr he.le
  have he' := mul_nonpos_of_nonneg_of_nonpos he.le hlp
  have he0 : 0 ≤ η := he.le
  rw [Real.log_div hk0.ne' hp.ne']
  linear_combination ha + hb' + hc + hd + he' + he0

theorem power_denominator_bound
    (P η : ℝ)
    (hP : 0 < P) (hP1 : P ≤ 1)
    (he : 0 < η) :
    P ≤ P ^ (1 - η) := by
  apply (Real.log_le_log_iff hP
    (Real.rpow_pos_of_pos hP (1 - η))).mp
  rw [Real.log_rpow hP]
  have h := mul_nonpos_of_nonneg_of_nonpos
    he.le (Real.log_nonpos hP.le hP1)
  linear_combination h

theorem logarithmic_loss
    (p P k η μ : ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1)
    (hP : 0 < P) (hP1 : P ≤ 1)
    (hk : 1 ≤ k)
    (he : 0 < η)
    (hkpow : k ^ η ≤ 2)
    (hbox :
      1 - μ / ((p * P) ^ (1 - η)) ≤
        (k ^ η - (1 - η) * p ^ η) / (P ^ (1 - η))) :
    1 - μ / ((p * P) ^ (1 - η)) ≤
      2 * η * (1 + Real.log (k / p)) / P := by
  have hnum := power_numerator_bound p k η hp hp1 hk he hkpow
  have hden := power_denominator_bound P η hP hP1 he
  have hkdiv : 1 ≤ k / p := by
    apply (le_div_iff₀ hp).2
    rw [one_mul]
    exact hp1.trans hk
  have hlog := Real.log_nonneg hkdiv
  have hn : 0 ≤ 2 * η * (1 + Real.log (k / p)) :=
    mul_nonneg
      (mul_nonneg (by norm_num) he.le)
      (add_nonneg zero_le_one hlog)
  calc
    _ ≤ (k ^ η - (1 - η) * p ^ η) / (P ^ (1 - η)) :=
      hbox
    _ ≤ (2 * η * (1 + Real.log (k / p))) / (P ^ (1 - η)) :=
      div_le_div_of_nonneg_right hnum
        (Real.rpow_nonneg hP.le _)
    _ ≤ _ := div_le_div_of_nonneg_left hn hP hden

/- ================================================================
   VI. Deleting the selected vertex
   ================================================================ -/

/--
V is q^(1-η).
W is the powered volume after removing the chosen vertex.
u is μ(B), v is an upper bound on μ(D), w is μ(B \ D).
-/
theorem delete_vertex
    (V W u v w h : ℝ)
    (hV : 0 < V) (hW : 0 < W)
    (hWV : W ≤ V)
    (hh : 0 ≤ h) (hsmall : 3 * h ≤ 1)
    (hbox : 1 - u / V ≤ 2 * h)
    (hdelete : v ≤ h * V)
    (hremain : u - v ≤ w) :
    1 - 3 * h ≤ w / W := by
  have hu : (1 - 2 * h) * V ≤ u := by
    have h' : 1 - 2 * h ≤ u / V := by
      linarith only [hbox, hh]
    exact (le_div_iff₀ hV).mp h'
  apply (le_div_iff₀ hW).2
  calc
    _ ≤ (1 - 3 * h) * V :=
      mul_le_mul_of_nonneg_left hWV (sub_nonneg.mpr hsmall)
    _ ≤ u - v := by
      linear_combination hu + hdelete
    _ ≤ w := hremain

theorem deletion_cost
    (a b M V h : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M)
    (hV : b ≤ V)
    (hbudget : 1 / (a * b * M) ≤ h) :
    1 / (a * M) ≤ h * V := by
  have hpos : 0 < a * b * M :=
    mul_pos (mul_pos ha hb) hM
  have hh : 0 ≤ h :=
    (div_nonneg zero_le_one hpos.le).trans hbudget
  calc
    _ = (1 / (a * b * M)) * b := by
      have ha' : a ≠ 0 := ha.ne'
      have hb' : b ≠ 0 := hb.ne'
      have hM' : M ≠ 0 := hM.ne'
      field_simp
    _ ≤ h * b := mul_le_mul_of_nonneg_right hbudget hb.le
    _ ≤ h * V := mul_le_mul_of_nonneg_left hV hh

/- ================================================================
   VII. Bernoulli budget
   ================================================================ -/

theorem linear_potential_step
    (δ h : ℝ) (j : ℕ)
    (hd : 0 ≤ δ) :
    (1 - 3 * h * ((j : ℝ) + 1)) * δ ≤
      (1 - 3 * h) * ((1 - 3 * h * (j : ℝ)) * δ) := by
  have hc : 0 ≤ 9 * h^2 * (j : ℝ) * δ :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (by norm_num) (sq_nonneg h))
        (Nat.cast_nonneg j))
      hd
  linear_combination hc

theorem potential_floor
    (δ h : ℝ) (j m : ℕ)
    (hd : 0 ≤ δ) (hh : 0 ≤ h)
    (hj : j ≤ m)
    (hbudget : 3 * h * (m : ℝ) ≤ 1 / 2) :
    δ / 2 ≤ (1 - 3 * h * (j : ℝ)) * δ := by
  have hj' : (j : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hj
  have hc := mul_le_mul_of_nonneg_left hj'
    (show 0 ≤ 3 * h from mul_nonneg (by norm_num) hh)
  have h₁ : (1 : ℝ) / 2 ≤ 1 - 3 * h * (j : ℝ) := by
    linarith only [hc, hbudget]
  calc
    δ / 2 = (1 / 2 : ℝ) * δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ hd

theorem bernoulli_budget
    (δ h : ℝ) (j m : ℕ)
    (hd : 0 ≤ δ) (hh : 0 ≤ h)
    (hsmall : 3 * h ≤ 1)
    (hj : j ≤ m)
    (hbudget : 3 * h * (m : ℝ) ≤ 1 / 2) :
    δ / 2 ≤ (1 - 3 * h)^j * δ := by
  have hbase : 0 ≤ 1 - 3 * h := sub_nonneg.mpr hsmall
  have hlin : ∀ n : ℕ,
      (1 - 3 * h * (n : ℝ)) * δ ≤ (1 - 3 * h)^n * δ := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        rw [Nat.cast_succ]
        calc
          _ ≤ (1 - 3 * h) *
              ((1 - 3 * h * (n : ℝ)) * δ) :=
            linear_potential_step δ h n hd
          _ ≤ (1 - 3 * h) * ((1 - 3 * h)^n * δ) :=
            mul_le_mul_of_nonneg_left ih hbase
          _ = (1 - 3 * h)^(n + 1) * δ := by
            rw [pow_succ', mul_assoc]
  exact (potential_floor δ h j m hd hh hj hbudget).trans (hlin j)

/- ================================================================
   VIII. Graph-theoretic blow-ups
   ================================================================ -/

section Graphs

variable {r N : ℕ}

abbrev Parts (r N : ℕ) := Fin r → Finset (Fin N)

/--
Partial representatives already selected.

Different parts are disjoint, including nonadjacent parts of H.
Edges are required precisely on the edges of H.
-/
def Compatible
    (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin N))
    (S : Parts r N) : Prop :=
  ∀ i j, i ≠ j →
    ∀ x ∈ S i, ∀ y ∈ S j,
      x ≠ y ∧ (H.Adj i j → G.Adj x y)

def HasEquipartiteBlowup
    (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin N))
    (t : ℕ) : Prop :=
  ∃ S : Parts r N,
    (∀ i, (S i).card = t) ∧ Compatible H G S

def HasEquipartiteCliqueBlowup
    (r : ℕ) (G : SimpleGraph (Fin N)) (t : ℕ) : Prop :=
  HasEquipartiteBlowup (⊤ : SimpleGraph (Fin r)) G t

def injectiveCopies
    (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin N)) : ℕ :=
  (Finset.univ.filter
    (fun f : Fin r → Fin N =>
      Function.Injective f ∧
        ∀ i j, H.Adj i j → G.Adj (f i) (f j))).card

def push (S : Parts r N) (i : Fin r) (v : Fin N) :
    Parts r N :=
  fun j => if j = i then insert v (S j) else S j

def mass (S : Parts r N) : ℕ :=
  ∑ i : Fin r, (S i).card

theorem mem_push
    (S : Parts r N) (i j : Fin r) (v x : Fin N) :
    x ∈ push S i v j ↔ x ∈ S j ∨ (j = i ∧ x = v) := by
  by_cases h : j = i
  · subst j
    simp [push, or_comm]
  · simp [push, h]

theorem compatible_empty
    (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin N)) :
    Compatible H G (fun _ => ∅) := by
  intro i j _ x hx
  simp at hx

/--
Local combinatorial condition for adding one representative.
-/
def CanAdd
    (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin N))
    (S : Parts r N) (i : Fin r) (v : Fin N) : Prop :=
  v ∉ S i ∧
    ∀ j, i ≠ j → ∀ y ∈ S j,
      v ≠ y ∧ (H.Adj i j → G.Adj v y)

theorem compatible_push
    (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin N))
    (S : Parts r N) (i : Fin r) (v : Fin N)
    (hc : Compatible H G S)
    (ha : CanAdd H G S i v) :
    Compatible H G (push S i v) := by
  intro a b hab x hx y hy
  rw [mem_push] at hx hy
  rcases hx with hx | ⟨hai, hxv⟩
  · rcases hy with hy | ⟨hbi, hyv⟩
    · exact hc a b hab x hx y hy
    · subst b
      subst y
      obtain ⟨hne, hedge⟩ := ha.2 a (Ne.symm hab) x hx
      exact ⟨Ne.symm hne, fun h => (hedge h.symm).symm⟩
  · subst a
    subst x
    rcases hy with hy | ⟨hbi, _⟩
    · exact ha.2 b hab y hy
    · exact (hab hbi.symm).elim

theorem push_card
    (S : Parts r N) (i j : Fin r) (v : Fin N)
    (hf : v ∉ S i) :
    (push S i v j).card =
      (S j).card + if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j
    simp [push, hf]
  · simp [push, h]

theorem mass_push
    (S : Parts r N) (i : Fin r) (v : Fin N)
    (hf : v ∉ S i) :
    mass (push S i v) = mass S + 1 := by
  unfold mass
  calc
    _ = ∑ j : Fin r,
          ((S j).card + if j = i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      exact push_card S i j v hf
    _ = _ := by
      simp [Finset.sum_add_distrib]

theorem cap_push
    (S : Parts r N) (i : Fin r) (v : Fin N) (t : ℕ)
    (hf : v ∉ S i)
    (hcap : ∀ j, (S j).card ≤ t)
    (hi : (S i).card < t) :
    ∀ j, (push S i v j).card ≤ t := by
  intro j
  rw [push_card S i j v hf]
  by_cases h : j = i
  · subst j
    rw [if_pos rfl]
    exact hi
  · rw [if_neg h, Nat.add_zero]
    exact hcap j

theorem full_of_mass
    (S : Parts r N) (t : ℕ)
    (hcap : ∀ i, (S i).card ≤ t)
    (hm : mass S = r * t) :
    ∀ i, (S i).card = t := by
  intro i
  by_contra hne
  have hlt : (S i).card < t :=
    lt_of_le_of_ne (hcap i) hne
  have hsum :
      (∑ j : Fin r, (S j).card) <
        ∑ _j : Fin r, t := by
    apply Finset.sum_lt_sum
    · intro j _
      exact hcap j
    · exact ⟨i, Finset.mem_univ i, hlt⟩
  have htotal : (∑ _j : Fin r, t) = r * t := by
    simp
  rw [htotal] at hsum
  change mass S < r * t at hsum
  exact (ne_of_lt hsum) hm

/--
Explicit example of the graph-theoretic conclusion.
The parts are images of the fibers of an embedding
Fin r × Fin t ↪ Fin N.
-/
theorem complete_blowup
    (r N t : ℕ) (hsize : r * t ≤ N) :
    HasEquipartiteCliqueBlowup r
      (⊤ : SimpleGraph (Fin N)) t := by
  have hcard :
      Fintype.card (Fin r × Fin t) ≤ Fintype.card (Fin N) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using hsize
  obtain ⟨e⟩ :
      Nonempty ((Fin r × Fin t) ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le hcard
  let S : Parts r N :=
    fun i => Finset.univ.image (fun j : Fin t => e (i, j))
  refine ⟨S, ?_, ?_⟩
  · intro i
    have hinj : Function.Injective
        (fun j : Fin t => e (i, j)) := by
      intro a b h
      have hab : (i, a) = (i, b) := e.injective h
      exact congrArg Prod.snd hab
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  · intro i j hij x hx y hy
    dsimp only [S] at hx hy
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
    subst x
    subst y
    have hne : e (i, a) ≠ e (j, b) := by
      intro h
      have hab : (i, a) = (j, b) := e.injective h
      exact hij (congrArg Prod.fst hab)
    refine ⟨hne, ?_⟩
    intro _
    simpa using hne

/- ================================================================
   IX. Interface to the geometric regularization argument
   ================================================================ -/

/--
Potential can be taken as the maximum over admissible remaining
candidate boxes compatible with S.

The local step supplies one vertex, one strict increase in mass
and the exact potential loss.
-/
structure FiniteGrowth
    (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin N))
    (t : ℕ) (δ h : ℝ) where
  potential : Parts r N → ℝ
  initial : δ ≤ potential (fun _ => ∅)
  advance :
    ∀ S : Parts r N,
      Compatible H G S →
      (∀ i, (S i).card ≤ t) →
      mass S < r * t →
      δ / 2 ≤ potential S →
      ∃ i : Fin r, ∃ v : Fin N,
        (S i).card < t ∧
        CanAdd H G S i v ∧
        (1 - 3 * h) * potential S ≤
          potential (push S i v)

/--
Finite global induction.
The witness at every step may choose a different coordinate.
-/
theorem growth_induction
    (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin N))
    (t : ℕ) (δ h : ℝ)
    (hd : 0 < δ)
    (hh : 0 ≤ h)
    (hsmall : 3 * h ≤ 1)
    (hbudget : 3 * h * ((r * t : ℕ) : ℝ) ≤ 1 / 2)
    (A : FiniteGrowth H G t δ h) :
    HasEquipartiteBlowup H G t := by
  have hbase : 0 ≤ 1 - 3 * h := sub_nonneg.mpr hsmall
  have build :
      ∀ j : ℕ, j ≤ r * t →
        ∃ S : Parts r N,
          Compatible H G S ∧
          (∀ i, (S i).card ≤ t) ∧
          mass S = j ∧
          (1 - 3 * h * (j : ℝ)) * δ ≤ A.potential S := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨fun _ => ∅, compatible_empty H G, ?_, ?_, ?_⟩
        · simp
        · simp [mass]
        · simpa using A.initial
    | succ j ih =>
        intro hj
        have hj' : j ≤ r * t := Nat.le_of_succ_le hj
        obtain ⟨S, hc, hcap, hm, hpot⟩ := ih hj'
        have hfloor : δ / 2 ≤ A.potential S :=
          (potential_floor δ h j (r * t)
            hd.le hh hj' hbudget).trans hpot
        have hlt : mass S < r * t := by
          rw [hm]
          exact hj
        obtain ⟨i, v, hi, ha, hnew⟩ :=
          A.advance S hc hcap hlt hfloor
        refine ⟨push S i v,
          compatible_push H G S i v hc ha,
          cap_push S i v t ha.1 hcap hi, ?_, ?_⟩
        · rw [mass_push S i v ha.1, hm]
        · rw [Nat.cast_succ]
          calc
            _ ≤ (1 - 3 * h) *
                ((1 - 3 * h * (j : ℝ)) * δ) :=
              linear_potential_step δ h j hd.le
            _ ≤ (1 - 3 * h) * A.potential S :=
              mul_le_mul_of_nonneg_left hpot hbase
            _ ≤ A.potential (push S i v) := hnew
  obtain ⟨S, hc, hcap, hm, _⟩ :=
    build (r * t) le_rfl
  exact ⟨S, full_of_mass S t hcap hm, hc⟩

end Graphs

/- ================================================================
   X. Explicit constants and the final Challenge contract
   ================================================================ -/

def coefficient (r : ℕ) (δ : ℝ) : ℝ :=
  (δ / 4) ^ ((1 : ℝ) / 3) /
    (12 * (r : ℝ) * Real.log (2 / δ) *
      (1 + Real.log (4 * (r : ℝ) / δ)))

theorem coefficient_pos
    (r : ℕ) (δ : ℝ)
    (hr : 3 ≤ r)
    (hd : 0 < δ) (hd1 : δ < 1) :
    0 < coefficient r δ := by
  have hr' : (3 : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by
    linarith only [hr']
  have h₁ : 1 < 2 / δ := by
    apply (lt_div_iff₀ hd).2
    linarith only [hd1]
  have h₂ : 1 < 4 * (r : ℝ) / δ := by
    apply (lt_div_iff₀ hd).2
    linarith only [hd1, hr']
  have hl₁ := Real.log_pos h₁
  have hl₂ := Real.log_pos h₂
  have hb : 0 < (δ / 4) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (div_pos hd (by norm_num)) _
  unfold coefficient
  exact div_pos hb
    (mul_pos
      (mul_pos (mul_pos (by norm_num) hr0) hl₁)
      (add_pos zero_lt_one hl₂))

/--
Scalar identity used to normalize the explicit coefficient.
-/
private theorem coefficient_scalar_identity
    (R A L B C : ℝ)
    (hR : 0 < R) (hA : 0 < A)
    (hL : 0 < L) (hB : 0 < B) (hC : 0 < C) :
    1 / (6 * R * ((2 * A / L) * C / B)) =
      B / (12 * R * A * C) * L := by
  have hD : 0 < 12 * R * A * C :=
    mul_pos (mul_pos (mul_pos (by norm_num) hR) hA) hC
  have hE : 0 < 6 * R * ((2 * A / L) * C / B) :=
    mul_pos
      (mul_pos (by norm_num) hR)
      (div_pos
        (mul_pos (div_pos (mul_pos (by norm_num) hA) hL) hC)
        hB)
  apply (div_eq_iff hE.ne').2
  calc
    (1 : ℝ) = (12 * R * A * C) / (12 * R * A * C) :=
      (div_self hD.ne').symm
    _ = B / (12 * R * A * C) * L *
        (6 * R * ((2 * A / L) * C / B)) := by
      field_simp
      <;> ring

/--
Exact algebraic identification of the coefficient before flooring.
-/
theorem coefficient_identity
    (r : ℕ) (δ M : ℝ)
    (hr : 3 ≤ r)
    (hd : 0 < δ) (hd1 : δ < 1)
    (hM : 1 < M) :
    let b := δ / 4
    let η := 2 * Real.log (2 / δ) / Real.log M
    let h := η * (1 + Real.log ((r : ℝ) / b)) /
      b ^ ((1 : ℝ) / 3)
    1 / (6 * (r : ℝ) * h) =
      coefficient r δ * Real.log M := by
  dsimp only
  have hr' : (3 : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by
    linarith only [hr']
  have h₁ : 1 < 2 / δ := by
    apply (lt_div_iff₀ hd).2
    linarith only [hd1]
  have h₂ : 1 < 4 * (r : ℝ) / δ := by
    apply (lt_div_iff₀ hd).2
    linarith only [hd1, hr']
  have hl₁ := Real.log_pos h₁
  have hl₂ := Real.log_pos h₂
  have hlM := Real.log_pos hM
  have hb := Real.rpow_pos_of_pos
    (show 0 < δ / 4 from div_pos hd (by norm_num))
    ((1 : ℝ) / 3)
  have hdiv : (r : ℝ) / (δ / 4) = 4 * (r : ℝ) / δ := by
    rw [div_div_eq_mul_div, mul_comm (r : ℝ) 4]
  have hc : 0 < 1 + Real.log (4 * (r : ℝ) / δ) :=
    add_pos zero_lt_one hl₂
  unfold coefficient
  rw [hdiv]
  exact coefficient_scalar_identity
    (r : ℝ)
    (Real.log (2 / δ))
    (Real.log M)
    ((δ / 4) ^ ((1 : ℝ) / 3))
    (1 + Real.log (4 * (r : ℝ) / δ))
    hr0 hl₁ hlM hb hc

/--
The final clique contract.
-/
def CliqueChallenge : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    ∀ γ : ℝ, 0 < γ → γ < 1 / (Nat.factorial r : ℝ) →
    ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ G : SimpleGraph (Fin N),
          γ * (N : ℝ)^r ≤ ((G.cliqueFinset r).card : ℝ) →
          ∃ t : ℕ,
            1 ≤ t ∧
            (coefficient r ((Nat.factorial r : ℝ) * γ) - ε) *
              Real.log (N : ℝ) ≤ (t : ℝ) ∧
            HasEquipartiteCliqueBlowup r G t

/--
The corresponding contract for injective labeled H-embeddings.
-/
def GraphChallenge : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    ∀ H : SimpleGraph (Fin r),
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ G : SimpleGraph (Fin N),
          δ * (N : ℝ)^r ≤ (injectiveCopies H G : ℝ) →
          ∃ t : ℕ,
            1 ≤ t ∧
            (coefficient r δ - ε) * Real.log (N : ℝ) ≤ (t : ℝ) ∧
            HasEquipartiteBlowup H G t

/--
A finite instance of the remaining interface.
The analytic threshold and the graph-to-box construction
supply these data.
-/
structure GrowthCertificate
    {r N : ℕ}
    (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin N))
    (δ ε : ℝ) where
  t : ℕ
  h : ℝ
  positive_t : 1 ≤ t
  target :
    (coefficient r δ - ε) * Real.log (N : ℝ) ≤ (t : ℝ)
  nonnegative_h : 0 ≤ h
  small_h : 3 * h ≤ 1
  budget : 3 * h * ((r * t : ℕ) : ℝ) ≤ 1 / 2
  growth : FiniteGrowth H G t δ h

theorem certificate_sound
    {r N : ℕ}
    (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin N))
    (δ ε : ℝ) (hd : 0 < δ)
    (A : GrowthCertificate H G δ ε) :
    ∃ t : ℕ,
      1 ≤ t ∧
      (coefficient r δ - ε) * Real.log (N : ℝ) ≤ (t : ℝ) ∧
      HasEquipartiteBlowup H G t := by
  exact ⟨A.t, A.positive_t, A.target,
    growth_induction H G A.t δ A.h hd
      A.nonnegative_h A.small_h A.budget A.growth⟩

/--
The remaining external theorem for cliques.
Its output is a local extension mechanism with an explicit budget.
-/
def CliqueRegularizationBridge : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    ∀ γ : ℝ, 0 < γ → γ < 1 / (Nat.factorial r : ℝ) →
    ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ G : SimpleGraph (Fin N),
          γ * (N : ℝ)^r ≤ ((G.cliqueFinset r).card : ℝ) →
          Nonempty (GrowthCertificate
            (⊤ : SimpleGraph (Fin r)) G
            ((Nat.factorial r : ℝ) * γ) ε)

/--
The global theorem follows from the explicitly isolated bridge.
-/
theorem clique_challenge_of_bridge
    (bridge : CliqueRegularizationBridge) :
    CliqueChallenge := by
  intro r hr γ hg hg1 ε he
  obtain ⟨N₀, hN₀⟩ := bridge r hr γ hg hg1 ε he
  refine ⟨N₀, ?_⟩
  intro N hN G hG
  obtain ⟨A⟩ := hN₀ N hN G hG
  have hf : 0 < (Nat.factorial r : ℝ) := by
    exact_mod_cast Nat.factorial_pos r
  exact certificate_sound
    (⊤ : SimpleGraph (Fin r)) G
    ((Nat.factorial r : ℝ) * γ) ε (mul_pos hf hg) A

/- ================================================================
   XI. Exact elementary regression examples
   ================================================================ -/

theorem control_profile :
    failures (1 / 16 : ℝ) [1 / 4, 1 / 2] =
      [3 / 64, 1 / 128] := by
  norm_num [failures]

theorem control_profile_success :
    (1 / 16 : ℝ) * ([1 / 4, 1 / 2] : List ℝ).prod =
      1 / 128 := by
  norm_num [List.prod_cons]

theorem control_profile_tail :
    ([1 / 4, 1 / 2] : List ℝ).prod = 1 / 8 := by
  norm_num [List.prod_cons]

theorem independent_bits_equality :
    ((1 / 64 : ℝ) / 1)^2 = 1 / 4096 := by
  norm_num

theorem shared_bits_equality :
    ((1 / 8 : ℝ) / 8)^2 = 1 / 4096 := by
  norm_num

theorem shared_bits_obstruction :
    (1 / 4 : ℝ)^3 < (1 / 8) / 2 := by
  norm_num

theorem parity_obstruction :
    (1 / 2 : ℝ) * 1 < 1 := by
  norm_num

theorem bottleneck_first_moment :
    ((Nat.choose 60 3 : ℝ)^2) * (1 / 16 : ℝ)^9 <
      18 / 1000 := by
  have hc : Nat.choose 60 3 = 34220 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose 60 3
    have hd : Nat.descFactorial 60 3 = 205320 := by
      norm_num [Nat.descFactorial]
    have hf : Nat.factorial 3 = 6 := by
      norm_num [Nat.factorial]
    rw [hd, hf] at h
    omega
  rw [hc]
  norm_num

end NikiforovGeneralBlowup.Core
end
