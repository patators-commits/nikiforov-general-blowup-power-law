module

public import NikiforovGeneralBlowup.Defs
public import NikiforovGeneralBlowup.Core
public import Mathlib.Tactic.IntervalCases

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical BigOperators

namespace NikiforovGeneralBlowup

set_option maxHeartbeats 2400000
set_option maxRecDepth 8000






variable {r N : ℕ} {H : SimpleGraph (Fin r)} {G : SimpleGraph (Fin N)}

lemma sz_nonneg {α : Type*} (X : Finset α) : 0 ≤ sz X := by
  unfold sz
  positivity

lemma sz_pos {α : Type*} {X : Finset α} : 0 < sz X ↔ X.Nonempty := by
  simp [sz, Finset.card_pos]

lemma sz_mono {α : Type*} {X Y : Finset α} (h : X ⊆ Y) :
    sz X ≤ sz Y := by
  unfold sz
  exact_mod_cast Finset.card_le_card h

@[simp] lemma mem_T {A : Parts r N} {x : Fin r → Fin N} :
    x ∈ T H G A ↔ IsEmbedding H G x ∧ ∀ i, x i ∈ A i := by
  simp [T]

lemma V_nonneg (A : Parts r N) : 0 ≤ V A :=
  prod_nonneg fun i _ => sz_nonneg (A i)

lemma V_pos {A : Parts r N} (h : 0 < M H G A) : 0 < V A := by
  obtain ⟨x,hx⟩ := sz_pos.mp h
  exact prod_pos fun i _ => sz_pos.mpr ⟨x i,(mem_T.mp hx).2 i⟩

lemma mass_le_volume (A : Parts r N) : M H G A ≤ V A := by
  let f : ↥(T H G A) → (∀ i, ↥(A i)) :=
    fun x i => ⟨x.val i,(mem_T.mp x.property).2 i⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  have h := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe, Fintype.card_pi] at h
  unfold M V sz
  exact_mod_cast h

lemma stable_fraction {A B : Parts r N} {lam : ℝ}
    (h : 0 < M H G A) (hs : Stable H G lam A) (hb : B ≤ A) :
    M H G B / M H G A ≤ (V B / V A) ^ lam := by
  have va := V_pos h
  by_cases hm : 0 < M H G B
  · have vb := V_pos hm
    have hh := hs B hb
    unfold score at hh
    rw [Real.div_rpow vb.le va.le]
    rw [div_le_div_iff₀ h (Real.rpow_pos_of_pos va lam)]
    have hc := (div_le_div_iff₀ (Real.rpow_pos_of_pos vb lam)
      (Real.rpow_pos_of_pos va lam)).mp hh
    simpa only [mul_comm] using hc
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hm) h.le).trans
      (Real.rpow_nonneg (div_nonneg (V_nonneg B) va.le) _)

def cut (A C : Parts r N) (P : Finset (Fin r)) : Parts r N :=
  fun j => if j ∈ P then C j else A j

lemma cut_le {A C : Parts r N} (hc : C ≤ A) (P : Finset (Fin r)) :
    cut A C P ≤ A := by
  intro j
  by_cases hj : j ∈ P
  · simpa [cut,hj] using hc j
  · simp [cut,hj]

def cost (A C : Parts r N) (P : Finset (Fin r)) :=
  ∑ j ∈ P, -Real.log (frac A C j)

lemma cut_volume {A C : Parts r N} (ha : ∀ i, 0 < sz (A i))
    (P : Finset (Fin r)) :
    V (cut A C P) / V A = ∏ j ∈ P, frac A C j := by
  unfold V
  rw [← prod_div_distrib]
  calc
    _ = ∏ j : Fin r, if j ∈ P then frac A C j else 1 := by
      apply prod_congr rfl
      intro j _
      by_cases h : j ∈ P
      · simp [cut,h,frac]
      · simp [cut,h,(ha j).ne']
    _ = _ := by rw [← prod_filter]; simp

lemma prod_exp_cost {A C : Parts r N} {P : Finset (Fin r)}
    (hp : ∀ j ∈ P, 0 < frac A C j) :
    ∏ j ∈ P, frac A C j = Real.exp (-cost A C P) := by
  unfold cost
  rw [← sum_neg_distrib, Real.exp_sum]
  apply prod_congr rfl
  intro j hj
  rw [neg_neg, Real.exp_log (hp j hj)]

lemma nbr_le (A : Parts r N) (U : Finset (Fin r))
    (i : Fin r) (v : Fin N) :
    nbr H G A U i v ≤ A := by
  intro j
  unfold nbr
  split
  · exact filter_subset _ _
  · exact le_rfl

lemma nbr_mem {A : Parts r N} {x : Fin r → Fin N}
    (hx : x ∈ T H G A) (U : Finset (Fin r)) (i j : Fin r) :
    x j ∈ nbr H G A U i (x i) j := by
  obtain ⟨he,ha⟩ := mem_T.mp hx
  unfold nbr
  split
  · rename_i h
    exact mem_filter.mpr ⟨ha j,he.1.ne h.2.2,he.2 i j⟩
  · exact ha j

def fib (X : Finset (Fin r → Fin N)) (P : Finset (Fin r))
    (x : Fin r → Fin N) :=
  X.filter fun y => ∀ j ∈ P, y j = x j

def energy (X : Finset (Fin r → Fin N)) (P : Finset (Fin r)) : ℝ :=
  ∑ x ∈ X, Real.log (sz (fib X P x))

lemma fib_pos {X : Finset (Fin r → Fin N)} {x : Fin r → Fin N}
    (hx : x ∈ X) (P : Finset (Fin r)) :
    0 < sz (fib X P x) :=
  sz_pos.mpr ⟨x,mem_filter.mpr ⟨hx,fun _ _ => rfl⟩⟩

lemma prefix_count {X Y Z : Finset (Fin r → Fin N)}
    (P : Finset (Fin r)) (h : ∀ x ∈ Y, fib X P x ⊆ Z) :
    ∑ x ∈ Y, sz (fib X P x) / sz (fib Y P x) ≤ sz Z := by
  calc
    _ = ∑ x ∈ Y, ∑ y ∈ Z, if y ∈ fib X P x then
          1 / sz (fib Y P x) else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter]
      have he : Z.filter (fun y => y ∈ fib X P x) = fib X P x := by
        ext y
        simp only [mem_filter]
        exact ⟨fun a => a.2,fun a => ⟨h x hx a,a⟩⟩
      rw [he,sum_const,nsmul_eq_mul]
      unfold sz
      ring
    _ = ∑ y ∈ Z, ∑ x ∈ Y, if y ∈ fib X P x then
          1 / sz (fib Y P x) else 0 := sum_comm
    _ ≤ ∑ _y ∈ Z, (1 : ℝ) := by
      apply sum_le_sum
      intro y _
      rw [← sum_filter]
      let F := Y.filter fun x => y ∈ fib X P x
      change (∑ x ∈ F, 1 / sz (fib Y P x)) ≤ 1
      by_cases hf : F.Nonempty
      · have hp := sz_pos.mpr hf
        calc
          _ ≤ ∑ _x ∈ F, 1 / sz F := by
            apply sum_le_sum
            intro x hx
            apply one_div_le_one_div_of_le hp
            apply sz_mono
            intro z hz
            have hyx := (mem_filter.mp (mem_filter.mp hx).2).2
            have hyz := (mem_filter.mp (mem_filter.mp hz).2).2
            exact mem_filter.mpr ⟨(mem_filter.mp hz).1,
              fun j hj => (hyz j hj).symm.trans (hyx j hj)⟩
          _ = 1 := by
            rw [sum_const,nsmul_eq_mul]
            change sz F * (1 / sz F) = 1
            field_simp
      · rw [not_nonempty_iff_eq_empty.mp hf]
        simp
    _ = _ := by simp [sz]

lemma prefix_step {A : Parts r N} {lam : ℝ}
    (hm : 0 < M H G A) (hs : Stable H G lam A)
    (U P : Finset (Fin r)) (i : Fin r) :
    energy (T H G A) P - energy (T H G A) (insert i P) +
      ∑ x ∈ T H G A, lam * cost A (nbr H G A U i (x i)) P
      ≤ M H G A * Real.log (sz (A i)) := by
  let X := T H G A
  let Y := fun v => X.filter fun x => x i = v
  let C := fun v => nbr H G A U i v
  let Z := fun v => T H G (cut A (C v) P)
  have ha : ∀ j, 0 < sz (A j) := by
    obtain ⟨x,hx⟩ := sz_pos.mp hm
    exact fun j => sz_pos.mpr ⟨x j,(mem_T.mp hx).2 j⟩
  have hi := ha i
  let f := fun x : Fin r → Fin N =>
    Real.log (sz (fib X P x)) -
    Real.log (sz (fib X (insert i P) x)) +
    lam * cost A (C (x i)) P - Real.log (sz (A i))
  have hv : ∀ v ∈ A i, ∑ x ∈ Y v, f x ≤
      M H G A / sz (A i) - sz (Y v) := by
    intro v _
    by_cases hy : (Y v).Nonempty
    · have cover : ∀ x ∈ Y v, fib X P x ⊆ Z v := by
        intro x hx y hyx
        obtain ⟨hx,hiv⟩ := mem_filter.mp hx
        obtain ⟨hy,he⟩ := mem_filter.mp hyx
        obtain ⟨hey,hay⟩ := mem_T.mp hy
        apply mem_T.mpr
        refine ⟨hey,fun j => ?_⟩
        by_cases hj : j ∈ P
        · rw [cut,if_pos hj,he j hj,← hiv]
          exact nbr_mem hx U i j
        · simpa [cut,hj] using hay j
      obtain ⟨x₀,h₀⟩ := hy
      have hx₀ := (mem_filter.mp h₀).1
      have hz : 0 < sz (Z v) := sz_pos.mpr
        ⟨x₀,cover x₀ h₀ (mem_filter.mpr ⟨hx₀,fun _ _ => rfl⟩)⟩
      have hc : ∀ j ∈ P, 0 < frac A (C v) j := by
        intro j _
        apply div_pos _ (ha j)
        apply sz_pos.mpr
        refine ⟨x₀ j,?_⟩
        rw [← (mem_filter.mp h₀).2]
        exact nbr_mem hx₀ U i j
      have hb := stable_fraction hm hs (cut_le (nbr_le
        (H := H) (G := G) A U i v) P)
      change sz (Z v) / M H G A ≤
        (V (cut A (C v) P) / V A) ^ lam at hb
      rw [cut_volume ha,prod_exp_cost hc,Real.rpow_def_of_pos
        (Real.exp_pos _),Real.log_exp] at hb
      have hl := Real.log_le_log (div_pos hz hm) hb
      rw [Real.log_div hz.ne' hm.ne',Real.log_exp] at hl
      let b := M H G A / sz (Z v) / sz (A i)
      have bp : 0 < b := div_pos (div_pos hm hz) hi
      have hn := prefix_count (X := X) (Y := Y v) (Z := Z v) P cover
      calc
        _ ≤ ∑ x ∈ Y v,
            (sz (fib X P x) / sz (fib (Y v) P x) * b - 1) := by
          apply sum_le_sum
          intro x hx
          obtain ⟨hxx,hiv⟩ := mem_filter.mp hx
          have h1 := fib_pos hxx P
          have h2 := fib_pos hx P
          have he : fib X (insert i P) x = fib (Y v) P x := by
            ext y
            simp [fib,Y,hiv,and_assoc,and_left_comm,and_comm]
          have hp := Real.log_le_sub_one_of_pos
            (mul_pos (div_pos h1 h2) bp)
          rw [Real.log_mul (div_pos h1 h2).ne' bp.ne',
            Real.log_div h1.ne' h2.ne'] at hp
          dsimp [f]
          rw [he,hiv]
          unfold b at hp ⊢
          rw [Real.log_div (div_pos hm hz).ne' hi.ne',
            Real.log_div hm.ne' hz.ne'] at hp
          linarith only [hp,hl]
        _ ≤ _ := by
          rw [sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul,mul_one]
          have hh := mul_le_mul_of_nonneg_right hn bp.le
          have he : sz (Z v) * b = M H G A / sz (A i) := by
            unfold b
            field_simp
          rw [he] at hh
          exact sub_le_sub hh (le_refl _)
    · have he := not_nonempty_iff_eq_empty.mp hy
      rw [he,sum_empty]
      have hz : sz (∅ : Finset (Fin r → Fin N)) = 0 := by simp [sz]
      rw [hz,sub_zero]
      exact div_nonneg hm.le hi.le
  have fiber : ∀ g : (Fin r → Fin N) → ℝ,
      ∑ v ∈ A i, ∑ x ∈ Y v, g x = ∑ x ∈ X, g x := by
    intro g
    simp only [Y,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    simp [(mem_T.mp hx).2 i]
  have hycard : ∑ v ∈ A i, sz (Y v) = M H G A := by
    simpa [sz,M,X] using fiber (fun _ => 1)
  have hrhs : ∑ v ∈ A i, (M H G A / sz (A i) - sz (Y v)) = 0 := by
    rw [sum_sub_distrib,hycard,sum_const,nsmul_eq_mul]
    change sz (A i) * (M H G A / sz (A i)) - M H G A = 0
    rw [show sz (A i) * (M H G A / sz (A i)) =
        M H G A * (sz (A i) / sz (A i)) by ring,
      div_self hi.ne',mul_one,sub_self]
  have hsum := sum_le_sum hv
  rw [hrhs,fiber f] at hsum
  have hlhs : ∑ x ∈ X, f x =
      energy (T H G A) P - energy (T H G A) (insert i P) +
        ∑ x ∈ T H G A, lam * cost A (nbr H G A U i (x i)) P -
        M H G A * Real.log (sz (A i)) := by
    simp only [f,X,C,energy,M,sz,sum_sub_distrib,sum_add_distrib,
      sum_const,nsmul_eq_mul] <;> ring
  linarith [hsum,hlhs]

lemma complementary_exposure {A : Parts r N} {lam : ℝ}
    (hm : 0 < M H G A) (hs : Stable H G lam A)
    (U : Finset (Fin r)) :
    ∑ i : Fin r, ∑ x ∈ T H G A,
      lam * cost A (nbr H G A U i (x i)) univ ≤
      2 * M H G A * Real.log (V A / M H G A) := by
  let X := T H G A
  let W := fun i : Fin r =>
    ∑ x ∈ X, lam * cost A (nbr H G A U i (x i)) univ
  let E := energy X
  have ha : ∀ i, 0 < sz (A i) := by
    obtain ⟨x,hx⟩ := sz_pos.mp hm
    exact fun i => sz_pos.mpr ⟨x i,(mem_T.mp hx).2 i⟩
  have hc : ∀ P : Finset (Fin r),
      E ∅ - E P + E Pᶜ - E univ + ∑ i ∈ P, W i ≤
        2 * M H G A * ∑ i ∈ P, Real.log (sz (A i)) := by
    intro P
    induction P using Finset.induction_on with
    | empty => simp
    | @insert i P hi ih =>
      have h1 := prefix_step hm hs U P i
      have h2 := prefix_step hm hs U (insert i P)ᶜ i
      have he : insert i (insert i P)ᶜ = Pᶜ := by
        ext j
        by_cases hj : j = i
        · simp [hj,hi]
        · simp [hj]
      rw [he] at h2
      have hw : W i =
          (∑ x ∈ X, lam * cost A (nbr H G A U i (x i)) P) +
          ∑ x ∈ X, lam * cost A (nbr H G A U i (x i)) (insert i P)ᶜ := by
        unfold W
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        rw [← mul_add]
        congr 1
        unfold cost
        have hz : -Real.log (frac A (nbr H G A U i (x i)) i) = 0 := by
          simp [frac,nbr,(ha i).ne']
        rw [← sum_add_sum_compl (insert i P)
          (fun j => -Real.log (frac A (nbr H G A U i (x i)) j)),
          sum_insert hi,hz,zero_add]
      rw [sum_insert hi,sum_insert hi,hw]
      dsimp only [E,X] at ih ⊢
      linarith only [ih,h1,h2]
  have he : E ∅ = M H G A * Real.log (M H G A) := by
    simp [E,energy,fib,X,M,sz]
  have hu : E univ = 0 := by
    unfold E energy
    apply sum_eq_zero
    intro x hx
    have hf : fib X univ x = {x} := by
      ext y
      simp only [fib,mem_filter,mem_univ,true_implies,mem_singleton]
      constructor
      · exact fun h => funext h.2
      · rintro rfl
        exact ⟨hx,fun _ => rfl⟩
    simp [hf,sz]
  have h := hc univ
  rw [compl_univ,he,hu] at h
  have hv : Real.log (V A) = ∑ i, Real.log (sz (A i)) := by
    unfold V
    exact Real.log_prod (fun i _ => (ha i).ne')
  rw [Real.log_div (V_pos hm).ne' hm.ne',hv]
  change (∑ i, W i) ≤ _
  linarith

theorem double_orientation_marginal_degree_product
    (A : Parts r N) (U : Finset (Fin r)) (m : ℝ)
    (hm : 1 < m) (hU : U.Nonempty) (hM : 0 < M H G A)
    (hs : Stable H G (1 - 1 / m) A) :
    ∃ i ∈ U, ∃ x ∈ T H G A,
      D H G A U i (x i) ^ (1 - 1 / m) ≥
      (M H G A / V A) ^ (2 / (U.card : ℝ)) := by
  let lam : ℝ := 1 - 1 / m
  let W := fun (i : Fin r) (x : Fin r → Fin N) =>
    lam * cost A (nbr H G A U i (x i)) univ
  have h := complementary_exposure hM hs U
  have ha : ∀ i, 0 < sz (A i) := by
    obtain ⟨x,hx⟩ := sz_pos.mp hM
    exact fun i => sz_pos.mpr ⟨x i,(mem_T.mp hx).2 i⟩
  have hout : ∀ i ∉ U, ∀ x, W i x = 0 := by
    intro i hi x
    simp [W,cost,frac,nbr,hi,fun j => (ha j).ne']
  have he : ∀ (P : Finset (Fin r)), P = univ →
      ∑ i ∈ P, ∑ x ∈ T H G A, W i x =
      ∑ i ∈ U, ∑ x ∈ T H G A, W i x := by
    rintro P rfl
    symm
    apply sum_subset (subset_univ U)
    intro i _ hi
    exact sum_eq_zero fun x _ => hout i hi x
  change (∑ i, ∑ x ∈ T H G A, W i x) ≤ _ at h
  rw [he univ rfl] at h
  have hk : 0 < (U.card : ℝ) := by exact_mod_cast card_pos.mpr hU
  have hx : (T H G A).Nonempty := sz_pos.mp hM
  have hex : ∃ i ∈ U, ∃ x ∈ T H G A,
      W i x ≤ 2 * Real.log (V A / M H G A) / U.card := by
    by_contra! hn
    have hh := sum_lt_sum_of_nonempty hU fun i hi =>
      sum_lt_sum_of_nonempty hx fun x hx' => hn i hi x hx'
    simp only [sum_const,nsmul_eq_mul] at hh
    have hf : (U.card : ℝ) * ((T H G A).card *
        (2 * Real.log (V A / M H G A) / U.card)) =
        2 * M H G A * Real.log (V A / M H G A) := by
      unfold M sz
      field_simp <;> ring
    rw [hf] at hh
    exact (not_lt_of_ge h) hh
  obtain ⟨i,hi,x,hx,hw⟩ := hex
  refine ⟨i,hi,x,hx,?_⟩
  have hp : ∀ j ∈ (univ : Finset (Fin r)),
      0 < frac A (nbr H G A U i (x i)) j :=
    fun j _ => div_pos (sz_pos.mpr ⟨x j,nbr_mem hx U i j⟩) (ha j)
  unfold D
  rw [prod_exp_cost hp,Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp,Real.rpow_def_of_pos (div_pos hM (V_pos hM)),
    Real.log_div hM.ne' (V_pos hM).ne']
  apply Real.exp_le_exp.mpr
  dsimp only [W,lam] at hw
  rw [Real.log_div (V_pos hM).ne' hM.ne'] at hw
  rw [show (Real.log (M H G A) - Real.log (V A)) *
      (2 / (U.card : ℝ)) =
      -(2 * (Real.log (V A) - Real.log (M H G A)) /
        (U.card : ℝ)) by ring]
  linarith only [hw]

lemma beta_ceiling (k : ℕ) (hk : 2 ≤ k) :
    6 * ((k : ℝ) - 2) ≤ (k : ℝ) * (k - 1) := by
  by_cases h : k ≤ 3
  · interval_cases k <;> norm_num
  · have h4 : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
    nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - 3 by linarith)
      (show 0 ≤ (k : ℝ) - 4 by linarith)]

lemma weighted_tangent {η C f : ℝ} (hη : 0 ≤ η) (hη' : η < 1)
    (hf : 0 ≤ f) :
    Real.exp (-η * C) * f ^ (1 - η) ≤
      (1 - η) * f + η * Real.exp (-C) := by
  by_cases h : f = 0
  · rw [h,Real.zero_rpow (by linarith : 1 - η ≠ 0)]
    simp only [mul_zero,zero_add]
    positivity
  have hp := lt_of_le_of_ne hf (Ne.symm h)
  let a := Real.log f
  let b := -C
  let z := (1 - η) * a + η * b
  have h1 := Real.add_one_le_exp (a - z)
  have h2 := Real.add_one_le_exp (b - z)
  have h3 := add_le_add
    (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hη'.le))
    (mul_le_mul_of_nonneg_left h2 hη)
  have hz : (1 - η) * (a - z + 1) + η * (b - z + 1) = 1 := by
    unfold z
    ring
  rw [hz,Real.exp_sub,Real.exp_sub] at h3
  have hh : Real.exp z ≤ (1 - η) * Real.exp a + η * Real.exp b := by
    have he := mul_le_mul_of_nonneg_right h3 (Real.exp_pos z).le
    rw [one_mul,add_mul] at he
    simpa only [mul_assoc,div_mul_cancel₀ _ (Real.exp_pos z).ne'] using he
  rw [Real.rpow_def_of_pos hp,← Real.exp_add]
  change Real.exp _ ≤ (1 - η) * f + η * Real.exp b
  rw [show -η * C + Real.log f * (1 - η) = z by
    unfold z a b; ring]
  simpa [a,Real.exp_log hp] using hh

def Safe (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N))
    (t : ℕ) (S A : Parts r N) :=
  ∀ i ∈ Active S t, ∀ v ∈ A i, ∀ j, ∀ w ∈ S j,
    w ≠ v ∧ (H.Adj j i → G.Adj w v)

lemma clean_exists (A : Parts r N) (lam : ℝ) :
    ∃ B ≤ A, Stable H G lam B ∧ score H G lam A ≤ score H G lam B := by
  let F := univ.filter fun B : Parts r N => B ≤ A
  have ha : A ∈ F := by simp [F]
  obtain ⟨B,hb,hmax⟩ := exists_max_image F (score H G lam) ⟨A,ha⟩
  have hba := (mem_filter.mp hb).2
  refine ⟨B,hba,?_,hmax A ha⟩
  intro C hc
  exact hmax C (mem_filter.mpr ⟨mem_univ _,hc.trans hba⟩)

lemma safe_insert {S A : Parts r N} {t : ℕ} {i : Fin r} {v : Fin N}
    (hs : Safe H G t S A) (hc : Compatible H G S)
    (hi : i ∈ Active S t) (hv : v ∈ A i) :
    Compatible H G (insertPart S i v) ∧
    Safe H G t (insertPart S i v) (advance H G A (Active S t) i v) := by
  have hnew := hs i hi v hv
  constructor
  · intro j k hjk x hx y hy
    by_cases hji : j = i
    · subst j
      simp [insertPart] at hx
      have hki : k ≠ i := Ne.symm hjk
      simp [insertPart,hki] at hy
      rcases hx with rfl | hx
      · have he := hnew k y hy
        exact ⟨Ne.symm he.1,fun h => (he.2 h.symm).symm⟩
      · exact hc i k hjk x hx y hy
    · simp [insertPart,hji] at hx
      by_cases hki : k = i
      · subst k
        simp [insertPart] at hy
        rcases hy with rfl | hy
        · exact hnew j x hx
        · exact hc j i hjk x hx y hy
      · simp [insertPart,hki] at hy
        exact hc j k hjk x hx y hy
  · intro j hj x hx k y hy
    have hjold : j ∈ Active S t := by
      have hsub : S j ⊆ insertPart S i v j := by
        intro w hw
        by_cases h : j = i
        · rw [insertPart,if_pos h]
          exact mem_insert_of_mem hw
        · rw [insertPart,if_neg h]
          exact hw
      exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt
        (card_le_card hsub) (mem_filter.mp hj).2⟩
    have hxold : x ∈ A j := by
      by_cases h : j = i
      · simp [advance,h] at hx
        simpa [h] using hx.2
      · rw [advance,if_neg h] at hx
        exact nbr_le (H := H) (G := G) A (Active S t) i v j hx
    by_cases hki : k = i
    · subst k
      simp [insertPart] at hy
      rcases hy with rfl | hy
      · by_cases hji : j = i
        · subst j
          simp [advance] at hx
          exact ⟨Ne.symm hx.1,fun h => False.elim (h.ne rfl)⟩
        · rw [advance,if_neg hji,nbr,if_pos ⟨hi,hjold,Ne.symm hji⟩] at hx
          exact (mem_filter.mp hx).2
      · exact hs j hjold x hxold i y hy
    · simp [insertPart,hki] at hy
      exact hs j hjold x hxold k y hy

lemma run_invariant {t n : ℕ} {δ : ℝ} {S A : Parts r N}
    (h : PolicyRun H G t δ n S A) :
    Compatible H G S ∧ Safe H G t S A ∧
    (∀ i, (S i).card ≤ t) ∧ ∑ i, (S i).card = n := by
  induction h with
  | start => simp [Compatible,Safe]
  | @step n S A B i v prev sub clean improve active candidate budget ih =>
    obtain ⟨hc,hs,hsize,hsum⟩ := ih
    have hsafe : Safe H G t S B :=
      fun j hj w hw => hs j hj w (sub j hw)
    obtain ⟨hc',hs'⟩ := safe_insert hsafe hc active candidate
    have hn : v ∉ S i := fun h =>
      (hsafe i active v candidate i v h).1 rfl
    have hlt := (mem_filter.mp active).2
    refine ⟨hc',hs',?_,?_⟩
    · intro j
      by_cases hji : j = i
      · simpa [insertPart,hji,card_insert_of_notMem hn] using
          Nat.succ_le_of_lt hlt
      · simpa [insertPart,hji] using hsize j
    · have he : ∀ j, (insertPart S i v j).card =
          (S j).card + if j = i then 1 else 0 := by
        intro j
        by_cases hji : j = i <;>
          simp [insertPart,hji,card_insert_of_notMem hn]
      simp_rw [he]
      simp [sum_add_distrib,hsum]

theorem every_terminal_run {t : ℕ} {δ : ℝ} {S : Parts r N}
    (h : TerminalPolicyRun H G t δ S) :
    (∀ i, (S i).card = t) ∧ Compatible H G S := by
  obtain ⟨A,hr⟩ := h
  obtain ⟨hc,_,hs,he⟩ := run_invariant hr
  refine ⟨fun i => le_antisymm (hs i) ?_,hc⟩
  by_contra! hi
  have hlt : ∑ j, (S j).card < ∑ _j : Fin r, t :=
    sum_lt_sum (fun j _ => hs j) ⟨i,mem_univ _,hi⟩
  simp [he] at hlt

theorem terminal_yields_blowup {t : ℕ} {δ : ℝ}
    (h : ∃ S, TerminalPolicyRun H G t δ S) :
    HasEquipartiteBlowup H G t := by
  obtain ⟨S,hs⟩ := h
  exact ⟨S,every_terminal_run hs⟩

theorem zero_terminal (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N))
    (δ : ℝ) :
    ∃ S, TerminalPolicyRun H G 0 δ S :=
  ⟨fun _ => ∅,fun _ => univ,by
    rw [Nat.mul_zero]
    exact PolicyRun.start⟩

theorem one_blowup_of_density (H : SimpleGraph (Fin r))
    (G : SimpleGraph (Fin N)) (δ : ℝ)
    (hN : 1 ≤ N) (hδ : 0 < δ)
    (hd : δ * (N : ℝ) ^ r ≤ injectiveCopies H G) :
    HasEquipartiteBlowup H G 1 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hp : 0 < (injectiveCopies H G : ℝ) :=
    lt_of_lt_of_le (mul_pos hδ (pow_pos hn r)) hd
  have hc : 0 < injectiveCopies H G := by exact_mod_cast hp
  obtain ⟨x,hx⟩ := card_pos.mp hc
  have he := (mem_filter.mp hx).2
  refine ⟨fun i => {x i},fun i => by simp,?_⟩
  intro i j hij v hv w hw
  simp only [mem_singleton] at hv hw
  subst v
  subst w
  exact ⟨he.1.ne hij,he.2 i j⟩

theorem factorial_clique_le_embeddings (r : ℕ)
    (G : SimpleGraph (Fin N)) :
    Nat.factorial r * (G.cliqueFinset r).card ≤
      injectiveCopies (⊤ : SimpleGraph (Fin r)) G := by
  let K := ↥(G.cliqueFinset r)
  have hk : ∀ s : K, G.IsNClique r s.val := by
    intro s
    exact SimpleGraph.mem_cliqueFinset_iff.mp s.property
  let e : ∀ s : K, Fin r ≃ ↥s.val :=
    fun s => (Fintype.equivFinOfCardEq
      (show Fintype.card ↥s.val = r from
        (Fintype.card_coe s.val).trans (hk s).2)).symm
  let f : Equiv.Perm (Fin r) × K → (Fin r → Fin N) :=
    fun p i => (e p.2 (p.1 i)).val
  have hmem : ∀ p, IsEmbedding (⊤ : SimpleGraph (Fin r)) G (f p) := by
    intro p
    have hinj : Function.Injective (f p) := by
      intro i j hij
      exact p.1.injective ((e p.2).injective (Subtype.ext hij))
    refine ⟨hinj,?_⟩
    intro i j hij
    exact (hk p.2).1 (e p.2 (p.1 i)).property
      (e p.2 (p.1 j)).property (hinj.ne hij.ne)
  have hrange : ∀ p, univ.image (f p) = p.2.val := by
    intro p
    ext v
    constructor
    · intro hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact (e p.2 (p.1 i)).property
    · intro hv
      let w : ↥p.2.val := ⟨v,hv⟩
      obtain ⟨i,hi⟩ := (e p.2).surjective w
      obtain ⟨j,hj⟩ := p.1.surjective i
      refine mem_image.mpr ⟨j,mem_univ _,?_⟩
      exact congrArg Subtype.val ((congrArg (e p.2) hj).trans hi)
  let E := univ.filter (IsEmbedding (⊤ : SimpleGraph (Fin r)) G)
  let F : Equiv.Perm (Fin r) × K → ↥E :=
    fun p => ⟨f p,mem_filter.mpr ⟨mem_univ _,hmem p⟩⟩
  have hi : Function.Injective F := by
    rintro ⟨σ,s⟩ ⟨τ,u⟩ he
    have hf : f (σ,s) = f (τ,u) := congrArg Subtype.val he
    have hsu : s = u := by
      apply Subtype.ext
      exact (hrange (σ,s)).symm.trans
        ((congrArg (fun g => univ.image g) hf).trans (hrange (τ,u)))
    subst u
    have hστ : σ = τ := by
      ext i
      exact congrArg Fin.val ((e s).injective (Subtype.ext (congrFun hf i)))
    subst τ
    rfl
  have h := Fintype.card_le_of_injective F hi
  simp only [K,E,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,
    Fintype.card_coe] at h
  exact h

/-! ## L1. Parameters and the score floor. -/

def rad (δ : ℝ) : ℝ := (δ / 4) ^ ((1 : ℝ) / 3)

structure Bounds (r N t : ℕ) (δ a e : ℝ) : Prop where
  rp : 1 ≤ (r : ℝ)
  np : 0 < (N : ℝ)
  dp : 0 < δ
  du : δ ≤ 1
  ap : 0 < a
  au : a ≤ 1 / 4
  ep : 0 < e
  eu : e ≤ 1
  total : (r : ℝ) * t * e = 1 / 2
  depth : (4 : ℝ) ^ a ≤ δ / 2 * (N : ℝ) ^ a
  pad : Real.log (2 / δ) ≤ (1 - a) * Real.log (4 / δ)
  pay : a * (2 + Real.log (4 * (r : ℝ) / δ)) ≤
    e * (1 - a) * (3 / 4) * rad δ

lemma parameter_bounds {t : ℕ} {δ : ℝ}
    (hr : 3 ≤ r) (hN : 1 ≤ N) (htp : 1 ≤ t)
    (hd : 0 < δ) (hdu : δ ≤ 1)
    (ht : (t : ℝ) ≤ coefficient r δ * Real.log (N : ℝ)) :
    Bounds r N t δ (eta r t δ) (eps r t) := by
  let L := Real.log (2 / δ)
  let R := Real.log (4 / δ)
  let K := Real.log (4 * (r : ℝ) / δ)
  let d := rad δ
  let a := eta r t δ
  let e := eps r t
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have hr0 : (0 : ℝ) < r := by linarith
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast htp
  have ht0 : (0 : ℝ) < t := by linarith
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hl2 : Real.log 2 ≤ L := by
    apply Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    apply (le_div_iff₀ hd).mpr
    linarith
  have hl : 0 < L := by linarith
  have hrlog : R = Real.log 2 + L := by
    dsimp [R,L]
    rw [show 4 / δ = 2 * (2 / δ) by ring,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
        (by positivity : (2 : ℝ) / δ ≠ 0)]
  have hrl : 0 < R := by linarith
  have hrk : R ≤ K := by
    apply Real.log_le_log (by positivity : 0 < (4 : ℝ) / δ)
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  have hk : 0 ≤ K := by linarith
  have hk1 : 0 < 1 + K := by linarith
  have hd0 : 0 < d := by
    exact Real.rpow_pos_of_pos (by positivity) _
  have hd1 : d ≤ 1 := by
    exact Real.rpow_le_one (by positivity) (by linarith) (by norm_num)
  have ha : a = d / (8 * (r : ℝ) * t * (1 + K)) := rfl
  have he : e = 1 / (2 * (r : ℝ) * t) := rfl
  have hap : 0 < a := by rw [ha]; positivity
  have hep : 0 < e := by rw [he]; positivity
  have hrt : 3 ≤ (r : ℝ) * t := by nlinarith
  have hden : 0 < 8 * (r : ℝ) * t * (1 + K) := by positivity
  have hae : a * (8 * (r : ℝ) * t * (1 + K)) = d := by
    rw [ha,div_mul_cancel₀ _ hden.ne']
  have has : a * (1 + K) ≤ 1 / 24 := by
    have h := mul_le_mul_of_nonneg_right hrt
      (show 0 ≤ a * (1 + K) by positivity)
    linarith only [h,hae,hd1]
  have hau : a ≤ 1 / 24 := by
    nlinarith only [has,mul_nonneg hap.le hk]
  have heu : e ≤ 1 := by
    rw [he]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hrt]
  have het : (r : ℝ) * t * e = 1 / 2 := by
    rw [he]
    field_simp <;> ring
  have hpad : L ≤ (1 - a) * R := by
    have h := mul_le_mul_of_nonneg_left hrk hap.le
    linarith only [h,has,hap,h2,hrlog]
  have hbig : 3 / 2 * L ≤ a * Real.log (N : ℝ) := by
    have hc : (t : ℝ) * (12 * r * L * (1 + K)) ≤
        d * Real.log (N : ℝ) := by
      change (t : ℝ) ≤ d / (12 * r * L * (1 + K)) *
        Real.log (N : ℝ) at ht
      rw [div_mul_eq_mul_div] at ht
      exact (le_div_iff₀ (by positivity)).mp ht
    rw [ha, show d / (8 * (r : ℝ) * t * (1 + K)) * Real.log (N : ℝ) =
        d * Real.log (N : ℝ) / (8 * (r : ℝ) * t * (1 + K)) by ring]
    apply (le_div_iff₀ hden).mpr
    have hq : 3 / 2 * L * (8 * (r : ℝ) * t * (1 + K)) =
        (t : ℝ) * (12 * r * L * (1 + K)) := by ring
    linarith only [hc, hq]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
        (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hsmall : a * Real.log 4 ≤ L / 2 := by
    rw [h4]
    have h := mul_le_mul_of_nonneg_right
      (show a ≤ 1 / 4 by linarith) (show 0 ≤ Real.log 2 by linarith)
    linarith
  have hdepth : (4 : ℝ) ^ a ≤ δ / 2 * (N : ℝ) ^ a := by
    have hdl : Real.log (δ / 2) = -L := by
      dsimp [L]
      rw [show δ / 2 = (2 / δ)⁻¹ by field_simp,Real.log_inv]
    have hp : 0 < δ / 2 := by positivity
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.rpow_def_of_pos hn]
    calc
      _ ≤ Real.exp (Real.log (δ / 2) + Real.log (N : ℝ) * a) := by
        apply Real.exp_le_exp.mpr
        rw [hdl]
        linarith only [hbig,hsmall]
      _ = _ := by rw [Real.exp_add,Real.exp_log hp]
  have hpay : a * (2 + K) ≤ e * (1 - a) * (3 / 4) * d := by
    have hid : 4 * a * (1 + K) = e * d := by
      rw [ha,he]
      field_simp <;> ring
    have h1 : a * (2 + K) ≤ e * d / 2 := by
      nlinarith only [hid,mul_nonneg hap.le hk]
    have h2' := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ≤ (1 - a) * (3 / 4) by linarith)
      (show 0 ≤ e * d by positivity)
    linarith only [h1,h2']
  exact ⟨hr1,hn,hd,hdu,hap,by linarith,hep,heu,het,hdepth,hpad,hpay⟩

lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hA : a ∈ Finset.cons a s ha := mem_cons.mpr (Or.inl rfl)
    have hS : ∀ i ∈ s, i ∈ Finset.cons a s ha :=
      fun i hi => mem_cons.mpr (Or.inr hi)
    rw [prod_cons, prod_cons]
    exact mul_le_mul (h1 a hA)
      (ih (fun i hi => h0 i (hS i hi)) (fun i hi => h1 i (hS i hi)))
      (prod_nonneg fun i hi => h0 i (hS i hi))
      ((h0 a hA).trans (h1 a hA))

lemma V_split (A : Parts r N) (i : Fin r) :
    V A = (∏ j ∈ univ.erase i, sz (A j)) * sz (A i) := by
  exact (Finset.prod_erase_mul _ _ (mem_univ i)).symm

lemma sz_upper (A : Parts r N) (i : Fin r) :
    sz (A i) ≤ (N : ℝ) := by
  simpa [sz] using sz_mono (subset_univ (A i))

lemma volume_upper (A : Parts r N) :
    V A ≤ (N : ℝ) ^ r := by
  calc
    _ ≤ ∏ _i : Fin r, (N : ℝ) :=
      prod_le_prod_real univ (fun i => sz (A i)) (fun _ => (N : ℝ))
        (fun i _ => sz_nonneg _) (fun i _ => sz_upper A i)
    _ = _ := by simp

lemma coordinate_volume (A : Parts r N) (i : Fin r) :
    V A * N ≤ (N : ℝ) ^ r * sz (A i) := by
  have h : (∏ j ∈ univ.erase i, sz (A j)) ≤
      ∏ _j ∈ univ.erase i, (N : ℝ) :=
    prod_le_prod_real (univ.erase i) (fun j => sz (A j)) (fun _ => (N : ℝ))
      (fun j _ => sz_nonneg _) (fun j _ => sz_upper A j)
  have he : (∏ _j ∈ univ.erase i, (N : ℝ)) * N = (N : ℝ) ^ r := by
    rw [Finset.prod_erase_mul _ _ (mem_univ i)]
    simp
  rw [V_split A i,← he]
  have h' := mul_le_mul_of_nonneg_right h
    (mul_nonneg (sz_nonneg (A i)) (Nat.cast_nonneg N : (0 : ℝ) ≤ N))
  linarith only [h']

lemma score_identity {A : Parts r N} {a : ℝ} (hv : 0 < V A) :
    score H G (1 - a) A = M H G A / V A * V A ^ a := by
  unfold score
  rw [Real.rpow_sub hv,Real.rpow_one]
  have hp := Real.rpow_pos_of_pos hv a
  field_simp <;> ring

lemma score_floor {t : ℕ} {δ a e : ℝ} {A : Parts r N}
    (b : Bounds r N t δ a e)
    (hf : δ / 2 * ((N : ℝ) ^ r) ^ a ≤ score H G (1 - a) A) :
    0 < M H G A ∧ δ / 2 ≤ M H G A / V A ∧
    ∀ i, 4 ≤ sz (A i) := by
  have hd := b.dp
  have hn := b.np
  have ha := b.ap
  have hp := Real.rpow_pos_of_pos (pow_pos hn r) a
  have hs : 0 < score H G (1 - a) A :=
    lt_of_lt_of_le (mul_pos (by positivity) hp) hf
  have hm : 0 < M H G A := by
    by_contra! h
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg h
      (Real.rpow_nonneg (V_nonneg A) (1-a)))) hs
  have hv := V_pos hm
  have hmv : M H G A / V A ≤ 1 :=
    (div_le_one hv).mpr (mass_le_volume A)
  have hmp := div_pos hm hv
  rw [score_identity hv] at hf
  have hpow := Real.rpow_le_rpow (V_nonneg A) (volume_upper A) ha.le
  have hdens : δ / 2 ≤ M H G A / V A := by
    have hh := hf.trans (mul_le_mul_of_nonneg_left hpow hmp.le)
    by_contra! h
    exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_right h hp)
  have hvol : δ / 2 * ((N : ℝ) ^ r) ^ a ≤ V A ^ a := by
    exact hf.trans (by
      simpa using mul_le_mul_of_nonneg_right hmv
        (Real.rpow_nonneg hv.le a))
  refine ⟨hm,hdens,fun i => ?_⟩
  have hcoord := Real.rpow_le_rpow
    (mul_nonneg hv.le hn.le) (coordinate_volume A i) ha.le
  rw [Real.mul_rpow hv.le hn.le,
    Real.mul_rpow (pow_nonneg hn.le r) (sz_nonneg (A i))] at hcoord
  have h1 := mul_le_mul_of_nonneg_right hvol
    (Real.rpow_nonneg hn.le a)
  have h2 := mul_le_mul_of_nonneg_left b.depth hp.le
  have h3 : ((N : ℝ) ^ r) ^ a * (4 : ℝ) ^ a ≤
      ((N : ℝ) ^ r) ^ a * sz (A i) ^ a := by
    calc
      _ ≤ ((N : ℝ) ^ r) ^ a * (δ / 2 * (N : ℝ) ^ a) := h2
      _ = δ / 2 * ((N : ℝ) ^ r) ^ a * (N : ℝ) ^ a := by ring
      _ ≤ V A ^ a * (N : ℝ) ^ a := h1
      _ ≤ _ := hcoord
  by_contra! hsmall
  have hstrict : sz (A i) ^ a < (4 : ℝ) ^ a :=
    Real.rpow_lt_rpow (sz_nonneg (A i)) hsmall ha
  exact (not_lt_of_ge h3) (mul_lt_mul_of_pos_left hstrict hp)



section TailClosure
structure BaseEngine : Prop where
  stable_fraction : ∀ {r N : ℕ} {H : SimpleGraph (Fin r)} {G : SimpleGraph (Fin N)}
    {A B : Parts r N} {lam : ℝ},
    0 < M H G A → Stable H G lam A → B ≤ A → M H G B / M H G A ≤ (V B / V A) ^ lam
  double_orientation : ∀ {r N : ℕ} {H : SimpleGraph (Fin r)} {G : SimpleGraph (Fin N)}
    (A : Parts r N) (U : Finset (Fin r)) (m : ℝ),
    1 < m → U.Nonempty → 0 < M H G A → Stable H G (1 - 1 / m) A →
    ∃ i ∈ U, ∃ x ∈ T H G A, D H G A U i (x i) ^ (1 - 1 / m) ≥ (M H G A / V A) ^ (2 / (U.card : ℝ))
  beta_ceiling : ∀ k : ℕ, 2 ≤ k → 6 * ((k : ℝ) - 2) ≤ (k : ℝ) * (k - 1)
  weighted_tangent : ∀ {η C f : ℝ}, 0 ≤ η → η < 1 → 0 ≤ f →
    Real.exp (-η * C) * f ^ (1 - η) ≤ (1 - η) * f + η * Real.exp (-C)
  clean_exists : ∀ {r N : ℕ} {H : SimpleGraph (Fin r)} {G : SimpleGraph (Fin N)}
    (A : Parts r N) (lam : ℝ), ∃ B ≤ A, Stable H G lam B ∧ score H G lam A ≤ score H G lam B
  run_invariant : ∀ {r N t n : ℕ} {H : SimpleGraph (Fin r)} {G : SimpleGraph (Fin N)}
    {δ : ℝ} {S A : Parts r N}, PolicyRun H G t δ n S A →
    Compatible H G S ∧ Safe H G t S A ∧ (∀ i, (S i).card ≤ t) ∧ ∑ i, (S i).card = n
  every_terminal_run : ∀ {r N t : ℕ} {H : SimpleGraph (Fin r)} {G : SimpleGraph (Fin N)}
    {δ : ℝ} {S : Parts r N}, TerminalPolicyRun H G t δ S → (∀ i, (S i).card = t) ∧ Compatible H G S
  zero_terminal : ∀ {r N : ℕ} (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N)) (δ : ℝ),
    ∃ S, TerminalPolicyRun H G 0 δ S
  factorial_clique : ∀ {N : ℕ} (r : ℕ) (G : SimpleGraph (Fin N)),
    Nat.factorial r * (G.cliqueFinset r).card ≤ injectiveCopies (⊤ : SimpleGraph (Fin r)) G
  parameter_bounds : ∀ {r N t : ℕ} {δ : ℝ}, 3 ≤ r → 1 ≤ N → 1 ≤ t → 0 < δ → δ ≤ 1 →
    (t : ℝ) ≤ coefficient r δ * Real.log (N : ℝ) → Bounds r N t δ (eta r t δ) (eps r t)
  score_floor : ∀ {r N t : ℕ} {H : SimpleGraph (Fin r)} {G : SimpleGraph (Fin N)}
    {δ a e : ℝ} {A : Parts r N}, Bounds r N t δ a e →
    δ / 2 * ((N : ℝ) ^ r) ^ a ≤ score H G (1 - a) A →
    0 < M H G A ∧ δ / 2 ≤ M H G A / V A ∧ ∀ i, 4 ≤ sz (A i)

set_option maxHeartbeats 2000000

variable {r N t : ℕ} {δ a e : ℝ}
variable {H : SimpleGraph (Fin r)} {G : SimpleGraph (Fin N)}

private def slice (A C : Parts r N) (i : Fin r) : Parts r N :=
  fun j => if j = i then C j else A j

private lemma volume_slice (A C : Parts r N) (i : Fin r) :
    V (slice A C i) = sz (C i) * ∏ j ∈ univ.erase i, sz (A j) := by
  unfold V
  rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [slice]
  · apply Finset.prod_congr rfl
    intro j hj
    simp [slice, (mem_erase.mp hj).1]

private lemma ratio_slice (A C : Parts r N) (i : Fin r) (hi : 0 < sz (A i)) :
    V (slice A C i) = frac A C i * V A := by
  rw [volume_slice]
  unfold frac V
  rw [← Finset.mul_prod_erase univ (fun j => sz (A j)) (mem_univ i)]
  field_simp <;> ring

private lemma split_box (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N))
    {A C : Parts r N} (h : C ≤ A) (i : Fin r) :
    ∃ R ≤ A, C ≤ slice A C i ∧ slice A C i ≤ A ∧
      M H G A ≤ M H G (slice A C i) + M H G R ∧
      V A = V (slice A C i) + V R := by
  let R := slice A (fun j => A j \ C j) i
  refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · simpa [R, slice, hj] using (sdiff_subset : A i \ C i ⊆ A i)
    · simp [R, slice, hj]
  · intro j
    by_cases hj : j = i
    · simp [slice, hj]
    · simpa [slice, hj] using h j
  · intro j
    by_cases hj : j = i
    · simpa [slice, hj] using h i
    · simp [slice, hj]
  · have ht : T H G A ⊆ T H G (slice A C i) ∪ T H G R := by
      intro x hx
      obtain ⟨_, hx, hm⟩ := mem_filter.mp hx
      by_cases hi : x i ∈ C i
      · apply mem_union_left
        refine mem_filter.mpr ⟨mem_univ _, hx, ?_⟩
        intro j
        by_cases hj : j = i
        · simpa [slice, hj] using hi
        · simpa [slice, hj] using hm j
      · apply mem_union_right
        refine mem_filter.mpr ⟨mem_univ _, hx, ?_⟩
        intro j
        by_cases hj : j = i
        · subst j
          simpa [R, slice] using (mem_sdiff.mpr ⟨hm i, hi⟩ : x i ∈ A i \ C i)
        · simpa [R, slice, hj] using hm j
    have hc := (card_le_card ht).trans (card_union_le _ _)
    unfold M sz
    exact_mod_cast hc
  · have hV : V A = sz (A i) * ∏ j ∈ univ.erase i, sz (A j) :=
      (Finset.mul_prod_erase univ (fun j => sz (A j)) (mem_univ i)).symm
    have hc : sz (A i \ C i) = sz (A i) - sz (C i) := by
      unfold sz
      rw [card_sdiff_of_subset (h i), Nat.cast_sub (card_le_card (h i))]
    dsimp [R]
    rw [hV, volume_slice, volume_slice, hc]
    ring

private lemma telescope (E : BaseEngine) {B C : Parts r N}
    (hM : 0 < M H G B) (hV : 0 < V B)
    (hs : Stable H G (1 - a) B) (ha : 0 ≤ a) (ha' : a < 1)
    (K : ℝ) (s : Finset (Fin r)) (A : Parts r N)
    (hAB : A ≤ B) (hCA : C ≤ A) (heq : ∀ j ∉ s, C j = A j) :
    Real.exp (-a * K) * (M H G A / M H G B - M H G C / M H G B) ≤
      (1 - a) * (V A / V B - V C / V B) +
        (s.card : ℝ) * (a * Real.exp (-K)) := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
      have h : C = A := funext fun j => heq j (notMem_empty j)
      subst C
      simp
  | @insert i s hi ih =>
      obtain ⟨R, hR, hCL, hLA, hm, hv⟩ := split_box H G hCA i
      have he : ∀ j ∉ s, C j = slice A C i j := by
        intro j hj
        by_cases hji : j = i
        · simp [slice, hji]
        · simpa [slice, hji] using heq j (by simp [hji, hj])
      have ht := ih (slice A C i) (hLA.trans hAB) hCL he
      have hR0 : 0 ≤ V R := by
        unfold V
        exact Finset.prod_nonneg fun j _ => by unfold sz; positivity
      have hf := E.stable_fraction hM hs (hR.trans hAB)
      have hz := (Real.exp_pos (-a * K)).le
      have hl := (mul_le_mul_of_nonneg_left hf hz).trans
        (E.weighted_tangent (C := K) ha ha' (div_nonneg hR0 hV.le))
      have hm' := div_le_div_of_nonneg_right hm hM.le
      rw [add_div] at hm'
      have hv' : V A / V B = V (slice A C i) / V B + V R / V B := by
        rw [← add_div, hv]
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, hv']
      linarith only [ht, hl, mul_le_mul_of_nonneg_left hm' hz]

private lemma prod_le_one_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      have hP : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg fun j _ => h0 j
      nlinarith [h0 i, h1 i, mul_nonneg (sub_nonneg.mpr (h1 i)) hP]

private lemma prod_le_prod_aux {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  revert h1
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert i s hi ih =>
      intro h1
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have hfg := h1 i (Finset.mem_insert_self i s)
      have ih' := ih fun j hj => h1 j (Finset.mem_insert_of_mem hj)
      have hP : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg fun j _ => h0 j
      nlinarith [mul_nonneg (sub_nonneg.mpr hfg) hP,
        mul_nonneg ((h0 i).trans hfg) (sub_nonneg.mpr ih')]

private lemma select_strip (E : BaseEngine) (b : Bounds r N t δ a e)
    (U : Finset (Fin r)) (i : Fin r) (hi : i ∈ U) (f : Fin r → ℝ)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    (hfi : f i = 1) (hout : ∀ j ∉ U, f j = 1)
    (hd : (δ / 2) ^ (2 / (U.card : ℝ)) ≤ (∏ j, f j) ^ (1 - a)) :
    ∃ j, δ / 4 ≤ f j ∧ f j * rad δ ≤ ∏ l, f l := by
  let W := U.erase i
  let k := U.card
  have hw : W.card = k - 1 := card_erase_of_mem hi
  have hprod : (∏ j ∈ W, f j) = ∏ j, f j := by
    apply Finset.prod_subset (subset_univ W)
    intro j _ hj
    by_cases hji : j = i
    · simpa [hji] using hfi
    · exact hout j (fun h => hj (mem_erase.mpr ⟨hji, h⟩))
  have hu : 0 < δ / 4 := by linarith [b.dp]
  have hu1 : δ / 4 ≤ 1 := by linarith [b.du]
  have hrad : 0 < rad δ := Real.rpow_pos_of_pos hu _
  rw [← hprod] at hd ⊢
  by_cases hW : W.Nonempty
  · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image W f hW
    have hk : 2 ≤ k := by
      have := card_pos.mpr hW
      omega
    have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have ha : 0 < 1 - a := by linarith [b.au]
    have hpad : (δ / 4) ^ (1 - a) ≤ δ / 2 := by
      have hp := b.pad
      have hδ := b.dp
      rw [Real.log_div (by norm_num) hδ.ne',
          Real.log_div (by norm_num) hδ.ne'] at hp
      rw [Real.rpow_def_of_pos hu, ← Real.exp_log (show 0 < δ / 2 by positivity),
          Real.exp_le_exp, Real.log_div hδ.ne' (by norm_num),
          Real.log_div hδ.ne' (by norm_num)]
      linarith only [hp]
    let P := ∏ l ∈ W, f l
    have hP : 0 ≤ P := Finset.prod_nonneg fun l _ => (hf l).1
    have hlow : (δ / 4) ^ (2 / (k : ℝ)) ≤ P := by
      have hbase : 0 ≤ (δ / 4) ^ (2 / (k : ℝ)) :=
        Real.rpow_nonneg hu.le _
      apply (Real.rpow_le_rpow_iff hbase hP ha).mp
      rw [← Real.rpow_mul hu.le,
          mul_comm (2 / (k : ℝ)) (1 - a), Real.rpow_mul hu.le]
      exact (Real.rpow_le_rpow (Real.rpow_nonneg hu.le _) hpad
        (show 0 ≤ 2 / (k : ℝ) by positivity)).trans hd
    have hPj : P ≤ f j := by
      have hq : (∏ l ∈ W.erase j, f l) ≤ 1 :=
        prod_le_one_aux (W.erase j) f (fun l => (hf l).1) (fun l => (hf l).2)
      calc
        P = f j * ∏ l ∈ W.erase j, f l :=
          (Finset.mul_prod_erase W f hj).symm
        _ ≤ f j * 1 := mul_le_mul_of_nonneg_left hq (hf j).1
        _ = f j := mul_one _
    refine ⟨j, ?_, ?_⟩
    · have hk' : 2 / (k : ℝ) ≤ 1 := by
        apply (div_le_iff₀ hk0).mpr
        rw [one_mul]
        exact_mod_cast hk
      calc
        δ / 4 = (δ / 4) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (δ / 4) ^ (2 / (k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hu hu1 hk'
        _ ≤ P := hlow
        _ ≤ f j := hPj
    · have hjp : f j ^ (k - 1) ≤ P := by
        change f j ^ (k - 1) ≤ ∏ l ∈ W, f l
        rw [← hw, ← Finset.prod_const]
        exact prod_le_prod_aux W (fun _ => f j) f (fun _ => (hf j).1) hmin
      have hx : (2 / (k : ℝ)) * ((k - 2 : ℕ) : ℝ) ≤
          (1 / 3 : ℝ) * ((k - 1 : ℕ) : ℝ) := by
        have hb := E.beta_ceiling k hk
        rw [Nat.cast_sub hk, Nat.cast_sub (show 1 ≤ k by omega)]
        push_cast
        field_simp
        linarith only [hb]
      have hr : rad δ ^ (k - 1) ≤ P ^ (k - 2) := by
        apply le_trans _ (pow_le_pow_left₀
          (Real.rpow_nonneg hu.le (2 / (k : ℝ))) hlow (k - 2))
        unfold rad
        rw [← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul hu.le, ← Real.rpow_mul hu.le]
        exact Real.rpow_le_rpow_of_exponent_ge hu hu1 hx
      have ht : (f j * rad δ) ^ (k - 1) ≤ P ^ (k - 1) := by
        rw [mul_pow]
        calc
          _ ≤ P * P ^ (k - 2) :=
            mul_le_mul hjp hr (pow_nonneg hrad.le _) hP
          _ = P ^ (k - 1) := by
            rw [mul_comm, ← pow_succ, show k - 2 + 1 = k - 1 by omega]
      have hn : 0 < ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < k - 1 by omega)
      apply (Real.rpow_le_rpow_iff (mul_nonneg (hf j).1 hrad.le) hP hn).mp
      simpa only [Real.rpow_natCast] using ht
  · have hw0 : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
    refine ⟨i, by rw [hfi]; exact hu1, ?_⟩
    rw [hfi, one_mul, hw0, prod_empty]
    unfold rad
    exact Real.rpow_le_one hu.le hu1 (by norm_num)

private lemma pay_budget (E : BaseEngine) (b : Bounds r N t δ a e)
    {p w m : ℝ} (hp : δ / 4 ≤ p) (hw : p * (3 / 4 * rad δ) ≤ w)
    (hm : Real.exp (-a * Real.log (4 * (r : ℝ) / δ)) * ((1 - a) * p - m) ≤
      (1 - a) * (p - w) +
        (r : ℝ) * (a * Real.exp (-Real.log (4 * (r : ℝ) / δ)))) :
    (1 - e) * w ^ (1 - a) ≤ m := by
  let K := Real.log (4 * (r : ℝ) / δ)
  let z := Real.exp (-a * K)
  have hd := b.dp
  have hr : 0 < (r : ℝ) := by linarith [b.rp]
  have ha := b.ap
  have he := b.ep
  have ha' : a < 1 := by linarith [b.au]
  have hp0 : 0 < p := by linarith
  have hrad : 0 < rad δ := by unfold rad; positivity
  have hw0 : 0 < w :=
    lt_of_lt_of_le (show 0 < p * (3 / 4 * rad δ) by positivity) hw
  have hK : 0 ≤ K := Real.log_nonneg ((one_le_div hd).mpr (by linarith [b.du, b.rp]))
  have hz : 0 < z := Real.exp_pos _
  have hex : (r : ℝ) * Real.exp (-K) = δ / 4 := by
    dsimp [K]
    rw [Real.exp_neg, Real.exp_log
      (show 0 < 4 * (r : ℝ) / δ by positivity)]
    field_simp <;> ring
  have hex' : Real.exp (-K) ≤ p := by
    calc
      _ ≤ (r : ℝ) * Real.exp (-K) := le_mul_of_one_le_left (Real.exp_pos _).le b.rp
      _ = δ / 4 := hex
      _ ≤ p := hp
  have hfee : (r : ℝ) * (a * Real.exp (-K)) ≤ a * p := by
    rw [mul_left_comm, hex]
    exact mul_le_mul_of_nonneg_left hp ha.le
  have hpay : a * (2 + K) * p ≤ e * (1 - a) * w := by
    calc
      _ ≤ e * (1 - a) * (3 / 4) * rad δ * p :=
        mul_le_mul_of_nonneg_right b.pay hp0.le
      _ = e * (1 - a) * (p * (3 / 4 * rad δ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw
        (mul_nonneg he.le (sub_nonneg.mpr ha'.le))
  have hz' : (1 - a) * p - z * ((1 - a) * p) ≤ a * K * p := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a * K))
      (mul_nonneg (sub_nonneg.mpr ha'.le) hp0.le)
    change (-a * K + 1) * ((1 - a) * p) ≤ z * ((1 - a) * p) at hh
    linarith only [hh, show 0 ≤ a ^ 2 * K * p by positivity]
  have ht := E.weighted_tangent (C := K) ha.le ha' hw0.le
  change z * w ^ (1 - a) ≤ _ at ht
  change z * ((1 - a) * p - m) ≤
    (1 - a) * (p - w) + (r : ℝ) * (a * Real.exp (-K)) at hm
  have hs : z * ((1 - e) * w ^ (1 - a)) ≤ (1 - e) * ((1 - a) * w) + a * p := by
    linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr b.eu),
      mul_le_mul_of_nonneg_left hex' ha.le,
      show 0 ≤ e * a * Real.exp (-K) by positivity]
  apply le_of_mul_le_mul_left _ hz
  linarith only [hs, hm, hz', hpay, hfee]

theorem step_advance_exists (E : BaseEngine)
    (b : Bounds r N t δ (eta r t δ) (eps r t))
    {S B : Parts r N}
    (hs : Stable H G (1 - eta r t δ) B)
    (hscore : δ / 2 * ((N : ℝ) ^ r) ^ (eta r t δ) ≤
      score H G (1 - eta r t δ) B)
    (hU : (Active S t).Nonempty) :
    ∃ i ∈ Active S t, ∃ v ∈ B i,
      (1 - eps r t) * score H G (1 - eta r t δ) B ≤
        score H G (1 - eta r t δ) (advance H G B (Active S t) i v) := by
  let a := eta r t δ
  let e := eps r t
  let U := Active S t
  change Bounds r N t δ a e at b
  change Stable H G (1 - a) B at hs
  obtain ⟨hM, hd, hsz⟩ := E.score_floor b hscore
  have hb : ∀ j, 0 < sz (B j) := fun j => by linarith [hsz j]
  have hV : 0 < V B := Finset.prod_pos fun j _ => hb j
  have ha : a < 1 := by linarith [b.au]
  have hm : 1 < 1 / a := (lt_div_iff₀ b.ap).mpr (by linarith)
  have ho := E.double_orientation (H := H) (G := G) B U (1 / a) hm hU hM
  rw [one_div_one_div] at ho
  obtain ⟨i, hi, x, hx, hD⟩ := ho hs
  let v := x i
  have hv : v ∈ B i := (mem_filter.mp hx).2.2 i
  refine ⟨i, hi, v, hv, ?_⟩
  let F := nbr H G B U i v
  let C := advance H G B U i v
  let f := frac B F
  have hFB : F ≤ B := by
    intro j
    dsimp [F, nbr]
    split
    · exact filter_subset _ _
    · exact le_rfl
  have hFi : F i = B i := by simp [F, nbr]
  have hCF : C ≤ F := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [C, advance, hFi] using (erase_subset v (B i))
    · simp [C, advance, F, hj]
  have hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1 := by
    intro j
    refine ⟨div_nonneg (by unfold sz; positivity) (hb j).le,
      (div_le_one (hb j)).mpr ?_⟩
    unfold sz
    exact_mod_cast card_le_card (hFB j)
  have hfi : f i = 1 := by
    dsimp [f, frac]
    rw [hFi, div_self (hb i).ne']
  have hout : ∀ j ∉ U, f j = 1 := by
    intro j hj
    have h : F j = B j := by simp [F, nbr, hj]
    dsimp [f, frac]
    rw [h, div_self (hb j).ne']
  have hd' : (δ / 2) ^ (2 / (U.card : ℝ)) ≤ (∏ j, f j) ^ (1 - a) := by
    have hbase : 0 ≤ δ / 2 := by linarith [b.dp]
    have hexp : 0 ≤ 2 / (U.card : ℝ) := by positivity
    exact (Real.rpow_le_rpow hbase hd hexp).trans hD
  obtain ⟨j, hp, hq⟩ := select_strip E b U i hi f hf hfi hout hd'
  let p := f j
  let L := slice B F j
  have hL : V L / V B = p := by
    change V (slice B F j) / V B = frac B F j
    rw [ratio_slice B F j (hb j), mul_div_cancel_right₀ _ hV.ne']
  have hVF : V F / V B = ∏ l, f l := by
    simp only [f, frac, V, Finset.prod_div_distrib]
  have hci : C i = (B i).erase v := by simp [C, advance]
  have hslice : slice F C i = C := by
    funext l
    by_cases h : l = i
    · simp [slice, h]
    · simp [slice, h, C, advance, F]
  have hratio : frac F C i = 1 - 1 / sz (B i) := by
    have hn : 1 ≤ (B i).card := card_pos.mpr ⟨v, hv⟩
    have hsz' : sz ((B i).erase v) = sz (B i) - 1 := by
      unfold sz
      rw [card_erase_of_mem hv, Nat.cast_sub hn, Nat.cast_one]
    unfold frac
    rw [hFi, hci, hsz', sub_div, div_self (hb i).ne']
  have hVC : V C / V B = (1 - 1 / sz (B i)) * ∏ l, f l := by
    have ht := ratio_slice F C i (by rw [hFi]; exact hb i)
    rw [hslice, hratio] at ht
    rw [ht, mul_div_assoc, hVF]
  have hw : p * (3 / 4 * rad δ) ≤ V C / V B := by
    have hq' : 3 / 4 ≤ 1 - 1 / sz (B i) := by
      have h := (div_le_iff₀ (hb i)).mpr
        (show (1 : ℝ) ≤ 1 / 4 * sz (B i) by linarith [hsz i])
      linarith
    rw [hVC]
    calc
      _ = 3 / 4 * (f j * rad δ) := by dsimp [p]; ring
      _ ≤ 3 / 4 * ∏ l, f l := mul_le_mul_of_nonneg_left hq (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right hq'
        (Finset.prod_nonneg fun l _ => (hf l).1)
  obtain ⟨R, hR, hFL, hLB, hmass, hvol⟩ := split_box H G hFB j
  have hVR : 0 ≤ V R := by
    unfold V
    exact Finset.prod_nonneg fun l _ => by unfold sz; positivity
  have hcomp := E.stable_fraction hM hs hR
  have htan := E.weighted_tangent (C := 0) b.ap.le ha (div_nonneg hVR hV.le)
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, mul_one] at htan
  have hstrip : (1 - a) * p ≤ M H G L / M H G B := by
    have hm' := div_le_div_of_nonneg_right hmass hM.le
    rw [div_self hM.ne', add_div] at hm'
    have hv' : 1 = V L / V B + V R / V B := by
      rw [← add_div, ← hvol, div_self hV.ne']
    rw [hL] at hv'
    have hv'' : (1 - a) * 1 = (1 - a) * (p + V R / V B) :=
      congrArg (fun y : ℝ => (1 - a) * y) hv'
    change 1 ≤ M H G L / M H G B + M H G R / M H G B at hm'
    linarith only [hm', hcomp, htan, hv'']
  let K := Real.log (4 * (r : ℝ) / δ)
  have htel := telescope E hM hV hs b.ap.le ha K univ L hLB
    (hCF.trans hFL) (by simp)
  rw [card_univ, Fintype.card_fin, hL] at htel
  have hcharge : Real.exp (-a * K) * ((1 - a) * p - M H G C / M H G B) ≤
      (1 - a) * (p - V C / V B) + (r : ℝ) * (a * Real.exp (-K)) :=
    (mul_le_mul_of_nonneg_left
      (sub_le_sub hstrip (le_refl (M H G C / M H G B)))
      (Real.exp_pos (-a * K)).le).trans htel
  have hbudget := pay_budget E b hp hw hcharge
  have hp0 : 0 < p := by change 0 < f j; linarith [b.dp]
  have hr0 : 0 < rad δ := by
    unfold rad
    exact Real.rpow_pos_of_pos (by linarith [b.dp]) _
  have hw0 : 0 < V C / V B :=
    lt_of_lt_of_le (show 0 < p * (3 / 4 * rad δ) by positivity) hw
  have hC : 0 < V C := by
    have h := (lt_div_iff₀ hV).mp hw0
    simpa only [zero_mul] using h
  rw [Real.div_rpow hC.le hV.le, ← mul_div_assoc,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hV _) hM] at hbudget
  change (1 - e) * (M H G B / V B ^ (1 - a)) ≤ M H G C / V C ^ (1 - a)
  rw [← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hV _)
    (Real.rpow_pos_of_pos hC _)]
  linarith only [hbudget]

theorem policy_run_exists (E : BaseEngine)
    (b : Bounds r N t δ (eta r t δ) (eps r t))
    (hd : δ * (N : ℝ) ^ r ≤ (injectiveCopies H G : ℝ))
    (n : ℕ) (hn : n ≤ r * t) :
    ∃ S A : Parts r N, PolicyRun H G t δ n S A ∧
      1 / 2 ≤ 1 - (n : ℝ) * eps r t ∧
      1 - (n : ℝ) * eps r t ≤ (1 - eps r t) ^ n ∧
      (1 - eps r t) ^ n * (δ * ((N : ℝ) ^ r) ^ eta r t δ) ≤
        score H G (1 - eta r t δ) A := by
  have hhalf (l : ℕ) (hl : l ≤ r * t) : 1 / 2 ≤ 1 - (l : ℝ) * eps r t := by
    have hc : (l : ℝ) ≤ (r : ℝ) * t := by exact_mod_cast hl
    linarith only [b.total, mul_le_mul_of_nonneg_right hc b.ep.le]
  have he : 0 ≤ 1 - eps r t := sub_nonneg.mpr b.eu
  have hX : 0 ≤ δ * ((N : ℝ) ^ r) ^ eta r t δ :=
    mul_nonneg b.dp.le (Real.rpow_nonneg (by positivity) _)
  induction n with
  | zero =>
      refine ⟨fun _ => ∅, fun _ => univ, .start, hhalf 0 hn, by simp, ?_⟩
      have hM : M H G (fun _ => univ) = (injectiveCopies H G : ℝ) := by
        simp [M, sz, T, injectiveCopies]
      have hV : V (fun _ : Fin r => (univ : Finset (Fin N))) = (N : ℝ) ^ r := by
        simp [V, sz]
      have hN : 0 < (N : ℝ) ^ r := pow_pos b.np _
      rw [score, hM, hV, pow_zero, one_mul,
          le_div_iff₀ (Real.rpow_pos_of_pos hN _), mul_assoc,
          ← Real.rpow_add hN,
          show eta r t δ + (1 - eta r t δ) = 1 by ring,
          Real.rpow_one]
      exact hd
  | succ n ih =>
      obtain ⟨S, A, prev, hh, hg, hs⟩ := ih (by omega)
      obtain ⟨B, hBA, hstable, himp⟩ :=
        E.clean_exists (H := H) (G := G) A (1 - eta r t δ)
      have hfloor : δ / 2 * ((N : ℝ) ^ r) ^ eta r t δ ≤
          score H G (1 - eta r t δ) B := by
        have h := mul_le_mul_of_nonneg_right (hh.trans hg) hX
        linarith only [h, hs, himp]
      obtain ⟨_, _, hcard, hsum⟩ := E.run_invariant prev
      have hU : (Active S t).Nonempty := by
        by_contra h
        have hall : ∀ i, (S i).card = t := by
          intro i
          apply le_antisymm (hcard i)
          exact le_of_not_gt fun hi => h ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
        simp [hall] at hsum
        omega
      obtain ⟨i, hi, v, hv, hbudget⟩ :=
        step_advance_exists E b hstable hfloor hU
      refine ⟨insertPart S i v, advance H G B (Active S t) i v,
        .step prev hBA hstable himp hi hv hbudget, hhalf _ hn, ?_, ?_⟩
      · rw [pow_succ, Nat.cast_succ]
        have hng : 0 ≤ (n : ℝ) * eps r t ^ 2 := by positivity
        linarith only [mul_le_mul_of_nonneg_right hg he, hng]
      · rw [pow_succ]
        calc
          _ = (1 - eps r t) *
              ((1 - eps r t) ^ n * (δ * ((N : ℝ) ^ r) ^ eta r t δ)) := by ring
          _ ≤ (1 - eps r t) * score H G (1 - eta r t δ) B :=
            mul_le_mul_of_nonneg_left (hs.trans himp) he
          _ ≤ _ := hbudget

theorem nikiforov_equipartite_blowup_from_embedding_density_of_base
    (E : BaseEngine) (H : SimpleGraph (Fin r)) (G : SimpleGraph (Fin N))
    (hr : 3 ≤ r) (hN : 1 ≤ N) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hd : δ * (N : ℝ) ^ r ≤ (injectiveCopies H G : ℝ))
    (ht : (t : ℝ) ≤ coefficient r δ * Real.log (N : ℝ)) :
    HasEquipartiteBlowup H G t := by
  have hterminal : ∃ S, TerminalPolicyRun H G t δ S := by
    by_cases hzero : t = 0
    · subst t
      exact E.zero_terminal H G δ
    · have b := E.parameter_bounds hr hN (show 1 ≤ t by omega) hδ hδ' ht
      obtain ⟨S, A, hrun, _⟩ := policy_run_exists E b hd (r * t) le_rfl
      exact ⟨S, A, hrun⟩
  obtain ⟨S, hS⟩ := hterminal
  exact ⟨S, E.every_terminal_run hS⟩

theorem nikiforov_clique_blowup_corollary_of_base
    (E : BaseEngine) (G : SimpleGraph (Fin N))
    (hr : 3 ≤ r) (hN : 1 ≤ N) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hd : δ * (N : ℝ) ^ r ≤
      (Nat.factorial r : ℝ) * ((G.cliqueFinset r).card : ℝ))
    (ht : (t : ℝ) ≤ coefficient r δ * Real.log (N : ℝ)) :
    HasEquipartiteBlowup (⊤ : SimpleGraph (Fin r)) G t := by
  have hc : (Nat.factorial r : ℝ) * ((G.cliqueFinset r).card : ℝ) ≤
      (injectiveCopies (⊤ : SimpleGraph (Fin r)) G : ℝ) := by
    exact_mod_cast E.factorial_clique r G
  exact nikiforov_equipartite_blowup_from_embedding_density_of_base
    E (⊤ : SimpleGraph (Fin r)) G hr hN hδ hδ' (hd.trans hc) ht

end TailClosure

lemma baseEngine_inst : BaseEngine where
  stable_fraction := fun h1 h2 h3 => stable_fraction h1 h2 h3
  double_orientation := fun A U m hm hU hM hs => double_orientation_marginal_degree_product A U m hm hU hM hs
  beta_ceiling := beta_ceiling
  weighted_tangent := fun h1 h2 h3 => weighted_tangent h1 h2 h3
  clean_exists := fun A lam => clean_exists A lam
  run_invariant := fun h => run_invariant h
  every_terminal_run := fun h => every_terminal_run h
  zero_terminal := fun H G δ => zero_terminal H G δ
  factorial_clique := fun r G => factorial_clique_le_embeddings r G
  parameter_bounds := fun hr hN htp hd hdu ht => parameter_bounds hr hN htp hd hdu ht
  score_floor := fun b hf => score_floor b hf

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
  have hterm : ∃ S : Parts r N, TerminalPolicyRun H G t δ S := by
    by_cases hzero : t = 0
    · subst t
      exact zero_terminal H G δ
    · have b := parameter_bounds (r := r) (N := N) (t := t) (δ := δ) hr hN (by omega) hδ hδ1 ht
      obtain ⟨S, A, hrun, _⟩ := policy_run_exists baseEngine_inst b hdens (r * t) le_rfl
      exact ⟨S, A, hrun⟩
  refine ⟨hterm, fun S hS => every_terminal_run hS, terminal_yields_blowup hterm⟩

theorem nikiforov_clique_blowup_corollary
    {r N : ℕ} (G : SimpleGraph (Fin N))
    (t : ℕ) (γ : ℝ)
    (hr : 3 ≤ r) (hN : 1 ≤ N) (hγ : 0 < γ)
    (hγ1 : (Nat.factorial r : ℝ) * γ ≤ 1)
    (hdens : γ * (N : ℝ) ^ r ≤ ((G.cliqueFinset r).card : ℝ))
    (ht : (t : ℝ) ≤ coefficient r ((Nat.factorial r : ℝ) * γ) * Real.log (N : ℝ)) :
    Nat.factorial r * (G.cliqueFinset r).card ≤ injectiveCopies (⊤ : SimpleGraph (Fin r)) G ∧
    HasEquipartiteBlowup (⊤ : SimpleGraph (Fin r)) G t := by
  have hfac := factorial_clique_le_embeddings r G
  have hrf_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hδ_pos : 0 < (Nat.factorial r : ℝ) * γ := mul_pos hrf_pos hγ
  have hmul := mul_le_mul_of_nonneg_left hdens hrf_pos.le
  rw [← mul_assoc] at hmul
  have hfacR : (Nat.factorial r : ℝ) * ((G.cliqueFinset r).card : ℝ) ≤
      (injectiveCopies (⊤ : SimpleGraph (Fin r)) G : ℝ) := by exact_mod_cast hfac
  exact ⟨hfac, (nikiforov_equipartite_blowup_from_embedding_density
    (⊤ : SimpleGraph (Fin r)) G t ((Nat.factorial r : ℝ) * γ)
    hr hN hδ_pos hγ1 (hmul.trans hfacR) ht).2.2⟩

end NikiforovGeneralBlowup

end
