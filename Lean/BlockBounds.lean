module

public import RotationCalculus

public section
namespace RTwo
open ROne
variable {J K A : Type*} [Fintype J] [NormedRing A] {G : Geometry J A} {Q : J → A}
  {V : ℝ} {d : ℕ} (growth : Growth G V d)

@[expose] noncomputable def volume (V : ℝ) (d R : ℕ) := V*((R:ℝ)+1)^d

include growth in
theorem volume_pos (R : ℕ) : 0 ≤ volume V d R := mul_nonneg growth.1 (by positivity)

include growth in
theorem sum_ball {i : J} {r : ℕ} {b : ℝ} {f : J → A} (hb : 0 ≤ b)
    (h : ∀ j ∈ ball G i r, ‖f j‖ ≤ b) : ‖∑ j ∈ ball G i r, f j‖ ≤ volume V d r*b := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (growth.2 i r) hb

include growth in
theorem band_bound {X : Matrix J J A} {b : ℝ} {r : ℕ} (hb : 0 ≤ b)
    (bound : ∀ i j, ‖X i j‖ ≤ b) (band : ∀ i j, r < G.d i j → X i j = 0) :
    Bi X (volume V d r*b) := by
  have one (i : J) (f : J → A) (u : ∀ j, ‖f j‖ ≤ b) (v : ∀ j, r < G.d i j → f j = 0) :
      ∑ j, ‖f j‖ ≤ volume V d r*b := by
    rw [← Finset.sum_subset (Finset.subset_univ (ball G i r)) (fun j _ hj => by
      rw [v j (lt_of_not_ge (mt mem_ball.mpr hj)),norm_zero])]
    apply (Finset.sum_le_sum (fun j _ => u j)).trans
    rw [Finset.sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (growth.2 i r) hb
  exact ⟨mul_nonneg (volume_pos growth r) hb,fun i => one i _ (bound i) (band i),
    fun j => one j _ (fun i => bound i j) (fun i u => band i j (by rwa [G.symm]))⟩

variable (x : LayerState G.loc Q) (R : ℕ) (p : Joint K Q) (e : K → J → ℝ)

variable [StarRing A] [DecidableEq J]

theorem band_B (j k : J) (dist : 4*R < G.d j k) : perturb p e G R (trunc x R) j k = 0 := by
  simp only [perturb,Matrix.of_apply]
  apply Finset.sum_eq_zero; intro i hi
  have a := mem_ball.mp hi
  have h : k ≠ j := by intro h; subst k; rw [G.refl] at dist; omega
  have out : k ∉ region G R i := by
    intro hk
    have b := mem_ball.mp hk
    have c := G.tri j i k
    omega
  simp [h,out]

theorem band_step (U : A) (j k : J) (dist : 4*R < G.d j k) : lifted x R p e U j k = 0 := by
  rw [lifted,Matrix.of_apply,Matrix.add_apply,W_band p e G R (by omega : R < G.d j k),
    band_B x R p e j k dist,zero_add,mul_zero]

variable [NormedStarGroup A]

omit [DecidableEq J] in
theorem norm_piece (i : J) : ‖genPiece p e G R (trunc x R) i‖ ≤ 2*x.size := by
  apply (norm_sub_le _ _).trans
  rw [norm_star,two_mul]
  have h := (raise_norm p e G R (trunc x R) i).trans (trunc_cost x R i)
  exact add_le_add h h

include growth in
theorem bound_B :
    Bi (perturb p e G R (trunc x R)) (volume V d (4*R) * (volume V d (2*R) * (2*x.size))) := by
  have hs : 0 ≤ x.size := x.tail_pos _
  apply band_bound growth (mul_nonneg (volume_pos growth _) (by positivity)) _ (band_B x R p e)
  intro j k
  simp only [perturb,Matrix.of_apply]
  apply sum_ball growth (by positivity)
  intro i _
  apply (norm_add_le _ _).trans
  rw [two_mul]
  apply add_le_add
  · split
    · rw [norm_neg,norm_star]; exact (raise_norm p e G R (trunc x R) i).trans (trunc_cost x R i)
    · simpa using hs
  · split
    · next hv =>
      apply (norm_mul_le _ _).trans
      apply (mul_le_of_le_one_right (norm_nonneg _) (p.contract _ hv)).trans
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (W_bound p e G R j i)).trans (trunc_cost x R i))
    · simpa using hs

omit [DecidableEq J] in
include growth in
theorem bound_L (j : J) :
    ‖remainder p e G R (trunc x R) (defects x) j‖ ≤ volume V d (2*R) *
      (x.tail ((R:ℝ)/4) + x.size^2 + x.size * (volume V d (2*R)*x.size)) := by
  have hs : 0 ≤ x.size := x.tail_pos _
  have ht := x.tail_pos ((R:ℝ)/4)
  have hv := volume_pos growth (2*R)
  apply sum_ball growth (by positivity)
  intro i _
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sub_le _ _).trans; apply add_le_add
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (W_bound p e G R j i)).trans (cutting_cost x R i))
    · rw [pow_two]
      apply (norm_mul_le _ _).trans; rw [norm_star]
      exact mul_le_mul ((raise_norm p e G R _ i).trans (trunc_cost x R i))
        (defect_cost x j) (norm_nonneg _) hs
  · apply (norm_mul_le _ _).trans
    apply mul_le_mul _ _ (norm_nonneg _) hs
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (W_bound p e G R j i)).trans (trunc_cost x R i))
    · apply sum_ball growth hs; intro k hk
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (p.contract _ hk)).trans (defect_cost x k))

#print axioms bound_B
#print axioms bound_L
end RTwo
