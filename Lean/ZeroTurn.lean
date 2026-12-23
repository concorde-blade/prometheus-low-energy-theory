module

public import SpinTensor

public section
namespace RTwo
open ROne Filter Topology NormedSpace
variable {J K H A : Type*} [Fintype J] [Fintype K] [NormedRing A] [StarRing A]
  {C rate : ℝ} {a : ℕ}

omit [StarRing A] in
theorem interaction_zero (G : Geometry J A) (R : ℕ) : interaction G R 0 = 0 := by
  apply le_antisymm _ (interaction_pos G R 0)
  apply Finset.sup'_le; intro i _; cases i <;> simp

theorem flow_identity (G : Geometry J A) (z : Schedule C a rate) : FlowWitness G z 1 0 := by
  choose R _h hr using scale_integer z
  have h (n : ℕ) : rotations (fun _ => (1:A)) n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [rotations,ih,one_mul]
  refine ⟨R,fun _ => 0,hr,fun _ _ => ⟨Subring.zero_mem _,by simp⟩,?_,?_,?_⟩
  · simpa only [Pi.zero_apply,Finset.sum_const_zero,exp_zero,funext h] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:A)) atTop (𝓝 1))
  · simp only [interaction_zero]; exact summable_zero
  · simp [interaction_zero]

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : K → (H →L[ℂ] H)} {e : K → J → ℝ} {g : ℝ}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

omit [CompleteSpace H] in
theorem Ground.offset {B : H →L[ℂ] H} {m : ℝ} (h : Ground B m) (q : ℝ) : Ground (shifted B q) (m+q) := by
  obtain ⟨x,nz,eq⟩ := h.1
  refine ⟨⟨x,nz,by rw [shifted_action,eq,add_smul]⟩,?_⟩
  intro y; rw [shifted_form,add_mul]; exact add_le_add (h.2 _) le_rfl

variable [FiniteDimensional ℂ H]

theorem free_inclusion (sp : Resolution P) (pos : ∀ x j, 0 ≤ e x j)
    (gap : ∀ x j, e x j = 0 ∨ g ≤ e x j) (hg : 0 < g) (js : List J) :
    (1-retain P e js)*calcReal (∑ j, siteH P e j) (inWindow g) = 0 := by
  rw [retain_spectral sp,total_spectral,real_of_resolution sp,one_sub_mul,sp.multiply,sub_eq_zero]
  congr 1; funext x
  simp only [Function.comp_apply,inWindow]
  split
  · rename_i h
    have z := (zero_good pos gap hg x).mp h
    rw [(good_iff e pos js x).mpr (fun j _ => z j),one_mul]
  · rw [mul_zero]

omit [FiniteDimensional ℂ H] in
theorem zero_shifted (sp : Resolution P) (pos : ∀ x j, 0 ≤ e x j)
    (good : ∃ x, P x ≠ 0 ∧ ∀ j, e x j = 0) (T : Finset J → (H →L[ℂ] H)) (q : ℝ) :
    Ground (bareH P e T 0 q) q ∧ shifted (bareH P e T 0 q) (-q) = ∑ j, siteH P e j := by
  have h := (free_ground sp pos good).offset q
  rw [zero_add] at h
  rw [bareH,zero_smul,add_zero,shift_twice,sub_self]
  exact ⟨h,by simp [shifted]⟩

#print axioms flow_identity
#print axioms free_inclusion
#print axioms zero_shifted
end RTwo
