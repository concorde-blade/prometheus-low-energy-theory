module

public import ContactStep

public section
namespace RTwo
open ROne
variable {J K A : Type*} [Fintype J] [NormedRing A] {G : Geometry J A} {Q : J → A}
  (x : LayerState G.loc Q) (R : ℕ)

@[expose] noncomputable def defects := ∑ r ∈ x.H, x.D r
@[expose] noncomputable def trunc := ∑ r ∈ x.H with 4*r ≤ R, x.D r

theorem sum_cost (j : J) (s : ℝ) :
    (∑ h ∈ x.H with s ≤ ((h:ℕ):ℝ), ‖x.D h j‖) ≤ x.tail s :=
  Finset.le_sup' (s:=Finset.univ) (f:=fun k : Option J =>
    k.elim 0 (fun j => ∑ h ∈ x.H with s ≤ ((h:ℕ):ℝ), ‖x.D h j‖)) (Finset.mem_univ (some j))

theorem all_cost (j : J) : (∑ h ∈ x.H, ‖x.D h j‖) ≤ x.size := by
  simpa [LayerState.size] using sum_cost x j 0

theorem defect_cost (j : J) : ‖defects x j‖ ≤ x.size := by
  rw [defects,Finset.sum_apply]; exact (norm_sum_le _ _).trans (all_cost x j)

theorem trunc_cost (j : J) : ‖trunc x R j‖ ≤ x.size := by
  rw [trunc,Finset.sum_apply]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => norm_nonneg _)).trans (all_cost x j))

theorem cutting_cost (j : J) : ‖defects x j - trunc x R j‖ ≤ x.tail ((R:ℝ)/4) := by
  rw [defects,trunc,Finset.sum_apply,Finset.sum_apply]
  rw [← Finset.sum_filter_add_sum_filter_not x.H (fun r => 4*r ≤ R) (fun r => x.D r j),
    add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (sum_cost x j ((R:ℝ)/4))
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro r hr
  obtain ⟨h,hn⟩ := Finset.mem_filter.mp hr
  refine Finset.mem_filter.mpr ⟨h, (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr ?_⟩
  exact_mod_cast (show R ≤ r*4 by omega)

omit [Fintype J] in
theorem trunc_left (j : J) : Q j * trunc x R j = trunc x R j := by
  rw [trunc,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun r hr => x.left r (Finset.mem_filter.mp hr).1 j)

omit [Fintype J] in
theorem trunc_inside (j : J) : trunc x R j ∈ G.loc j (R/4) := by
  rw [trunc,Finset.sum_apply]
  apply (G.loc j _).sum_mem; intro r hr
  obtain ⟨h,h'⟩ := Finset.mem_filter.mp hr
  exact G.mono j (by omega : r ≤ R/4) (x.support r h j)

omit [Fintype J] in
theorem trunc_comm (sep : ∀ i j r, r < G.d i j → ∀ v ∈ G.loc i r, Q j * v = v * Q j)
    (i j : J) (d : R < 4*G.d i j) : Q j * trunc x R i = trunc x R i * Q j :=
  sep i j (R/4) (by omega) _ (trunc_inside x R i)

variable [StarRing A] (p : Joint K Q) (e : K → J → ℝ)

theorem gen_norm [NormedStarGroup A] :
    ‖generator p e G R (trunc x R)‖ ≤ (Fintype.card J:ℝ) * 2*x.size := by
  rw [generator]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : J, 2*x.size := by
      apply Finset.sum_le_sum; intro i _
      unfold genPiece
      apply (norm_sub_le _ _).trans
      rw [norm_star,two_mul]
      have h := (raise_norm p e G R (trunc x R) i).trans (trunc_cost x R i)
      exact add_le_add h h
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

/-- The quadratic conjugation remainder is an explicit difference. No
first-order identity or remainder estimate is postulated. -/
@[expose] noncomputable def second (U q B : A) := star U * q * U - (q + bracket q B)

@[expose] noncomputable def updated (U : A) (j : J) := Q j *
  (U * remainder p e G R (trunc x R) (defects x) j * star U +
    U * second U (Q j) (generator p e G R (trunc x R)) * star U)

@[expose] noncomputable def lifted [DecidableEq J] (U : A) : Matrix J J A :=
  Matrix.of (fun j i => Q j * U * (W p e G R + perturb p e G R (trunc x R)) j i)

theorem updated_left (U : A) (j : J) : Q j * updated x R p e U j = updated x R p e U j := by
  rw [updated,← mul_assoc,p.idempotent]

theorem exact_step [DecidableEq J] (bits : ∀ i k, p.bad i k = flag (e k i))
    (qstar : ∀ j, star (Q j) = Q j)
    (sep : ∀ i j r, r < G.d i j → ∀ v ∈ G.loc i r, Q j * v = v * Q j)
    (U : A) (hu : star U * U = 1) (hu' : U * star U = 1) :
    test (Q - updated x R p e U) U = (lifted x R p e U).mulVec x.row := by
  funext j
  let L := remainder p e G R (trunc x R) (defects x) j
  let Y := second U (Q j) (generator p e G R (trunc x R))
  let K := W p e G R + perturb p e G R (trunc x R)
  have first : Q j + bracket (Q j) (generator p e G R (trunc x R)) = L + K.mulVec x.row j :=
    first_order p e G R _ bits qstar (trunc_left x R) (trunc_comm x R sep) (defects x) j
  have expansion : star U * Q j * U = L + K.mulVec x.row j + Y := by
    rw [← first]; unfold Y second; rw [add_sub_cancel]
  have step := Transport.step (Q j) U (star U) (K.mulVec x.row j) L Y (p.idempotent j) hu' hu expansion
  change (Q j - updated x R p e U j) * U = ∑ i, (Q j * U * K j i) * x.row i
  apply step.trans
  change Q j * U * (∑ i, K j i * x.row i) = _
  simp only [Finset.mul_sum,mul_assoc]

#print axioms cutting_cost
#print axioms exact_step
end RTwo
