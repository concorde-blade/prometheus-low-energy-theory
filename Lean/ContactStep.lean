module

public import FiberOperators
public import StepRule

public section
namespace RTwo
open ROne
variable {J K A : Type*} [NormedRing A] [Fintype J] {Q : J → A}
  (p : Joint K Q) (e : K → J → ℝ) (G : Geometry J A) (R : ℕ) (Z : J → A)

omit [Fintype J] in
/-- All diagonal functions commute with each Q. -/
theorem diag_comm (j : J) (v : K → ℝ) : Q j * p.diag v = p.diag v * Q j := by
  rw [← p.recover j,p.mul,p.mul]; congr 1; funext k; exact mul_comm _ _

theorem outside_comm (i j : J) (d : 2*R < G.d i j)
    (comm : ∀ t, R < 4*G.d i t → Q t * Z i = Z i * Q t) :
    Q j * raiseBlock p e G R Z i = raiseBlock p e G R Z i * Q j := by
  simp only [raiseBlock,core,W,Matrix.of_apply,Joint.good]
  rw [← mul_assoc,diag_comm,mul_assoc,← mul_assoc (Q j),comm j (by omega),
      mul_assoc (Z i),diag_comm, mul_assoc,mul_assoc]

theorem contact_iff (i j : J) : i ∈ region G R j ↔ j ∈ region G R i := by
  simp only [region,mem_ball,G.symm j i]

variable [StarRing A]
@[expose] noncomputable def genPiece (i : J) := star (raiseBlock p e G R Z i) - raiseBlock p e G R Z i
@[expose] noncomputable def generator := ∑ i, genPiece p e G R Z i

@[expose] def bracket (x y : A) := x*y - y*x

theorem skew : star (generator p e G R Z) = -generator p e G R Z := by
  simp only [generator,star_sum,genPiece,star_sub,star_star,← Finset.sum_neg_distrib,neg_sub]

theorem first_contact (bits : ∀ i k, p.bad i k = flag (e k i)) (qstar : ∀ j, star (Q j) = Q j)
    (hi : ∀ i, Q i * Z i = Z i) (comm : ∀ i t, R < 4*G.d i t → Q t * Z i = Z i * Q t)
    (j : J) : bracket (Q j) (generator p e G R Z) =
    ∑ i ∈ region G R j, (-(star (raiseBlock p e G R Z i) * Q j) -
      W p e G R j i * Z i * p.good (region G R i)) := by
  rw [bracket,generator,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset (Finset.subset_univ (region G R j)) (by
    intro i _ hout
    have far := mt (contact_iff G R i j).mpr hout
    have d : 2*R < G.d i j := lt_of_not_ge (mt mem_ball.mpr far)
    have c := outside_comm p e G R Z i j d (comm i)
    have cs := congrArg star c
    rw [star_mul,star_mul,qstar] at cs
    rw [genPiece,mul_sub,sub_mul,c,cs,sub_self])]
  apply Finset.sum_congr rfl; intro i hin
  have near := (contact_iff G R i j).mp hin
  have r := raise_right p e G R Z i j near
  have s := congrArg star r
  rw [star_mul,qstar,star_zero] at s
  rw [genPiece,mul_sub,sub_mul,r,s,raise_left p e G R bits Z i j (hi i) (comm i) near,
    core,← mul_assoc,sub_zero,zero_sub]
  abel

@[expose] noncomputable def remainder (D : J → A) (j : J) :=
  ∑ i ∈ region G R j, (W p e G R j i * (D i - Z i) - star (raiseBlock p e G R Z i) * D j +
    W p e G R j i * Z i * ∑ k ∈ region G R i, p.part (region G R i) k * D k)

variable [DecidableEq J]
@[expose] noncomputable def perturb : Matrix J J A := Matrix.of (fun j k =>
  ∑ i ∈ region G R j, ((if k = j then -star (raiseBlock p e G R Z i) else 0) +
    if k ∈ region G R i then W p e G R j i * Z i * p.part (region G R i) k else 0))

theorem perturb_act (v : J → A) (j : J) :
    (perturb p e G R Z).mulVec v j =
    ∑ i ∈ region G R j, (-(star (raiseBlock p e G R Z i) * v j) +
      W p e G R j i * Z i * ∑ k ∈ region G R i, p.part (region G R i) k * v k) := by
  change ∑ k, perturb p e G R Z j k * v k = _
  simp only [perturb,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  simp only [add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,neg_mul,mul_assoc]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.mul_sum]

omit [DecidableEq J] [StarRing A] in
theorem W_action (v : J → A) (j : J) : (W p e G R).mulVec v j =
    ∑ i ∈ region G R j, W p e G R j i * v i := by
  symm; apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hin
  have d : 2*R < G.d j i := lt_of_not_ge (mt mem_ball.mpr hin)
  rw [W_band p e G R (by omega : R < G.d j i),zero_mul]

/-- S10, not a supplied block identity. The sum over sites uses WQ=Q and
the local joint resolution. No projection is moved through a defect. -/
theorem first_order (bits : ∀ i k, p.bad i k = flag (e k i)) (qstar : ∀ j, star (Q j) = Q j)
    (hi : ∀ i, Q i * Z i = Z i) (comm : ∀ i t, R < 4*G.d i t → Q t * Z i = Z i * Q t)
    (D : J → A) (j : J) :
    Q j + bracket (Q j) (generator p e G R Z) = remainder p e G R Z D j +
      (W p e G R + perturb p e G R Z).mulVec (Q-D) j := by
  have qj : Q j = ∑ i ∈ region G R j, W p e G R j i * Q i := by
    rw [← W_action, W_fixes p e G R bits]
  rw [first_contact p e G R Z bits qstar hi comm, Matrix.add_mulVec,Pi.add_apply,
    W_action,perturb_act,remainder]
  conv_lhs => lhs; rw [qj]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have decomp : 1-p.good (region G R i) = ∑ k ∈ region G R i,
      p.part (region G R i) k * ((Q-D) k + D k) := by
    simp only [Pi.sub_apply,sub_add_cancel,p.resolution]
  have h := Transport.center (region G R i) (p.part (region G R i)) (Q-D) D
    (W p e G R j i) (star (raiseBlock p e G R Z i)) (Z i) ((Q-D) i) (D i) ((Q-D) j) (D j)
    (p.good (region G R i)) decomp
  simp only [Pi.sub_apply,sub_add_cancel] at h ⊢
  simp only [sub_eq_add_neg,add_assoc] at h ⊢
  exact h

#print axioms first_contact
#print axioms first_order
end RTwo
