module

public import UnitCells

public section
namespace RTwo
namespace Chrono
open Set Drive NormedSpace Filter Topology
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup B] {D : ℝ → B} {X : ℝ → A} {a : ℝ} {xs : List B}

@[expose] noncomputable def march (f : B → A) : List B → A
  | [] => 1
  | e::ys => march f ys * exp (f e)

theorem cell_step {e : B} (m : ∀ t ∈ Ioc a (a+1), D t = e) (f : B → A)
    (c : ContinuousOn X (Icc a (a+1)))
    (p : ∀ t ∈ Ioo a (a+1), ContinuousAt D t → HasDerivAt X (f (D t)*X t) t) :
    X (a+1) = exp (f e) * X a := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  let Z := fun t : ℝ => exp ((t-a) • (-f e))*X t
  have h := fundamental (constant_cell m) (X:=Z) (Y:=fun _ => 0)
    (by unfold Z; fun_prop) (by
      intro t ht u
      have d := p t ht u
      rw [m t ⟨ht.1,ht.2.le⟩] at d
      have r := ((hasDerivAt_exp_smul_const (-f e) (t-a)).scomp (h:=fun y : ℝ => y-a) t
        (show HasDerivAt (fun y : ℝ => y-a) 1 t from (hasDerivAt_id t).sub_const a)).mul d
      simpa only [Z,Pi.mul_def,Function.comp_def,one_smul,mul_neg,neg_mul,mul_assoc,neg_add_cancel] using r)
    intervalIntegrable_const
  simp only [Z,add_sub_cancel_left,one_smul,sub_self,zero_smul,exp_zero,one_mul,
    intervalIntegral.integral_zero] at h
  rw [← sub_eq_zero.mp h.symm,← mul_assoc,← exp_add_of_commute (Commute.refl (f e)).neg_right,add_neg_cancel,exp_zero,one_mul]

theorem endpoint (m : cells D a xs) (f : B → A) (c : ContinuousOn X (Icc a (a+xs.length)))
    (p : ∀ t ∈ Ioo a (a+xs.length), ContinuousAt D t → HasDerivAt X (f (D t)*X t) t) :
    X (a+xs.length) = march f xs * X a := by
  induction xs generalizing a with
  | nil => simp [march]
  | cons e ys ih =>
    rw [cells] at m; rw [cell_end] at c p ⊢
    have b : a ≤ a+1 := by linarith
    have q : a+1 ≤ a+1+(ys.length:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have w := cell_step m.1 f (c.mono (Icc_subset_Icc le_rfl q))
      (fun t ht => p t ⟨ht.1,ht.2.trans_le q⟩)
    rw [ih m.2 (c.mono (Icc_subset_Icc b le_rfl)) (fun t ht => p t ⟨b.trans_lt ht.1,ht.2⟩),
      w,march,mul_assoc]

theorem path_product (m : cells D a xs) (f : B → A)
    (p : Path D (fun s => f (D s)) a (a+xs.length) X) : X (a+xs.length) = march f xs := by
  rw [endpoint m f p.2.1 p.2.2,p.1,mul_one]

#print axioms cell_step
#print axioms path_product
end Chrono
end RTwo
