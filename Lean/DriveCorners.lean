module

public import DriveLimit

public section
namespace RTwo
namespace Drive
open Set Filter Topology NormedSpace
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {P X : A}

/-- Corner propagators are extended by the identity, not by zero. -/
@[expose] def padUnit (P X : A) := X*P + (1-P)

theorem corner_exp (idp : P*P = P) (c : Commute P X) (t : ℝ) :
    exp (t • (P*X*P)) = padUnit P (exp (t • X)) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have h : SemiconjBy P (t • X) (t • (P*X*P)) := by
    change P*_ = _*P; rw [mul_smul_comm,smul_mul_assoc,mul_assoc (P*X),idp,c.eq,mul_assoc,idp]
  have k : SemiconjBy (1-P) (0 : A) (t • (P*X*P)) := by
    change (1-P)*_ = _*(1-P); rw [mul_zero,smul_mul_assoc,mul_assoc (P*X),mul_sub,mul_one,idp,
      sub_self,mul_zero,smul_zero]
  have l := h.exp_right.eq; have r := k.exp_right.eq
  rw [exp_zero,mul_one] at r
  rw [(c.smul_right t).exp_right.eq] at l
  unfold padUnit; rw [l,r,← mul_add,add_sub_cancel, mul_one]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem pad_join {Y : A} (idp : P*P = P) (c : Commute P X) :
    padUnit P Y * padUnit P X = padUnit P (Y*X) := by
  have z : P*(1-P) = 0 := by rw [mul_sub,mul_one,idp,sub_self]
  have q : (1-P)*P = 0 := by rw [sub_mul,one_mul,idp,sub_self]
  have e : (1-P)*X = X*(1-P) := ((Commute.one_left X).sub_left c).eq
  unfold padUnit
  rw [add_mul,mul_add,mul_add,mul_assoc Y P (X*P),← mul_assoc P X,c.eq,mul_assoc X P P,idp,
    mul_assoc Y P (1-P),z,mul_zero,add_zero,← mul_assoc (1-P) X P,e,mul_assoc,q,mul_zero,zero_add,
    mul_sub (1-P),mul_one,q,sub_zero,mul_assoc Y X P]

theorem mesh_half (n : ℕ) : mesh (2*n+1)+mesh (2*n+1) = mesh n := by
  unfold mesh; push_cast; field_simp; ring

variable [StarRing A] {G : ℝ → A} {v : ℝ → ℝ} {a b r s p : ℝ}

/-- Retag the given cells once, now using actual values of G. An
arbitrary old step label need not commute with P. -/
theorem Tiles.retag (u : Tiles G v r a b X p) (rs : r+r = s) (hp : star P = P) (idp : P*P = P)
    (n : ‖P‖ ≤ 1) (law : ∀ t ∈ Ioo a b, star (G t) = -G t ∧ Commute P (G t)) :
    ∃ Y q, Tiles G v s a b Y q ∧ Commute P Y ∧
      Tiles (fun t => P*G t*P) v s a b (padUnit P Y) q := by
  induction u with
  | @slab a b X x ab _ near =>
    rcases ab.eq_or_lt with e|e
    · subst b; refine ⟨1,0,Tiles.zero _ _ _ _,Commute.one_right _,?_⟩
      rw [padUnit,one_mul,add_sub_cancel]; exact Tiles.zero _ _ _ _
    obtain ⟨j,aj,jb⟩ := exists_between e
    have m := near j ⟨aj,jb⟩; obtain ⟨sk,c⟩ := law j ⟨aj,jb⟩
    have test (t) (ht : t ∈ Ioo a b) : ‖G j-G t‖ ≤ s ∧ |v j-v t| ≤ s := by
      have h := near t ht
      have f := norm_sub_le_of_le h.1 m.1
      have g := norm_sub_le_of_le (show ‖x-v t‖ ≤ r from h.2) (show ‖x-v j‖ ≤ r from m.2)
      rw [sub_sub_sub_cancel_left,rs] at f g
      exact ⟨f,g⟩
    refine ⟨_,_,slab ab sk test,(c.smul_right _).exp_right,?_⟩
    rw [← corner_exp idp c]
    apply slab ab (by rw [star_mul,star_mul,hp,sk,neg_mul,mul_neg,← mul_assoc])
    intro t ht; rw [← sub_mul,← mul_sub]; exact ⟨(Response.shrink_pair n n _).trans (test t ht).1,(test t ht).2⟩
  | join l h il ih =>
    obtain ⟨L,y,fl,cl,pl⟩ := il (fun t z => law t ⟨z.1,z.2.trans_le h.ordered⟩)
    obtain ⟨R,z,fr,cr,pr⟩ := ih (fun t w => law t ⟨l.ordered.trans_lt w.1,w.2⟩)
    exact ⟨_,_,fl.join fr,cr.mul_right cl,(pad_join idp cl) ▸ pl.join pr⟩

#print axioms corner_exp
#print axioms pad_join
#print axioms Tiles.retag
end Drive
end RTwo
