module

public import DriveDerivative

public section
namespace RTwo
namespace Drive
open Set NormedSpace Filter Topology Asymptotics
variable {B E : Type*} [NormedAddCommGroup B] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : ℝ → B} {a b : ℝ} {f : ℝ → E}

theorem flat (ab : a ≤ b) (h : ContinuousOn f (Icc a b)) (d : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    ∀ x ∈ Icc a b, f x = f a := by
  rcases ab.eq_or_lt with e|e
  · intro x hx; rw [le_antisymm (hx.2.trans e.ge) hx.1]
  obtain ⟨t,at',tb⟩ := exists_between e
  have eq : EqOn f (fun _ => f t) (Ioo a b) := by
    intro x hx
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
      (fun y hy => (d y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (d y hy).deriv) hx (show t ∈ Ioo a b from ⟨at',tb⟩)
  have cl := eq.of_subset_closure h continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo e.ne])
  exact fun _ hx => (cl hx).trans (cl (left_mem_Icc.mpr ab)).symm

theorem Pieces.constant (pieces : Pieces D a b) (h : ContinuousOn f (Icc a b))
    (d : ∀ x ∈ Ioo a b, ContinuousAt D x → HasDerivAt f 0 x) : ∀ x ∈ Icc a b, f x = f a := by
  induction pieces with
  | @part a b ab g cont agree =>
    apply flat ab h; intro x hx
    have mem := Ioo_mem_nhds hx.1 hx.2
    exact d x hx ((cont.continuousAt (Filter.mem_of_superset mem Ioo_subset_Icc_self)).congr
      (Filter.eventuallyEq_of_mem mem (fun _ ht => agree ht)))
  | @join a b c l r il ir =>
    have ll := il (h.mono (Icc_subset_Icc le_rfl r.ordered))
      (fun x hx => d x ⟨hx.1,hx.2.trans_le r.ordered⟩)
    have rr := ir (h.mono (Icc_subset_Icc l.ordered le_rfl))
      (fun x hx => d x ⟨l.ordered.trans_lt hx.1,hx.2⟩)
    intro x hx; rcases le_total x c with xc|cx
    · exact ll x ⟨hx.1,xc⟩
    · exact (rr x ⟨cx,hx.2⟩).trans (ll c (right_mem_Icc.mpr l.ordered))

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [CStarRing A] [StarModule ℝ A]
  {X Y G : ℝ → A} {p q v : ℝ → ℝ} {Z : A} {x : ℝ}

theorem star_derivative (h : HasDerivAt X Z x) : HasDerivAt (fun t => star (X t)) (star Z) x := by
  apply hasDerivAt_iff_isLittleO.mpr; apply isLittleO_iff.mpr; intro r hr
  filter_upwards [isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp h) hr] with y hy
  rw [← norm_star (X y-X x-(y-x) • Z),star_sub,star_sub,star_smul,star_trivial (y-x)] at hy
  exact hy

/-- Initial value problem; unitarity and a product formula are *not*
included among the assumptions on rival solutions. -/
@[expose] def Evolution (D : ℝ → B) (G : ℝ → A) (v : ℝ → ℝ) (a b : ℝ) (X : ℝ → A) (p : ℝ → ℝ) :=
  X a = 1 ∧ p a = 0 ∧ ContinuousOn X (Icc a b) ∧ ContinuousOn p (Icc a b) ∧
    ∀ t ∈ Ioo a b, ContinuousAt D t → HasDerivAt X (G t*X t) t ∧ HasDerivAt p (v t) t

theorem Evolution.unique (h : Evolution D G v a b X p) (k : Evolution D G v a b Y q)
    (pieces : Pieces D a b) (sk : ∀ t ∈ Ioo a b, star (G t) = -G t) (unit : ∀ t ∈ Icc a b, X t ∈ unitary A) :
    EqOn Y X (Icc a b) ∧ EqOn q p (Icc a b) := by
  obtain ⟨x0,p0,cx,cp,dx⟩ := h; obtain ⟨y0,q0,cy,cq,dy⟩ := k
  have flow := pieces.constant (cx.star.mul cy) (by
    intro t ht ct
    have d := (star_derivative (dx t ht ct).1).mul (dy t ht ct).1
    rw [star_mul,sk t ht] at d
    simp only [mul_neg,neg_mul,mul_assoc,neg_add_cancel] at d; exact d)
  have cost := pieces.constant (cq.sub cp) (by
    intro t ht ct; simpa only [sub_self] using (dy t ht ct).2.sub (dx t ht ct).2)
  constructor
  · intro t ht
    have d : star (X t)*Y t = star (X a)*Y a := flow t ht; rw [x0,y0,star_one,one_mul] at d
    rw [← one_mul (Y t),← (unit t ht).2,mul_assoc,d,mul_one]
  · intro t ht; have d : q t-p t = q a-p a := cost t ht; rw [q0,p0,sub_self] at d
    exact sub_eq_zero.mp d

#print axioms Pieces.constant
#print axioms star_derivative
#print axioms Evolution.unique
end Drive
end RTwo
