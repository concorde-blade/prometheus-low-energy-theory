module

public import DriveRate

public section
namespace RTwo
namespace Drive
open Set NormedSpace
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
  {G : ℝ → A} {v : ℝ → ℝ} {a b r x y u q : ℝ} {U T : A} {X : ℝ → A} {p : ℝ → ℝ}

/-- Prefix integrals, all coupled to the same scalar cost. -/
@[expose] def Track (G : ℝ → A) (v : ℝ → ℝ) (a b : ℝ) (X : ℝ → A) (p : ℝ → ℝ) :=
  ∀ t ∈ Icc a b, Integral G v a t (X t) (p t)

theorem Tiles.bound (h : Tiles G v r a b U u) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Ioo a b, ‖G t‖ ≤ C ∧ |v t| ≤ C := by
  induction h with
  | @slab a b Y s _ _ near =>
    refine ⟨max 0 (max (‖Y‖+r) (|s|+r)),le_max_left _ _,?_⟩
    intro t ht
    have z := near t ht
    have m := norm_sub_le_of_le (le_refl ‖Y‖) z.1
    have n := norm_sub_le_of_le (le_refl ‖s‖) (show ‖s-v t‖ ≤ r from z.2)
    rw [sub_sub_cancel] at m n
    exact ⟨m.trans ((le_max_left _ _).trans (le_max_right _ _)),n.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  | @join a c b _ _ _ _ _ _ il ir =>
    obtain ⟨L,l,f⟩ := il; obtain ⟨R,_,g⟩ := ir
    let C := max (max L R) (max ‖G c‖ |v c|)
    have lc : L ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have rc : R ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    refine ⟨C,l.trans lc,?_⟩
    intro t ht; rcases lt_trichotomy t c with h|h|h
    · exact ⟨(f t ⟨ht.1,h⟩).1.trans lc,(f t ⟨ht.1,h⟩).2.trans lc⟩
    · subst t; exact ⟨(le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩
    · exact ⟨(g t ⟨h,ht.2⟩).1.trans rc,(g t ⟨h,ht.2⟩).2.trans rc⟩

variable [CompleteSpace A] [CStarRing A] [StarModule ℝ A] [Nontrivial A]

theorem Integral.path (h : Integral G v a b U u) : ∃ X p, Track G v a b X p ∧ X b = U ∧ p b = u := by
  have w (t : ℝ) (ht : t ∈ Icc a b) : ∃ V s, Integral G v a t V s := by
    obtain ⟨V,_,s,_,hv,_⟩ := h.cut ht.1 ht.2; exact ⟨V,s,hv⟩
  choose! X p f using w
  exact ⟨X,p,f,(f b (right_mem_Icc.mpr h.ordered)).unique h⟩

theorem Track.initial (f : Track G v a b X p) (ab : a ≤ b) : X a = 1 ∧ p a = 0 :=
  (f a (left_mem_Icc.mpr ab)).unique (start _ _ _)

theorem Track.advance (f : Track G v a b X p) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (xy : x ≤ y)
    (sk : star T = -T) (near : ∀ t ∈ Ioo x y, ‖T-G t‖ ≤ r ∧ |q-v t| ≤ r) :
    ‖X y-exp ((y-x) • T)*X x‖ ≤ r*(y-x) ∧ ‖p y-p x-(y-x)*q‖ ≤ r*(y-x) := by
  have l := f x hx
  obtain ⟨V,W,s,z,iv,iw,e,k⟩ := (f y hy).cut hx.1 xy
  obtain ⟨rfl,rfl⟩ := l.unique iv
  have m := iw.approx (Tiles.slab xy sk near)
  simp only [Prod.dist_eq,max_le_iff] at m; simp only [dist_eq_norm] at m
  constructor
  · rw [e,← sub_mul]
    exact (norm_mul_le _ _).trans (by rw [CStarRing.norm_of_mem_unitary l.unit,mul_one]; exact m.1)
  · rw [k,add_sub_cancel_left]; exact m.2

theorem Track.local_estimate (f : Track G v a b X p) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (sk : star T = -T) (near : ∀ t ∈ Ioo (min x y) (max x y), ‖T-G t‖ ≤ r ∧ |q-v t| ≤ r) :
    ‖X y-exp ((y-x) • T)*X x‖ ≤ r*‖y-x‖ ∧ ‖p y-p x-(y-x)*q‖ ≤ r*‖y-x‖ := by
  rcases le_total x y with xy|yx
  · rw [min_eq_left xy,max_eq_right xy] at near
    rw [Real.norm_of_nonneg (sub_nonneg.mpr xy)]; exact f.advance hx hy xy sk near
  rw [min_eq_right yx,max_eq_left yx] at near
  have z := f.advance hy hx yx sk near
  rw [norm_sub_rev y x,Real.norm_of_nonneg (sub_nonneg.mpr yx)]
  have inv : exp ((y-x) • T)*exp ((x-y) • T) = 1 := by rw [← join_exp T y x y,sub_self,zero_smul,exp_zero]
  constructor
  · have w := norm_mul_le (exp ((y-x) • T)) (X x-exp ((x-y) • T)*X y)
    rw [mul_sub,← mul_assoc,inv,one_mul,flow_norm sk,one_mul] at w
    rw [norm_sub_rev]; exact w.trans z.1
  · rw [show p y-p x-(y-x)*q = -(p x-p y-(x-y)*q) by ring,norm_neg]; exact z.2

#print axioms Tiles.bound
#print axioms Integral.path
#print axioms Track.local_estimate
end Drive
end RTwo
