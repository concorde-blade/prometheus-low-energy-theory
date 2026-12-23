module

public import PieceMass

public section
namespace RTwo
namespace Chrono
open Set Drive ROne
variable {J A : Type*} [Fintype J] [DecidableEq J] [NormedRing A]
  {F : ℝ → Finset J → A} {Z : ℝ → A} {a b : ℝ} {T : Finset (Finset J)}
  {W S : Finset J} {x : A} {G : Geometry J A} {w : Weight} {i : J} {r : ℕ}

theorem omitted (E : Finset J → A) (z : A) (T : Finset (Finset J)) :
    ‖bracket (total T E) z - bracket (total Finset.univ E) z‖ ≤
      ∑ X ∈ Finset.univ \ T, ‖bracket z (E X)‖ := by
  have e : bracket (total T E) z - bracket (total Finset.univ E) z =
      bracket z (∑ X ∈ Finset.univ \ T, E X) := by
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ T)]; unfold total bracket; noncomm_ring
  rw [e,bracket_sum]; exact norm_sum_le _ _

variable [NormedAlgebra ℝ A] [StarRing A] [CompleteSpace A] [CStarRing A] [StarModule ℝ A]
  [Nontrivial A] {U V : ℝ → A}

theorem truncation (h : Pieces F a b) (sk : ∀ s ∈ Ioo a b, ∀ X, star (F s X) = -F s X)
    (c : ContinuousOn Z (Icc a b))
    (d : ∀ s ∈ Ioo a b, ContinuousAt F s → HasDerivAt Z (bracket (total T (F s)) (Z s)) s)
    (u : Path F (fun s => total Finset.univ (F s)) a b U) :
    ‖Z b-act (U b) (Z a)‖ ≤ ∑ X ∈ Finset.univ \ T, paid F Z a b X := by
  let p := fun t => ∑ X ∈ Finset.univ \ T, paid F Z a t X
  have cp : ContinuousOn p (Icc a b) := continuousOn_finsetSum _ (fun X _ => paid_cont h c X)
  have m := comparison h (total_cont Finset.univ) (fun s hs => skew_total _ (sk s hs) _) u c cp (by
    intro t ht ct
    have w : HasDerivAt p (∑ X ∈ Finset.univ \ T, spend F Z t X) t :=
      HasDerivAt.fun_sum (A:=fun X s => paid F Z a s X) (A':=spend F Z t)
        (fun X _ => paid_deriv h c ht ct X)
    exact ⟨_,_,d t ht ct,w,omitted (F t) (Z t) T⟩)
  simpa only [p,paid_zero,Pi.zero_apply,Finset.sum_const_zero,sub_zero] using m

/-- A center need not lie in the initial set; its charge pays the exact
initial weighted radius. This also works for pseudometrics. -/
theorem radial (h : Pieces F a b) (sk : ∀ s ∈ Ioo a b, ∀ X, star (F s X) = -F s X)
    (sep : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ∀ Y X, Disjoint Y X → Commute (F s X) (F t Y))
    (start : ∀ t ∈ Ioo a b, ∀ Y, Disjoint S Y → Commute x (F t Y))
    (u : Path F (fun s => total Finset.univ (F s)) a b U)
    (q : Path F (fun s => total (allowed W) (F s)) a b V)
    {v : (Finset J → A) → ℝ} (cv : Continuous v)
    (fee : ∀ t ∈ Ioo a b, LRprice G w (F t) (v (F t))) (cover : ball G i r ⊆ W) :
    ‖act (U b) x - act (V b) x‖ ≤ ‖x‖*lrCharge G w i S*Real.exp (2*(∫ s in a..b, v (F s))) / w.val r := by
  let Z := fun s => act (V s) x
  have init : Z a = x := by simp [Z,act,q.1]
  have c : ContinuousOn Z (Icc a b) := (q.2.1.mul continuousOn_const).mul q.2.1.star
  have d (s) (hs : s ∈ Ioo a b) (ct : ContinuousAt F s) :
      HasDerivAt Z (bracket (total (allowed W) (F s)) (Z s)) s :=
    act_deriv (q.2.2 s hs ct) (skew_total _ (sk s hs) _) x
  have m := accumulated h sk c d sep (S:=S) (by rw [init]; exact start) cv fee i
  have z := truncation h sk c d u
  rw [init] at m z
  have l := boundary_mass cover (paid_pos F Z h.ordered) w Finset.univ
  have full : allowed (Finset.univ : Finset J) = Finset.univ := by ext; simp [allowed]
  rw [full] at l
  rw [norm_sub_rev]; exact z.trans (l.trans (div_le_div_of_nonneg_right m (w.pos _).le))

#print axioms omitted
#print axioms truncation
#print axioms radial
end Chrono
end RTwo
