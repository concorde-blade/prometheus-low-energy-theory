module

public import PieceBudget

public section
namespace RTwo
namespace Chrono
open ROne Set Drive
variable {J A : Type*} [Fintype J] [DecidableEq J] [NormedRing A]
  {F : ℝ → Finset J → A} {Z : ℝ → A} {a b t : ℝ} {T : Finset (Finset J)} {Y S : Finset J} {x y : A}

@[expose] def total (T : Finset (Finset J)) (E : Finset J → A) := ∑ X ∈ T, E X

omit [DecidableEq J] [Fintype J] in
theorem total_cont (T : Finset (Finset J)) : Continuous (total T (A:=A)) := by unfold total; fun_prop

omit [Fintype J] in
theorem touch_identity (E : Finset J → A) (z : A)
    (sep : ∀ X, Disjoint Y X → Commute (E X) y) :
    bracket (bracket (total T E) z) y - bracket (total (T.filter (Disjoint Y)) E) (bracket z y) =
    -bracket (∑ X ∈ T with ¬Disjoint Y X, bracket z (E X)) y := by
  have h : Commute (total (T.filter (Disjoint Y)) E) y :=
    Commute.sum_left _ _ _ (fun X hx => sep X (Finset.mem_filter.mp hx).2)
  have f := bracket_swap h z (total T E)
  have p : total T E - total (T.filter (Disjoint Y)) E = ∑ X ∈ T with ¬Disjoint Y X, E X :=
    sub_eq_iff_eq_add'.mpr (Finset.sum_filter_add_sum_filter_not T (Disjoint Y) E).symm
  rw [p,bracket_sum] at f
  rw [← f]; unfold bracket; noncomm_ring

theorem source_bound (E : Finset J → A) (z : A) (T : Finset (Finset J))
    (sep : ∀ X, Disjoint Y X → Commute (E X) y) :
    ‖bracket (bracket (total T E) z) y - bracket (total (T.filter (Disjoint Y)) E) (bracket z y)‖ ≤
    2*‖y‖ * touchMass (fun X => ‖bracket z (E X)‖) Y := by
  rw [touch_identity E z sep,norm_neg]
  apply (bracket_cost _ _).trans; apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.subset_univ T))
    (fun _ _ _ => norm_nonneg _)

variable [NormedAlgebra ℝ A] [StarRing A] [CompleteSpace A] [CStarRing A] [StarModule ℝ A] [Nontrivial A]

/-- The test y is frozen at the final time. Nonincident generators are
removed by their own chronological propagator, not by deleting derivatives. -/
theorem test_bound (h : Pieces F a b) (sk : ∀ s ∈ Ioo a b, ∀ X, star (F s X) = -F s X)
    (c : ContinuousOn Z (Icc a b))
    (d : ∀ s ∈ Ioo a b, ContinuousAt F s → HasDerivAt Z (bracket (total T (F s)) (Z s)) s)
    (sep : ∀ s ∈ Ioo a b, ∀ X, Disjoint Y X → Commute (F s X) y) :
    ‖bracket (Z b) y‖ ≤ ‖bracket (Z a) y‖ + 2*‖y‖ * touchMass (paid F Z a b) Y := by
  let L := T.filter (Disjoint Y)
  have sl (s) (hs : s ∈ Ioo a b) : star (total L (F s)) = -total L (F s) := skew_total _ (sk s hs) _
  obtain ⟨U,u,un,_⟩ := construct h (total_cont L) sl
  let p := fun t => 2*‖y‖ * touchMass (paid F Z a t) Y
  have cp : ContinuousOn p (Icc a b) := continuousOn_const.mul
    (continuousOn_finsetSum _ (fun X _ => paid_cont h c X))
  have cz : ContinuousOn (fun t => bracket (Z t) y) (Icc a b) :=
    (c.mul continuousOn_const).sub (continuousOn_const.mul c)
  have m := comparison h (total_cont L) sl u cz cp (by
    intro t ht ct
    have e := d t ht ct
    have w : HasDerivAt p (2*‖y‖*touchMass (spend F Z t) Y) t :=
      (HasDerivAt.fun_sum (u:=Finset.univ.filter (fun X => ¬Disjoint Y X))
        (A:=fun X s => paid F Z a s X) (A':=spend F Z t) (fun X _ => paid_deriv h c ht ct X)).const_mul _
    exact ⟨_,_,(e.mul_const y).sub (e.const_mul y),w,source_bound (F t) (Z t) T (sep t ht)⟩)
  have za : p a = 0 := by simp [p,paid_zero,touchMass]
  rw [za,sub_zero] at m
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add m (act_bound (un b (right_mem_Icc.mpr h.ordered)) _)).trans_eq (add_comm _ _))

/-- A separate cumulative cost is kept for every term, even outside T. -/
theorem instant (h : Pieces F a b) (sk : ∀ s ∈ Ioo a b, ∀ X, star (F s X) = -F s X)
    (c : ContinuousOn Z (Icc a b))
    (d : ∀ s ∈ Ioo a b, ContinuousAt F s → HasDerivAt Z (bracket (total T (F s)) (Z s)) s)
    (sep : ∀ s ∈ Ioo a b, ∀ r ∈ Ioo a b, ∀ Y X, Disjoint Y X → Commute (F s X) (F r Y))
    (start : ∀ r ∈ Ioo a b, ∀ Y, Disjoint S Y → Commute (Z a) (F r Y))
    (ht : t ∈ Ioo a b) (Y : Finset J) :
    spend F Z t Y ≤ probeSource (F t) S (Z a) Y + 2*‖F t Y‖ * touchMass (paid F Z a t) Y := by
  have lt := left_pieces h (Ioo_subset_Icc_self ht)
  have sub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo le_rfl ht.2.le
  have q := test_bound (T:=T) (Y:=Y) lt (fun s hs => sk s (sub hs)) (c.mono (Icc_subset_Icc le_rfl ht.2.le))
    (fun s hs => d s (sub hs)) (fun s hs => sep s (sub hs) t ht Y)
  apply q.trans; apply add_le_add_left
  unfold probeSource; split
  · next h => rw [bracket,(start t ht Y h).eq,sub_self,norm_zero]
  · exact (bracket_cost _ _).trans_eq (by ring)

#print axioms touch_identity
#print axioms test_bound
#print axioms instant
end Chrono
end RTwo
