module

public import PieceLoss
public import PieceDepth

public section
namespace RTwo
namespace Chrono
open Set Drive ROne
variable {J A : Type*} [Fintype J] [DecidableEq J] [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
  [CompleteSpace A] [CStarRing A] [StarModule ℝ A] [Nontrivial A]
  {F : ℝ → Finset J → A} {a b : ℝ} {T : Finset (Finset J)} {x : A} {U V : ℝ → A}
  {S W : Finset J} {G : Geometry J A} {r : ℕ}

omit [DecidableEq J] in
theorem constant_orbit (h : Pieces F a b) (sk : ∀ s ∈ Ioo a b, ∀ X, star (F s X) = -F s X)
    (start : ∀ t ∈ Ioo a b, ∀ Y, Commute x (F t Y)) (u : Path F (fun s => total T (F s)) a b U) :
    act (U b) x = x := by
  have m := comparison h (total_cont T) (fun s hs => skew_total _ (sk s hs) _) u
    (Z:=fun _ => x) continuousOn_const (p:=fun _ => 0) continuousOn_const (by
      intro s hs _
      have c : Commute x (total T (F s)) := Commute.sum_right _ _ _ (fun X _ => start s hs X)
      exact ⟨0,0,hasDerivAt_const s x,hasDerivAt_const s (0:ℝ),by simp [bracket,c.eq]⟩)
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (m.trans_eq (sub_self _)))).symm

/-- The finite support S need not be connected or of bounded diameter.
Only the original price is integrated. The contraction of the auxiliary
metric is used in a nonnegative scalar estimate, never for supports. -/
theorem neighborhood (h : Pieces F a b) (sk : ∀ s ∈ Ioo a b, ∀ X, star (F s X) = -F s X)
    (sep : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ∀ Y X, Disjoint Y X → Commute (F s X) (F t Y))
    (start : ∀ t ∈ Ioo a b, ∀ Y, Disjoint S Y → Commute x (F t Y))
    (u : Path F (fun s => total Finset.univ (F s)) a b U)
    (q : Path F (fun s => total (allowed W) (F s)) a b V)
    (cover : ∀ j ∈ S, ball G j r ⊆ W) (w : Weight) :
    ‖act (U b) x - act (V b) x‖ ≤ ‖x‖ * S.card * Real.exp (2*(∫ s in a..b, price G w (F s))) / w.val r := by
  by_cases ne : S.Nonempty
  · obtain ⟨i,hi⟩ := ne
    have e := radial h sk sep start u q (price_cont G w) (fun t _ => depth_price G w ⟨i,hi⟩ (F t))
      (depth_cover ⟨i,hi⟩ hi cover)
    rwa [depth_charge G w ⟨i,hi⟩ hi] at e
  · have c := fun t ht Y => start t ht Y (by rw [Finset.not_nonempty_iff_eq_empty.mp ne]; simp)
    rw [constant_orbit h sk c u,constant_orbit h sk c q,sub_self,norm_zero]
    exact div_nonneg (by positivity) (w.pos _).le

/-- S5, including existence, both actual initial value problems, and the
same full and restricted paths for all eligible (possibly odd) operators.
The numerical factor here is one, hence also implies the stated two. -/
theorem piecewise_lr (h : Pieces F a b) (sk : ∀ s ∈ Ioo a b, ∀ X, star (F s X) = -F s X)
    (sep : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ∀ Y X, Disjoint Y X → Commute (F s X) (F t Y))
    (G : Geometry J A) (W : Finset J) :
    ∃ U V, Path F (fun s => total Finset.univ (F s)) a b U ∧ Path F (fun s => total (allowed W) (F s)) a b V ∧
      (∀ t ∈ Icc a b, U t ∈ unitary A ∧ V t ∈ unitary A) ∧
      (∀ X, Path F (fun s => total Finset.univ (F s)) a b X → EqOn X U (Icc a b)) ∧
      (∀ Y, Path F (fun s => total (allowed W) (F s)) a b Y → EqOn Y V (Icc a b)) ∧
      ∀ (S : Finset J) (r : ℕ) (x : A), (∀ j ∈ S, ball G j r ⊆ W) →
        (∀ t ∈ Ioo a b, ∀ Y, Disjoint S Y → Commute x (F t Y)) →
        ∀ {μ ξ : ℝ} (hm : 0 ≤ μ) (hx : 0 < ξ) (one : ξ ≤ 1),
        let I := ∫ s in a..b, price G (s4 hm hx one) (F s)
        ‖act (U b) x - act (V b) x‖ ≤ S.card * ‖x‖ * Real.exp (2*I - μ*(r:ℝ)^ξ) := by
  obtain ⟨U,u,uu,eu⟩ := construct h (total_cont Finset.univ) (fun t ht => skew_total _ (sk t ht) _)
  obtain ⟨V,v,uv,ev⟩ := construct h (total_cont (allowed W)) (fun t ht => skew_total _ (sk t ht) _)
  refine ⟨U,V,u,v,fun t ht => ⟨uu t ht,uv t ht⟩,eu,ev,?_⟩
  intro S r x cover start μ ξ hm hx one
  apply (neighborhood h sk sep start u v cover (s4 hm hx one)).trans_eq
  dsimp only [s4]; rw [Real.exp_sub,mul_div_assoc,mul_comm ‖x‖]

#print axioms constant_orbit
#print axioms neighborhood
#print axioms piecewise_lr
end Chrono
end RTwo
