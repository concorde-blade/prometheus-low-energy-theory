module

public import PieceMotion
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

public section
namespace RTwo
namespace Chrono
open Set Drive Filter Topology
variable {B E : Type*} [NormedAddCommGroup B] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : ℝ → B} {a b : ℝ} {p : ℝ → ℝ} {X : ℝ → E}

theorem rises (h : Pieces D a b) (c : ContinuousOn p (Icc a b))
    (d : ∀ t ∈ Ioo a b, ContinuousAt D t → ∃ y, HasDerivAt p y t ∧ 0 ≤ y) : p a ≤ p b := by
  induction h with
  | @part a b ab f u e =>
    have w (x) (hx : x ∈ interior (Icc a b)) : ∃ y, HasDerivAt p y x ∧ 0 ≤ y := by
      rw [interior_Icc] at hx
      have mem := Ioo_mem_nhds hx.1 hx.2
      exact d x hx ((u.continuousAt (Filter.mem_of_superset mem Ioo_subset_Icc_self)).congr
        (Filter.eventuallyEq_of_mem mem (fun _ ht => e ht)))
    have m := monotoneOn_of_deriv_nonneg (convex_Icc a b) c
      (fun t ht => (w t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun t ht => (w t ht).choose_spec.1.deriv.symm ▸ (w t ht).choose_spec.2)
    exact m (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
  | join l r il ir =>
    exact (il (c.mono (Icc_subset_Icc le_rfl r.ordered))
      (fun s hs => d s ⟨hs.1,hs.2.trans_le r.ordered⟩)).trans
      (ir (c.mono (Icc_subset_Icc l.ordered le_rfl)) (fun s hs => d s ⟨l.ordered.trans_lt hs.1,hs.2⟩))

theorem variation (h : Pieces D a b) (cx : ContinuousOn X (Icc a b)) (c : ContinuousOn p (Icc a b))
    (d : ∀ t ∈ Ioo a b, ContinuousAt D t → ∃ v y, HasDerivAt X v t ∧ HasDerivAt p y t ∧ ‖v‖ ≤ y) :
    ‖X b-X a‖ ≤ p b-p a := by
  obtain ⟨g,ng,eg⟩ := exists_dual_vector'' ℝ (X b-X a)
  have m := rises h (c.sub (g.continuous.comp_continuousOn cx)) (by
    intro t ht ct
    obtain ⟨v,y,dx,dp,le⟩ := d t ht ct
    refine ⟨_,dp.sub (g.hasFDerivAt.comp_hasDerivAt t dx),sub_nonneg.mpr ?_⟩
    apply (le_abs_self _).trans; rw [← Real.norm_eq_abs]
    exact (g.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) ng).trans le))
  have eq : g (X b-X a) = ‖X b-X a‖ := eg
  rw [map_sub] at eq
  change p a-g (X a) ≤ p b-g (X b) at m
  linarith only [eq,m]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
  [CompleteSpace A] [CStarRing A] [StarModule ℝ A] [Nontrivial A]
  {U Z : ℝ → A} {f : B → A}

/-- Inhomogeneous comparison with all noncommuting transport removed. -/
theorem comparison (h : Pieces D a b) (cf : Continuous f)
    (sk : ∀ t ∈ Ioo a b, star (f (D t)) = -f (D t)) (u : Path D (fun t => f (D t)) a b U)
    (cz : ContinuousOn Z (Icc a b)) (c : ContinuousOn p (Icc a b))
    (d : ∀ t ∈ Ioo a b, ContinuousAt D t → ∃ v y,
      HasDerivAt Z v t ∧ HasDerivAt p y t ∧ ‖v-bracket (f (D t)) (Z t)‖ ≤ y) :
    ‖Z b-act (U b) (Z a)‖ ≤ p b-p a := by
  have un := Path.unit h cf sk u
  have ub := un b (right_mem_Icc.mpr h.ordered)
  have m := variation h (pull_cont u.2.1 cz) c (by
    intro t ht ct
    obtain ⟨v,y,dz,dp,le⟩ := d t ht ct
    exact ⟨_,_,pull_deriv (u.2.2 t ht ct) (sk t ht) b dz,dp,
      (pull_bound ub (un t (Ioo_subset_Icc_self ht)) _).trans le⟩)
  rw [pull_left u.1,pull_right ub] at m; exact m

#print axioms rises
#print axioms variation
#print axioms comparison
end Chrono
end RTwo
