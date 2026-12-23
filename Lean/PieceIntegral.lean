module

public import PieceMotion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public section
namespace RTwo
namespace Chrono
open Set Drive Filter Topology MeasureTheory intervalIntegral
variable {B E F : Type*} [NormedAddCommGroup B] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {D : ℝ → B} {X : ℝ → E} {a b t : ℝ}

theorem paired (h : Pieces D a b) (c : ContinuousOn X (Icc a b)) :
    Pieces (fun s => (D s,X s)) a b := by
  induction h with
  | part ab G w e =>
    exact .part ab (fun s => (G s,X s)) (w.prodMk c) (fun _ ht => Prod.ext (e ht) rfl)
  | join l r il ir =>
    exact (il (c.mono (Icc_subset_Icc le_rfl r.ordered))).join (ir (c.mono (Icc_subset_Icc l.ordered le_rfl)))

theorem integrable (h : Pieces D a b) : IntervalIntegrable D MeasureTheory.volume a b := by
  induction h with
  | part ab G w e =>
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ab]
    exact (w.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun e measurableSet_Ioo
  | join _ _ l r => exact l.trans r

variable [NormedSpace ℝ E] {Y : ℝ → E}

theorem primitive_cont (h : Pieces X a b) :
    ContinuousOn (fun s => ∫ r in a..s, X r) (Icc a b) := by
  have c := continuousOn_primitive_interval' (integrable h) (left_mem_uIcc (a:=a) (b:=b))
  rwa [uIcc_of_le h.ordered] at c

variable [CompleteSpace E]

theorem primitive_deriv (h : Pieces X a b) (ht : t ∈ Ioo a b) (c : ContinuousAt X t) :
    HasDerivAt (fun s => ∫ r in a..s, X r) (X t) t := by
  apply integral_hasDerivAt_right (integrable (left_pieces h (Ioo_subset_Icc_self ht))) _ c
  exact ⟨Ioo a b,Ioo_mem_nhds ht.1 ht.2,
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le h.ordered).mp (integrable h)).aestronglyMeasurable⟩

/-- No derivative is required at a jump of D, and the integrand may
have arbitrary point values there. -/
theorem fundamental (h : Pieces D a b) (c : ContinuousOn X (Icc a b))
    (d : ∀ s ∈ Ioo a b, ContinuousAt D s → HasDerivAt X (Y s) s)
    (iy : IntervalIntegrable Y MeasureTheory.volume a b) : (∫ s in a..b, Y s) = X b-X a := by
  induction h with
  | part ab G w e =>
    apply integral_eq_sub_of_hasDerivAt_of_le ab c _ iy
    intro x hx
    have mem := Ioo_mem_nhds hx.1 hx.2
    exact d x hx ((w.continuousAt (Filter.mem_of_superset mem Ioo_subset_Icc_self)).congr
      (Filter.eventuallyEq_of_mem mem (fun _ ht => e ht)))
  | @join a b t l r il ir =>
    have L := Icc_subset_Icc (le_refl a) r.ordered
    have R := Icc_subset_Icc l.ordered (le_refl b)
    have ab := l.ordered.trans r.ordered
    have left : IntervalIntegrable Y MeasureTheory.volume a t := iy.mono_set (by
      rw [uIcc_of_le l.ordered,uIcc_of_le ab]; exact L)
    have right : IntervalIntegrable Y MeasureTheory.volume t b := iy.mono_set (by
      rw [uIcc_of_le r.ordered,uIcc_of_le ab]; exact R)
    rw [← integral_add_adjacent_intervals left right,
      il (c.mono L) (fun s hs => d s ⟨hs.1,hs.2.trans_le r.ordered⟩) left,
      ir (c.mono R) (fun s hs => d s ⟨l.ordered.trans_lt hs.1,hs.2⟩) right]
    abel

#print axioms paired
#print axioms integrable
#print axioms primitive_deriv
#print axioms fundamental
end Chrono
end RTwo
