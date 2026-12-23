module

public import CARRoughRaw
public import NetFlow

public section
namespace RTwo
namespace Columns
open ROne
variable {A : Type*} [NormedAddCommGroup A] {Y : ℕ → A}

/-- Retain the entire infinite remainder at the full component radius.
A single folding is used at all stopping scales. -/
@[expose] noncomputable def foldAt (w : ℕ) (Y : ℕ → A) (r : ℕ) :=
  if r = w then ∑' n, Y (n+w) else Y r

theorem fold_total (w : ℕ) (h : Summable Y) :
    ∑ r ∈ Finset.range (w+1), foldAt w Y r = ∑' n, Y n := by
  rw [Finset.sum_range_succ,← h.sum_add_tsum_nat_add w]
  have a : ∀ r ∈ Finset.range w, foldAt w Y r = Y r := fun r hr =>
    ite_eq_right (Finset.mem_range.mp hr).ne
  rw [Finset.sum_congr rfl a,foldAt,ite_eq_left rfl]

theorem fold_tail (w k : ℕ) (h : Summable Y) (le : k ≤ w) :
    ∑ r ∈ Finset.range (w+1) with k ≤ r, foldAt w Y r = ∑' n, Y (n+k) := by
  have a : (Finset.range (w+1)).filter (fun r => ¬ k ≤ r) = Finset.range k := by
    ext r; rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]; omega
  have b : ∀ r ∈ Finset.range k, foldAt w Y r = Y r := fun r hr =>
    ite_eq_right ((Finset.mem_range.mp hr).trans_le le).ne
  have f := Finset.sum_filter_add_sum_filter_not (Finset.range (w+1)) (fun r => k ≤ r) (foldAt w Y)
  rw [a,Finset.sum_congr rfl b,fold_total w h,← h.sum_add_tsum_nat_add k,add_comm] at f
  exact add_left_cancel f

theorem fold_bound (w k : ℕ) (h : Summable (fun r => ‖Y r‖)) :
    ∑ r ∈ Finset.range (w+1) with k ≤ r, ‖foldAt w Y r‖ ≤ ∑' n, ‖Y (n+k)‖ := by
  by_cases le : k ≤ w
  · rw [← fold_tail w k h le]; apply Finset.sum_le_sum; intro r _
    rw [foldAt,foldAt]; split
    · exact norm_tsum_le_tsum_norm (f:=fun t => Y (t+w)) ((summable_nat_add_iff w (f:=fun t => ‖Y t‖)).mpr h)
    · exact le_rfl
  · have a : (Finset.range (w+1)).filter (fun r => k ≤ r) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem; intro r hr
      rw [Finset.mem_filter,Finset.mem_range] at hr; omega
    rw [a,Finset.sum_empty]; exact tsum_nonneg (fun _ => norm_nonneg _)

#print axioms fold_total
#print axioms fold_tail
#print axioms fold_bound
end Columns
end RTwo
