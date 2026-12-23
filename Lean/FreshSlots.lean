module

public import MemoryPermutation

public section
namespace RTwo
namespace Memory
open Symm Response
variable {I T : Type*} [DecidableEq T] [AddGroup I]

/-- On a finite cyclic alphabet this adds the recorded bin index to
just one cell. It is a permutation also off the initial all-zero state. -/
@[expose] def tick (k : T) (y : I) : Equiv.Perm (T → I) where
  toFun x := Function.update x k (y + x k)
  invFun x := Function.update x k (-y + x k)
  left_inv x := by simp [Function.update_idem]
  right_inv x := by simp [Function.update_idem]

theorem prev_hit (k : T) (x : T → I) : (tick k (x k)).symm x = Function.update x k 0 := by
  change Function.update x k (-(x k)+x k) = _; rw [neg_add_cancel]

theorem prev_miss (k : T) (x : T → I) {y : I} (h : y ≠ x k) : (tick k y).symm x k ≠ 0 := by
  change Function.update x k (-y+x k) k ≠ 0
  rw [Function.update_self]; exact fun e => h (neg_add_eq_zero.mp e)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [DecidableEq I] [Fintype I] {K : Op H}

@[expose] noncomputable def slice (K : Op H) (f : ℝ → I) (i : I) := calcReal K (fun t => if f t = i then 1 else 0)

omit [AddGroup I] [Fintype I] in
theorem slice_sum (hk : star K = K) (f : ℝ → I) (i : I) :
    slice K f i = ∑ t : ↥(bins K), if f t.val = i then bin K t.val else 0 := by
  rw [slice,Lines.test_lines hk (Finset.Subset.refl _)]
  change (∑ t : ↥(bins K), (if f t.val = i then (1:ℝ) else 0) • bin K t.val) = _
  apply Finset.sum_congr rfl; intro j _; split <;> simp

omit [AddGroup I] in
theorem sharp_bins (hk : star K = K) (f : ℝ → I) : Resolution (slice K f) := by
  constructor
  · simp only [slice_sum hk]; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]; exact bins_full hk
  · intro i; exact calc_self hk _
  · intro i; rw [slice,calc_mul hk]; congr 1; funext t; split <;> simp
  · intro i j ne; rw [slice,slice,calc_mul hk,← calc_zero hk]; congr 1; funext t
    by_cases h : f t = i <;> simp [h,ne]

#print axioms prev_hit
#print axioms prev_miss
#print axioms sharp_bins
end Memory
end RTwo
