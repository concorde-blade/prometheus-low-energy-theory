module

public import GridSupport

public section
namespace RTwo
namespace PulseGrid
open ROne

theorem radial_sum (n N j : ℕ) (hj : j < N) (f : ℝ → ℝ) (pos : ∀ t, 0 ≤ f t) :
    (∑ k ∈ Finset.range N, f |gap n j k|) ≤ 2 * ∑ k ∈ Finset.range N, f (k/n) := by
  have left : (∑ k ∈ Finset.range (j+1), f |gap n j k|) ≤ ∑ k ∈ Finset.range N, f (k/n) := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show j+1 ≤ N from hj)) (fun _ _ _ => pos _))
    rw [← Finset.sum_range_reflect (fun k : ℕ => f (k/n)) (j+1)]
    apply Finset.sum_le_sum; intro k hk
    have h : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel,Nat.cast_sub h,gap,abs_of_nonneg (div_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr h)) (Nat.cast_nonneg _))]
  have right : (∑ k ∈ Finset.Ico (j+1) N, f |gap n j k|) ≤ ∑ k ∈ Finset.range N, f (k/n) := by
    have sub : Finset.Ico (j+1) N ⊆ Finset.Ico j N := by
      intro k hk; exact Finset.mem_Ico.mpr ⟨(Nat.le_succ j).trans (Finset.mem_Ico.mp hk).1,(Finset.mem_Ico.mp hk).2⟩
    apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => pos _)).trans
    rw [Finset.sum_Ico_eq_sum_range]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N j))
      (fun _ _ _ => pos _))
    apply Finset.sum_le_sum; intro k _
    rw [gap,Nat.cast_add,show (j:ℝ)-(j+k) = -k by ring,neg_div,abs_neg,abs_of_nonneg (by positivity)]
  rw [Finset.sum_Ico_eq_sub _ (show j+1 ≤ N from hj)] at right
  linarith only [left,right]

@[expose] noncomputable def envelope (δ t : ℝ) := (1+t) * Real.exp (-(δ*Real.sqrt t))

theorem envelope_pos {t : ℝ} (ht : 0 ≤ t) (δ : ℝ) : 0 ≤ envelope δ t := by unfold envelope; positivity

theorem envelope_block {n : ℕ} (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) (r : ℕ) :
    (∑ k ∈ Finset.range n, envelope δ (((r*n+k:ℕ):ℝ)/n)) ≤
      2*n*(((r:ℝ)+1)^1 * Real.exp (-(δ*Real.sqrt r))) := by
  have np : (0:ℝ) < n := by positivity
  have z (k : ℕ) (hk : k ∈ Finset.range n) : envelope δ (((r*n+k:ℕ):ℝ)/n) ≤
      (2*((r:ℝ)+1)) * Real.exp (-(δ*Real.sqrt r)) := by
    have a : (k:ℝ) < n := Nat.cast_lt.mpr (Finset.mem_range.mp hk)
    have lo : (r:ℝ) ≤ ((r*n+k:ℕ):ℝ)/n := by
      rw [le_div_iff₀ np,Nat.cast_add,Nat.cast_mul]; exact le_add_of_nonneg_right (by positivity)
    have hi : ((r*n+k:ℕ):ℝ)/n ≤ (r:ℝ)+1 := by
      rw [div_le_iff₀ np,Nat.cast_add,Nat.cast_mul]; linarith only [a]
    unfold envelope
    exact mul_le_mul (by linarith only [hi,Nat.cast_nonneg (α:=ℝ) r])
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt lo) hd.le)))
      (by positivity) (by positivity)
  apply (Finset.sum_le_sum z).trans
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,pow_one]; exact le_of_eq (by ring)

theorem envelope_sum {n : ℕ} (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) (m : ℕ) :
    (∑ k ∈ Finset.range (m*n), envelope δ (k/n)) ≤
      2*n*∑ r ∈ Finset.range m, ((r:ℝ)+1)^1 * Real.exp (-(δ*Real.sqrt r)) := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,Finset.sum_range_succ,mul_add]
    exact add_le_add ih (envelope_block hn hd r)

theorem envelope_row {n j : ℕ} (hn : 0 < n) (hj : j < length n) {δ : ℝ} (hd : 0 < δ) :
    (∑ k ∈ Finset.range (length n), envelope δ |gap n j k|) ≤ 4*n*budget 1 δ := by
  have eq : length n = 2*n*n := by unfold length; ring
  have h := radial_sum n (length n) j hj (fun t => envelope δ |t|) (fun _ => envelope_pos (abs_nonneg _) _)
  have ep (k : ℕ) : |(k:ℝ)/n| = (k:ℝ)/n := abs_of_nonneg (by positivity)
  simp only [abs_abs,ep] at h
  rw [eq] at h ⊢
  have z := (envelope_sum hn hd (2*n)).trans
    (mul_le_mul_of_nonneg_left (sum_price 1 (2*n) hd) (by positivity))
  linarith only [h,z]

#print axioms radial_sum
#print axioms envelope_row
end PulseGrid
end RTwo
