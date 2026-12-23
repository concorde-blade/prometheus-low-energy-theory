module

public import ResetWeights

public section
namespace RTwo
namespace Mixing
variable {X I J : Type*} [Fintype X] [Fintype I] [Fintype J]
  {m : X → I → J → ℝ} {d r : X → ℝ} {h q : J → ℝ} {p : I → ℝ}

theorem tangent_log {a b c w t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (support : 0 < w*t → 0 < a ∧ 0 < b) :
    w*t*(1+Real.log a + Real.log b + Real.log c - Real.log t) ≤ w*(a*b*c) := by
  rcases (mul_nonneg hw ht).eq_or_lt with h|h
  · rw [← h,zero_mul]; positivity
  obtain ⟨ap,bp⟩ := support h
  have tp : 0 < t := pos_of_mul_pos_right h hw
  have z := Real.log_le_sub_one_of_pos (show 0 < a*b*c/t by positivity)
  rw [Real.log_div (by positivity) tp.ne',Real.log_mul (by positivity) hc.ne',Real.log_mul ap.ne' bp.ne'] at z
  rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hw
  rw [mul_comm,← le_div_iff₀ tp]; linarith only [z]

theorem reference (b : Balanced m d h) (q : J → ℝ) (r : X → ℝ) :
    (∑ x, ∑ i, ∑ j, m x i j * (r x * q j * d x)) = (∑ x, r x) * ∑ j, h j*q j := by
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm,Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
  rw [← Finset.sum_mul,← b.2.2.2 x j]; ring

/-- The output reference q need not be normalized on the full Hilbert
space. Only its mass on the output corner is counted. -/
theorem cross_cost (b : Balanced m d h) (nn : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (qr : ∀ j, 0 ≤ q j) (rr : ∀ x, 0 ≤ r x) (qmass : ∑ j, h j*q j ≤ 1) (rmass : ∑ x, r x = 1)
    (support : ∀ x i j, 0 < m x i j*p i → 0 < r x ∧ 0 < q j) :
    entropy p + (∑ x, events m p x * Real.log (r x)) + (∑ j, output m p j * Real.log (q j)) +
      (∑ x, events m p x * Real.log (d x)) ≤ 0 := by
  have bound : mean m p (fun x i j => 1+Real.log (r x)+Real.log (q j)+Real.log (d x)-Real.log (p i)) ≤ 1 := by
    unfold mean
    apply le_trans _ (le_trans (reference b q r).le (by rw [rmass,one_mul]; exact qmass))
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      tangent_log (b.2.1 x i j) (nn i) (rr x) (qr j) (b.1 x) (support x i j)
  rw [mean_sub,mean_add,mean_add,mean_add,mean_input b p (fun _ => 1),mean_events,mean_output,
    mean_events,mean_input b] at bound
  simp only [mul_one,one] at bound
  unfold entropy; linarith only [bound]

/-- S49 at the level of two eigenbases. Null outcomes contribute exactly
zero, without regularizing the density or dividing by a vanishing weight. -/
theorem entropy_loss (b : Balanced m d h) (le : ∀ j, h j ≤ 1)
    (nn : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1) :
    entropy p - entropy (output m p) ≤ entropy (events m p) - ∑ x, events m p x * Real.log (d x) := by
  have pos x i j := mul_nonneg (b.2.1 x i j) (nn i)
  have qr (j) : 0 ≤ output m p j := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => pos _ _ _))
  have rr (x) : 0 ≤ events m p x := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => pos _ _ _))
  obtain ⟨er,eq⟩ := normalized b one
  have qmass : (∑ j, h j * output m p j) ≤ 1 :=
    (Finset.sum_le_sum (fun j _ => mul_le_of_le_one_left (qr j) (le j))).trans_eq eq
  have bound := cross_cost b nn one qr rr qmass er (fun x i j hp =>
    ⟨hp.trans_le (event_cell b nn x i j).1,hp.trans_le (event_cell b nn x i j).2⟩)
  unfold entropy at *; linarith only [bound]

#print axioms tangent_log
#print axioms cross_cost
#print axioms entropy_loss
end Mixing
end RTwo
