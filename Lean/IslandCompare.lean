module

public import SpinIslands

public section
namespace RTwo
namespace Islands
open ROne Symm Spin Filter Topology PulseGrid NormedSpace Thermal Stats Relay
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {E : J → Type*} [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
  (D : Islands J) (b : OrthonormalBasis (Config E) ℂ H)

/-- This explicitly volume-dependent bound is only for dominated convergence
inside one volume, never a price used in the conclusions. -/
theorem compare_bill (n r : ℕ) (Y : J → Op H) :
    interaction (geometry b (D.fill n)) r Y ≤ (Fintype.card J:ℝ)^2 * D.bill r Y := by
  let G := geometry b (D.fill n)
  let N := (Fintype.card J:ℝ)
  have nn : 0 ≤ N := Nat.cast_nonneg _
  have bound (i : J) : ((ball G i (2*r)).card:ℝ) * Real.exp (stretch (4*(r:ℝ))) * ‖Y i‖ ≤ N * D.bill r Y := by
    have v : ((ball G i (2*r)).card:ℝ) ≤ N := Nat.cast_le.mpr (Finset.card_le_univ _)
    rw [mul_assoc,mul_comm _ ‖Y i‖,← D.bill_eq b (D.gap_gt (2*r)).2.1]
    exact mul_le_mul v (priced_entry _ _ _ _) (by positivity) nn
  have pos := D.bill_pos r Y
  apply Finset.sup'_le; intro o _; cases o with
  | none => change 0 ≤ _; positivity
  | some j =>
    apply (Finset.sum_le_sum (s:=ball G j (2*r)) (fun i _ => bound i)).trans
    rw [Finset.sum_const,nsmul_eq_mul,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (mul_nonneg nn pos)

variable {Y : ℕ → J → Op H} {R : ℕ → ℕ}

theorem restore_cost {M : ℝ} (sm : Summable (fun j => D.bill (R j) (Y j)))
    (bd : (∑' j, D.bill (R j) (Y j)) ≤ M) :
    ∀ᶠ n in atTop, Summable (fun j => interaction (geometry b (D.fill n)) (R j) (Y j)) ∧
      (∑' j, interaction (geometry b (D.fill n)) (R j) (Y j)) ≤ 2*M := by
  let c j := D.bill (R j) (Y j)
  let f n j := interaction (geometry b (D.fill n)) (R j) (Y j)
  let v := (Fintype.card J:ℝ)^2
  have pos : 0 ≤ v := sq_nonneg _
  have nn (j) : 0 ≤ c j := D.bill_pos _ _
  have total : Summable (fun j => v*c j) := sm.mul_left v
  have le (n j) : f n j ≤ v*c j := D.compare_bill b n (R j) (Y j)
  have all (n) : Summable (f n) := Summable.of_nonneg_of_le (fun _ => interaction_pos _ _ _) (le n) total
  have tail : ∃ k, (∑' j, v*c (j+k)) ≤ M := by
    rcases lt_or_ge 0 M with h|h
    · obtain ⟨k,hk⟩ := ((tendsto_sum_nat_add (fun j => v*c j)).eventually_lt_const h).exists
      exact ⟨k,hk.le⟩
    · have z : M = 0 := le_antisymm h ((tsum_nonneg nn).trans bd)
      refine ⟨0,?_⟩; simp only [Nat.add_zero,tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left bd pos).trans (by rw [z,mul_zero])
  obtain ⟨k,hk⟩ := tail
  filter_upwards [eventually_ge_atTop ((Finset.range k).sup fun j => 2*R j)] with n hn
  refine ⟨all n,?_⟩
  change (∑' j, f n j) ≤ _
  rw [← (all n).sum_add_tsum_nat_add k,two_mul]
  apply add_le_add
  · apply le_trans _ ((sm.sum_le_tsum (Finset.range k) (fun _ _ => nn _)).trans bd)
    apply Finset.sum_le_sum; intro j hj
    exact (D.bill_eq b ((Finset.le_sup (f:=fun j => 2*R j) hj).trans_lt (hn.trans_lt (D.gap_gt n).2.1)) (Y j)).le
  · exact (((summable_nat_add_iff k).mpr (all n)).tsum_le_tsum (fun j => le n (j+k))
      ((summable_nat_add_iff k).mpr total)).trans hk

#print axioms restore_cost
end Islands
end RTwo
