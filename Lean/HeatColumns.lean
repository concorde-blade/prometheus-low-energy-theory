module

public import HeatActivation

public section
namespace RTwo
namespace Thermal
open ROne Symm Stats
variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Fintype I] [Fintype J] {ρ : Op H} {a b : ℝ}

/-- Charge a column one row at a time; the state is not normalized a
second time on an enlarged direct sum. -/
@[expose] noncomputable def bill (ρ : Op H) (r : I → Op H) := ∑ i, traceNorm (r i*ρ)

omit [CompleteSpace H] in
theorem bill_nonneg (ρ : Op H) (r : I → Op H) : 0 ≤ bill ρ r := Finset.sum_nonneg fun _ _ => norm_nn _

omit [CompleteSpace H] in
theorem matrix_bill (M : Matrix J I (Op H)) (c : ∀ i, (∑ j, ‖M j i‖) ≤ a) (ρ : Op H) (r : I → Op H) :
    bill ρ (M.mulVec r) ≤ a * bill ρ r := by
  have f (j) : traceNorm (M.mulVec r j * ρ) ≤ ∑ i, ‖M j i‖*traceNorm (r i * ρ) := by
    change traceNorm ((∑ i, M j i*r i)*ρ) ≤ _
    rw [Finset.sum_mul]; apply (Stats.norm_sum _ _).trans
    exact Finset.sum_le_sum fun _ _ => by rw [mul_assoc]; exact norm_left _ _
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => f j)).trans
  rw [Finset.sum_comm,bill,Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
  rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (c i) (norm_nn _)

omit [CompleteSpace H] in
theorem bill_correction [DecidableEq I] {T : Matrix I I (Op H)} (z : Bi T a) (ha : a ≤ 1)
    (ρ : Op H) (r : I → Op H) : bill ρ ((1+T).mulVec r) ≤ 2 * bill ρ r := by
  rw [Matrix.add_mulVec,Matrix.one_mulVec]
  have f (i) : traceNorm ((r+T.mulVec r) i * ρ) ≤ traceNorm (r i*ρ)+traceNorm (T.mulVec r i*ρ) := by
    rw [Pi.add_apply,add_mul]; exact Stats.norm_add _ _
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => f i)).trans
  rw [Finset.sum_add_distrib,two_mul]
  exact add_le_add le_rfl ((matrix_bill T z.col ρ r).trans (mul_le_of_le_one_left (bill_nonneg _ _) ha))

theorem bill_gather [DecidableEq J] (C : I → Op H) (center : I → J) (h : ∀ i, ‖star (C i)‖ ≤ 1)
    (ρ : Op H) (r : I → Op H) : bill ρ ((gather C center).mulVec r) ≤ bill ρ r := by
  have m (i) : (∑ j, ‖gather C center j i‖) ≤ 1 := by
    rw [Finset.sum_eq_single (center i)]
    · simpa only [gather,Matrix.of_apply,ite_true] using h i
    · intro j _ ne; simp [gather,ne.symm]
    · simp
  exact (matrix_bill _ m ρ r).trans_eq (one_mul _)

omit [Fintype I] in
theorem bill_average {Γ : Set (Op H)} {R : Super H} (av : R ∈ hull Γ) (hu : ∀ S ∈ Γ, S ∈ unitary (Op H))
    (comm : ∀ S ∈ Γ, Commute S ρ) (x : J → Op H) : bill ρ (R ∘ x) ≤ bill ρ x := by
  exact Finset.sum_le_sum (fun j _ => keep_right_cost av hu traceNorm Stats.norm_continuous norm_mix
    (fun S hs => norm_conj (hu S hs)) ρ comm (x j))

variable [Nontrivial H] {K : Op H} {β w : ℝ}

theorem bill_filter (hk : star K = K) (c : Commute K ρ) (ν : I → ℝ) (w : ℝ) (X : I → Op H) :
    bill ρ (energyFilter hk ν PulseGrid.window w X) ≤ bill ρ X :=
  Finset.sum_le_sum fun i _ => filter_trace hk c ν w X i

theorem bill_narrow (hk : star K = K) (ν : I → ℝ) (hw : 0 < w) (hb : 0 ≤ β)
    (C : I → Op H) (hc : ∀ i, ‖star (C i)‖ ≤ 1) :
    bill (gibbs K β) (energyFilter hk ν PulseGrid.window w C) ≤
      Real.exp (β*(3/8*w)) * ∑ i, weight β (ν i) := by
  rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
  apply (narrow_activated hk ν hw hb C i).trans
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (weight_pos _ _).le
    ((norm_star (C i)).ge.trans (hc i))) (Real.exp_pos _).le

#print axioms matrix_bill
#print axioms bill_correction
#print axioms bill_gather
#print axioms bill_average
#print axioms bill_narrow
end Thermal
end RTwo
