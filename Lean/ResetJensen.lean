module

public import ResetUpper

public section
namespace RTwo
namespace Mixing
open Thermal
variable {I J X : Type*} [Fintype I] [Fintype J] [Fintype X] {β M : ℝ}
  {m : X → I → J → ℝ} {d t : X → ℝ} {h f : J → ℝ} {p e : I → ℝ}

/-- Normalize the combined measure only when its mass is nonzero. -/
theorem jensen_mass (hb : 0 ≤ β) (nn : ∀ i, 0 ≤ p i)
    (bd : (∑ i, p i * e i) ≤ (∑ i, p i) * M) :
    (∑ i, p i)*Thermal.weight β M ≤ ∑ i, p i * Thermal.weight β (e i) := by
  let a := ∑ i, p i
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i _ => nn i)
  rcases ha.eq_or_lt with hz|pos
  · change a*_ ≤ _; rw [← hz,zero_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (nn i) (weight_pos _ _).le
  let q := fun i => a⁻¹ * p i
  have one : ∑ i, q i = 1 := by unfold q; rw [← Finset.mul_sum]; exact inv_mul_cancel₀ pos.ne'
  have mean : (∑ i, q i*e i) ≤ M := by
    simp only [q,mul_assoc,← Finset.mul_sum]; exact (inv_mul_le_iff₀ pos).mpr bd
  have h := Reset.combined_boltzmann Finset.univ q e β M hb
    (fun i _ => mul_nonneg (inv_nonneg.mpr ha) (nn i)) one mean
  simp only [q,mul_assoc,← Finset.mul_sum] at h
  exact (le_inv_mul_iff₀ pos).mp h

theorem jensen_slice (b : Balanced m d h) (hb : 0 ≤ β) (x : X) (j : J)
    (bd : (∑ i, m x i j * e i) ≤ (∑ i, m x i j) * (f j+t x)) :
    Thermal.weight β (t x)/d x * (h j*Thermal.weight β (f j)) ≤
      ∑ i, m x i j * Thermal.weight β (e i) := by
  apply le_trans _ (jensen_mass hb (fun i => b.2.1 x i j) bd)
  rw [weight_add,← b.2.2.2 x j]; have hd := b.1 x
  apply le_of_eq; field_simp

/-- Sum over all prescribed outcomes x and all output basis vectors j.
The same d enters from the normalized forward map and unscaled insertion. -/
theorem inserted_sum (b : Balanced m d h) (hb : 0 ≤ β)
    (bd : ∀ x j, (∑ i, m x i j * e i) ≤ (∑ i, m x i j) * (f j+t x)) :
    tariff β t d * (∑ j, h j*Thermal.weight β (f j)) ≤ ∑ i, Thermal.weight β (e i) := by
  rw [tariff,Finset.sum_mul]
  have row := mean_input b (fun i => Thermal.weight β (e i)) (fun _ => 1)
  simp only [mean,mul_one] at row
  rw [← row]
  apply Finset.sum_le_sum; intro x _
  rw [Finset.mul_sum,Finset.sum_comm (f:=fun i j => m x i j*Thermal.weight β (e i))]
  exact Finset.sum_le_sum fun j _ => jensen_slice b hb x j (bd x j)

#print axioms jensen_mass
#print axioms inserted_sum
end Mixing
end RTwo
