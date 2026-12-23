module

public import ExactBins

public section
namespace RTwo
namespace Response
open Symm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {A : Op H} (adj : star A = A) (f : ℝ → Op H)

/-- A spectral gate with operator values. No measurability assumption is
needed on a finite spectrum. A register operation need not commute with
any other register operation. -/
@[expose] noncomputable def gate (A : Op H) (f : ℝ → Op H) :=
  ∑ i : ↥(bins A), f i.val * bin A i.val

include adj in
theorem on_bin (t : ℝ) : gate A f * bin A t = f t * bin A t := by
  calc
    _ = f t * (∑ i : ↥(bins A), bin A i.val) * bin A t := by
      rw [gate,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      by_cases h : i.val = t
      · rw [h]
      · rw [mul_assoc,bin_orth adj h,mul_zero,mul_assoc,bin_orth adj h,mul_zero]
    _ = _ := by rw [bins_full adj,mul_one]

include adj in
theorem bin_detect {X Y : Op H} (h : ∀ t, X * bin A t = Y * bin A t) : X = Y := by
  have e : X * (∑ i : ↥(bins A), bin A i.val) = Y * (∑ i : ↥(bins A), bin A i.val) := by
    rw [Finset.mul_sum,Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => h i.val)
  simpa only [bins_full adj,mul_one] using e

include adj in
theorem gate_real (g : ℝ → ℝ) : gate A (fun t => g t • 1) = calcReal A g := by
  apply bin_detect adj; intro t; rw [on_bin adj,times_bin adj,smul_mul_assoc,one_mul]

include adj in
theorem gate_comm {Y : Op H} (c : Commute Y A) (cf : ∀ t, Commute Y (f t)) : Commute Y (gate A f) :=
  Commute.sum_right _ _ _ (fun _ _ => (cf _).mul_right (calc_comm adj c _))

include adj in
theorem gate_calc (comm : ∀ t, Commute (f t) A) (g : ℝ → ℝ) :
    Commute (calcReal A g) (gate A f) :=
  gate_comm adj f (calc_comm adj (Commute.refl _) g).symm (fun t => (calc_comm adj (comm t) _).symm)

include adj in
theorem gate_contract (comm : ∀ t, Commute (f t) A) (con : ∀ t, ‖f t‖ ≤ 1) : ‖gate A f‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro x
  rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← proj_squares (bins_resolution adj) (gate A f x),
    ← proj_squares (bins_resolution adj) x]
  apply Finset.sum_le_sum; intro i _
  change ‖(bin A i.val * gate A f) x‖^2 ≤ ‖bin A i.val x‖^2
  have c : Commute (bin A i.val) (gate A f) := gate_calc adj f comm _
  rw [c.eq,on_bin adj]
  exact pow_le_pow_left₀ (norm_nonneg _) (((f i.val).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (con _))) _

include adj in
theorem gate_rotate (U : Op H) (u : U ∈ unitary (Op H)) (comm : ∀ t, Commute U (f t)) :
    gate (star U * A * U) f = star U * gate A f * U := by
  have ad : star (star U * A * U) = star U * A * U := by rw [star_mul,star_mul,star_star,adj,mul_assoc]
  apply bin_detect ad; intro t
  rw [on_bin ad,bin,calc_pull adj u.1 u.2]
  simp only [← mul_assoc]
  rw [mul_assoc _ U (star U),u.2,mul_one]
  have cb := commute_inverse u (comm t)
  change f t * star U * bin A t * U = star U * gate A f * bin A t * U
  rw [mul_assoc (star U) (gate A f),on_bin adj,← mul_assoc (star U) (f t),cb.eq]

#print axioms gate_contract
#print axioms gate_rotate
end Response
end RTwo
