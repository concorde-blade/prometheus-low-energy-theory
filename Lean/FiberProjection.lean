module

public import FiberClusters

public section
namespace RTwo
open ROne
variable {J A : Type*} [NormedRing A] [Fintype J] {G : Geometry J A} {R : ℕ}
    {h : J → ℝ} {g : ℝ} {i j : J}

@[expose] noncomputable def flag (v : ℝ) := if 0 < v then (1:ℝ) else 0
@[expose] noncomputable def metric (g v : ℝ) := if 0 < v then v else g

theorem mass_pos (v : 0 < h i) : 0 < ∑ t ∈ cell G R h i, h t :=
  Finset.sum_pos (fun _ ht => (mem_cell.mp ht).1.target) ⟨i,mem_cell.mpr (together_self.mpr v)⟩

theorem weight_nonneg : 0 ≤ weight G R h j i := by
  by_cases v : Together G R h j i
  · rw [weight_eq v]; exact (div_pos v.1.target (mass_pos v.1.source)).le
  · rw [weight_zero v]

theorem row_sum (G : Geometry J A) (R : ℕ) (h : J → ℝ) (j : J) :
    (∑ i, weight G R h j i) = flag (h j) := by
  by_cases a : 0 < h j
  · rw [flag, ite_eq_left a]
    calc
      _ = ∑ i ∈ cell G R h j, weight G R h j i := by
        symm; exact Finset.sum_subset (Finset.subset_univ _) (fun _ _ hi =>
          weight_zero (mt mem_cell.mpr hi))
      _ = ∑ i ∈ cell G R h j, h i / ∑ t ∈ cell G R h j, h t :=
        Finset.sum_congr rfl (fun _ hi => weight_eq (mem_cell.mp hi))
      _ = 1 := by rw [← Finset.sum_div, div_self (mass_pos a).ne']
  · rw [flag, ite_eq_right a]
    exact Finset.sum_eq_zero (fun _ _ => weight_zero (fun v => a v.1.source))

theorem weight_unit : weight G R h j i ≤ 1 := by
  apply le_trans (Finset.single_le_sum (f:=weight G R h j) (fun _ _ => weight_nonneg) (Finset.mem_univ i))
  rw [row_sum, flag]; split <;> norm_num

theorem detailed (g : ℝ) : metric g (h j)*weight G R h j i = metric g (h i)*weight G R h i j := by
  by_cases v : Together G R h j i
  · rw [metric,ite_eq_left v.1.source,metric,ite_eq_left v.1.target,weight_eq v,weight_eq v.symm,v.same]
    ring
  · rw [weight_zero v,weight_zero (fun w => v w.symm),mul_zero,mul_zero]

theorem same_row (v : Together G R h j i) (t : J) : weight G R h j t = weight G R h i t := by
  classical
  unfold weight; rw [v.same]

theorem fixes (G : Geometry J A) (R : ℕ) (h : J → ℝ) (j : J) :
    (∑ i, weight G R h j i * flag (h i)) = flag (h j) := by
  rw [← row_sum G R h j]
  apply Finset.sum_congr rfl; intro i _
  by_cases v : Together G R h j i
  · rw [flag,ite_eq_left v.1.target,mul_one]
  · rw [weight_zero v,zero_mul]

theorem idempotent (G : Geometry J A) (R : ℕ) (h : J → ℝ) (j k : J) :
    ∑ i, weight G R h j i * weight G R h i k = weight G R h j k := by
  calc
    _ = ∑ i, weight G R h j i * weight G R h j k := by
      apply Finset.sum_congr rfl; intro i _
      by_cases v : Together G R h j i
      · rw [same_row v k]
      · rw [weight_zero v,zero_mul,zero_mul]
    _ = _ := by
      rw [← Finset.sum_mul,row_sum,flag]
      split
      · exact one_mul _
      · next a => rw [zero_mul,weight_zero (fun v => a v.1.source)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
@[expose] noncomputable def project (G : Geometry J A) (R : ℕ) (h : J → ℝ) (v : J → H) (j : J) :=
  ∑ i, weight G R h j i • v i

theorem pointwise (G : Geometry J A) (R : ℕ) (h : J → ℝ) (v : J → H) (j : J) :
    ‖project G R h v j‖^2 ≤ ∑ i, weight G R h j i * ‖v i‖^2 := by
  by_cases a : 0 < h j
  · have e : (∑ i, weight G R h j i) = 1 := by rw [row_sum,flag,ite_eq_left a]
    have b := Transport.metric_contract Finset.univ (weight G R h j) v (project G R h v j)
      (fun _ _ => weight_nonneg) (by rw [e,one_smul]; rfl)
    rwa [e,one_mul] at b
  · have hz (i : J) : weight G R h j i = 0 := weight_zero (fun u => a u.1.source)
    simp [project,hz]

theorem metric_nonneg (hg : 0 ≤ g) (x : ℝ) : 0 ≤ metric g x := by
  unfold metric; split <;> linarith

/-- Contractivity on a full joint fiber: include all cells at once, including
the rows corresponding to zero local energy, using detailed balance. -/
theorem fiber_contract (G : Geometry J A) (R : ℕ) (h : J → ℝ) (v : J → H) (hg : 0 ≤ g) :
    (∑ j, metric g (h j)*‖project G R h v j‖^2) ≤ ∑ i, metric g (h i)*‖v i‖^2 := by
  calc
    _ ≤ ∑ j, metric g (h j) * ∑ i, weight G R h j i * ‖v i‖^2 :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (pointwise G R h v j) (metric_nonneg hg _))
    _ = ∑ i, ∑ j, (metric g (h i)*weight G R h i j) * ‖v i‖^2 := by
      rw [Finset.sum_comm (f:=fun i j => (metric g (h i)*weight G R h i j) * ‖v i‖^2)]
      apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [← mul_assoc, detailed])
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro i _
      rw [← Finset.sum_mul,← Finset.mul_sum,row_sum,flag]
      split
      · rw [mul_one]
      · rw [mul_zero,zero_mul]; exact mul_nonneg (metric_nonneg hg _) (sq_nonneg _)

/-- Aggregate over every joint energy label without a dimension factor. -/
theorem full_contract {K : Type*} [Fintype K] (G : Geometry J A) (R : ℕ)
    (e : K → J → ℝ) (v : K → J → H) (hg : 0 ≤ g) :
    (∑ j, ∑ k, metric g (e k j)*‖project G R (e k) (v k) j‖^2) ≤
      ∑ j, ∑ k, metric g (e k j)*‖v k j‖^2 := by
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun k _ => fiber_contract G R (e k) (v k) hg)

#print axioms fixes
#print axioms idempotent
#print axioms full_contract
end RTwo
