module

public import DetectorQuotient
public import FrameBound

public section
namespace RTwo
open ROne
variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

theorem half_sq (x y : H) : inner ℝ x y ≤ (‖x‖^2+‖y‖^2)/2 := by
  have h := sq_nonneg (‖x-y‖); rw [norm_sub_sq_real] at h; linarith

theorem signed_half (x y : H) {a : ℝ} (ha : |a| ≤ 1) : a*inner ℝ x y ≤ (‖x‖^2+‖y‖^2)/2 := by
  apply (le_abs_self _).trans; rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) ha).trans
  apply (abs_real_inner_le_norm x y).trans; linarith only [sq_nonneg (‖x‖-‖y‖)]

/-- Bound the perturbation of the graded commutator by both Schur sums. -/
theorem bi_charge {X : Matrix I I (H →L[ℂ] H)} {b : ℝ} (h : Bi X b) (u : I → H) :
    ∑ i, ∑ j, inner ℝ (u i) (X i j (u j)) ≤ b * ∑ i, ‖u i‖^2 := by
  have a : (∑ i, ∑ j, ‖X i j‖ * ‖u i‖^2) ≤ b * ∑ i, ‖u i‖^2 := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (h.row i) (sq_nonneg _)
  have c : (∑ i, ∑ j, ‖X i j‖ * ‖u j‖^2) ≤ b * ∑ i, ‖u i‖^2 := by
    rw [Finset.sum_comm,Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (h.col i) (sq_nonneg _)
  have f (i j : I) : inner ℝ (u i) (X i j (u j)) ≤
      (‖X i j‖*‖u i‖^2+‖X i j‖*‖u j‖^2)/2 := by
    apply (le_abs_self _).trans; apply (abs_real_inner_le_norm _ _).trans
    apply (mul_le_mul_of_nonneg_left ((X i j).le_opNorm _) (norm_nonneg _)).trans
    linarith only [mul_nonneg (norm_nonneg (X i j)) (sq_nonneg (‖u i‖-‖u j‖))]
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => f i j))).trans
  simp only [← Finset.sum_div,Finset.sum_add_distrib]; linarith only [a,c]

variable [CompleteSpace H]

/-- The sign is allowed to be zero on the same site (there the bare frame
will be kept exactly) and ±1 on different sites. -/
@[expose] noncomputable def swapped (σ : I → I → ℝ) (L : I → (H →L[ℂ] H)) : Matrix I I (H →L[ℂ] H) :=
  Matrix.of (fun i j => (σ i j) • (star (L j) * L i))

@[expose] noncomputable def direct (L : I → (H →L[ℂ] H)) : Matrix I I (H →L[ℂ] H) :=
  Matrix.of (fun i j => L i * star (L j))

@[expose] noncomputable def graded (σ : I → I → ℝ) (L : I → (H →L[ℂ] H)) := direct L - swapped σ L

@[expose] noncomputable def load (ν : I → ℝ) (L : I → (H →L[ℂ] H)) (v : H) (i : I) := ν i • (L i v)

omit [CompleteSpace H] in
theorem load_sq (ν : I → ℝ) (L : I → (H →L[ℂ] H)) (v : H) :
    (∑ i, ‖load ν L v i‖^2) = ∑ i, ν i^2*‖L i v‖^2 := by
  simp only [load,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem square_expand (ν : I → ℝ) (L : I → (H →L[ℂ] H)) (v : H) :
    ‖detector ν L v‖^2 = ∑ i, ∑ j, inner ℝ (load ν L v i) (direct L i j (load ν L v j)) := by
  have eq : detector ν L v = ∑ i, star (L i) (load ν L v i) := by
    rw [detector_vec]; apply Finset.sum_congr rfl; intro i _
    rw [load,(star (L i)).map_smul_of_tower]
  rw [← real_inner_self_eq_norm_sq,eq,sum_inner]
  apply Finset.sum_congr rfl; intro i _; rw [inner_sum]
  exact Finset.sum_congr rfl (fun j _ => dual_vec (L i) (load ν L v i) (star (L j) (load ν L v j)))

omit [Fintype I] in
theorem swapped_term (ν : I → ℝ) (L : I → (H →L[ℂ] H)) (v : H) (σ : I → I → ℝ) (i j : I) :
    inner ℝ (load ν L v i) (swapped σ L i j (load ν L v j)) =
      (ν i*ν j) * (σ i j*inner ℝ (L i (L j v)) (L j (L i v))) := by
  change inner ℝ (ν i • L i v) (σ i j • star (L j) (L i (ν j • L j v))) = _
  rw [(L i).map_smul_of_tower,(star (L j)).map_smul_of_tower,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,real_inner_comm,dual_vec]; ring

theorem main_cross (ν : I → ℝ) (hν : ∀ i, 0 ≤ ν i) (L : I → (H →L[ℂ] H)) (v : H)
    (σ : I → I → ℝ) (sgn : ∀ i j, |σ i j| ≤ 1) :
    ∑ i, ∑ j, inner ℝ (load ν L v i) (swapped σ L i j (load ν L v j)) ≤
      ∑ i, ν i * form (detector ν L) (L i v) := by
  let w (i j : I) := ν i * (ν j * ‖L j (L i v)‖^2)
  have f (i j : I) : inner ℝ (load ν L v i) (swapped σ L i j (load ν L v j)) ≤
      (w j i + w i j)/2 := by
    rw [swapped_term]
    apply (mul_le_mul_of_nonneg_left (signed_half _ _ (sgn i j)) (mul_nonneg (hν i) (hν j))).trans
    unfold w; exact le_of_eq (by ring)
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => f i j))).trans
  simp only [← Finset.sum_div,Finset.sum_add_distrib,detector_form,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun i j => w j i)]
  change ((∑ i, ∑ j, w i j) + (∑ i, ∑ j, w i j))/2 ≤ ∑ i, ∑ j, w i j
  linarith

#print axioms bi_charge
#print axioms main_cross
end RTwo
