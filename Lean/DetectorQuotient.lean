module

public import Rayleigh

public section
namespace RTwo
variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

@[expose] noncomputable def mismatch (K : H →L[ℂ] H) (ν : I → ℝ) (L : I → (H →L[ℂ] H)) (i : I) :=
  K * L i - L i * K + ν i • L i

omit [Fintype I] in
theorem mismatch_row (K : H →L[ℂ] H) (η : ℝ) (ν : I → ℝ) (L : I → (H →L[ℂ] H)) (v : H) (i : I) :
    shifted K η (L i v) = L i (shifted K η v) - ν i • L i v + mismatch K ν L i v := by
  rw [shifted_action,shifted_action,map_add,(L i).map_smul_of_tower]
  change _ = _ + (K (L i v) - L i (K v) + ν i • L i v)
  abel

theorem inner_column (w u : I → H) (ν : I → ℝ) :
    (∑ i, ν i * inner ℝ (w i) (u i))^2 ≤ (∑ i, ν i^2*‖w i‖^2) * (∑ i, ‖u i‖^2) := by
  let x := fun i => |ν i| *‖w i‖
  have a : |∑ i, ν i*inner ℝ (w i) (u i)| ≤ ∑ i, x i*‖u i‖ := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum; intro i _
    unfold x; rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) a 2).trans
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun i => ‖u i‖)).trans
  simp only [x,mul_pow,sq_abs,le_refl]

variable [CompleteSpace H]
@[expose] noncomputable def detector (ν : I → ℝ) (L : I → (H →L[ℂ] H)) := ∑ i, ν i • (star (L i) * L i)

omit [Fintype I] in
theorem dual_vec (T : H →L[ℂ] H) (v w : H) : inner ℝ (star T v) w = inner ℝ v (T w) := by
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
  exact congrArg RCLike.re (T.adjoint_inner_left w v)

omit [Fintype I] [CompleteSpace H] in
theorem sum_vec (s : Finset I) (F : I → (H →L[ℂ] H)) (v : H) :
    (∑ i ∈ s, F i) v = ∑ i ∈ s, F i v := map_sum (atVector v) F s

theorem detector_vec (ν : I → ℝ) (L : I → (H →L[ℂ] H)) (v : H) :
    detector ν L v = ∑ i, ν i • (star (L i) (L i v)) := sum_vec _ _ _

theorem detector_pair (ν : I → ℝ) (L : I → (H →L[ℂ] H)) (v w : H) :
    inner ℝ (detector ν L v) w = ∑ i, ν i * inner ℝ (L i v) (L i w) := by
  rw [detector_vec,sum_inner]; simp only [real_inner_smul_left,dual_vec]

theorem detector_sym (ν : I → ℝ) (L : I → (H →L[ℂ] H)) : SymForm (detector ν L) := by
  intro v w; rw [real_inner_comm,detector_pair,detector_pair]
  apply Finset.sum_congr rfl; intro i _; rw [real_inner_comm]

theorem detector_form (ν : I → ℝ) (L : I → (H →L[ℂ] H)) (v : H) :
    form (detector ν L) v = ∑ i, ν i * ‖L i v‖^2 := by
  rw [form,real_inner_comm,detector_pair]; simp only [real_inner_self_eq_norm_sq]

theorem cost_identity (ν : I → ℝ) (L : I → (H →L[ℂ] H)) (K : H →L[ℂ] H) (η : ℝ) (v : H) :
    (∑ i, ν i * form (shifted K η) (L i v)) = inner ℝ (detector ν L v) (shifted K η v) -
      (∑ i, ν i^2 * ‖L i v‖^2) + ∑ i, ν i * inner ℝ (L i v) (mismatch K ν L i v) :=
  Energy.row_identity Finset.univ (fun i => L i v) (fun i => shifted K η (L i v))
    (fun i => L i (shifted K η v)) (fun i => mismatch K ν L i v) ν _ _
    (fun i _ => mismatch_row K η ν L v i) (detector_pair ν L v _).symm

variable [FiniteDimensional ℂ H] {g z : ℝ}
/-- S32 from the two preceding estimates. Neither a maximizing vector nor
a kernel assumption nor any many-body gap is supplied. -/
theorem detector_sharp (ν : I → ℝ) (L : I → (H →L[ℂ] H)) (K : H →L[ℂ] H)
    (sk : SymForm K) (pk : ∀ v, 0 ≤ form K v) (hg : 0 < g) (hν : ∀ i, g ≤ ν i)
    (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (square : ∀ v, ‖detector ν L v‖^2 ≤ (1+z)*(∑ i, ν i^2 * ‖L i v‖^2) +
      ∑ i, ν i * form (detector ν L) (L i v))
    (error : ∀ v, (∑ i, ‖mismatch K ν L i v‖^2) ≤ z^2*g*form K v)
    (w : H) : (∑ i, ν i*‖L i w‖^2) ≤ (1+4*z)*form K w := by
  rw [← detector_form]
  by_contra! bad
  obtain ⟨η,t,v,hη,ht,hk,bound,sat⟩ := shifted_witness (detector_sym ν L) sk pk (by positivity) bad
  have nt (i : I) := hg.le.trans (hν i)
  have formEq : (∑ i, ν i*‖L i v‖^2) = t*form (shifted K η) v := by
    rw [← detector_form,form,sat,real_inner_smul_right]; rfl
  have d := Energy.cost_lower Finset.univ (fun i => L i v) ν g t _ hg (fun i _ => hν i) formEq
  have err := (inner_column (fun i => L i v) (fun i => mismatch K ν L i v) ν).trans
    (mul_le_mul_of_nonneg_left ((error v).trans (mul_le_mul_of_nonneg_left
      (show form K v ≤ form (shifted K η) v by rw [shifted_form]; exact le_add_of_nonneg_right (by positivity))
        (by positivity))) (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [mul_comm _ (z^2*g*_)] at err
  have a : (∑ i, ν i * form (detector ν L) (L i v)) ≤ t*(∑ i, ν i * form (shifted K η) (L i v)) := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
    rw [mul_left_comm t]; exact mul_le_mul_of_nonneg_left (bound _) (nt i)
  have c := Energy.sharp_quotient (by linarith only [ht,hz] : 0 < t) hz hz1 hg hk sat d err
    ((square v).trans (add_le_add le_rfl a)) (cost_identity ν L K η v)
  exact ht.not_ge c

#print axioms detector_sharp
end RTwo
