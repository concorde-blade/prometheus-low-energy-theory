module

public import ResetLogs

public section
namespace RTwo
namespace Mixing
open Thermal Symm Stats
variable {X I H : Type*} [Fintype X] {S : X → Type*} [∀ x, Fintype (S x)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A P ρ : Op H}
  {V : ∀ x, S x → Op H} {d : X → ℝ} {L : X → Op H}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- Algebraic normalization of the unscaled reset matrices. No output
orthogonality between different x, entropy or energy inequality is assumed. -/
@[expose] def Kraus (V : ∀ x, S x → Op H) (d : X → ℝ) (L : X → Op H) (P : Op H) : Prop :=
  (∀ x, 0 < d x) ∧ (∑ x, L x) = 1 ∧
  (∀ x, ∑ s, star (V x s)*V x s = d x • L x) ∧ (∀ x, ∑ s, V x s*star (V x s) = P)

@[expose] noncomputable def branch (V : ∀ x, S x → Op H) (d : X → ℝ) (x : X) : Op H →ₗ[ℝ] Op H where
  toFun A := (d x)⁻¹ • ∑ s, V x s*A*star (V x s)
  map_add' := by intro A B; simp only [mul_add,add_mul,Finset.sum_add_distrib,smul_add]
  map_smul' := by
    intro c A
    simp only [RingHom.id_apply,mul_smul_comm,smul_mul_assoc,← Finset.smul_sum]
    rw [smul_comm]

@[expose] noncomputable def reset (V : ∀ x, S x → Op H) (d : X → ℝ) (ρ : Op H) := ∑ x, branch V d x ρ
/-- The dual of one reset outcome, before division by d. -/
@[expose] noncomputable def dualSum (V : ∀ x, S x → Op H) (x : X) (A : Op H) :=
  ∑ s, star (V x s)*A*V x s

omit [Fintype X] in
theorem branch_eval (V : ∀ x, S x → Op H) (d : X → ℝ) (x : X) (ρ : Op H) :
    branch V d x ρ = (d x)⁻¹ • ∑ s, V x s*ρ*star (V x s) := rfl

omit [Fintype X] in
theorem branch_dual (V : ∀ x, S x → Op H) (d : X → ℝ) (x : X) (A ρ : Op H) :
    tr (A*branch V d x ρ) = ((d x)⁻¹:ℝ) • tr (ρ*dualSum V x A) := by
  rw [branch_eval,mul_smul_comm,tr_real,dualSum,Finset.mul_sum,Finset.mul_sum,map_sum,map_sum]
  simp only [trace_pull,Complex.real_smul]

theorem branch_unit (k : Kraus V d L P) (x : X) : branch V d x 1 = (d x)⁻¹ • P := by
  simp only [branch_eval,mul_one,k.2.2.2]

theorem branch_tr (k : Kraus V d L P) (ρ : Op H) (x : X) : tr (branch V d x ρ) = tr (L x*ρ) := by
  have h := branch_dual V d x 1 ρ
  simp only [one_mul,dualSum,mul_one,k.2.2.1,mul_smul_comm,tr_real,Complex.real_smul,
    Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (k.1 x).ne')] at h
  rw [h,cycle]

theorem sum_tr (k : Kraus V d L P) (ρ : Op H) : tr (reset V d ρ) = tr ρ := by
  rw [reset,map_sum]; simp only [branch_tr k]; rw [← map_sum,← Finset.sum_mul,k.2.1,one_mul]

theorem branch_positive (k : Kraus V d L P) (s : positive ρ) (x : X) : positive (branch V d x ρ) := by
  rw [branch_eval]
  constructor
  · simp only [star_smul,star_trivial,star_sum,(s.sandwich _).1]
  · intro v
    rw [form]; change 0 ≤ inner ℝ v ((d x)⁻¹ • (∑ s, V x s*ρ*star (V x s)) v)
    rw [real_inner_smul_right,sum_vec,inner_sum]
    exact mul_nonneg (inv_nonneg.mpr (k.1 x).le) (Finset.sum_nonneg fun i _ => (s.sandwich (V x i)).2 v)

theorem reset_density (k : Kraus V d L P) (s : density ρ) : density (reset V d ρ) := by
  refine ⟨⟨?_,?_⟩,(sum_tr k ρ).trans s.2⟩
  · rw [reset,star_sum]; apply Finset.sum_congr rfl; exact fun x _ => (branch_positive k s.1 x).1
  · intro v; rw [reset,linear_forms]; exact Finset.sum_nonneg fun x _ => (branch_positive k s.1 x).2 v

#print axioms branch_dual
#print axioms sum_tr
#print axioms reset_density
end Mixing
end RTwo
