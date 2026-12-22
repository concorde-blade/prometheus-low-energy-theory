module

public import UniformTransport
public import Energy

public section
namespace RTwo
open Metric
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

@[expose] noncomputable def form (B : H →L[ℂ] H) (v : H) := inner ℝ v (B v)
@[expose] def SymForm (B : H →L[ℂ] H) := ∀ v w, inner ℝ v (B w) = inner ℝ (B v) w
@[expose] noncomputable def shifted (K : H →L[ℂ] H) (η : ℝ) := K + η • (1:H →L[ℂ] H)

theorem form_cont (B : H →L[ℂ] H) : Continuous (form B) := continuous_id.inner B.continuous

theorem form_scale (B : H →L[ℂ] H) (v : H) (t : ℝ) : form B (t • v) = t^2 * form B v := by
  rw [form,B.map_smul_of_tower,real_inner_smul_left,real_inner_smul_right,form,pow_two,mul_assoc]

theorem shifted_action (K : H →L[ℂ] H) (η : ℝ) (v : H) : shifted K η v = K v + η • v := rfl

theorem shifted_form (K : H →L[ℂ] H) (η : ℝ) (v : H) :
    form (shifted K η) v = form K v + η * ‖v‖^2 := by
  rw [form,shifted_action,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,form]

theorem shifted_sym {K : H →L[ℂ] H} (s : SymForm K) (η : ℝ) : SymForm (shifted K η) := by
  intro v w; rw [shifted_action,shifted_action,inner_add_right,inner_add_left,real_inner_smul_right,
    real_inner_smul_left,s v w]

theorem vanish_form {S : H →L[ℂ] H} (sym : SymForm S) (pos : ∀ v, 0 ≤ form S v)
    {v : H} (zero : form S v = 0) : S v = 0 := by
  by_contra h
  let t := (form S (S v)+1)/(2*‖S v‖^2)
  have hp : 0 < ‖S v‖ := norm_pos_iff.mpr h
  have a := pos (S v - t • v)
  unfold form at a zero
  rw [map_sub,S.map_smul_of_tower,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,
    sym v (S v),real_inner_self_eq_norm_sq,zero] at a
  have eq : t * (2*‖S v‖^2) = form S (S v)+1 := div_mul_cancel₀ _ (by positivity)
  unfold form at eq; linarith only [eq,a]

theorem saturate_quotient {B K : H →L[ℂ] H} (sb : SymForm B) (sk : SymForm K) {t : ℝ}
    (bound : ∀ w, form B w ≤ t*form K w) {v : H} (eq : form B v = t*form K v) : B v = t • K v := by
  let S := t • K - B
  have a (w : H) : S w = t • K w - B w := rfl
  have b (w : H) : form S w = t*form K w-form B w := by rw [form,a,inner_sub_right,real_inner_smul_right]; rfl
  have s : SymForm S := by
    intro y w; rw [a,a,inner_sub_right,inner_sub_left,real_inner_smul_right,real_inner_smul_left,sk,sb]
  have z := vanish_form s (fun w => by rw [b]; exact sub_nonneg.mpr (bound w)) (v:=v) (by rw [b,eq,sub_self])
  rw [a,sub_eq_zero] at z; exact z.symm

variable [FiniteDimensional ℂ H]
/-- Attainment for a positive definite denominator. No eigenvalue spacing
or supplied maximizing vector appears in the assumptions. -/
theorem max_form {B K : H →L[ℂ] H} (sb : SymForm B) (sk : SymForm K)
    (pk : ∀ w : H, w ≠ 0 → 0 < form K w) {c : ℝ} {w : H} (bad : c*form K w < form B w) :
    ∃ t v, c < t ∧ 0 < form K v ∧ (∀ y, form B y ≤ t*form K y) ∧ B v = t • K v := by
  let : ProperSpace H := FiniteDimensional.proper ℂ H
  let f := fun v => form B v / form K v
  have nz : w ≠ 0 := by intro h; simp [h,form] at bad
  have unit (y : H) (hy : y ≠ 0) : ‖y‖⁻¹ • y ∈ sphere (0:H) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have non (v : H) (hv : v ∈ sphere (0:H) 1) : v ≠ 0 := by intro e; simp [e] at hv
  have cont : ContinuousOn f (sphere (0:H) 1) := (form_cont B).continuousOn.div (form_cont K).continuousOn
    (fun y hy => (pk y (non y hy)).ne')
  obtain ⟨v,hv,max⟩ := (isCompact_sphere (0:H) 1).exists_isMaxOn ⟨_,unit w nz⟩ cont
  have k := pk v (non v hv)
  have bound (y : H) : form B y ≤ f v * form K y := by
    by_cases hy : y = 0
    · simp [hy,form]
    have m := (div_le_iff₀ (pk _ (non _ (unit y hy)))).mp (isMaxOn_iff.mp max _ (unit y hy))
    rw [form_scale,form_scale,mul_left_comm (f v)] at m
    exact le_of_mul_le_mul_left m (by have := norm_pos_iff.mpr hy; positivity)
  have lt := lt_of_mul_lt_mul_right (bad.trans_le (bound w)) (pk w nz).le
  exact ⟨f v,v,lt,k,bound,saturate_quotient sb sk bound (div_mul_cancel₀ _ k.ne').symm⟩

/-- Regularize only a putative violation. Since a positive scalar shift
commutes with all detector rows, the cancellation in S32 is unchanged. This
also handles B=0 and K=0 without division on their kernels. -/
theorem shifted_witness {B K : H →L[ℂ] H} (sb : SymForm B) (sk : SymForm K)
    (pk : ∀ v : H, 0 ≤ form K v) {c : ℝ} (hc : 0 < c) {w : H} (bad : c*form K w < form B w) :
    ∃ (η t : ℝ) (v : H), 0 < η ∧ c < t ∧ 0 < form (shifted K η) v ∧
      (∀ y, form B y ≤ t*form (shifted K η) y) ∧ B v = t • shifted K η v := by
  have nz : w ≠ 0 := by intro h; simp [h,form] at bad
  have hp := norm_pos_iff.mpr nz
  let η := (form B w-c*form K w)/(2*c*‖w‖^2)
  have pos : 0 < η := div_pos (sub_pos.mpr bad) (by positivity)
  have k (v : H) (hv : v ≠ 0) : 0 < form (shifted K η) v := by
    rw [shifted_form]; exact add_pos_of_nonneg_of_pos (pk _) (by have := norm_pos_iff.mpr hv; positivity)
  have a : c*form (shifted K η) w < form B w := by
    have u : η*(2*c*‖w‖^2) = form B w-c*form K w := div_mul_cancel₀ _ (by positivity)
    rw [shifted_form]; linarith only [bad,u]
  obtain ⟨t,v,h⟩ := max_form sb (shifted_sym sk η) k a
  exact ⟨η,t,v,pos,h⟩

#print axioms max_form
#print axioms shifted_witness
end RTwo
