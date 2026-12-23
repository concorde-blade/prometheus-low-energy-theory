module

public import DriveIntegral

public section
namespace RTwo
namespace Drive
open Symm Response Amp Lines NormedSpace Set
variable {J H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {φ : Op H →⋆ₐ[ℂ] Op F} {B : Finset J → Subring (Op H)} {K P : Op H} {Y : Op F}
  {S : Finset J} {s : ℕ} {t : ℝ}

@[expose] noncomputable def waits (t e : ℝ) := phase (-(t*e)) • (1 : Op ℂ)
@[expose] noncomputable def pulse (S : Finset J) (Y : Op F) (t : ℝ) : List (Pulse J F ℂ) :=
  [.read (waits t),.probe S (exp (t • clock Y))]

theorem scalar_sep (φ : Op H →⋆ₐ[ℂ] Op F) (X : Op H) (Y : Op ℂ) : Commute (silent F Y) (φ X) :=
  silent_sep (φ X) Y

theorem wait_norm (t e : ℝ) : ‖waits t e‖ ≤ 1 := by rw [waits,norm_smul,phase_norm,one_mul,norm_one]

theorem wait_unit (t e : ℝ) : waits t e ∈ unitary (Op ℂ) := by
  have j (z : ℝ) : star (phase z) * phase z = 1 := by rw [← phase_neg,← phase_add,neg_add_cancel,phase_zero]
  constructor <;> rw [waits,star_smul,star_one,smul_mul_assoc,one_mul,smul_smul]
  · rw [j,one_smul]
  · rw [mul_comm,j,one_smul]


theorem control_gate (h : star Y = Y) (loc : Amp.confined φ B S Y) (cp : Commute (φ P) Y) (size : S.card ≤ s) (t : ℝ) :
    (∀ x ∈ pulse S Y t, Pulse.valid φ B P s x) ∧ (∀ x ∈ pulse S Y t, Records.reversible x) := by
  have unit := unit_time (B:=clock Y) (clock_skew h) t
  have con : ‖exp (t • clock Y)‖ ≤ 1 := by apply complementary_norm (Y:=0); rw [unit.1,mul_zero,add_zero]
  constructor <;> intro x hx <;> simp only [pulse,List.mem_cons,List.not_mem_nil,or_false] at hx <;>
    rcases hx with rfl|rfl
  · exact wait_norm _
  · exact ⟨by exact_mod_cast size,con,fun X d Z hz => (((loc X d Z hz).smul_left (-Complex.I)).smul_left t).exp_left,
      ((cp.smul_right (-Complex.I)).smul_right t).exp_right⟩
  · exact wait_unit _
  · exact unit


variable [Nontrivial F]

theorem weight_bound (h : star Y = Y) (S : Finset J) (ht : 0 ≤ t) :
    ((pulse S Y t).map (Pulse.weight (silent F))).sum ≤ t*‖Y‖ := by
  simp only [pulse,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Pulse.weight,add_zero,zero_add]
  have r := residual_le (silent F) (exp (t • clock Y)) 1
  rw [map_one] at r
  exact r.trans ((jump_time (clock_skew h) ht).trans_eq (by rw [clock_norm]))

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ H]

omit [Nontrivial F] in
theorem wait_exact (φ : Op H →⋆ₐ[ℂ] Op F) (hk : star K = K) (t : ℝ) :
    jointGate φ (silent F) K (waits t) = exp (t • clock (φ K)) := by
  have a := adj φ hk
  rw [joint_gate _ _ hk (scalar_sep φ)]
  apply bin_detect a; intro e
  rw [on_bin a,waits,map_smul (silent F),map_one (silent F),smul_mul_assoc,one_mul]
  symm; apply exp_column
  rw [smul_mul_assoc,clock,smul_mul_assoc,bin_eigen a,← Complex.coe_smul,← Complex.coe_smul e,smul_smul,
    smul_smul,Complex.ofReal_neg,Complex.ofReal_mul]
  congr 1; ring

omit [Nontrivial F] in
theorem pulse_product (φ : Op H →⋆ₐ[ℂ] Op F) (hk : star K = K) (S : Finset J) (Y : Op F) (t : ℝ) :
    ((pulse S Y t).map (Pulse.physical φ (silent F) K)).prod = exp (t • clock (φ K))*exp (t • clock Y) := by
  simp only [pulse,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Pulse.physical,wait_exact φ hk]

#print axioms control_gate
#print axioms weight_bound
#print axioms wait_exact
end Drive
end RTwo
