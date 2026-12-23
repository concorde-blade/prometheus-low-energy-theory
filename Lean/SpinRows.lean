module

public import SpinLevels

public section
namespace RTwo
namespace Spin
open ROne
variable {J H : Type*} {D : J → Type*} (E : ∀ j, D j → ℝ)

abbrev Excitation (j : J) := {u : D j // 0 < E j u}
abbrev KernelLabel (j : J) := {a : D j // E j a = 0}
abbrev Fiber (j : J) := Excitation E j × KernelLabel E j
abbrev Row := Σ j, Fiber E j

@[expose] def center (i : Row E) := i.fst
@[expose] def frequency (i : Row E) := E i.fst i.snd.1.val

theorem positive (i : Row E) : 0 < frequency E i := i.snd.1.property

theorem frequency_bound {g top : ℝ} (range : ∀ j u, E j u = 0 ∨ g ≤ E j u ∧ E j u ≤ top)
    (i : Row E) : g ≤ frequency E i ∧ frequency E i ≤ top := by
  exact (range i.fst i.snd.1.val).resolve_left (ne_of_gt i.snd.1.property)

variable [Fintype J] [DecidableEq J] [∀ j, Fintype (D j)]

omit [Fintype J] [DecidableEq J] in
theorem kernel_count (good : ∀ j, ∃ a, E j a = 0) (j : J) : 0 < Fintype.card (KernelLabel E j) := by
  obtain ⟨a,h⟩ := good j; exact Fintype.card_pos_iff.mpr ⟨⟨a,h⟩⟩

theorem row_sum {A : Type*} [AddCommMonoid A] (f : Row E → A) (j : J) :
    (∑ i with center E i = j, f i) = ∑ q : Fiber E j, f ⟨j,q⟩ := by
  rw [Finset.sum_filter,Fintype.sum_sigma,Finset.sum_eq_single j]
  · simp [center]
  · intro i _ hi; simp [center,hi]
  · simp

theorem row_card (j : J) : (Finset.univ.filter (fun i => center E i = j)).card = Fintype.card (Fiber E j) := by
  simpa using row_sum E (fun _ => (1:ℕ)) j

theorem row_bound {N : ℕ} (dim : ∀ j, Fintype.card (D j) ≤ N) (j : J) :
    ((Finset.univ.filter (fun i => center E i = j)).card:ℝ) ≤ (N:ℝ)^2 := by
  rw [row_card,Fintype.card_prod,pow_two]
  exact_mod_cast Nat.mul_le_mul ((Fintype.card_subtype_le (fun u => 0 < E j u)).trans (dim j))
    ((Fintype.card_subtype_le (fun a => E j a = 0)).trans (dim j))

@[expose] noncomputable def rowScale (j : J) := (Real.sqrt (Fintype.card (KernelLabel E j)))⁻¹

omit [Fintype J] [DecidableEq J] in
theorem scale_square (good : ∀ j, ∃ a, E j a = 0) (j : J) :
    (Fintype.card (KernelLabel E j):ℝ) * (rowScale E j * rowScale E j) = 1 := by
  have h : (0:ℝ) < Fintype.card (KernelLabel E j) := by exact_mod_cast kernel_count E good j
  unfold rowScale; rw [← pow_two,inv_pow,Real.sq_sqrt h.le,mul_inv_cancel₀ h.ne']

variable [∀ j, DecidableEq (D j)] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Config D) ℂ H)

/-- All kernel labels are used, with no choice of a preferred vacuum. -/
@[expose] noncomputable def lower (i : Row E) :=
  rowScale E i.fst • unitOp b i.fst i.snd.2.val i.snd.1.val

theorem lower_inside (i : Row E) : lower E b i ∈ algebra b {center E i} := by
  rw [lower,← Complex.coe_smul]; exact algebra_scale b (unit_inside b _ _ _) _

theorem lower_down (i : Row E) : siteH (lineProj b) (levels E) (center E i) * lower E b i = 0 := by
  rw [lower,center,mul_smul_comm,local_eigen,i.snd.2.property,zero_smul,smul_zero]

theorem lower_up (i : Row E) : siteH (lineProj b) (levels E) (center E i) * star (lower E b i) =
    frequency E i • star (lower E b i) := by
  rw [lower,center,star_smul,star_trivial,unit_star,mul_smul_comm,local_eigen,frequency,smul_comm]

theorem lower_mass (j : J) (u : Excitation E j) (a : KernelLabel E j) :
    star (lower E b ⟨j,u,a⟩) * lower E b ⟨j,u,a⟩ =
    (rowScale E j * rowScale E j) • unitOp b j u.val u.val := by
  simp only [lower,star_smul,star_trivial,unit_star,smul_mul_assoc,mul_smul_comm,unit_mul,smul_smul]

theorem lower_frame (good : ∀ j, ∃ a, E j a = 0) (j : J) :
    (∑ i with center E i = j, star (lower E b i)*lower E b i) = Resolution.flags (lineProj b) (levels E) j := by
  rw [row_sum,Fintype.sum_prod_type,bare_projection]
  apply Finset.sum_congr rfl; intro u _
  simp only [lower_mass,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,scale_square E good,one_smul]

#print axioms row_bound
#print axioms lower_up
#print axioms lower_frame
end Spin
end RTwo
