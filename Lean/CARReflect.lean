module

public import CARSlice

public section
namespace RTwo
namespace CAR
open Symm ROne
variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  {α : Op H →⋆ₐ[ℂ] Op F} (inj : Function.Injective α)
  {A B : Op H} {c m : ℝ}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
noncomputable local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
include inj

omit [FiniteDimensional ℂ F] in
theorem reflect_positive (ha : star A = A) (p : ∀ v, 0 ≤ form (α A) v) (x : H) : 0 ≤ form A x := by
  obtain ⟨b,e,rfl⟩ := finite_resolution A ha
  have sp := line_resolution b
  rw [spectral_form sp]; apply Finset.sum_nonneg; intro i _
  have nz : α (lineProj b i) ≠ 0 := fun h => line_ne_zero b i (inj (h.trans (map_zero α).symm))
  obtain ⟨v,hv,ex⟩ := eigen_witness (Amp.resolution α sp) (Amp.diagonal α (lineProj b) e).symm (i:=i) nz
  have s := p v; rw [eigen_form ex] at s
  exact mul_nonneg (nonneg_of_mul_nonneg_left s (pow_pos (norm_pos_iff.mpr hv) _)) (sq_nonneg _)

omit [FiniteDimensional ℂ F] in
theorem reflect_order (ha : star A = A) (hb : star B = B)
    (p : ∀ v, c*form (α A) v ≤ form (α B) v) (x : H) : c*form A x ≤ form B x := by
  have h : star (B-c • A) = B-c • A := by rw [star_sub,star_smul,hb,ha,star_trivial]
  have f : ∀ v, 0 ≤ form (α (B-c • A)) v := by
    intro v; rw [map_sub,Amp.real_smul]
    change 0 ≤ inner ℝ v (α B v - c • α A v)
    rw [inner_sub_right,real_inner_smul_right]; exact sub_nonneg.mpr (p v)
  have q := reflect_positive inj h f x
  change 0 ≤ inner ℝ x (B x - c • A x) at q
  rw [inner_sub_right,real_inner_smul_right] at q
  exact sub_nonneg.mp q

omit [FiniteDimensional ℂ F] in
/-- Reflect order of A* A to avoid using any dimension-sensitive bound
on the coordinate restriction. -/
theorem reflect_norm (Y : Op H) : ‖α Y‖ = ‖Y‖ := by
  apply le_antisymm (Amp.contraction α Y)
  have id (X : Op F) (v : F) : form (star X * X) v = ‖X v‖^2 := by
    have u := dress_form 1 X v; rw [mul_one] at u; exact u.trans (real_inner_self_eq_norm_sq _)
  let c := ‖α Y‖^2
  have p : ∀ v, (1:ℝ)*form (α (star Y * Y)) v ≤ form (α (c • 1)) v := by
    intro v; rw [one_mul,map_mul,map_star,id,Amp.real_smul,map_one]
    change _ ≤ inner ℝ v (c • v)
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((α Y).le_opNorm v) 2).trans_eq (mul_pow _ _ _)
  have h := reflect_order inj (by rw [star_mul,star_star]) (by rw [star_smul,star_trivial,star_one]) p
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _); intro x
  have sq := h x
  have id' : form (star Y * Y) x = ‖Y x‖^2 := by
    have u := dress_form 1 Y x; rw [mul_one] at u; exact u.trans (real_inner_self_eq_norm_sq _)
  rw [one_mul,id'] at sq
  change ‖Y x‖^2 ≤ inner ℝ x (c • x) at sq
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq] at sq
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp; rw [mul_pow]; exact sq

omit [FiniteDimensional ℂ F] in
theorem reflect_ground [Nontrivial H] (ha : star A = A) (g : Ground (α A) m) : Ground A m := by
  obtain ⟨b,e,rfl⟩ := finite_resolution A ha
  let _ : Nonempty (Fin (Module.finrank ℂ H)) := Fin.pos_iff_nonempty.mp (Module.finrank_pos (R:=ℂ))
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  have h := at_bottom (line_resolution b) i (line_ne_zero b i) (e:=e) (fun j => hi j (Finset.mem_univ _))
  have nz : α (lineProj b i) ≠ 0 := fun w => line_ne_zero b i (inj (w.trans (map_zero α).symm))
  have k := at_bottom (Amp.resolution α (line_resolution b)) i nz (e:=e) (fun j => hi j (Finset.mem_univ _))
  rw [Amp.diagonal] at g; rw [g.unique k]; exact h

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] in
theorem reflect_unit (h : α A ∈ unitary (Op F)) : A ∈ unitary (Op H) := by
  constructor
  · apply inj; rw [map_mul,map_star,map_one]; exact h.1
  · apply inj; rw [map_mul,map_star,map_one]; exact h.2

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] in
theorem reflect_comm (h : Commute (α A) (α B)) : Commute A B := by
  change A*B=B*A; apply inj; rw [map_mul,map_mul,h.eq]

#print axioms reflect_order
#print axioms reflect_norm
#print axioms reflect_ground
end CAR
end RTwo
