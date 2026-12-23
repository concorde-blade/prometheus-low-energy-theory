module

public import SpinEmbedding

public section
namespace RTwo
namespace ImageUnits
open Spin ROne
variable {D H : Type*} [Fintype D] [DecidableEq D] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (φ : Matrix D D ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

@[expose] noncomputable def entry (a b : D) := φ (Matrix.single a b 1)
@[expose] noncomputable def proj (a : D) := entry φ a a
@[expose] noncomputable def diag (e : D → ℝ) := φ (Matrix.diagonal fun u => (e u : ℂ))

theorem entry_adj (a b : D) : star (entry φ a b) = entry φ b a := by
  rw [entry,← map_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single,star_one]; rfl

theorem entry_mul (a b c : D) : entry φ a b * entry φ b c = entry φ a c := by
  rw [entry,entry,← map_mul,Matrix.single_mul_single_same,one_mul]; rfl

theorem resolve : Resolution (proj φ) := by
  constructor
  · change ∑ a, φ (Matrix.single a a 1) = 1; rw [← map_sum,Matrix.sum_single_one,map_one]
  · intro i; exact entry_adj φ i i
  · intro i; exact entry_mul φ i i i
  · intro i j ne; rw [proj,proj,entry,entry,← map_mul,Matrix.single_mul_single_of_ne _ _ _ _ ne,map_zero]


theorem diag_spectral (e : D → ℝ) : diag φ e = spectral (proj φ) e := by
  have h : Matrix.diagonal (fun a => (e a:ℂ)) = ∑ i, (e i:ℂ) • Matrix.single i i 1 := by
    apply Matrix.ext; intro x y
    simp only [Matrix.diagonal_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply]
    by_cases a : x = y
    · subst y; simp
    · rw [ite_eq_right a]; symm; apply Finset.sum_eq_zero; intro i _
      simp only [ite_eq_right (show ¬(i = x ∧ i = y) from fun t => a (t.1.symm.trans t.2)),smul_zero]
  rw [diag,h,map_sum]
  change _ = ∑ i, e i • φ (Matrix.single i i 1)
  apply Finset.sum_congr rfl; intro i _
  rw [map_smul,← IsScalarTower.algebraMap_smul ℂ (e i) (φ _),Complex.coe_algebraMap]

theorem diag_entry (e : D → ℝ) (a b : D) : diag φ e * entry φ a b = e a • entry φ a b := by
  rw [diag_spectral,← entry_mul φ a a b,← mul_assoc]
  change spectral (proj φ) e * proj φ a * _ = _
  rw [spectral_col (resolve φ),smul_mul_assoc]; rfl

theorem flag_sum (E : D → ℝ) : diag φ (fun a => flag (E a)) =
    ∑ u : {a : D // 0 < E a}, proj φ u.val := by
  rw [diag_spectral]; change ∑ i, flag (E i) • proj φ i = _
  simp only [flag,ite_smul,one_smul,zero_smul]
  rw [← Finset.sum_filter]; exact Finset.sum_subtype _ (p:=fun i => 0 < E i) (by simp) (proj φ)

#print axioms resolve
#print axioms diag_spectral
#print axioms diag_entry
end ImageUnits
end RTwo
