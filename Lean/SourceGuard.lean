module

public import FixedLayer

public section
namespace RTwo
open ROne Symm
variable {J K H : Type*} [Fintype J] [Fintype K] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {P : K → Op H} {e : K → J → ℝ}
  {C rate θ : ℝ} {a : ℕ} {loc : J → ℕ → Subring (Op H)}

/-- Output of the actual common transport *before* charging the global
Hamiltonian. Keeping the averaged source rows here retains S7 for the
trace estimate, which would not follow just from the energy inequality. -/
@[expose] def SourceGuard (z : Schedule C a rate) (g δ : ℝ) (P : K → Op H)
    (e : K → J → ℝ) (r : J → Op H) (W : Op H) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧ (∀ j, ‖r j‖ ≤ 2) ∧
  (∀ ψ : H, (inner ℂ (W ψ) ((∑ j, siteH P e j) (W ψ))).re ≤
    (1+(z.total*Real.exp z.total)*δ) * ∑ j, (inner ℂ (r j ψ)
      ((siteH P e j + g • ((1:Op H) - Resolution.flags P e j)) (r j ψ))).re)

theorem guard_row_size (z : Schedule C a rate) (res : Resolution P) (x : LayerState loc (Resolution.flags P e))
    (pos : 0 ≤ θ) (small : θ*Real.exp z.b ≤ 1) (tail : x.tail 0 ≤ θ) (j : J) : ‖x.row j‖ ≤ 2 := by
  have h : θ ≤ 1 := (le_mul_of_one_le_right pos (Real.one_le_exp_iff.mpr (zero_le_one.trans z.hb))).trans small
  have q : ‖Resolution.flags P e j‖ ≤ 1 := res.contract _
    (fun k => by simp only [flag]; split <;> simp) (fun k => by simp only [flag]; split <;> simp)
  exact (norm_le_norm_sub_add (x.row j) (Resolution.flags P e j)).trans
    ((add_le_add ((x.residual j).trans (tail.trans h)) q).trans (by norm_num))

#print axioms guard_row_size
end RTwo
