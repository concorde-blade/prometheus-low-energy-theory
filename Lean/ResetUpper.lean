module

public import ResetPrices

public section
namespace RTwo
namespace Mixing
open Thermal Symm Stats
variable {I J X H : Type*} [Fintype I] [Fintype J] [Fintype X]
  {m : X → I → J → ℝ} {d : X → ℝ} {h : J → ℝ}

theorem occupied [Nonempty I] (b : Balanced m d h) : Nonempty X ∧ ∃ j, 0 < h j := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨x,_,nx⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((b.2.2.1 i).trans_ne one_ne_zero)
  obtain ⟨j,_,nj⟩ := Finset.exists_ne_zero_of_sum_ne_zero nx
  refine ⟨⟨x⟩,j,?_⟩
  rw [← b.2.2.2 x j]
  exact mul_pos (lt_of_lt_of_le (lt_of_le_of_ne (b.2.1 x i j) (Ne.symm nj))
    (Finset.single_le_sum (f:=fun k => m x k j) (fun k _ => b.2.1 x k j) (Finset.mem_univ i))) (b.1 x)

variable [DecidableEq I] [DecidableEq J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {P A ρ : Op H} (b : OrthonormalBasis I ℂ H) (c : OrthonormalBasis J ℂ H)
  {S : X → Type*} [∀ x, Fintype (S x)] {V : ∀ x, S x → Op H} {L : X → Op H}
  {e : I → ℝ} {f : J → ℝ}

theorem gibbs_diag (e : I → ℝ) (β : ℝ) :
    let A := spectral (lineProj b) e
    gibbs A β = spectral (lineProj b) (boltz β (partition A β) e) := by
  dsimp only; rw [gibbs,heat,real_of_resolution (line_resolution b),spectral_scale]; rfl

theorem corner_trace (f : J → ℝ) (eq : spectral (lineProj c) f = P*A*P) (β : ℝ) :
    (∑ j, atom c j P*Thermal.weight β (f j)) = restricted A P β := by
  rw [restricted,← eq,heat,real_of_resolution (line_resolution c),atom_pair]; rfl

variable [Nontrivial H]

theorem corner_pos (k : Kraus V d L P) (sa : star P = P) (idp : P*P = P)
    (adj : star A = A) (β : ℝ) : Nonempty X ∧ 0 < restricted A P β := by
  let I := Fin (Module.finrank ℂ H)
  have : Nonempty I := Fin.pos_iff_nonempty.mp Module.finrank_pos
  obtain ⟨c,f,eq⟩ := finite_resolution (P*A*P) (by rw [star_mul,star_mul,sa,adj,mul_assoc])
  obtain ⟨ne,j,hj⟩ := occupied (table_balanced (stdOrthonormalBasis ℂ H) c k)
  rw [← corner_trace c f eq]
  exact ⟨ne,Finset.sum_pos' (fun l _ => mul_nonneg (atom_nn c (projected sa idp) l) (weight_pos _ _).le)
    ⟨j,Finset.mem_univ _,mul_pos hj (weight_pos _ _)⟩⟩

set_option maxHeartbeats 600000 in
/-- Upper bound for the true compressed trace. Both bases are on the full
space: no accidental count of the padded zero eigenspace in Z_P. -/
theorem reset_upper (k : Kraus V d L P) (sa : star P = P) (idp : P*P = P)
    (adj : star A = A) (β : ℝ) (t : X → ℝ) :
    let ρ := gibbs A β
    Real.log (partition A β) - Real.log (restricted A P β) ≤ Real.log (tariff β t d) +
      β*((tr (reset V d ρ*(P*A*P))).re + (∑ x, law L ρ x*t x) - (tr (ρ*A)).re) := by
  obtain ⟨b,e,rfl⟩ := finite_resolution _ adj
  let A := spectral (lineProj b) e
  obtain ⟨c,f,eq⟩ := finite_resolution (P*A*P) (by rw [star_mul,star_mul,sa,adj,mul_assoc])
  obtain ⟨ne,pos⟩ := corner_pos k sa idp adj β
  have bd := log_cost (table_balanced b c k) (partition_pos adj β) pos
    (partition_diag b e β).symm (corner_trace c f eq β) t
  dsimp only at bd ⊢
  rw [table_output,table_events b c k] at bd
  rw [gibbs_diag,← eq,atom_pair c,atom_pair b]
  simp only [atom_diag]; exact bd

#print axioms occupied
#print axioms corner_pos
#print axioms reset_upper
end Mixing
end RTwo
