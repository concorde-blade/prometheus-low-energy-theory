module

public import LocalExpansion

public section
namespace RTwo
open ROne NormedSpace
variable {J A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [DecidableEq J] [Fintype J]
  {G : Geometry J A} {B : Finset J → Subring A} {Ω : Set A} {F D T E : Finset J → A} {H : A}
  {α β L M N : ℝ} {r : ℕ} [StarRing A] [StarModule ℝ A] [CompleteSpace A] [CStarRing A] [Nontrivial A]

/-- D is the finite-range input, T=[∑F,H] written as an interaction. H itself
can be extensive. E need not have finite range. The same rate may be used for
the next step on all three output interactions. -/
theorem rotated_error (net : Regions G B) (f : SkewTerms B Ω F) (d : FieldTerms B Ω D)
    (t : FieldTerms B Ω T) (e : FieldTerms B Ω E) (eq : bracket (∑ X, F X) H = ∑ X, T X)
    (rf : Reach G F r) (rd : Reach G D r) (rt : Reach G T r)
    (a : AtRate G α F L) (b : AtRate G α D M) (c : AtRate G α T M) (u : AtRate G α E N)
    (hb : 0 ≤ β) (gap : β < α) (hl : 0 ≤ L) (hm : 0 ≤ M) (hn : 0 ≤ N) (small : speed α β L ≤ 1/2)
    (k : ℕ) : ∃ Y Z : Finset J → A,
    FieldTerms B Ω Y ∧ FieldTerms B Ω Z ∧ Reach G Y (k*r+r) ∧
    AtRate G β Y (4*speed α β L*M) ∧ AtRate G β Z (4*speed α β L^(k+1)*M + 2*N) ∧
    turn F * (H + (∑ X, D X) + (∑ X, E X)) * star (turn F) =
      H + (∑ X, D X) + (∑ X, T X) + (∑ X, Y X) + (∑ X, Z X) := by
  obtain ⟨pd,rd',bd,td,ed,sd⟩ := split_price net f d a b hb gap hl hm small rf rd k
    (q:=0) (by norm_num [coefficient]) (ordinary_series f D)
  obtain ⟨pt,rt',bt,tt,et,st⟩ := split_price net f t a c hb gap hl hm small rf rt k
    (q:=1) (by norm_num [coefficient]) (base_series f eq)
  obtain ⟨pe,be,se⟩ := carry_tail net f e a u hb gap hl hn small
  refine ⟨adPoly F D 0 k + adPoly F T 1 k,adTail F D 0 (k+1) + adTail F T 1 (k+1) + adTail F E 0 0,
    pd.add pt,(td.add tt).add pe,rd'.add rt',(bd.add bt).weaken (by exact le_of_eq (by ring)),
    ((ed.add et).add be).weaken (by exact le_of_eq (by ring)),?_⟩
  simp only [mul_add,add_mul,Pi.add_apply,Finset.sum_add_distrib]
  rw [sd,se,sub_eq_iff_eq_add.mp st]; abel

#print axioms rotated_error
end RTwo
