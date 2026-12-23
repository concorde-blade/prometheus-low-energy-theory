module

public import TaylorBounds

public section
namespace RTwo
open ROne NormedSpace
variable {J A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [DecidableEq J] [Fintype J]
  {G : Geometry J A} {B : Finset J → Subring A} {F D : Finset J → A} {q k : ℕ} {Y H : A}
  {α β L M : ℝ} {Ω : Set A} {r s : ℕ}

@[expose] noncomputable def turn (F : Finset J → A) := exp (∑ X, F X)

omit [NormedAlgebra ℝ A] [Fintype J] [DecidableEq J] in
theorem nested_next (S H : A) (n : ℕ) : nestedAd S H (n+1) = nestedAd S (bracket S H) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nestedAd,ih]; rfl

theorem ad_split (one : coefficient q 0 = 1)
    (whole : HasSum (fun n => ∑ X, adTerm F D q n X) Y)
    (tail : HasSum (fun n => ∑ X, adTerm F D q (n+(k+1)) X) (∑ X, adTail F D q (k+1) X)) :
    Y = (∑ X, D X) + (∑ X, adPoly F D q k X) + ∑ X, adTail F D q (k+1) X := by
  have h := whole.unique ((hasSum_nat_add_iff (f:=fun n => ∑ X, adTerm F D q n X) (k+1)).mp tail)
  rw [h,Finset.sum_range_succ',term_sum F D q 0,one,one_smul,nestedAd]
  simp only [adPoly,Finset.sum_apply]
  rw [Finset.sum_comm (f:=fun X n => adTerm F D q (n+1) X)]
  abel

variable [StarRing A] [StarModule ℝ A] [CompleteSpace A] [CStarRing A] [Nontrivial A]

omit [NormedAlgebra ℝ A] [DecidableEq J] [StarModule ℝ A] [CompleteSpace A] [CStarRing A] [Nontrivial A] in
theorem turn_skew (f : SkewTerms B Ω F) : star (∑ X, F X) = - ∑ X, F X := by
  rw [star_sum]; simp only [f.adj,Finset.sum_neg_distrib]

theorem ordinary_series (f : SkewTerms B Ω F) (D : Finset J → A) :
    HasSum (fun n => ∑ X, adTerm F D 0 n X) (turn F * (∑ X, D X) * star (turn F)) := by
  simpa only [term_sum,coefficient,add_zero,turn,one_smul,one_pow,one_div] using
    conjugation_series (turn_skew f) (∑ X, D X) 1

theorem base_series (f : SkewTerms B Ω F) (eq : bracket (∑ X, F X) H = ∑ X, D X) :
    HasSum (fun n => ∑ X, adTerm F D 1 n X) (turn F * H * star (turn F) - H) := by
  have h := conjugation_series (turn_skew f) H 1
  have t := (hasSum_nat_add_iff' (f:=fun n : ℕ => ((1:ℝ)^n/(n.factorial:ℝ)) •
    nestedAd (∑ X, F X) H n) 1).mpr h
  simpa only [term_sum,coefficient,turn,one_smul,one_pow,one_div,Finset.sum_range_one,
    Nat.factorial_zero,Nat.cast_one,inv_one,nested_next,eq,show nestedAd (∑ X, F X) H 0 = H from rfl] using t

variable (net : Regions G B) (f : SkewTerms B Ω F) (d : FieldTerms B Ω D)
  (a : AtRate G α F L) (b : AtRate G α D M) (hb : 0 ≤ β) (gap : β < α) (hl : 0 ≤ L) (hm : 0 ≤ M)
  (small : speed α β L ≤ 1/2)

include net f d a b hb gap hl hm small in
/-- Even an infinite-range error can be fed into the next rotation. -/
theorem carry_tail : FieldTerms B Ω (adTail F D 0 0) ∧ AtRate G β (adTail F D 0 0) (2*M) ∧
    turn F * (∑ X, D X) * star (turn F) = ∑ X, adTail F D 0 0 X := by
  obtain ⟨pr,bd,h⟩ := tail_price net f d a b hb gap hl hm small 0 0
  rw [pow_zero,mul_one] at bd
  exact ⟨pr,bd,(ordinary_series f D).unique h⟩

omit [Nontrivial A] in include net f d a b hb gap hl hm small in
/-- A finite polynomial through degree k and a genuine per-site remainder,
for the action on a term or on a first commutator with H₀. -/
theorem split_price (rf : Reach G F r) (rd : Reach G D s) (k : ℕ) (one : coefficient q 0 = 1)
    (whole : HasSum (fun n => ∑ X, adTerm F D q n X) Y) :
    FieldTerms B Ω (adPoly F D q k) ∧ Reach G (adPoly F D q k) (k*r+s) ∧
    AtRate G β (adPoly F D q k) (2*speed α β L*M) ∧
    FieldTerms B Ω (adTail F D q (k+1)) ∧ AtRate G β (adTail F D q (k+1)) (2*speed α β L^(k+1)*M) ∧
    Y = (∑ X, D X) + (∑ X, adPoly F D q k X) + ∑ X, adTail F D q (k+1) X := by
  obtain ⟨p,c⟩ := poly_price net f d a b hb gap hl hm small q k
  obtain ⟨v,w,h⟩ := tail_price net f d a b hb gap hl hm small q (k+1)
  exact ⟨p,poly_reach net f d rf rd q k,c,v,w,ad_split one whole h⟩

#print axioms base_series
#print axioms carry_tail
#print axioms split_price
end RTwo
