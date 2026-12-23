module

public import NormalIteration

public section
namespace RTwo
open ROne
variable {J A : Type*} [NormedRing A] [StarRing A] [DecidableEq J] [Fintype J]
  {G : Geometry J A} {B : Finset J → Subring A} {Ω : Set A} {q : Finset J → A}
  {T D F E : Finset J → A} {α L V C l : ℝ} {r d k : ℕ}

@[expose] noncomputable def barePrice (V : ℝ) (d r k : ℕ) (L : ℝ) := finiteFee V d r (2+k) * L
@[expose] noncomputable def normalPrice (g V : ℝ) (d r k : ℕ) (L : ℝ) :=
  finalPrice g k k (barePrice V d r k L)
@[expose] noncomputable def normalRadius (g V : ℝ) (d r k : ℕ) (L : ℝ) :=
  min 1 (rotationRadius g k k (barePrice V d r k L))

theorem barePrice_nonneg (V : ℝ) (d r k : ℕ) (h : 0 ≤ L) : 0 ≤ barePrice V d r k L :=
  mul_nonneg (Real.exp_pos _).le h

theorem normalPrice_nonneg (g V : ℝ) (d r k : ℕ) (h : 0 ≤ L) : 0 ≤ normalPrice g V d r k L :=
  (barePrice_nonneg V d r k h).trans (finalPrice_ge g k k (barePrice_nonneg V d r k h))

theorem normalRadius_pos {g : ℝ} (hg : 0 < g) (V : ℝ) (d r k : ℕ) (h : 0 ≤ L) :
    0 < normalRadius g V d r k L := lt_min zero_lt_one (rotationRadius_pos hg (barePrice_nonneg V d r k h) _ _)

omit [StarRing A] in
theorem zero_price (h : 0 ≤ C) : AtRate G α 0 C := by intro i; simpa [charged] using h

omit [StarRing A] [DecidableEq J] [Fintype J] in
theorem zero_reach (G : Geometry J A) (r : ℕ) : Reach G (0 : Finset J → A) r :=
  fun _ h => False.elim (h rfl)

omit [StarRing A] in
theorem price_contact (a : AtRate G 2 T C) : Contact G id T 1 C := by
  have p := a.toContact (β:=1) (by norm_num) zero_le_one; norm_num at p; exact p

theorem finish_split (valid : ValidSplit G B Ω q D F E r k (k+1) 2 C l) (hl : 0 ≤ l) (lt : l ≤ 1)
    (hc : 0 ≤ C) (H : A) :
    FieldTerms B Ω D ∧ FieldTerms B Ω (F+E) ∧ Blocks q D ∧ Reach G D r ∧
    Contact G id D 1 (C*l) ∧ Contact G id (F+E) 1 (2*C*l^(k+1)) ∧
    Contact G id (D+(F+E)) 1 (3*C*l) ∧ fieldH H D F E = H + ∑ X, (D+(F+E)) X := by
  obtain ⟨d,f,e,b,rd,_,ad,af,ae⟩ := valid
  have err := (af.add ae).weaken (show C*l^(k+1) + C*l^(k+1) ≤ 2*C*l^(k+1) from le_of_eq (by ring))
  refine ⟨d,f.add e,b,rd,price_contact ad,price_contact err,price_contact ((ad.add err).weaken ?_),?_⟩
  · have h := mul_le_mul_of_nonneg_left (weak_power hl lt (by omega : 1 ≤ k+1)) hc
    linarith only [h]
  · simp only [fieldH,Pi.add_apply,Finset.sum_add_distrib]; abel

variable [NormedAlgebra ℝ A] [StarModule ℝ A]

theorem initial_split (net : Regions G B) (growth : Growth G V d) (terms : FieldTerms B Ω T)
    (range : Reach G T r) (bound : Price T L) (h : 0 ≤ L) (q : Finset J → A) (k : ℕ) (t : ℝ) :
    ValidSplit G B Ω q 0 (t • T) 0 r k 1 (2+k) (barePrice V d r k L) |t| := by
  have c := barePrice_nonneg V d r k h
  refine ⟨FieldTerms.zero _ _,FieldTerms.smul net terms t,FieldTerms.zero _ _,fun X => Commute.zero_left _,
    zero_reach _ _,range.smul _,zero_price (by positivity),?_,zero_price (by positivity)⟩
  have p := (finite_rate growth (by positivity : (0:ℝ) ≤ 2+k) range bound).smul t
  rw [pow_one,mul_comm (barePrice _ _ _ _ _)]; exact p

omit [StarRing A] [DecidableEq J] [StarModule ℝ A] in
theorem seed_identity (H : A) (T : Finset J → A) (t : ℝ) :
    fieldH H 0 (t • T) 0 = H + t • (∑ X, T X) := by simp [fieldH,Finset.smul_sum]

#print axioms normalRadius_pos
#print axioms initial_split
#print axioms finish_split
end RTwo
