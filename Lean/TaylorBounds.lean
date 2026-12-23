module

public import InteractionSum

public section
namespace RTwo
open ROne
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {F D : Finset J → A} {α β L M w : ℝ} {Ω : Set A} {r s : ℕ}

/-- The offset 1 handles H₀ via its first commutator; its extensive total
norm never appears. Offset 0 handles all ordinary conjugations. -/
@[expose] noncomputable def coefficient (q n : ℕ) : ℝ := (Nat.factorial (n+q):ℝ)⁻¹

theorem factor_cancel (q n : ℕ) (hw : 0 ≤ w) (hm : 0 ≤ M) :
    |coefficient q n| * ((n.factorial:ℝ) * w ^ n * M) ≤ w ^ n * M := by
  unfold coefficient; rw [abs_of_nonneg (by positivity),← mul_assoc,← mul_assoc]
  have h : (n.factorial:ℝ) ≤ (Nat.factorial (n+q):ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_right n q)
  have z : ((Nat.factorial (n+q):ℝ))⁻¹ * n.factorial ≤ 1 := by
    rw [← div_eq_inv_mul,div_le_one (by positivity)]; exact h
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) z) hm

theorem geom_tail (hw : 0 ≤ w) (small : w ≤ 1/2) (hm : 0 ≤ M) (m : ℕ) :
    HasSum (fun n : ℕ => w^(n+m)*M) ((1-w)⁻¹*(w^m*M)) ∧ (1-w)⁻¹*(w^m*M) ≤ 2*w^m*M := by
  have lt : w < 1 := by linarith only [small]
  constructor
  · simpa only [pow_add,mul_assoc] using (hasSum_geometric_of_lt_one hw lt).mul_right (w^m*M)
  · rw [mul_assoc (2:ℝ)]; apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr lt)]; linarith only [small]

variable [NormedAlgebra ℝ A]
@[expose] noncomputable def adTerm (F D : Finset J → A) (q n : ℕ) : Finset J → A :=
  coefficient q n • chains F D n
@[expose] noncomputable def adTail (F D : Finset J → A) (q m : ℕ) :=
  sumInteraction (fun n => adTerm F D q (n+m))
@[expose] noncomputable def adPoly (F D : Finset J → A) (q k : ℕ) :=
  ∑ n ∈ Finset.range k, adTerm F D q (n+1)

theorem term_sum (F D : Finset J → A) (q n : ℕ) :
    ∑ X, adTerm F D q n X = coefficient q n • nestedAd (∑ X, F X) (∑ X, D X) n := by
  simp only [adTerm,Pi.smul_apply,← Finset.smul_sum,chains_total]

variable [StarRing A] [StarModule ℝ A] (net : Regions G B) (f : SkewTerms B Ω F) (d : FieldTerms B Ω D)
  (a : AtRate G α F L) (b : AtRate G α D M) (hb : 0 ≤ β) (gap : β < α) (hl : 0 ≤ L) (hm : 0 ≤ M)
  (small : speed α β L ≤ 1/2)
include net f d in
theorem term_laws (q n : ℕ) : FieldTerms B Ω (adTerm F D q n) :=
  FieldTerms.smul net (chains_laws net f d n) _

omit [StarModule ℝ A] in include net f d a b hb gap hl hm in
theorem term_price (q n : ℕ) : AtRate G β (adTerm F D q n) (speed α β L ^ n * M) :=
  ((chains_price net f.mem d.mem a b hb gap hl hm n).smul _).weaken
    (factor_cancel q n (speed_nonneg gap hl) hm)

omit [StarModule ℝ A] in include net f d in
theorem poly_reach (rf : Reach G F r) (rd : Reach G D s) (q k : ℕ) :
    Reach G (adPoly F D q k) (k*r+s) := by
  apply Reach.finite; intro n hn
  exact ((chains_reach net f.mem d.mem rf rd (n+1)).smul _).enlarge
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.mem_range.mp hn)) s)

include net f d a b hb gap hl hm small in
theorem poly_price (q k : ℕ) : FieldTerms B Ω (adPoly F D q k) ∧
    AtRate G β (adPoly F D q k) (2*speed α β L*M) := by
  have price (n : ℕ) := term_price net f d a b hb gap hl hm q (n+1)
  obtain ⟨h,j⟩ := geom_tail (speed_nonneg gap hl) small hm 1
  refine ⟨FieldTerms.finite (U:=fun n => adTerm F D q (n+1)) (fun n => term_laws net f d q (n+1)) _,?_⟩
  have r := h.summable.sum_le_tsum (Finset.range k) (fun n _ => mul_nonneg (pow_nonneg (speed_nonneg gap hl) _) hm)
  rw [h.tsum_eq,pow_one] at r; rw [pow_one] at j
  exact (AtRate.finite (U:=fun n => adTerm F D q (n+1)) (p:=fun n => speed α β L ^ (n+1) * M)
    price (Finset.range k)).weaken (r.trans j)

variable [CompleteSpace A] [ContinuousStar A]
include net f d a b hb gap hl hm small in
theorem tail_price (q m : ℕ) : FieldTerms B Ω (adTail F D q m) ∧
    AtRate G β (adTail F D q m) (2*speed α β L^m*M) ∧
    HasSum (fun n => ∑ X, adTerm F D q (n+m) X) (∑ X, adTail F D q m X) := by
  obtain ⟨h,j⟩ := geom_tail (speed_nonneg gap hl) small hm m
  obtain ⟨v,pr,sm⟩ := sum_rate net (U:=fun n => adTerm F D q (n+m))
    (fun n => term_laws net f d q (n+m)) (fun n => term_price net f d a b hb gap hl hm q (n+m))
    hb (fun n => mul_nonneg (pow_nonneg (speed_nonneg gap hl) _) hm) h
  exact ⟨v,pr.weaken j,sm⟩

#print axioms term_price
#print axioms poly_price
#print axioms tail_price
end RTwo
