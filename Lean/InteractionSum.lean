module

public import TermLaws

public section
namespace RTwo
open ROne Filter
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {F : Finset J → A} {β L : ℝ} {Ω : Set A}
  {U : ℕ → Finset J → A} {p : ℕ → ℝ}

theorem AtRate.point (a : AtRate G β F L) (hb : 0 ≤ β) (hL : 0 ≤ L) (h : F ∅ = 0)
    (X : Finset J) : ‖F X‖ ≤ L := by
  rcases X.eq_empty_or_nonempty with z|⟨i,hi⟩
  · simpa only [z,h,norm_zero] using hL
  have w : 1 ≤ rateW G β X := Real.one_le_exp (by positivity)
  refine (le_mul_of_one_le_left (norm_nonneg _) w).trans ?_
  exact (Finset.single_le_sum (f:=charged G β F) (fun Y _ => charged_nonneg _ _ _ Y)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ X,hi⟩)).trans (a i)

@[expose] noncomputable def sumInteraction (U : ℕ → Finset J → A) (X : Finset J) := ∑' n, U n X

theorem AtRate.limit (a : ∀ n, AtRate G β (U n) (p n)) (hp : HasSum p L)
    (sm : ∀ X, Summable fun n => ‖U n X‖) : AtRate G β (sumInteraction U) L := by
  intro i
  let b (X : Finset J) := rateW G β X * ∑' n, ‖U n X‖
  calc
    _ ≤ ∑ X with i ∈ X, b X := by
      apply Finset.sum_le_sum; intro X _
      exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (sm X)) (Real.exp_pos _).le
    _ ≤ _ := by
      have h (X : Finset J) : HasSum (fun n => charged G β (U n) X) (b X) :=
        (sm X).hasSum.mul_left _
      have t := hasSum_sum (f:=fun X n => charged G β (U n) X) (s:=Finset.univ.filter (fun X => i ∈ X))
        (a:=b) (fun X _ => h X)
      exact hasSum_le (fun n => a n i) t hp

theorem AtRate.finite (a : ∀ n, AtRate G β (U n) (p n)) (s : Finset ℕ) :
    AtRate G β (∑ n ∈ s, U n) (∑ n ∈ s, p n) := by
  induction s using Finset.induction_on with
  | empty => intro i; simp [charged]
  | @insert n t h ih => rw [Finset.sum_insert h,Finset.sum_insert h]; exact (a n).add ih

omit [Fintype J] [DecidableEq J] in
theorem Reach.finite {R : ℕ} {s : Finset ℕ} (a : ∀ n ∈ s, Reach G (U n) R) :
    Reach G (∑ n ∈ s, U n) R := by
  intro X hx; by_contra gt; apply hx; rw [Finset.sum_apply]; apply Finset.sum_eq_zero
  intro n hn; by_contra ne; exact gt (a n hn X ne)

variable [StarRing A]

omit [Fintype J] [DecidableEq J] in
theorem FieldTerms.finite (a : ∀ n, FieldTerms B Ω (U n)) (s : Finset ℕ) :
    FieldTerms B Ω (∑ n ∈ s, U n) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact FieldTerms.zero _ _
  | @insert n t h ih => rw [Finset.sum_insert h]; exact (a n).add ih

variable [NormedAlgebra ℝ A] [CompleteSpace A] [ContinuousStar A] (net : Regions G B)

omit [Fintype J] [DecidableEq J] [CompleteSpace A] in include net in
theorem FieldTerms.limit (a : ∀ n, FieldTerms B Ω (U n)) (sm : ∀ X, Summable fun n => U n X) :
    FieldTerms B Ω (sumInteraction U) := by
  have h (X) := (sm X).hasSum.tendsto_sum_nat
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simp [sumInteraction,fun n => (a n).mem.1]
  · intro X; exact (net.closed X).mem_of_tendsto (h X) (Eventually.of_forall
      (fun s => (B X).sum_mem (fun n _ => (a n).mem.2 X)))
  · intro X; exact tendsto_nhds_unique (h X).star (by simpa only [sumInteraction,star_sum,fun n => (a n).adj X] using h X)
  · intro z hz X; exact tendsto_nhds_unique (tendsto_const_nhds.mul (h X))
      (by simpa only [sumInteraction,Finset.mul_sum,Finset.sum_mul,fun n => (a n).sym z hz X |>.eq] using
        ((h X).mul (tendsto_const_nhds (x:=z))))

include net in
theorem sum_rate (a : ∀ n, FieldTerms B Ω (U n)) (b : ∀ n, AtRate G β (U n) (p n))
    (hb : 0 ≤ β) (hp : ∀ n, 0 ≤ p n) (sp : HasSum p L) :
    FieldTerms B Ω (sumInteraction U) ∧ AtRate G β (sumInteraction U) L ∧
    HasSum (fun n => ∑ X, U n X) (∑ X, sumInteraction U X) := by
  have le (X) (n) := (b n).point hb (hp n) (a n).mem.1 X
  have sm (X) : Summable (fun n => U n X) := sp.summable.of_norm_bounded (le X)
  have sm' (X) : Summable (fun n => ‖U n X‖) := sp.summable.of_norm_bounded
    (by intro n; rw [norm_norm]; exact le X n)
  exact ⟨FieldTerms.limit net a sm,AtRate.limit b sp sm',
    hasSum_sum (f:=fun X n => U n X) (fun X _ => (sm X).hasSum)⟩

#print axioms AtRate.limit
#print axioms FieldTerms.limit
#print axioms sum_rate
end RTwo
