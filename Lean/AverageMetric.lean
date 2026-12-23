module

public import AverageLaws

public section
namespace RTwo
namespace Symm
variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : Set (Op H)} {R : Super H} {S Y : Op H} (m r : J → Op H)

omit [CompleteSpace H] in
theorem mix_sq (x y : H) : ‖mix x y‖^2 ≤ (‖x‖^2 + ‖y‖^2) / 2 := by
  linarith only [mix_quad x y,sq_nonneg ‖x-y‖]

omit [CompleteSpace H] in
theorem mix_image (A : Op H) (x y : H) : A (mix x y) = mix (A x) (A y) := by
  rw [mix,mix,A.map_smul_of_tower,map_add]

omit [CompleteSpace H] in
theorem mix_col (R T : Super H) (x : H) :
    (∑ j, ‖m j (mix R T (r j) x)‖ ^ 2) ≤
    ((∑ j, ‖m j (R (r j) x)‖ ^ 2) + ∑ j, ‖m j (T (r j) x)‖ ^ 2) / 2 := by
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_le_sum; intro j _; rw [mix_apply,mix_vec,mix_image]; exact mix_sq _ _

theorem rotated_term (hu : S ∈ unitary (Op H)) (h : Commute S Y) (X : Op H) (x : H) :
    ‖Y (adjointAction S X x)‖ = ‖Y (X (star S x))‖ := by
  change ‖(Y*S) (X (star S x))‖ = _; rw [← h.eq]; exact unitary_norm hu.1 _

omit [CompleteSpace H] in
theorem col_closed (F : H → ℝ) : IsClosed {T : Super H | ∀ x, (∑ j, ‖m j (T (r j) x)‖ ^ 2) ≤ F x} := by
  rw [Set.ofPred_forall]; apply isClosed_iInter; intro x
  apply isClosed_le _ continuous_const; apply continuous_finsetSum; intro j _
  exact ((m j).continuous.comp ((eval_cont (r j)).clm_apply continuous_const)).norm.pow 2

/-- A quadratic comparison for every vector is stable under one common
average of the rows, with no enlargement of the comparison coefficient. -/
theorem keep_bound (hr : R ∈ hull Ω) (hu : ∀ S ∈ Ω, S ∈ unitary (Op H))
    (comm : ∀ S ∈ Ω, ∀ j, Commute S (m j)) (F : H → ℝ)
    (invariant : ∀ S ∈ Ω, ∀ x, F (star S x) = F x)
    (bound : ∀ x, (∑ j, ‖m j (r j x)‖ ^ 2) ≤ F x) :
    ∀ x, (∑ j, ‖m j (R (r j) x)‖ ^ 2) ≤ F x := by
  apply (mem_hull Ω).mp hr {T | ∀ x, (∑ j, ‖m j (T (r j) x)‖ ^ 2) ≤ F x}
  refine ⟨col_closed m r F,bound,?_,?_⟩
  · intro U a V b x
    exact (mix_col m r U V x).trans (by linarith only [a x,b x])
  · intro S h U a x
    apply le_trans _ ((a (star S x)).trans_eq (invariant S h x))
    apply Finset.sum_le_sum; intro j _
    exact (congrArg (· ^ 2) (rotated_term (hu S h) (comm S h j) (U (r j)) x)).le

theorem form_invariant (hu : S ∈ unitary (Op H)) (h : Commute S Y) (x : H) :
    form Y (star S x) = form Y x := by
  rw [← dress_form,star_star,h.eq,mul_assoc,hu.2,mul_one]

#print axioms keep_bound
#print axioms form_invariant
end Symm
end RTwo
