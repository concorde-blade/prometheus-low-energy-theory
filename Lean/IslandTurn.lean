module

public import IslandCompact

public section
namespace RTwo
namespace Islands
open ROne Symm Spin Filter Topology PulseGrid NormedSpace
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {E : J → Type*} [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
  {D : Islands J} {b : OrthonormalBasis (Config E) ℂ H} {F : Finset J → Op H}
  {Y : ℕ → Finset J → Op H} {r : ℕ} {L : ℝ} {P : Op H} {Ω : Set (Op H)}

theorem rate_limit (t : ∀ X, Tendsto (fun n => Y n X) along (𝓝 (F X)))
    (h : ∀ n, AtRate (geometry b (D.fill n)) 2 (Y n) L) (m : ℕ) :
    AtRate (geometry b (D.fill m)) 2 F L := by
  intro i; let G := geometry b (D.fill m)
  apply le_of_tendsto (tendsto_finsetSum (f:=fun X n => charged G 2 (Y n) X)
    (a:=charged G 2 F) _ (fun X _ => (t X).norm.const_mul _))
  apply along_top; filter_upwards [eventually_ge_atTop m] with n le
  apply le_trans _ (h n i); apply Finset.sum_le_sum; intro X _
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (add_le_add_right (Nat.cast_le.mpr (D.extent_mono b le X)) _) (by norm_num))) (norm_nonneg _)

theorem reach_limit (t : ∀ X, Tendsto (fun n => Y n X) along (𝓝 (F X)))
    (h : ∀ n, Reach (geometry b (D.fill n)) (Y n) r) (X : Finset J) (ne : F X ≠ 0) : D.near X r := by
  by_contra no
  apply ne; apply tendsto_nhds_unique_of_eventuallyEq (t X) tendsto_const_nhds
  apply along_top; filter_upwards [eventually_ge_atTop r] with n hn
  by_contra z; exact no (D.fill_near (hn.trans_lt (D.gap_gt n).2.1) (h n X z))

/-- Stepwise compactness keeps the actual chronological list, not just a
unitary with the correct spectrum. In particular the P--P block stays zero. -/
theorem one_turn (a : ∀ n, SkewTerms (algebra b) Ω (Y n))
    (h : ∀ n, Reach (geometry b (D.fill n)) (Y n) r)
    (q : ∀ n, AtRate (geometry b (D.fill n)) 2 (Y n) L)
    (p : ∀ n, P*(∑ X, Y n X)*P = 0) (pos : 0 ≤ L) :
    ∃ F, SkewTerms (algebra b) Ω F ∧ (∀ X, F X ≠ 0 → D.near X r) ∧
      (∀ m, AtRate (geometry b (D.fill m)) 2 F L) ∧ P*(∑ X, F X)*P = 0 ∧
      Tendsto (fun n => turn (Y n)) along (𝓝 (turn F)) ∧
      (∀ S, (∀ n, Y n = S) → F = S) := by
  choose F t using fun X => op_limit (fun n => Y n X) (fun n => rate_entry (q n) (a n).mem.1 pos X)
  have ts := tendsto_finsetSum (f:=fun X n => Y n X) (a:=F) Finset.univ (fun X _ => t X)
  refine ⟨F,terms_limit t a,reach_limit t h,rate_limit t q,
    tendsto_nhds_unique_of_eventuallyEq ((ts.const_mul P).mul_const P) tendsto_const_nhds
      (Eventually.of_forall p),?_,?_⟩
  · let +nondep : NormedAlgebra ℚ (Op H) := .restrictScalars ℚ ℝ (Op H)
    exact ts.exp
  · intro S same; funext X
    exact tendsto_nhds_unique_of_eventuallyEq (t X) tendsto_const_nhds
      (Eventually.of_forall fun n => congrFun (same n) X)

#print axioms one_turn
end Islands
end RTwo
