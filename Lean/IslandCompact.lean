module

public import IslandBalls

public section
namespace RTwo
namespace Islands
open ROne Symm Spin Filter Topology PulseGrid
variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {C : ℝ}

/-- Use one ultrafilter, simultaneously for all depths and all sites of the
fixed system. No uniform compactness in the system size is assumed. -/
theorem compact_along {E : Type*} [NormedAddCommGroup E] [ProperSpace E] (f : ℕ → E)
    (h : ∀ n, ‖f n‖ ≤ C) : ∃ x : E, Tendsto f along (𝓝 x) := by
  have b : (↑((Ultrafilter.of (atTop : Filter ℕ)).map f) : Filter E) ≤ 𝓟 (Metric.closedBall (0:E) C) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    change ∀ᶠ n in along, f n ∈ Metric.closedBall (0:E) C
    exact Eventually.of_forall (fun n => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h n))
  obtain ⟨x,_,t⟩ := (isCompact_closedBall (0:E) C).ultrafilter_le_nhds _ b
  rw [Ultrafilter.coe_map] at t; exact ⟨x,t⟩

omit [CompleteSpace H] in
theorem op_limit (f : ℕ → Op H) (h : ∀ n, ‖f n‖ ≤ C) : ∃ x, Tendsto f along (𝓝 x) := by
  let _ := FiniteDimensional.proper ℂ (Op H)
  exact compact_along f h

variable {x : Op H} {f : ℕ → Op H}
omit [FiniteDimensional ℂ H] in
theorem skew_limit (t : Tendsto f along (𝓝 x)) (a : ∀ n, star (f n) = -f n) : star x = -x :=
  tendsto_nhds_unique_of_eventuallyEq t.star t.neg (Eventually.of_forall a)

omit [FiniteDimensional ℂ H] in
theorem unit_limit (t : Tendsto f along (𝓝 x)) (a : ∀ n, f n ∈ unitary (Op H)) : x ∈ unitary (Op H) :=
  ⟨tendsto_nhds_unique_of_eventuallyEq (t.star.mul t) tendsto_const_nhds (Eventually.of_forall fun n => (a n).1),
   tendsto_nhds_unique_of_eventuallyEq (t.mul t.star) tendsto_const_nhds (Eventually.of_forall fun n => (a n).2)⟩

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem comm_limit (t : Tendsto f along (𝓝 x)) {S : Op H} (a : ∀ n, Commute S (f n)) : Commute S x :=
  tendsto_nhds_unique_of_eventuallyEq (t.const_mul S) (t.mul_const S) (Eventually.of_forall fun n => (a n).eq)

variable [Fintype J] [DecidableEq J] {G : Geometry J (Op H)} {L : ℝ}
  {B : Finset J → Subring (Op H)} {Ω : Set (Op H)} {F : Finset J → Op H}

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem rate_entry (bill : AtRate G 2 F L) (zero : F ∅ = 0) (pos : 0 ≤ L) (X : Finset J) : ‖F X‖ ≤ L := by
  rcases X.eq_empty_or_nonempty with h|⟨i,hi⟩
  · simpa only [h,zero,norm_zero] using pos
  have c := bill i
  have r : 1 ≤ rateW G 2 X := Real.one_le_exp_iff.mpr (by positivity)
  exact (le_mul_of_one_le_left (norm_nonneg _) r).trans ((Finset.single_le_sum
    (fun Y _ => charged_nonneg G 2 F Y) (Finset.mem_filter.mpr ⟨Finset.mem_univ X,hi⟩)).trans c)

variable {E : J → Type*} [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
  {b : OrthonormalBasis (Config E) ℂ H} {Y : ℕ → Finset J → Op H}

theorem terms_limit (t : ∀ X, Tendsto (fun n => Y n X) along (𝓝 (F X)))
    (a : ∀ n, SkewTerms (algebra b) Ω (Y n)) : SkewTerms (algebra b) Ω F := by
  refine ⟨⟨tendsto_nhds_unique_of_eventuallyEq (t ∅) tendsto_const_nhds
    (Eventually.of_forall fun n => (a n).mem.1),?_⟩,fun X => skew_limit (t X) (fun n => (a n).adj X),
    fun S s X => comm_limit (t X) (fun n => (a n).sym S s X)⟩
  intro X; exact (algebra_closed b X).mem_of_tendsto (t X) (Eventually.of_forall fun n => (a n).mem.2 X)

#print axioms op_limit
#print axioms terms_limit
end Islands
end RTwo
