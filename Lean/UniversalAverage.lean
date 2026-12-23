module

public import SuperMass

public section
namespace RTwo
namespace Symm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (Ω : Set (Op H))

/-- Test against arbitrary closed midpoint-stable constraints which hold for
the identity and persist under postcomposition by each symmetry. -/
@[expose] def Stable (F : Set (Super H)) : Prop :=
  IsClosed F ∧ 1 ∈ F ∧ (∀ R ∈ F, ∀ T ∈ F, mix R T ∈ F) ∧
    ∀ S ∈ Ω, ∀ R ∈ F, (adjointAction S).comp R ∈ F

@[expose] def hull : Set (Super H) := ⋂ F ∈ {F | Stable Ω F}, F

theorem mem_hull {R : Super H} : R ∈ hull Ω ↔ ∀ F, Stable Ω F → R ∈ F := by
  simp only [hull,Set.mem_iInter,Set.mem_ofPred_eq]

theorem hull_stable : Stable Ω (hull Ω) := by
  refine ⟨isClosed_biInter (fun _ h => h.1), (mem_hull Ω).mpr (fun _ h => h.2.1),?_,?_⟩
  · intro R hr T ht
    exact (mem_hull Ω).mpr fun F h => h.2.2.1 R ((mem_hull Ω).mp hr F h) T ((mem_hull Ω).mp ht F h)
  · intro S hs R hr
    exact (mem_hull Ω).mpr fun F h => h.2.2.2 S hs R ((mem_hull Ω).mp hr F h)

variable [Nontrivial H] (hu : ∀ S ∈ Ω, S ∈ unitary (Op H))
include hu in
theorem hull_contract {R : Super H} (h : R ∈ hull Ω) : ‖R‖ ≤ 1 := by
  apply (mem_hull Ω).mp h {T | ‖T‖ ≤ 1}
  refine ⟨?_,?_,?_,?_⟩
  · have eq : {T : Super H | ‖T‖ ≤ 1} = Metric.closedBall (0:Super H) 1 := by
      ext T; rw [Metric.mem_closedBall,Set.mem_ofPred_eq,dist_zero_right T]
    rw [eq]; exact Metric.isClosed_closedBall
  · change ‖(1:Super H)‖ ≤ 1; rw [norm_one]
  · intro T ht U hU; change ‖T‖ ≤ 1 at ht; change ‖U‖ ≤ 1 at hU
    exact (mix_bound T U).trans (by linarith only [ht,hU])
  · intro S hs T ht; change ‖T‖ ≤ 1 at ht
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro x
    exact (adjoint_bound (hu S hs) _).trans ((T.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _)))

variable [FiniteDimensional ℂ H]
include hu in
/-- One common complex-linear contraction for all inputs. No finite group,
commuting generators, or measure on a symmetry group is required. -/
theorem average_exists : ∃ R : Super H, R ∈ hull Ω ∧ ∀ S ∈ Ω, ∀ X, Commute S (R X) := by
  let _ := FiniteDimensional.proper ℂ (Super H)
  have stable := hull_stable Ω
  have compact : IsCompact (hull Ω) := (isCompact_closedBall (0:Super H) 1).of_isClosed_subset stable.1
    (fun R h => Metric.mem_closedBall.mpr ((dist_zero_right R).le.trans (hull_contract Ω hu h)))
  let b := stdOrthonormalBasis ℂ H
  let a := Module.finBasis ℂ (Op H)
  obtain ⟨R,hr,low⟩ := compact.exists_isMinOn ⟨1,stable.2.1⟩ (mass_cont b a).continuousOn
  refine ⟨R,hr,?_⟩; intro S hs X
  have eq := strict_minimum b a (mass_invariant b a (hu S hs) R)
    (low (stable.2.2.1 R hr _ (stable.2.2.2 S hs R hr)))
  have point : R X = S * R X * star S := ContinuousLinearMap.ext_iff.mp eq X
  exact (show S * R X = R X * S from calc
    _ = S * R X * star S * S := by rw [mul_assoc _ (star S),(hu S hs).1,mul_one]
    _ = R X * S := congrArg (· * S) point.symm)

#print axioms hull_contract
#print axioms average_exists
end Symm
end RTwo
