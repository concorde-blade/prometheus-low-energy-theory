module

public import DriveApprox

public section
namespace RTwo
namespace Drive
open Symm Response Amp Lines NormedSpace Set Filter Topology
variable {J H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nontrivial F]
  [FiniteDimensional ℂ H] {φ : Op H →⋆ₐ[ℂ] Op F} {B : Finset J → Subring (Op H)}
  {K P Z : Op H} {D : ℝ → Op F} {s : ℕ} {a b : ℝ}

omit [Nontrivial F] in
theorem Match.limit {xs : ℕ → List (Pulse J F ℂ)} {X : ℕ → Op F} {p : ℕ → ℝ} {U : Op F}
    (h : ∀ n, Match φ K D (mesh n) a b (xs n) (X n) (p n)) (tx : Tendsto X atTop (𝓝 U)) :
    Tendsto (fun n => run φ K (xs n)) atTop (𝓝 U) := by
  have z := mesh_zero.mul_const (b-a); rw [zero_mul] at z
  have t : Tendsto (fun n => run φ K (xs n)-X n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (h n).2.2) z)
  simpa only [sub_add_cancel,zero_add] using t.add tx

variable [FiniteDimensional ℂ F]

/-- Common discretizations with a common integrated physical cost. The
number of elementary factors is not bounded as the mesh tends to zero. -/
theorem product_formula (hk : star K = K) (hz : star Z = Z) (h : Pieces D a b)
    (loc : localControl φ B P s D a b) :
    ∃ (U V : Op F) (L : ℝ) (xs : ℕ → List (Pulse J F ℂ)) (p : ℕ → ℝ),
      Integral (generator (φ K) D) (speed D) a b U L ∧ Integral (generator (φ Z) D) (speed D) a b V L ∧
      0 ≤ L ∧ Tendsto (fun n => run φ K (xs n)) atTop (𝓝 U) ∧
      Tendsto (fun n => run φ Z (xs n)) atTop (𝓝 V) ∧ Tendsto p atTop (𝓝 L) ∧
      (∀ n, ∀ x ∈ xs n, Pulse.valid φ B P s x) ∧ (∀ n, ((xs n).map (Pulse.weight (silent F))).sum ≤ p n) := by
  choose xs X Y p valid cost hx hy using fun n => approximate hk hz h loc (mesh_pos n)
  obtain ⟨U,L,tu,tl⟩ := converge (fun n => (hx n).1)
  obtain ⟨V,M,tv,tm⟩ := converge (fun n => (hy n).1)
  have eq : M = L := tendsto_nhds_unique tm tl
  subst M
  refine ⟨U,V,L,xs,p,⟨X,p,fun n => (hx n).1,tu,tl⟩,⟨Y,p,fun n => (hy n).1,tv,tl⟩,
    ge_of_tendsto tl ?_,Match.limit hx tu,Match.limit hy tv,tl,valid,cost⟩
  exact Eventually.of_forall (fun n =>
    (Pulse.weight_le φ (silent F) B P s (xs n) (valid n)).1.trans (cost n))

#print axioms Match.limit
#print axioms product_formula
end Drive
end RTwo
