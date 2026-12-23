module

public import HalfLineEnd

public section
namespace RTwo
namespace Chrono
open Set Drive Filter Topology MeasureTheory CAR ROne Symm Relay
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] {D : Islands J} {B : Finset J → Subring (Op H)} {Γ : Set (Op H)}
  {F : ℝ → Finset J → Op H} {ys : ℕ → List (Finset J → Op H)} {M : ℝ} {U : Op H}

/-- Exact time evolution, with a limit at all real times tending to
infinity. Neither a chosen subsequence nor a sequence of time meshes is
part of this predicate. -/
@[expose] def arrival (F : ℝ → Finset J → Op H) (T : Finset (Finset J)) (V : Op H) :=
  ∃ X, (∀ b : ℝ, 0 ≤ b → Path F (fun t => total T (F t)) 0 b X) ∧
    (∀ t : ℝ, 0 ≤ t → X t ∈ unitary (Op H)) ∧
    (∀ b : ℝ, 0 ≤ b → ∀ Y, Path F (fun t => total T (F t)) 0 b Y → EqOn Y X (Icc 0 b)) ∧
    Tendsto X atTop (𝓝 V)

theorem arrive (net : Support B) (q : ∀ s : ℝ, 0 < s → nativeField D B Γ (F s))
    (p : ∀ b : ℝ, 0 ≤ b → Pieces F 0 b) (fin : IntegrableOn (fun s => actual D cruise (F s)) (Ioi 0))
    (m : ∀ n, cells F 0 (ys n)) (late : Tendsto (fun n => (0:ℝ)+(ys n).length) atTop atTop)
    (T : Finset (Finset J)) (lim : Tendsto (fun n => march (total T) (ys n)) atTop (𝓝 U)) :
    arrival F T U := by
  obtain ⟨X,x,u,uniq⟩ := global_path p (total_cont T) (fun t ht => skew_total _ (q t ht).1.adj _)
  refine ⟨X,x,u,uniq,limit_all_times net p q x fin late ?_⟩
  exact lim.congr' (Eventually.of_forall fun n => (path_product (m n) _ (x _ (cell_pieces (m n)).ordered)).symm)

/-- S4 in the one fixed weight exp(r^(1/32)). The generator is even and
termwise symmetric for the original graded net, and each nonzero support
stays on one actual component. -/
@[expose] def integrated (D : Islands J) (B : Finset J → Subring (Op H)) (Γ : Set (Op H))
    (U : Op H) (M : ℝ) :=
  ∃ F : ℝ → Finset J → Op H,
    (∀ b : ℝ, 0 ≤ b → Pieces F 0 b) ∧ (∀ t : ℝ, 0 < t → nativeField D B Γ (F t)) ∧
    IntegrableOn (fun s => actual D cruise (F s)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), actual D cruise (F t)) ≤ M ∧ arrival F Finset.univ U ∧
    ∀ W : Finset J, ∃ V ∈ unitary (Op H), V ∈ B W ∧ (∀ Z ∈ Γ, Commute Z V) ∧ arrival F (allowed W) V ∧
      ∀ (S : Finset J) (r : ℕ) (x : Op H), (∀ i ∈ S, D.disk i r ⊆ W) →
        (∀ Y, Disjoint S Y → ∀ y ∈ B Y, Commute x y) →
        let bound := ‖x‖ * S.card * Real.exp (2*M - stretch r)
        ‖act U x - act V x‖ ≤ bound ∧ ‖act (star U) x - act (star V) x‖ ≤ bound

variable [FiniteDimensional ℂ H]

set_option maxHeartbeats 1000000 in
theorem literal_generation (net : Support B) (z : D.net_Generated net Γ U M) : integrated D B Γ U M := by
  obtain ⟨xs,R,Y,u,q,regions⟩ := local_limits net z
  obtain ⟨F,m⟩ := common_cells D xs R Y
  have late := horizon D xs R Y
  have p (b : ℝ) (hb : 0 ≤ b) : Pieces F 0 b := by
    obtain ⟨n,hn⟩ := (late.eventually (eventually_ge_atTop b)).exists
    exact left_pieces (cell_pieces (m n)) ⟨hb,hn⟩
  have native (t : ℝ) (ht : 0 < t) : nativeField D B Γ (F t) := by
    obtain ⟨n,hn⟩ := (late.eventually (eventually_ge_atTop t)).exists
    exact (q n).1 _ (from_cell (m n) t ⟨ht,hn⟩)
  obtain ⟨fin,cost⟩ := whole_cost m late (fun n => (q n).2)
  refine ⟨F,p,native,fin,cost,arrive net native p fin m late _ ?_,?_⟩
  · simpa only [march_full] using u
  · intro W; obtain ⟨V,v,l,s,t,e⟩ := regions W
    exact ⟨V,v,l,s,arrive net native p fin m late _ t,e⟩

#print axioms arrive
#print axioms literal_generation
end Chrono
end RTwo
