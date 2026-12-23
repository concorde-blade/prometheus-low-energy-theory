module

public import IslandCompare

public section
namespace RTwo
namespace Islands
open ROne Symm Spin Filter Topology PulseGrid NormedSpace Thermal Stats Relay
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {E : J → Type*} [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
  {D : Islands J} {b : OrthonormalBasis (Config E) ℂ H} {Γ : Set (Op H)} {W : Op H}
  {V rate β t : ℝ} {a k : ℕ} {z : Schedule V a rate}

/-- Reuse the finite-metric response estimates for this very same W.
No change of the generators or of the gauge takes place. -/
theorem intrinsic.restore (p : D.intrinsic b Γ z W (β*|t|^k)) :
    ∀ᶠ n in atTop, FlowWitness (locked (geometry b (D.fill n)) Γ) z W ((2*β)*|t|^k) := by
  obtain ⟨R,Y,rad,loc,lim,sm,cost⟩ := p
  filter_upwards [D.restore_cost b sm cost] with n h
  refine ⟨R,Y,rad,?_,lim,h.1,?_⟩
  · intro j i; refine ⟨(mem_locked _ _).mpr ⟨?_,(loc j i).2.2⟩,(loc j i).2.1⟩
    exact algebra_mono b (D.disk_sub n i (2*R j)) (loc j i).1
  · rw [mul_assoc]; exact h.2

variable {g vol top J₀ : ℝ} {d r₀ N : ℕ}

theorem half_radius {hg : 0 < g} {hv : 0 ≤ vol} {hj : 0 ≤ J₀}
    (small : |t| < jointRadius d k r₀ N hg hv hj top / 2) :
    let u := strictScale d k r₀ hg hv (sq_nonneg (N:ℝ)) hj
    let γ := driftFactor u vol top
    let K := normalPrice g vol d r₀ k J₀
    |t| < jointRadius d k r₀ N hg hv hj top ∧ 8*(Amp.totalScale (2*γ) K k*|t|) ≤ 1 := by
  have sm : |2*t| < jointRadius d k r₀ N hg hv hj top := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith only [small]
  have speed := (experimentRadius_small (jointRadius_small sm).1).2
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at speed
  have gain (γ K : ℝ) (hc : 0 ≤ K) : 8*(Amp.totalScale (2*γ) K k*|t|) ≤ 8*(Amp.totalScale γ K k*(2*|t|)) := by
    unfold Amp.totalScale; rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [show 0 ≤ k*K*|t| by positivity]
  exact ⟨by linarith only [small,abs_nonneg t],(gain _ _ (normalPrice_nonneg g vol d r₀ k hj)).trans speed⟩

#print axioms intrinsic.restore
#print axioms half_radius
end Islands
end RTwo
