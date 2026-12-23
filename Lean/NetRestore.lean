module

public import NetCompare

public section
namespace RTwo
namespace Islands
open CAR ROne Symm Spin Filter Topology PulseGrid NormedSpace Thermal Stats Relay
variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {𝓑 : Finset J → Subring (Op H)}
  {D : Islands J} {b : Support 𝓑} {Γ : Set (Op H)} {W : Op H}
  {V rate β t : ℝ} {a k : ℕ} {z : Schedule V a rate}

/-- Reuse the finite-metric response estimates for this very same W.
No change of the generators or of the gauge takes place. -/
theorem net_intrinsic.restore (b : Support 𝓑) (p : D.net_intrinsic 𝓑 Γ z W (β*|t|^k)) :
    ∀ᶠ n in atTop, FlowWitness (locked (b.geom (D.fill n)) Γ) z W ((2*β)*|t|^k) := by
  obtain ⟨R,Y,rad,loc,lim,sm,cost⟩ := p
  filter_upwards [D.net_restore_cost b sm cost] with n h
  refine ⟨R,Y,rad,?_,lim,h.1,?_⟩
  · intro j i; refine ⟨(mem_locked _ _).mpr ⟨?_,(loc j i).2.2⟩,(loc j i).2.1⟩
    exact b.mono (D.disk_sub n i (2*R j)) (loc j i).1
  · rw [mul_assoc]; exact h.2

#print axioms net_intrinsic.restore
end Islands
end RTwo
