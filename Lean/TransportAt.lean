module

public import TransportIslands

public section
namespace RTwo
namespace Columns
open CAR ROne Symm Filter Topology PulseGrid Islands
variable {J H K : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {B : Finset J → Subring (Op H)} {Γ : Set (Op H)}
  {D : Islands J} {X : J → Op H} {V c g top θ : ℝ} {d : ℕ}

@[expose] noncomputable def cost (h Q r : J → Op H) (g : ℝ) (v : H) :=
  ∑ i, form (h i + g • (1-Q i)) (r i v)

@[expose] noncomputable def loss {L c : ℝ} {a : ℕ} (z : Schedule L a c) (θ : ℝ) :=
  1+(z.total*Real.exp z.total)*(θ*Real.exp z.b)

variable [DecidableEq J] [Fintype K] [Nontrivial H] [FiniteDimensional ℂ H]
  {P : K → Op H}

set_option maxHeartbeats 1200000 in
/-- Apply the transport on each filled metric, with the exact original
rows. Symmetries are locked into every layer, with no averaging of r. -/
theorem transfer_at (b : Support B) (unit : ∀ S ∈ Γ, S ∈ unitary (Op H))
    (hd : 1 ≤ d) (hv : 0 ≤ V) (hg : 0 < g) (gt : g ≤ top) (hc : 0 < c)
    (growth : ∀ j r, ((D.disk j r).card:ℝ) ≤ V*((r:ℝ)+1)^d)
    (sp : Resolution P) (e : K → J → ℝ) (site : ∀ j, siteH P e j ∈ B {j})
    (sym : ∀ S ∈ Γ, ∀ j, Commute S (siteH P e j))
    (levels : ∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top)
    (left : ∀ i, Resolution.flags P e i * X i = X i)
    (w : series D B Γ X c θ) (pos : 0 ≤ θ) (small : θ*Real.exp (chooseSchedule V d g top hc).b ≤ 1)
    (n : ℕ) :
    let G := locked (b.geom (D.fill n)) Γ
    let z := chooseSchedule V d g top hc
    let Q := Resolution.flags P e
    ∃ W : Op H, FlowWitness G z W (flowFee z V d * (θ*Real.exp z.b)) ∧
      Stops G z g top (θ*Real.exp z.b) Q (Q-X) W ∧
      (∀ S ∈ Γ, Commute S W) ∧
      ∀ v : H, form (∑ i, siteH P e i) (W v) ≤ loss z θ * cost (siteH P e) Q (Q-X) g v := by
  let G := b.geom (D.fill n)
  let z := chooseSchedule V d g top hc
  have reg := b.regions (D.fill n)
  have ns := regions_net reg (b.reverse (D.fill n))
  have net := locked_net G Γ ns unit
  have proj := locked_site G Γ sp e (RTwo.site_projection reg sp e site) sym
  have q (i : J) : Resolution.flags P e i ∈ (locked G Γ).loc i 0 :=
    Resolution.single_site net P proj i flag
  obtain ⟨x,eq,tail⟩ := series_seed b n unit q (sp.joint e).idempotent (sp.joint e).unitBound left hc.le pos w
  have gs : Growth (locked G Γ) V d := ⟨hv,D.fill_grows hd growth n⟩
  obtain ⟨W,_,_,cmp,_,stop,flow,_⟩ := uniform_path z (by omega) le_rfl hg gt net gs sp e proj levels x pos small tail
  rw [eq] at stop cmp
  exact ⟨W,flow,stop,(locked_flow G Γ flow).2,cmp⟩

#print axioms transfer_at
end Columns
end RTwo
