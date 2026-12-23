module

public import TransportAt

public section
namespace RTwo
namespace Columns
open CAR ROne Symm Filter Topology PulseGrid Islands NormedSpace
variable {J K H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {B : Finset J → Subring (Op H)} {Γ : Set (Op H)}
  {D : Islands J} {X : J → Op H} {V c g top θ : ℝ} {d : ℕ}

theorem generated_mem (b : Support B) {C M : ℝ} {a : ℕ} {z : Schedule C a c} {W : Op H}
    (flow : D.net_intrinsic B Γ z W M) : W ∈ B Finset.univ := by
  obtain ⟨R,Y,_,m,lim,_⟩ := flow
  have reg := b.regions (D.fill 0)
  apply (reg.closed _).mem_of_tendsto lim
  apply Eventually.of_forall; intro k
  induction k with
  | zero => exact Subring.one_mem _
  | succ k ih =>
    change exp (∑ j, Y k j) * prefixRot Y k ∈ _
    apply Subring.mul_mem _ _ ih
    have h : ∑ j, Y k j ∈ B Finset.univ :=
      Subring.sum_mem _ fun j _ => b.mono (Finset.subset_univ _) (m k j).1
    apply (reg.closed _).mem_of_tendsto (exp_series_hasSum_exp' (𝕂:=ℝ) (∑ j, Y k j))
    exact Eventually.of_forall fun s => Subring.sum_mem _ fun n _ => reg.scalar (Subring.pow_mem _ h n) _

variable [DecidableEq J] [Fintype K] [Nontrivial H] {P : K → Op H}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

set_option maxHeartbeats 1100000 in
/-- S7 and S8 use the very same limit. The coefficients selected for each
stopping depth may differ, but the rows, layers, and limiting unitary do not. -/
theorem transfer (b : Support B) (unit : ∀ S ∈ Γ, S ∈ unitary (Op H))
    (hd : 1 ≤ d) (hv : 0 ≤ V) (hg : 0 < g) (gt : g ≤ top) (hc : 0 < c)
    (growth : ∀ j r, ((D.disk j r).card:ℝ) ≤ V*((r:ℝ)+1)^d)
    (sp : Resolution P) (e : K → J → ℝ) (site : ∀ j, siteH P e j ∈ B {j})
    (sym : ∀ S ∈ Γ, ∀ j, Commute S (siteH P e j))
    (levels : ∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top)
    (left : ∀ i, Resolution.flags P e i * X i = X i)
    (w : series D B Γ X c θ) (pos : 0 ≤ θ) (small : θ*Real.exp (chooseSchedule V d g top hc).b ≤ 1) :
    let z := chooseSchedule V d g top hc
    let Q := Resolution.flags P e
    ∃ W : Op H, W ∈ unitary (Op H) ∧ W ∈ B Finset.univ ∧ (∀ S ∈ Γ, Commute S W) ∧
      D.net_intrinsic B Γ z W (flowFee z V d * (θ*Real.exp z.b)) ∧
      intrinsicStops D z g top (θ*Real.exp z.b) Q (Q-X) W ∧
      ∀ v : H, form (star W*(∑ i, siteH P e i)*W) v ≤ loss z θ * cost (siteH P e) Q (Q-X) g v := by
  choose U flow stop symm cmp using transfer_at b unit hd hv hg gt hc growth sp e site sym levels left w pos small
  obtain ⟨W,lim,un,gen⟩ := D.net_flow_limit b flow
  refine ⟨W,un,generated_mem b gen,fun S hs => comm_limit lim (fun n => symm n S hs),gen,
    stops_limit b Γ lim stop,?_⟩
  intro v
  let A := ∑ i, siteH P e i
  have f : Continuous (fun Y : Op H => form Y v) := continuous_const.inner (continuous_id.clm_apply continuous_const)
  apply le_of_tendsto (f.continuousAt.tendsto.comp ((lim.star.mul_const A).mul lim))
  apply Eventually.of_forall; intro n
  exact (dress_form A (U n) v).trans_le (cmp n v)

#print axioms generated_mem
#print axioms transfer
end Columns
end RTwo
