module

public import HeatSpin

public section
namespace RTwo
open ROne Symm Relay Thermal
namespace Spin
noncomputable local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
open ROne
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [Nontrivial H] {g top V₀ J₀ : ℝ} {d k r₀ N : ℕ}
  {L : J → Type*} [∀ j, NormedAddCommGroup (L j)] [∀ j, InnerProductSpace ℂ (L j)]
  [∀ j, CompleteSpace (L j)] [∀ j, FiniteDimensional ℂ (L j)]

open Relay
set_option maxHeartbeats 2600000 in
/-- Preserve the actual witness while adding the full set of previously
proved register, recording and controlled-dynamics conclusions. -/
theorem spin_thermal (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (hk : 2 ≤ k)
    (t q : ℝ) (small : |t| < experimentRadius d k r₀ N hg hV hj top)
    (ρ : Distances J) (growth : ∀ i r, ((ρ.disk i r).card:ℝ) ≤ V₀*((r:ℝ)+1)^d)
    (dim : ∀ j, Module.finrank ℂ (L j) ≤ N)
    (b : OrthonormalBasis (Config D) ℂ H) (c : ∀ j, OrthonormalBasis (D j) ℂ (L j))
    (A Q : ∀ j, L j →L[ℂ] L j)
    (adj : ∀ j, star (A j) = A j) (sa : ∀ j, star (Q j) = Q j)
    (idem : ∀ j, Q j * Q j = Q j) (kernel : ∀ j, Q j ≠ 1)
    (lo : ∀ j x, g*form (Q j) x ≤ form (A j) x)
    (hi : ∀ j x, form (A j) x ≤ top*form (Q j) x)
    (F : ∀ S : Finset J, Block D S) (empty : F ∅ = 0) (self : ∀ S, star (F S) = F S)
    (range : ∀ S, F S ≠ 0 → ρ.size S ≤ r₀)
    (bound : ∀ i, (∑ S with i ∈ S, ‖terms b F S‖) ≤ J₀) :
    let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
    let K := normalPrice g V₀ d r₀ k J₀
    let h := fun j => embed b j (c j) (A j)
    let Q' := fun j => embed b j (c j) (Q j)
    DrivePlus d k r₀ N hg hV hj top t q (geometry b ρ) (algebra b) h Q' (terms b F)
      (HeatData u V₀ top K t q N (geometry b ρ) (algebra b) h Q' (terms b F) (siteActivity A Q)) := by
  obtain ⟨tiny,speed⟩ := experimentRadius_small small
  obtain ⟨p,ha,cost,xs,W,m,zero,nz,pay,vu,vs,lw,rw,flow,ground,lu,ru,sym,thermal,energy,windows⟩ :=
    heated_spin hg gt hV hj (show 1 ≤ k by omega) t q tiny ρ growth dim b c A Q adj sa idem kernel lo hi
      F empty self range bound
  refine ⟨p,ha,cost,xs,W,m,zero,nz,pay,vu,vs,lw,rw,flow,ground,lu,ru,sym,thermal,energy,?_⟩
  have len : xs.length ≤ k := by
    by_cases ht : t = 0
    · rw [(zero ht).1,List.length_nil]; exact Nat.zero_le _
    · exact (nz ht).1.le
  have lt : |t| ≤ 1 := le_trans tiny.le ((min_le_left _ _).trans (min_le_left _ _))
  let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
  let z := chooseSchedule V₀ d g top u.ht
  let β := flowFee z V₀ d*(u.finalCost*Real.exp z.b)
  have eq : flowFee z V₀ d*(u.finalCost*|t|^k*Real.exp z.b) = β*|t|^k := by unfold β; ring
  rw [eq] at flow
  have ak := shifted_self (raw_adj b c A adj F self t q) (-m)
  obtain ⟨lower,res,upper⟩ := thresholds (V:=V₀) (top:=top) (J₀:=J₀) (r₀:=r₀) u (abs_nonneg t) tiny
  refine ⟨u.scale_ge,lower,res,upper,?_,?_⟩
  · intro js
    have r := kernel_product b c Q sa idem js
    exact all_cuts ak r.1 r.2 lu ru (windows js)
  have data (j) := one_site_cost (adj j) (sa j) (idem j) (kernel j) hg gt (lo j) (hi j)
  let h := fun j => embed b j (c j) (A j)
  let Q' := fun j => embed b j (c j) (Q j)
  have ma (j) : h j ∈ algebra b {j} := embed_mem b _ _ _
  have mq (j) : Q' j ∈ algebra b {j} := embed_mem b _ _ _
  have ah (j) : star (h j) = h j := by unfold h; rw [← map_star,adj]
  have aq (j) : star (Q' j) = Q' j := by unfold Q'; rw [← map_star,sa]
  have ip (j) : Q' j*Q' j = Q' j := by unfold Q'; rw [← map_mul,idem]
  have hit (j) : Q' j*h j = h j := by unfold Q' h; rw [← map_mul,(data j).2]
  have bd (j) : ‖h j‖ ≤ top := (Amp.contraction (embed b j (c j)) (A j)).trans (data j).1
  have supp : Supported (algebra b) (terms b F) := ⟨empty_term b F empty,fun S => tensor_mem S b _⟩
  have hc := normalPrice_nonneg g V₀ d r₀ k hj
  have ht := hg.le.trans gt
  have expn := path_expansion (region_laws b ρ) (region_reverse b ρ) (algebra_all b) (metric_growth b ρ hV growth)
    ht hj ma mq bd ah aq ip hit supp (fun S => tensor_adj S b _ (self S)) (range_terms b F ρ range) bound
    flow pay len hk hc lt speed lu
  have null := (annihilate (region_laws b ρ) mq aq ip ah hit).2.2
  have prices := fees_nn hV d r₀ (L:=Amp.totalScale β (normalPrice g V₀ d r₀ k J₀) k)
    (by unfold Amp.totalScale; positivity) ht hj
  have r := kernel_product b c Q sa idem Finset.univ.toList
  have all := responses_of_path (region_laws b ρ) (region_reverse b ρ) mq aq ip null
    hg u.scale_ge prices.1 prices.2 ⟨lw,rw⟩ flow pay len hk hc lt expn ak r.1 r.2 (windows Finset.univ.toList)
  have cut := all_cuts ak r.1 r.2 lu ru (windows Finset.univ.toList)
  exact ⟨prices.1,prices.2,expn,all,
    Records.records_of_responses (region_laws b ρ) ak r.1 r.2 lu u.scale_ge (abs_nonneg t) upper cut all,
    Drive.drives_of_responses ak r.1 r.2 all⟩

#print axioms spin_thermal
end Spin
end RTwo
