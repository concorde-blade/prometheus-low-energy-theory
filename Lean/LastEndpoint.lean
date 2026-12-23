module

public import LastFees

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
set_option maxHeartbeats 850000 in
/-- S50 and the lower product estimate for the same witness as the
spectral, response, record and controlled-dynamics conclusions. -/
theorem spin_before (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (hk : 2 ≤ k)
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
    let Z := shifted ((∑ j, h j) + t • ∑ X, terms b F X) q
    DrivePlus d k r₀ N hg hV hj top t q (geometry b ρ) (algebra b) h Q' (terms b F)
      (fun V W => HeatData u V₀ top K t q N (geometry b ρ) (algebra b) h Q' (terms b F) (siteActivity A Q) V W ∧
        Before Z (W*V) Q' (siteActivity A Q) k (degree d) |t| K (heatRate u V₀ top K)
          (3/8*u.scale) (Thermal.remainder u V₀ top K N)) := by
  obtain ⟨p,ha,cost,xs,W,m,zero,nz,pay,vu,vs,lw,rw,flow,ground,lu,ru,sym,thermal,rest⟩ :=
    spin_thermal hg gt hV hj hk t q small ρ growth dim b c A Q adj sa idem kernel lo hi F empty self range bound
  refine ⟨p,ha,cost,xs,W,m,zero,nz,pay,vu,vs,lw,rw,flow,ground,lu,ru,sym,⟨thermal,?_⟩,rest⟩
  by_cases hz : t = 0
  · obtain ⟨x,w⟩ := zero hz
    rw [x,w,hz,abs_zero,zero_smul,add_zero,preUnit,one_mul]
    exact before_zero (fun _ h => spin_free_trace b c A Q adj sa idem kernel hg lo hi q h) hk _ _ _ _ _
  obtain ⟨norm,r,tr⟩ := thermal hz
  let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
  let z := chooseSchedule V₀ d g top u.ht
  let K := normalPrice g V₀ d r₀ k J₀
  have eq : flowFee z V₀ d*(u.finalCost*|t|^k*Real.exp z.b) = driftFactor u V₀ top*|t|^k := by
    change _ = flowFee z V₀ d*(u.finalCost*Real.exp z.b)*|t|^k; ring
  rw [eq] at flow
  obtain ⟨tiny,speed⟩ := experimentRadius_small small
  have lt : |t| ≤ 1 := le_trans tiny.le ((min_le_left _ _).trans (min_le_left _ _))
  have ht := hg.le.trans gt
  have hc : 0 ≤ K := normalPrice_nonneg g V₀ d r₀ k hj
  let h := fun j => embed b j (c j) (A j)
  have ah (j) : star (h j) = h j := by unfold h; rw [← map_star,adj]
  have bd (j) : ‖h j‖ ≤ top := (Amp.contraction (embed b j (c j)) (A j)).trans
    (one_site_cost (adj j) (sa j) (idem j) (kernel j) hg gt (lo j) (hi j)).1
  have split := last_split (region_laws b ρ) (region_reverse b ρ) (algebra_all b) (metric_growth b ρ hV growth)
    ht (fun j => embed_mem b j (c j) (A j)) bd ah norm (locked_flow _ _ flow).1 rw hc (abs_nonneg t) lt hk speed
  obtain ⟨φ,E,sep,inside,good,nn,_,he,qe,we,_⟩ := reset_sites b c A Q adj sa idem kernel hg lo hi
  have final := before_absorption (u:=u) (z:=z) (W:=W) (V:=preUnit xs) (C:=K) (l:=|t|)
    (R:=heatRate u V₀ top K) (vol:=V₀) (top:=top) (N:=N) (q:=q) (r:=r)
    φ E sep good nn (remote_sites φ E (region_laws b ρ) inside) he qe we
    (raw_adj b c A adj F self t q) ⟨lu,ru⟩ split tr (heatRate_nn u V₀ ht hc) (abs_nonneg t)
  exact final

#print axioms spin_before
end Spin
end RTwo
