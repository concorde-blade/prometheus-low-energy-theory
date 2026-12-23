module

public import IslandExperiments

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
set_option maxHeartbeats 2800000 in
/-- Same W V simultaneously for the full graph (also disconnected), the
sector identities, thermal ratio, and the response including controls and
records. Only the auxiliary response estimate spends twice the W budget.
The original intrinsic costs and the spectral cutoff are unchanged. -/
theorem spin_graph (hd : 1 ≤ d) (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (order : max 3 (degree d+1) ≤ k)
    (t q : ℝ) (small : |t| < jointRadius d k r₀ N hg hV hj top / 2)
    (ρ : Islands J) (growth : ∀ i r, ((ρ.disk i r).card:ℝ) ≤ V₀*((r:ℝ)+1)^d)
    (dim : ∀ j, Module.finrank ℂ (L j) ≤ N)
    (b : OrthonormalBasis (Config D) ℂ H) (c : ∀ j, OrthonormalBasis (D j) ℂ (L j))
    (A Q : ∀ j, L j →L[ℂ] L j)
    (adj : ∀ j, star (A j) = A j) (sa : ∀ j, star (Q j) = Q j)
    (idem : ∀ j, Q j * Q j = Q j) (kernel : ∀ j, Q j ≠ 1)
    (lo : ∀ j x, g*form (Q j) x ≤ form (A j) x)
    (hi : ∀ j x, form (A j) x ≤ top*form (Q j) x)
    (F : ∀ S : Finset J, Block D S) (empty : F ∅ = 0) (self : ∀ S, star (F S) = F S)
    (range : ∀ S, F S ≠ 0 → ρ.near S r₀)
    (bound : ∀ i, (∑ S with i ∈ S, ‖terms b F S‖) ≤ J₀) :
    let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
    let K := normalPrice g V₀ d r₀ k J₀
    let h := fun j => embed b j (c j) (A j)
    let Q' := fun j => embed b j (c j) (Q j)
    let Z := shifted ((∑ j, h j) + t • ∑ X, terms b F X) q
    let C := common d k r₀ N hg hV hj top
    let Ω := {y : Op H | (∀ j, Commute y (h j)) ∧ ∀ X, Commute y (terms b F X)}
    let Γ := ρ.group b Ω
    let P := corner Q' Finset.univ
    let a := g-u.scale*|t|
    let z := chooseSchedule V₀ d g top u.ht
    let γ := driftFactor u V₀ top
    let Λ := Amp.totalScale γ K k
    0 < jointRadius d k r₀ N hg hV hj top / 2 ∧ 0 < u.scale ∧ 0 < C ∧ 0 < 1-C*|t| ∧
      C*|t| < g/2 ∧ 0 < a ∧
    ∃ (xs : List (Finset J → Op H)) (W : Op H) (m : ℝ),
      let U := W*preUnit xs
      let H₀ := ∑ i, h i
      let K' := shifted Z (-m)
      (t = 0 → xs = [] ∧ W = 1 ∧ U = 1) ∧ (t ≠ 0 → xs.length = k ∧ xs.head? = some (t • physicalSW h (terms b F))) ∧
      (∀ n, PaidTurns (geometry b (ρ.fill n)) (algebra b) Ω P xs (finalRange k k r₀) 1 K |t|) ∧
      (∀ (i : ℕ) Y, xs[i]? = some Y → ∀ X, Y X ≠ 0 → ρ.near X (finalRange k k r₀)) ∧
      ρ.intrinsic b Γ z W (γ*|t|^k) ∧
      γ*|t|^k + xs.length*(K*|t|) ≤ Λ*|t| ∧
      Ground Z m ∧ W ∈ unitary (Op H) ∧ U ∈ unitary (Op H) ∧ (∀ S ∈ Γ, Commute S U) ∧
      (∀ ψ, (1-C*|t|)*form (star U*H₀*U) ψ ≤ form K' ψ) ∧
      (1-P)*U*calcReal K' (inWindow a) = 0 ∧
      (∀ I : Set ℝ, I ⊆ Set.Iio a → U*projector K' I*star U = P*projector (P*(U*K'*star U)*P) I*P) ∧
      (∀ r, r ≤ upperCut g u.scale |t| → completeCut K' P U r) ∧
      Sector.Exact Γ K' P U a ∧
      Ratio Z U Q' (siteActivity A Q) |t| C ∧ DensityBound Z U Q' |t| C g ∧
      let L₁ := Amp.totalScale (2*γ) K k
      let b₁ := fee₁ V₀ d r₀ L₁ top J₀
      let b₂ := fee₂ V₀ d r₀ L₁ top J₀
      let T := ∑ S, terms b F S
      ρ.expansion b P U H₀ T t b₁ b₂ ∧
      allResponses.{_,_,0,0} (algebra b) K' P U T g u.scale |t| L₁ |2*γ| b₁ b₂ ∧
      Records.allRecords (algebra b) K' P U T g u.scale |t| L₁ |2*γ| b₁ b₂ ∧
      Drive.allDrives (algebra b) K' P U T g u.scale |t| L₁ |2*γ| b₁ b₂ := by
  obtain ⟨tiny,speed⟩ := Islands.half_radius small
  obtain ⟨dr,sc,co,sm,lt,ha,xs,W,m,zero,nz,pay,near,path,cost,gr,uw,un,sym,energy,kill,proj,cuts,sector,ratio,density⟩ :=
    spin_islands hd hg gt hV hj order t q tiny ρ growth dim b c A Q adj sa idem kernel lo hi F empty self range bound
  refine ⟨half_pos dr,sc,co,sm,lt,ha,xs,W,m,zero,nz,pay,near,path,cost,gr,uw,un,sym,energy,kill,proj,cuts,
    sector,ratio,density,?_⟩
  let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
  have len : xs.length ≤ k := by
    by_cases e : t = 0
    · rw [(zero e).1,List.length_nil]; exact Nat.zero_le _
    · exact (nz e).1.le
  have hk : 2 ≤ k := by omega
  have hk' := shifted_self (raw_adj b c A adj F self t q) (-m)
  have hp := kernel_product b c Q sa idem Finset.univ.toList
  have lt' := (jointRadius_small tiny).2.1
  have up := (thresholds (V:=V₀) (top:=top) (J₀:=J₀) (r₀:=r₀) u (abs_nonneg t)
    (experimentRadius_small (jointRadius_small tiny).1).1).2.2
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
  have grow (n) := metric_growth b (ρ.fill n) hV (ρ.fill_grows hd growth n)
  have reach (n) := range_terms b F (ρ.fill n) (fun S ne => ρ.near_fill (range S ne) n)
  exact Islands.experiments hV grow hg u.scale_ge up ht hj ma mq bd ah aq ip hit supp
    (fun S => tensor_adj S b _ (self S)) reach bound uw path pay len hk hc lt' speed hk' hp.1 hp.2 cuts

#print axioms spin_graph
end Spin
end RTwo
