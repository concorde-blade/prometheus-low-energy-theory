module

public import SpinCharges

public section
namespace RTwo
universe fSpace rSpace
open ROne Symm
variable {J K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {P : K → (H →L[ℂ] H)}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

variable [Fintype J] [DecidableEq J] {g top V₀ J₀ : ℝ}

/-- This proposition is only an output. It refers to the actual h, Q and T,
not eigenvectors, row embeddings, filters or particular resolutions. -/
@[expose] def ExperimentConclusion (d k r₀ N : ℕ) (hg : 0 < g) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀)
    (top t q : ℝ) (G : Geometry J (H →L[ℂ] H)) (B : Finset J → Subring (H →L[ℂ] H))
    (h Q : J → (H →L[ℂ] H)) (T : Finset J → (H →L[ℂ] H)) : Prop :=
    let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
    let l := |t|
    let c := normalPrice g V₀ d r₀ k J₀
    let H₀ := ∑ j, h j
    let A := shifted (H₀ + t • ∑ S, T S) q
    let z := chooseSchedule V₀ d g top u.ht
    let price := comparisonFee u V₀ top (anchorFee u.s 1*(3*c)) z
    let a := g-u.scale*l
    let R := fun js : List J => (js.map (fun j => 1-Q j)).prod
    let Ω := {y : H →L[ℂ] H | (∀ j, Commute y (h j)) ∧ ∀ X, Commute y (T X)}
    let Γ := localGroup G Ω
    0 ≤ price ∧ 0 < a ∧ 0 < 1-price*l ∧
    ∃ (xs : List (Finset J → (H →L[ℂ] H))) (W : H →L[ℂ] H) (m : ℝ),
    let V := preUnit xs
    (t = 0 → xs = [] ∧ W = 1) ∧
    (t ≠ 0 → xs.length = k ∧ xs.head? = some (t • physicalSW h T)) ∧
    PaidTurns G B Ω (R Finset.univ.toList) xs (finalRange k k r₀) 1 c l ∧
    V ∈ unitary (H →L[ℂ] H) ∧ (∀ y ∈ Ω, Commute y V) ∧
    star W * W = 1 ∧ W * star W = 1 ∧
    FlowWitness (locked G Γ) z W (flowFee z V₀ d*(u.finalCost*l^k*Real.exp z.b)) ∧
    let U := W * V
    let K' := shifted A (-m)
    Ground A m ∧ star U * U = 1 ∧ U * star U = 1 ∧
    (∀ S ∈ Γ, Commute S U) ∧
    (∀ ψ : H, (1-price*l)*form (star U * H₀ * U) ψ ≤ form K' ψ) ∧
    (∀ js : List J, let p := R js
                    let Z := U*K'*star U
                    (1-p)*U*calcReal K' (inWindow a) = 0 ∧
                    (∀ r, r < a → ∀ x, Z x = r • x ↔ p x = x ∧ p (Z x) = r • x) ∧
                    (∀ f : ℝ → ℝ, (∀ r, a ≤ r → f r = 0) → calcReal Z f = calcReal (padded p Z a) f) ∧
                    (∀ r, r < a → U * calcReal K' (closedWindow r) * star U =
                      calcReal (padded p Z a) (closedWindow r)) ∧
                    Response.spectral_and_mixed K' p U a) ∧
    let β := flowFee z V₀ d*(u.finalCost*Real.exp z.b)
    let Λ := Amp.totalScale β c k
    let b₁ := Relay.fee₁ V₀ d r₀ Λ top J₀
    let b₂ := Relay.fee₂ V₀ d r₀ Λ top J₀
    let p := R Finset.univ.toList
    let A₁ := ∑ S, T S
    Amp.allRegisters.{_,_,fSpace,rSpace} B K' p U a l Λ |β| ∧
    0 ≤ b₁ ∧ 0 ≤ b₂ ∧ Relay.localExpansion G B p U H₀ A₁ t b₁ b₂ ∧
    Relay.experiments.{_,_,fSpace,rSpace} B K' p U a l Λ |β| (b₁*l) ∧
    ∀ s : ℝ, p*A₁*p = s • p → Relay.experiments.{_,_,fSpace,rSpace} B K' p U a l Λ |β| (b₂*l^2)

namespace Spin
open ROne
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [Nontrivial H] {g top V₀ J₀ : ℝ} {d k r₀ N : ℕ}
  {L : J → Type*} [∀ j, NormedAddCommGroup (L j)] [∀ j, InnerProductSpace ℂ (L j)]
  [∀ j, CompleteSpace (L j)] [∀ j, FiniteDimensional ℂ (L j)]

open Relay
set_option maxHeartbeats 1800000 in
/-- S1 to S2 and S34--42 on ordinary finite spin spaces. The same U
works for all finite registers and all probe lists. For scalar PTP
both rates hold, with no change to U, the observables or the cutoff. -/
theorem spin_experiments (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (hk : 2 ≤ k)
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
    ExperimentConclusion.{fSpace,rSpace} d k r₀ N hg hV hj top t q (geometry b ρ) (algebra b)
      (fun j => embed b j (c j) (A j)) (fun j => embed b j (c j) (Q j)) (terms b F) := by
  obtain ⟨tiny,speed⟩ := experimentRadius_small small
  obtain ⟨p,ha,cost,xs,W,m,zero,nz,pay,vu,vs,lw,rw,flow,ground,lu,ru,sym,energy,windows,all⟩ :=
    spin_with_registers.{fSpace,rSpace} hg gt hV hj hk t q tiny ρ growth dim b c A Q adj sa idem kernel lo hi
      F empty self range bound
  refine ⟨p,ha,cost,xs,W,m,zero,nz,pay,vu,vs,lw,rw,flow,ground,lu,ru,sym,energy,windows,all,?_⟩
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
  exact ⟨prices.1,prices.2,expn,mixed (region_laws b ρ) mq aq ip null expn ru prices.1 prices.2 all⟩

#print axioms spin_experiments
end Spin
end RTwo
