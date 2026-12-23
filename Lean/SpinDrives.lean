module

public import AllDrives

public section
namespace RTwo
open ROne Symm Relay
variable {J K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {P : K → (H →L[ℂ] H)}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

variable [Fintype J] [DecidableEq J] {g top V₀ J₀ : ℝ}

/-- This proposition is only an output. It refers to the actual h, Q and T,
not eigenvectors, row embeddings, filters or particular resolutions. -/
@[expose] def DriveConclusion (d k r₀ N : ℕ) (hg : 0 < g) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀)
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
    1 ≤ u.scale ∧ g/2 < a ∧ a ≤ reserve g u.scale l ∧ reserve g u.scale l ≤ upperCut g u.scale l ∧
    (∀ js : List J, ∀ c, c ≤ upperCut g u.scale l → completeCut K' (R js) U c) ∧
    let β := flowFee z V₀ d*(u.finalCost*Real.exp z.b)
    let Λ := Amp.totalScale β c k
    let b₁ := Relay.fee₁ V₀ d r₀ Λ top J₀
    let b₂ := Relay.fee₂ V₀ d r₀ Λ top J₀
    let p := R Finset.univ.toList
    let A₁ := ∑ S, T S
    0 ≤ b₁ ∧ 0 ≤ b₂ ∧ Relay.localExpansion G B p U H₀ A₁ t b₁ b₂ ∧
    allResponses.{_,_,0,0} B K' p U A₁ g u.scale l Λ |β| b₁ b₂ ∧
    Records.allRecords B K' p U A₁ g u.scale l Λ |β| b₁ b₂ ∧
    Drive.allDrives B K' p U A₁ g u.scale l Λ |β| b₁ b₂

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
/-- S1 to S2, S34--42 and the recording and time-dependent drive corollaries. The same U
works for all finite registers and all probe lists. For scalar PTP
both rates hold, and the original endpoint is admissible for nonzero
coupling by the spare width of this very same filtering construction. -/
theorem spin_drives (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (hk : 2 ≤ k)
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
    DriveConclusion d k r₀ N hg hV hj top t q (geometry b ρ) (algebra b)
      (fun j => embed b j (c j) (A j)) (fun j => embed b j (c j) (Q j)) (terms b F) := by
  obtain ⟨p,ha,cost,xs,W,m,zero,nz,pay,vu,vs,lw,rw,flow,ground,lu,ru,sym,energy,
      large,lower,res,upper,windows,nn,nq,expansion,all,records⟩ :=
    spin_records hg gt hV hj hk t q small ρ growth dim b c A Q adj sa idem kernel lo hi F empty self range bound
  have ak := shifted_self (raw_adj b c A adj F self t q) (-m)
  have pr := kernel_product b c Q sa idem Finset.univ.toList
  exact ⟨p,ha,cost,xs,W,m,zero,nz,pay,vu,vs,lw,rw,flow,ground,lu,ru,sym,energy,
    large,lower,res,upper,windows,nn,nq,expansion,all,records,
    Drive.drives_of_responses ak pr.1 pr.2 all⟩

#print axioms spin_drives
end Spin
end RTwo
