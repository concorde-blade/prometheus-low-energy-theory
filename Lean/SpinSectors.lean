module

public import SectorExact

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
set_option maxHeartbeats 1800000 in
/-- Include all sectors of the termwise symmetry algebra on the same path.
In particular, degeneracy is tested by the complex dimensions of actual
sector eigenspaces, not by counting distinct eigenvalues. -/
theorem spin_sectors (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (order : max 3 (degree d+1) ≤ k)
    (t q : ℝ) (small : |t| < jointRadius d k r₀ N hg hV hj top)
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
    let C := common d k r₀ N hg hV hj top
    let G := geometry b ρ
    let Ω := {y : Op H | (∀ j, Commute y (h j)) ∧ ∀ X, Commute y (terms b F X)}
    let Γ := localGroup G Ω
    let P := corner Q' Finset.univ
    let a := g-u.scale*|t|
    let z := chooseSchedule V₀ d g top u.ht
    let γ := driftFactor u V₀ top
    let Λ := Amp.totalScale γ K k
    0 < jointRadius d k r₀ N hg hV hj top ∧ 0 < u.scale ∧ 0 < C ∧ 0 < 1-C*|t| ∧
      C*|t| < g/2 ∧ 0 < a ∧
    ∃ (xs : List (Finset J → Op H)) (W : Op H) (m : ℝ),
      let U := W*preUnit xs
      let H₀ := ∑ i, h i
      let K' := shifted Z (-m)
      (t = 0 → U = 1) ∧ (t ≠ 0 → xs.length = k ∧ xs.head? = some (t • physicalSW h (terms b F))) ∧
      PaidTurns G (algebra b) Ω P xs (finalRange k k r₀) 1 K |t| ∧
      FlowWitness (locked G Γ) z W (γ*|t|^k) ∧
      γ*|t|^k + xs.length*(K*|t|) ≤ Λ*|t| ∧
      Ground Z m ∧ U ∈ unitary (Op H) ∧ (∀ S ∈ Γ, Commute S U) ∧
      (∀ ψ, (1-C*|t|)*form (star U*H₀*U) ψ ≤ form K' ψ) ∧
      (1-P)*U*calcReal K' (inWindow a) = 0 ∧
      (∀ I : Set ℝ, I ⊆ Set.Iio a → U*projector K' I*star U = P*projector (P*(U*K'*star U)*P) I*P) ∧
      (∀ r, r ≤ upperCut g u.scale |t| → completeCut K' P U r) ∧
      Sector.Exact Γ K' P U a ∧
      Ratio Z U Q' (siteActivity A Q) |t| C ∧ DensityBound Z U Q' |t| C g ∧
      let b₁ := fee₁ V₀ d r₀ Λ top J₀
      let b₂ := fee₂ V₀ d r₀ Λ top J₀
      let T := ∑ S, terms b F S
      localExpansion G (algebra b) P U H₀ T t b₁ b₂ ∧
      allResponses.{_,_,0,0} (algebra b) K' P U T g u.scale |t| Λ |γ| b₁ b₂ ∧
      Records.allRecords (algebra b) K' P U T g u.scale |t| Λ |γ| b₁ b₂ ∧
      Drive.allDrives (algebra b) K' P U T g u.scale |t| Λ |γ| b₁ b₂ := by
  obtain ⟨dr,sc,co,sm,lt,ha,xs,W,m,zero,nz,pay,flow,cost,ground,un,sym,energy,kill,proj,cuts,rest⟩ :=
    spin_joint hg gt hV hj order t q small ρ growth dim b c A Q adj sa idem kernel lo hi F empty self range bound
  refine ⟨dr,sc,co,sm,lt,ha,xs,W,m,zero,nz,pay,flow,cost,ground,un,sym,energy,kill,proj,cuts,?_,rest⟩
  obtain ⟨φ,E,_,_,_,_,_,he,qe,_,_⟩ := reset_sites b c A Q adj sa idem kernel hg lo hi
  have hp := kernel_product b c Q sa idem Finset.univ.toList
  have ak := shifted_self (raw_adj b c A adj F self t q) (-m)
  have cut := all_cuts ak hp.1 hp.2 un.1 un.2 kill _ le_rfl
  exact Sector.exact_of_terms φ E (T:=terms b F) (t:=t) (q:=q) (m:=m) he qe
    (fun Y y => ⟨y.1.1,y.1.2,sym Y y⟩) rfl rfl cut ak hp.1 hp.2 un

#print axioms spin_sectors
end Spin
end RTwo
