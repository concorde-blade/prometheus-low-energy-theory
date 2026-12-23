module

public import CARStrict

public section
namespace RTwo
namespace CAR
open ROne Symm Spin Thermal ImageUnits SiteReset Relay Stats
variable {J H : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
  {D : J → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (ε : ∀ i, D i → Bool)
  {g top V₀ J₀ : ℝ} {d k r₀ N : ℕ}

set_option maxHeartbeats 4000000 in
/-- All generators, both interaction decompositions and the responses now
use the actual graded even algebra, also on balls covering the entire system.
The parameter N is an upper bound on the *site* dimension. -/
theorem graded_result (rel : Relations φ ε) (rank : Module.finrank ℂ H = ∏ i, Fintype.card (D i))
    (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (order : max 3 (degree d+1) ≤ k)
    (t q : ℝ) (small : |t| < jointRadius d k r₀ N hg hV hj top)
    (ρ : Distances J) (growth : ∀ i r, ((ρ.disk i r).card:ℝ) ≤ V₀*((r:ℝ)+1)^d)
    (dim : ∀ j, Fintype.card (D j) ≤ N) (E : ∀ j, D j → ℝ) (good : ∀ j, ∃ a, E j a = 0)
    (bands : ∀ j u, E j u = 0 ∨ g ≤ E j u ∧ E j u ≤ top)
    (T : Finset J → Op H) (empty : T ∅ = 0) (loc : ∀ X, T X ∈ even (sites φ ε) X)
    (self : ∀ X, star (T X) = T X) (range : ∀ X, T X ≠ 0 → ρ.size X ≤ r₀)
    (bound : ∀ i, (∑ X with i ∈ X, ‖T X‖) ≤ J₀) :
    let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
    let c := normalPrice g V₀ d r₀ k J₀
    let C := common d k r₀ N hg hV hj top
    let h := onsite φ E
    let Q := bad φ E
    let P := corner Q Finset.univ
    let B := even (sites φ ε)
    let G := trueNet rel ρ
    let Ω := termsComm h T
    let Γ := group (sites φ ε) h T
    let H₀ := ∑ i, h i
    let A := shifted (H₀+t • ∑ S, T S) q
    let z := chooseSchedule V₀ d g top u.ht
    let γ := driftFactor u V₀ top
    let Λ := Amp.totalScale γ c k
    let a := g-u.scale*|t|
    0 < 1-C*|t| ∧ C*|t| < g/2 ∧ g/2 < a ∧
    ∃ (ys : List (Finset J → Op H)) (W : Op H) (m : ℝ),
      let U := W*preUnit ys
      let K := shifted A (-m)
      (t = 0 → ys = [] ∧ W = 1 ∧ U = 1) ∧ (t ≠ 0 → ys.length = k ∧ ys.head? = some (t • physicalSW h T)) ∧
      PaidTurns G B Ω P ys (finalRange k k r₀) 1 c |t| ∧
      W ∈ unitary (Op H) ∧ FlowWitness (locked G Γ) z W (γ*|t|^k) ∧
      γ*|t|^k + ys.length*(c*|t|) ≤ Λ*|t| ∧
      Generated G B Γ U (Λ*|t|) ∧ U ∈ even (sites φ ε) Finset.univ ∧
      Ground A m ∧ U ∈ unitary (Op H) ∧ (∀ S ∈ Γ, Commute S U) ∧
      (∀ ψ, (1-C*|t|)*form (star U*H₀*U) ψ ≤ form K ψ) ∧
      (1-P)*U*calcReal K (inWindow a) = 0 ∧
      (∀ I : Set ℝ, I ⊆ Set.Iio a → U*projector K I*star U = P*projector (P*(U*K*star U)*P) I*P) ∧
      (∀ y, y ≤ upperCut g u.scale |t| → completeCut K P U y) ∧ Sector.Exact Γ K P U a ∧
      Ratio A U Q (activity E) |t| C ∧ DensityBound A U Q |t| C g ∧
      let b₁ := fee₁ V₀ d r₀ Λ top J₀
      let b₂ := fee₂ V₀ d r₀ Λ top J₀
      let T' := ∑ S, T S
      localExpansion G B P U H₀ T' t b₁ b₂ ∧
      allResponses.{_,_,0,0} B K P U T' g u.scale |t| Λ |γ| b₁ b₂ ∧
      Records.allRecords B K P U T' g u.scale |t| Λ |γ| b₁ b₂ ∧
      Drive.allDrives B K P U T' g u.scale |t| Λ |γ| b₁ b₂ := by
  obtain ⟨tiny,lt,_,_⟩ := jointRadius_small small
  have ord : 2 ≤ k := by have := (max_le_iff.mp order).1; omega
  obtain ⟨sl,sg,lower,ys,W,m,zero,nz,pay,uw,flow,total,gr,un,sym,form,cut,pro,cuts,sectors,
    ratio,density,expn,_⟩ := joint_result φ ε rel hg gt hV hj order t q small ρ growth dim E good bands
      T empty loc self range bound
  let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
  let c := normalPrice g V₀ d r₀ k J₀
  let γ := driftFactor u V₀ top
  let Λ := Amp.totalScale γ c k
  have hc : 0 ≤ c := normalPrice_nonneg g V₀ d r₀ k hj
  have ma (i) : onsite φ E i ∈ even (sites φ ε) {i} := site_diagonal φ ε i _
  have mq (i) : bad φ E i ∈ even (sites φ ε) {i} := site_diagonal φ ε i _
  have hp := parity_group rel ma loc
  have p := strict_paid rel rank ρ hp.1 pay
  have f := strict_flow rel rank ρ hp flow
  have gen := generated_path (Γ:=group (sites φ ε) (onsite φ E) T) (Ω:=termsComm (onsite φ E) T) (fun _ h => h.1) p f total hc (abs_nonneg t) lt
  have pu := sym _ hp
  have cp := Sector.corner_comm (Q:=bad φ E) (S:=parity φ ε) (fun i => parity_sign rel (even_iff.mp (mq i))) Finset.univ
  have ex := strict_expansion rel rank ρ cp un pu (Commute.sum_right _ _ _ (fun i _ => hp.1.1 i))
    (Commute.sum_right _ _ _ (fun S _ => hp.1.2 S)) expn
  refine ⟨sl,sg,lower,ys,W,m,zero,nz,p,uw,f,total,gen,uncap rel rank (cap_full _ _) pu,
    gr,un,sym,form,cut,pro,cuts,sectors,ratio,density,ex,?_⟩
  have net := physical_support φ ε rel
  have nn (j u) : 0 ≤ E j u := (bands j u).elim (fun h => h.ge) (fun h => hg.le.trans h.1)
  have aq (j) := (bad_proj φ E j).1
  have ip (j) := (bad_proj φ E j).2
  have null := (annihilate (net.regions ρ) mq aq ip (onsite_star φ E) (onsite_hit φ E nn)).2.2
  have prices := fees_nn hV d r₀ (L:=Λ) (by unfold Λ Amp.totalScale; positivity) (hg.le.trans gt) hj
  have ak := shifted_self (raw_star φ E T self t q) (-m)
  have kp := kernel_corner φ E rel.offsite
  have len : ys.length ≤ k := by
    by_cases h : t = 0
    · rw [(zero h).1,List.length_nil]; exact Nat.zero_le _
    · exact (nz h).1.le
  have all := responses_of_path.{0,0} (net.regions ρ) (net.reverse ρ) mq aq ip null
    hg u.scale_ge prices.1 prices.2 uw f p len ord hc lt ex ak kp.1 kp.2 (cuts _ le_rfl).1
  have upper := (thresholds (V:=V₀) (top:=top) (J₀:=J₀) (r₀:=r₀) u (abs_nonneg t) (experimentRadius_small tiny).1).2.2
  exact ⟨all,Records.records_of_responses (net.regions ρ) ak kp.1 kp.2 un.1 u.scale_ge (abs_nonneg t)
    upper cuts all,Drive.drives_of_responses ak kp.1 kp.2 all⟩

#print axioms graded_result
end CAR
end RTwo
