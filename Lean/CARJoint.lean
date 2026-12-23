module

public import CARPhysical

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
/-- One physical path and one ground energy for every subsequent use.
The parameter N is an upper bound on the *site* dimension. -/
theorem joint_result (rel : Relations φ ε)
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
    let B := capTop (even (sites φ ε))
    let G := base rel ρ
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
  obtain ⟨tiny,lt,sl,sg⟩ := jointRadius_small small
  obtain ⟨three,degree_le⟩ := max_le_iff.mp order
  have ord : 2 ≤ k := by omega
  obtain ⟨_,ys,W,m,zero,nz,pay,uw,flow,gr,un,sym,pre,energy,kill⟩ :=
    physical_before φ ε rel hg gt hV hj ord t q tiny ρ growth dim E good bands T empty loc self range bound
  let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
  let c := normalPrice g V₀ d r₀ k J₀
  let γ := driftFactor u V₀ top
  let Λ := Amp.totalScale γ c k
  have ht := hg.le.trans gt
  have hc : 0 ≤ c := normalPrice_nonneg g V₀ d r₀ k hj
  have act : Activation (activity E) g N := fun _ hb => activity_bound E good dim bands hb
  have nn (j u) : 0 ≤ E j u := (bands j u).elim (fun h => h.ge) (fun h => hg.le.trans h.1)
  have pos (x : H) : 0 ≤ form (∑ j, onsite φ E j) x := by
    rw [linear_forms]; apply Finset.sum_nonneg; intro j _
    rw [onsite,diag_spectral,spectral_form (resolve (φ j))]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (nn j a) (sq_nonneg _)
  obtain ⟨_,dim_le,le,coef⟩ := shared_bounds u V₀ top c N
  have ratio := pre.absorb (s:=common d k r₀ N hg hV hj top) act (abs_nonneg t) lt degree_le
    (heatRate_nn u V₀ ht hc) (Thermal.remainder_nn u hV ht hc N) coef (sg.le.trans (half_le_self hg.le))
  have ak := shifted_self (raw_star φ E T self t q) (-m)
  have hp := kernel_corner φ E rel.offsite
  have cuts := all_cuts ak hp.1 hp.2 un.1 un.2 kill
  obtain ⟨strict,speed⟩ := experimentRadius_small tiny
  obtain ⟨lower,res,upper⟩ := thresholds (V:=V₀) (top:=top) (J₀:=J₀) (r₀:=r₀) u (abs_nonneg t) strict
  have cut := cuts _ (res.trans upper)
  have len : ys.length ≤ k := by
    by_cases h : t = 0
    · rw [(zero h).1,List.length_nil]; exact Nat.zero_le _
    · exact (nz h).1.le
  refine ⟨sub_pos.mpr sl,sg,lower,ys,W,m,?_,nz,pay,uw,flow,?_,gr,un,sym,
    share_form (abs_nonneg t) le pos energy,cut.1,cut.borel ak hp.1 hp.2 un,cuts,?_,
    ratio,ratio.density act dim_le,?_⟩
  · intro h; obtain ⟨x,y⟩ := zero h; exact ⟨x,y,by rw [x,y,preUnit,one_mul]⟩
  · exact (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len) (mul_nonneg hc (abs_nonneg t))) _).trans
      (Amp.scale_dom ord (abs_nonneg t) lt γ c).1
  · exact Sector.exact_of_terms φ E (h:=onsite φ E) (T:=T) (t:=t) (q:=q) (m:=m) rfl rfl
      (fun Y y => ⟨y.1.1,y.1.2,sym Y y⟩) rfl rfl cut ak hp.1 hp.2 un
  let B := capTop (even (sites φ ε))
  have net := (physical_support φ ε rel).cap
  have ma (j) : onsite φ E j ∈ B {j} := cap_mem (site_diagonal φ ε j _)
  have mq (j) : bad φ E j ∈ B {j} := cap_mem (site_diagonal φ ε j _)
  have aq (j) := (bad_proj φ E j).1
  have ip (j) := (bad_proj φ E j).2
  have hit := onsite_hit φ E nn
  have expn := path_expansion (net.regions ρ) (net.reverse ρ) (cap_full _) ⟨hV,growth⟩
    ht hj ma mq (onsite_norm φ E hg gt bands) (onsite_star φ E) aq ip hit
    (F:=T) ⟨empty,fun S => cap_mem (loc S)⟩ self (r:=r₀) range bound flow pay len ord hc lt speed un.1
  have null := (annihilate (net.regions ρ) mq aq ip (onsite_star φ E) hit).2.2
  have prices := fees_nn hV d r₀ (L:=Λ) (by unfold Λ Amp.totalScale; positivity) ht hj
  have all := responses_of_path.{0,0} (net.regions ρ) (net.reverse ρ) mq aq ip null
    hg u.scale_ge prices.1 prices.2 uw flow pay len ord hc lt expn ak hp.1 hp.2 kill
  exact ⟨expn,all,Records.records_of_responses (net.regions ρ) ak hp.1 hp.2 un.1 u.scale_ge (abs_nonneg t)
    upper cuts all,Drive.drives_of_responses ak hp.1 hp.2 all⟩

#print axioms joint_result
end CAR
end RTwo
