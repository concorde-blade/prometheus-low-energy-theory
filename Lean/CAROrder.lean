module

public import NetOrderPass

public section
namespace RTwo
namespace CAR
open ROne Symm Spin Thermal ImageUnits SiteReset Relay Stats
variable {J H : Type*} [Fintype J] [DecidableEq J]
  {D : J → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (ε : ∀ i, D i → Bool)
  {g top V₀ J₀ : ℝ} {d k r₀ N : ℕ}

set_option maxHeartbeats 5200000 in
/-- All generators, both interaction decompositions and the responses now
use the actual graded even algebra, also on balls covering the entire system.
There is no thermal absorption: this works already at k = 2. -/
theorem graded_order (hd : 1 ≤ d) (rel : Relations φ ε) (rank : Module.finrank ℂ H = ∏ i, Fintype.card (D i))
    (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (order : 2 ≤ k)
    (t q : ℝ) (small : |t| < jointRadius d k r₀ N hg hV hj top)
    (ρ : Islands J) (growth : ∀ i r, ((ρ.disk i r).card:ℝ) ≤ V₀*((r:ℝ)+1)^d)
    (dim : ∀ j, Fintype.card (D j) ≤ N) (E : ∀ j, D j → ℝ) (good : ∀ j, ∃ a, E j a = 0)
    (bands : ∀ j u, E j u = 0 ∨ g ≤ E j u ∧ E j u ≤ top)
    (T : Finset J → Op H) (empty : T ∅ = 0) (loc : ∀ X, T X ∈ even (sites φ ε) X)
    (self : ∀ X, star (T X) = T X) (range : ∀ X, T X ≠ 0 → ρ.near X r₀)
    (bound : ∀ i, (∑ X with i ∈ X, ‖T X‖) ≤ J₀) :
    let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
    let c := normalPrice g V₀ d r₀ k J₀
    let C := common d k r₀ N hg hV hj top
    let h := onsite φ E
    let Q := bad φ E
    let P := corner Q Finset.univ
    let B := even (sites φ ε)
    let net := physical_support φ ε rel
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
      (∀ n, PaidTurns (net.geom (ρ.fill n)) B Ω P ys (finalRange k k r₀) 1 c |t|) ∧
      (∀ (i : ℕ) Y, ys[i]? = some Y → ∀ X, Y X ≠ 0 → ρ.near X (finalRange k k r₀)) ∧
      W ∈ unitary (Op H) ∧ ρ.net_intrinsic B Γ z W (γ*|t|^k) ∧
      γ*|t|^k + ys.length*(c*|t|) ≤ Λ*|t| ∧
      ρ.net_Generated net Γ U (Λ*|t|) ∧ U ∈ even (sites φ ε) Finset.univ ∧
      Ground A m ∧ U ∈ unitary (Op H) ∧ (∀ S ∈ Γ, Commute S U) ∧
      (∀ ψ, (1-C*|t|)*form (star U*H₀*U) ψ ≤ form K ψ) ∧
      (1-P)*U*calcReal K (inWindow a) = 0 ∧
      (∀ I : Set ℝ, I ⊆ Set.Iio a → U*projector K I*star U = P*projector (P*(U*K*star U)*P) I*P) ∧
      (∀ y, y ≤ upperCut g u.scale |t| → completeCut K P U y) ∧ Sector.Exact Γ K P U a ∧
      let b₁ := fee₁ V₀ d r₀ Λ top J₀
      let b₂ := fee₂ V₀ d r₀ Λ top J₀
      let T' := ∑ S, T S
      let Λ₂ := Amp.totalScale (2*γ) c k
      ρ.net_expansion net P U H₀ T' t b₁ b₂ ∧
      allResponses.{_,_,0,0} B K P U T' g u.scale |t| Λ₂ |2*γ| b₁ b₂ ∧
      Records.allRecords B K P U T' g u.scale |t| Λ₂ |2*γ| b₁ b₂ ∧
      Drive.allDrives B K P U T' g u.scale |t| Λ₂ |2*γ| b₁ b₂ := by
  let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
  let z := chooseSchedule V₀ d g top u.ht
  let c := normalPrice g V₀ d r₀ k J₀
  let C := common d k r₀ N hg hV hj top
  let h := onsite φ E
  let Q := bad φ E
  let P := corner Q Finset.univ
  let B := even (sites φ ε)
  let net := physical_support φ ε rel
  let Ω := termsComm h T
  let Γ := group (sites φ ε) h T
  let H₀ := ∑ i, h i
  let Z := shifted (H₀+t • ∑ S, T S) q
  let γ := driftFactor u V₀ top
  let Λ := Amp.totalScale γ c k
  let a := g-u.scale*|t|
  let r := upperCut g u.scale |t|
  let b₁ := fee₁ V₀ d r₀ Λ top J₀
  let b₂ := fee₂ V₀ d r₀ Λ top J₀
  have hc : 0 ≤ c := normalPrice_nonneg g V₀ d r₀ k hj
  have hp := kernel_corner φ E rel.offsite
  have hz := raw_star φ E T self t q
  obtain ⟨tiny,lt,sl,sg⟩ := jointRadius_small small
  obtain ⟨low,lower,upper⟩ := thresholds (V:=V₀) (top:=top) (J₀:=J₀) (r₀:=r₀) u (abs_nonneg t) (experimentRadius_small tiny).1
  have data (n : ℕ) : ∃ (xs : List (Finset J → Op H)) (W : Op H) (m : ℝ),
      (t = 0 → xs = [] ∧ W = 1) ∧ (t ≠ 0 → xs.length = k ∧ xs.head? = some (t • physicalSW h T)) ∧
      PaidTurns (net.geom (ρ.fill n)) B Ω P xs (finalRange k k r₀) 1 c |t| ∧
      FlowWitness (locked (net.geom (ρ.fill n)) Γ) z W (γ*|t|^k) ∧ Ground Z m ∧
      (∀ S ∈ Γ, Commute S (W*preUnit xs)) ∧
      (∀ v, (1-C*|t|)*form (star (W*preUnit xs)*H₀*(W*preUnit xs)) v ≤ form (shifted Z (-m)) v) ∧
      (1-P)*(W*preUnit xs)*calcReal (shifted Z (-m)) (inWindow r) = 0 ∧
      W*preUnit xs ∈ B Finset.univ ∧
      localExpansion (net.geom (ρ.fill n)) B P (W*preUnit xs) H₀ (∑ S, T S) t b₁ b₂ := by
    cases isEmpty_or_nonempty J with
    | inl hJ =>
      obtain ⟨xs,W,m,zr,nz,pay,flow,ground,sym,energy,kill,_,mem,expand⟩ :=
        blank_tuple (net.geom (ρ.fill n)) B Ω Γ h Q T (activity E) empty z order
          γ (drift_nn _ _ _) r₀ c C t q r b₁ b₂
      exact ⟨xs,W,m,zr,nz,pay,flow,ground,sym,energy,kill,mem,expand⟩
    | inr hJ =>
      let ρ' := ρ.fill n
      have grows := ρ.fill_grows hd growth n
      have near : ∀ X, T X ≠ 0 → ρ'.size X ≤ r₀ := fun X ne => ρ.near_fill (range X ne) n
      obtain ⟨_,xs,W,m,zr,nz,pay,uw,flow,ground,un,sym,_,energy,kill⟩ :=
        physical_before φ ε rel hg gt hV hj order t q tiny ρ' grows dim E good bands T empty loc self near bound
      have len : xs.length ≤ k := by
        by_cases h : t = 0
        · rw [(zr h).1,List.length_nil]; exact Nat.zero_le _
        · exact (nz h).1.le
      have ht := hg.le.trans gt
      have nn (i j) : 0 ≤ E i j := (bands i j).elim (fun h => h.ge) (fun h => hg.le.trans h.1)
      have pos (x : H) : 0 ≤ form (∑ j, onsite φ E j) x := by
        rw [linear_forms]; apply Finset.sum_nonneg; intro j _
        rw [onsite,diag_spectral,spectral_form (resolve (φ j))]
        exact Finset.sum_nonneg fun a _ => mul_nonneg (nn j a) (sq_nonneg _)
      have ma (i) : h i ∈ B {i} := site_diagonal φ ε i _
      have mq (i) : Q i ∈ B {i} := site_diagonal φ ε i _
      have pg := parity_group rel ma loc
      have pu := sym _ pg
      have cp := Sector.corner_comm (Q:=Q) (S:=parity φ ε) (fun i => parity_sign rel (even_iff.mp (mq i))) Finset.univ
      have cap := net.cap
      have expn := path_expansion (cap.regions ρ') (cap.reverse ρ') (cap_full _) ⟨hV,grows⟩
        ht hj (fun i => cap_mem (ma i)) (fun i => cap_mem (mq i)) (onsite_norm φ E hg gt bands) (onsite_star φ E)
        (fun i => (bad_proj φ E i).1) (fun i => (bad_proj φ E i).2) (onsite_hit φ E nn)
        (F:=T) ⟨empty,fun S => cap_mem (loc S)⟩ self (r:=r₀) near bound flow pay len order hc lt
        (experimentRadius_small tiny).2 un.1
      have ex := strict_expansion rel rank ρ' cp un pu (Commute.sum_right _ _ _ (fun i _ => pg.1.1 i))
        (Commute.sum_right _ _ _ (fun S _ => pg.1.2 S)) expn
      exact ⟨xs,W,m,zr,nz,strict_paid rel rank ρ' pg.1 pay,strict_flow rel rank ρ' pg flow,ground,sym,
        share_form (abs_nonneg t) (shared_bounds u V₀ top c N).2.2.1 pos energy,kill,
        uncap rel rank (cap_full _ _) pu,ex⟩
  obtain ⟨ys,W,m,zero,nz,pay,path,ground,uw,un,sym,energy,kill,mem,expand⟩ :=
    ρ.net_order_limit net hc data
  have ak := shifted_self hz (-m)
  have cuts := all_cuts ak hp.1 hp.2 un.1 un.2 kill
  have cut := cuts a (lower.trans upper)
  have sector := Sector.exact_of_terms φ E (h:=h) (T:=T) (t:=t) (q:=q) (m:=m) (Γ:=Γ) rfl rfl
    (fun Y y => ⟨y.1.1,y.1.2,sym Y y⟩) rfl rfl cut ak hp.1 hp.2 un
  have len : ys.length ≤ k := by
    by_cases e : t = 0
    · rw [(zero e).1,List.length_nil]; exact Nat.zero_le _
    · exact (nz e).1.le
  have ord : 2 ≤ k := by omega
  have total : γ*|t|^k + ys.length*(c*|t|) ≤ Λ*|t| :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len) (mul_nonneg hc (abs_nonneg t))) _).trans
      (Amp.scale_dom ord (abs_nonneg t) lt γ c).1
  have gen := Islands.net_generate (Γ:=Γ) (Ω:=Ω) (fun _ h => h.1) pay path total hc (abs_nonneg t) lt
  refine ⟨sub_pos.mpr sl,sg,low,ys,W,m,?_,nz,pay,Islands.net_paid_near pay,uw,path,total,gen,mem,ground,un,sym,
    energy,cut.1,cut.borel ak hp.1 hp.2 un,cuts,sector,expand,?_⟩
  · intro e; exact ⟨(zero e).1,(zero e).2,by rw [(zero e).1,(zero e).2,preUnit,one_mul]⟩
  obtain ⟨n,flow⟩ := (path.restore net).exists
  have reg := net.regions (ρ.fill n)
  have aq (j) := (bad_proj φ E j).1
  have ip (j) := (bad_proj φ E j).2
  have mq (i) : Q i ∈ B {i} := site_diagonal φ ε i _
  have nn (j u) : 0 ≤ E j u := (bands j u).elim (fun h => h.ge) (fun h => hg.le.trans h.1)
  have null := (annihilate reg mq aq ip (onsite_star φ E) (onsite_hit φ E nn)).2.2
  have fees := fees_nn hV d r₀ (L:=Λ) (by unfold Λ Amp.totalScale; positivity) (hg.le.trans gt) hj
  have tests := responses_of_path.{0,0} reg (net.reverse _) mq aq ip null hg u.scale_ge fees.1 fees.2
    uw flow (pay n) len ord hc lt (expand.at_fill n) ak hp.1 hp.2 kill
  exact ⟨tests,Records.records_of_responses reg ak hp.1 hp.2 un.1 u.scale_ge (abs_nonneg t)
    upper cuts tests,Drive.drives_of_responses ak hp.1 hp.2 tests⟩

#print axioms graded_order
end CAR
end RTwo
