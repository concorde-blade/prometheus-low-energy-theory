module

public import IslandPass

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
/-- Spin S1--3 on a disjoint union, with the original growth constant.
All nonzero preliminary terms and every piece of the infinite path are
supported inside individual components. The single limit also keeps the
chosen first coefficient and the reserved, larger spectral window. -/
theorem spin_islands (hd : 1 ≤ d) (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (order : max 3 (degree d+1) ≤ k)
    (t q : ℝ) (small : |t| < jointRadius d k r₀ N hg hV hj top)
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
    0 < jointRadius d k r₀ N hg hV hj top ∧ 0 < u.scale ∧ 0 < C ∧ 0 < 1-C*|t| ∧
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
      Ratio Z U Q' (siteActivity A Q) |t| C ∧ DensityBound Z U Q' |t| C g := by
  let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
  let z := chooseSchedule V₀ d g top u.ht
  let K := normalPrice g V₀ d r₀ k J₀
  let γ := driftFactor u V₀ top
  let h := fun j => embed b j (c j) (A j)
  let Q' := fun j => embed b j (c j) (Q j)
  let Z := shifted ((∑ j, h j) + t • ∑ X, terms b F X) q
  let C := common d k r₀ N hg hV hj top
  let Ω := {y : Op H | (∀ j, Commute y (h j)) ∧ ∀ X, Commute y (terms b F X)}
  let Γ := ρ.group b Ω
  let P := corner Q' Finset.univ
  let a := g-u.scale*|t|
  let r := upperCut g u.scale |t|
  have hc : 0 ≤ K := normalPrice_nonneg g V₀ d r₀ k hj
  have hp := kernel_product b c Q sa idem Finset.univ.toList
  have hz := raw_adj b c A adj F self t q
  obtain ⟨tiny,lt,sl,sg⟩ := jointRadius_small small
  obtain ⟨low,lower,upper⟩ := thresholds (V:=V₀) (top:=top) (J₀:=J₀) (r₀:=r₀) u (abs_nonneg t) (experimentRadius_small tiny).1
  have sub : a ≤ r := lower.trans upper
  have data (n : ℕ) : ∃ (xs : List (Finset J → Op H)) (W : Op H) (m : ℝ),
      (t = 0 → xs = [] ∧ W = 1) ∧ (t ≠ 0 → xs.length = k ∧ xs.head? = some (t • physicalSW h (terms b F))) ∧
      PaidTurns (geometry b (ρ.fill n)) (algebra b) Ω P xs (finalRange k k r₀) 1 K |t| ∧
      FlowWitness (locked (geometry b (ρ.fill n)) Γ) z W (γ*|t|^k) ∧ Ground Z m ∧
      (∀ S ∈ Γ, Commute S (W*preUnit xs)) ∧
      (∀ v, (1-C*|t|)*form (star (W*preUnit xs)*(∑ i, h i)*(W*preUnit xs)) v ≤ form (shifted Z (-m)) v) ∧
      (1-P)*(W*preUnit xs)*calcReal (shifted Z (-m)) (inWindow r) = 0 ∧
      Ratio Z (W*preUnit xs) Q' (siteActivity A Q) |t| C := by
    obtain ⟨_,_,_,xs,W,m,zero,nz,pay,_,_,_,_,flow,ground,_,_,sym,
      ⟨_,_,ratio,_,pos⟩,energy,_,_,_,_,cuts,_⟩ := spin_ratio hg gt hV hj order t q small (ρ.fill n)
        (ρ.fill_grows hd growth n) dim b c A Q adj sa idem kernel lo hi F empty self
        (fun S ne => ρ.near_fill (range S ne) n) bound
    have eq : flowFee z V₀ d*(u.finalCost*|t|^k*Real.exp z.b) = γ*|t|^k := by
      change _ = flowFee z V₀ d*(u.finalCost*Real.exp z.b)*|t|^k; ring
    have le := (shared_bounds u V₀ top K N).2.2.1
    unfold Γ; rw [← ρ.common_group b n Ω,← eq]
    exact ⟨xs,W,m,zero,nz,pay,flow,ground,sym,share_form (abs_nonneg t) le pos energy,
      (cuts Finset.univ.toList r le_rfl).1,ratio⟩
  obtain ⟨ys,W,m,zero,nz,pay,path,ground,uw,un,sym,energy,kill,ratio⟩ :=
    ρ.limit_tuple b hz hp.1 hc data
  have ak := shifted_self hz (-m)
  have cuts := all_cuts ak hp.1 hp.2 un.1 un.2 kill
  have cut := cuts a sub
  have act := (spin_activity b c A Q adj sa idem kernel hg lo hi dim).1
  obtain ⟨φ,E,_,_,_,_,_,he,qe,_,_⟩ := reset_sites b c A Q adj sa idem kernel hg lo hi
  have sector := Sector.exact_of_terms φ E (T:=terms b F) (t:=t) (q:=q) (m:=m) (Γ:=Γ) he qe
    (fun Y y => ⟨y.1.1,y.1.2,sym Y y⟩) rfl rfl cut ak hp.1 hp.2 un
  refine ⟨jointRadius_pos _ _ _ _ _ _ _ _,u.scale_pos,common_pos _ _ _ _ _ _ _ _,sub_pos.mpr sl,sg,
    (half_pos hg).trans low,ys,W,m,?_,nz,pay,Islands.paid_near pay,path,?_,ground,uw,un,sym,energy,cut.1,
    cut.borel ak hp.1 hp.2 un,cuts,sector,ratio,ratio.density act (shared_bounds u V₀ top K N).2.1⟩
  · intro e; exact ⟨(zero e).1,(zero e).2,by rw [(zero e).1,(zero e).2,preUnit,one_mul]⟩
  · have len : ys.length ≤ k := by
      by_cases e : t = 0
      · rw [(zero e).1,List.length_nil]; exact Nat.zero_le _
      · exact (nz e).1.le
    have ord : 2 ≤ k := by omega
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len) (mul_nonneg hc (abs_nonneg t))) _).trans
      (Amp.scale_dom ord (abs_nonneg t) lt γ K).1

#print axioms spin_islands
end Spin
end RTwo
