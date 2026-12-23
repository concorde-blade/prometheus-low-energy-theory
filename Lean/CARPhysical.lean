module

public import CARSpectral

public section
namespace RTwo
namespace CAR
open ROne Symm Spin Thermal ImageUnits SiteReset Aux Relay
variable {J H : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
  {D : J → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (ε : ∀ i, D i → Bool)
  {g top V₀ J₀ : ℝ} {d k r₀ N : ℕ}

set_option maxHeartbeats 3500000 in
/-- Physical energy, spare window, unabsorbed thermal bound, and their
common path from homogeneous matrix units alone. The auxiliary dimension,
representation and all auxiliary symmetries have disappeared. -/
theorem physical_before (rel : Relations φ ε)
    (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (hk : 2 ≤ k)
    (t q : ℝ) (small : |t| < experimentRadius d k r₀ N hg hV hj top)
    (ρ : Distances J) (growth : ∀ i r, ((ρ.disk i r).card:ℝ) ≤ V₀*((r:ℝ)+1)^d)
    (dim : ∀ j, Fintype.card (D j) ≤ N) (E : ∀ j, D j → ℝ) (good : ∀ j, ∃ a, E j a = 0)
    (bands : ∀ j u, E j u = 0 ∨ g ≤ E j u ∧ E j u ≤ top)
    (T : Finset J → Op H) (empty : T ∅ = 0) (loc : ∀ X, T X ∈ even (sites φ ε) X)
    (self : ∀ X, star (T X) = T X) (range : ∀ X, T X ≠ 0 → ρ.size X ≤ r₀)
    (bound : ∀ i, (∑ X with i ∈ X, ‖T X‖) ≤ J₀) :
    let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
    let c := normalPrice g V₀ d r₀ k J₀
    let h := onsite φ E
    let Q := bad φ E
    let P := corner Q Finset.univ
    let G := base rel ρ
    let Ω := termsComm h T
    let Γ := group (sites φ ε) h T
    let H₀ := ∑ i, h i
    let A := shifted (H₀+t • ∑ S, T S) q
    let z := chooseSchedule V₀ d g top u.ht
    let γ := driftFactor u V₀ top
    0 < g-u.scale*|t| ∧
    ∃ (ys : List (Finset J → Op H)) (W : Op H) (m : ℝ),
      let U := W*preUnit ys
      let K := shifted A (-m)
      (t = 0 → ys = [] ∧ W = 1) ∧ (t ≠ 0 → ys.length = k ∧ ys.head? = some (t • physicalSW h T)) ∧
      PaidTurns G (capTop (even (sites φ ε))) Ω P ys (finalRange k k r₀) 1 c |t| ∧
      W ∈ unitary (Op H) ∧ FlowWitness (locked G Γ) z W (γ*|t|^k) ∧
      Ground A m ∧ U ∈ unitary (Op H) ∧ (∀ S ∈ Γ, Commute S U) ∧
      Before A U Q (activity E) k (degree d) |t| c (heatRate u V₀ top c)
        (3/8*u.scale) (Thermal.remainder u V₀ top c N) ∧
      (∀ ψ, (1-energyPrice u V₀ top c*|t|)*form (star U*H₀*U) ψ ≤ form K ψ) ∧
      (1-P)*U*calcReal K (inWindow (upperCut g u.scale |t|)) = 0 := by
  let I := Fin (Module.finrank ℂ H)
  let _ : Nonempty I := Fin.pos_iff_nonempty.mp (Module.finrank_pos (R:=ℂ))
  let b := stdOrthonormalBasis ℂ H
  let f := EuclideanSpace.basisFun (I × Bits J) ℂ
  let α := Amp.system b f
  let h := onsite φ E
  let Q := bad φ E
  let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
  let c := normalPrice g V₀ d r₀ k J₀
  let z := chooseSchedule V₀ d g top u.ht
  have inj := faithful b f
  obtain ⟨_,ha,_,xs,W,m,zero,nz,pay,_,_,lw,rw,flow,ground,lu,ru,sym,pre,energy,cut⟩ :=
    extended_before φ ε (crosses b f) rel hg gt hV hj hk t q small ρ growth dim E good bands T empty loc self range bound
  obtain ⟨ys,rfl⟩ := list_image b f (h:=h) (T:=T) pay
  have eq : flowFee z V₀ d*(u.finalCost*|t|^k*Real.exp z.b) = driftFactor u V₀ top*|t|^k := by
    change _ = flowFee z V₀ d*(u.finalCost*Real.exp z.b)*|t|^k; ring
  rw [eq] at flow
  obtain ⟨fw,path⟩ := lower_flow b f rel ρ (h:=h) (T:=T) flow
  let w := slice b f W
  have v : α w = W := fw
  have full : α (w*preUnit ys) = W*preUnit (ys.map fun A => α ∘ A) := by rw [map_mul,v,lift_pre]
  have P := kernel_corner φ E rel.offsite
  have low := lower_spectral b f (onsite_star φ E) (raw_star φ E T self t q) P.1
    (U:=w*preUnit ys) (m:=m) (w:=activity E) (k:=k) (p:=degree d) (l:=|t|) (c:=c)
    (R:=heatRate u V₀ top c) (a:=3/8*u.scale) (M:=Thermal.remainder u V₀ top c N)
    (μ:=1-energyPrice u V₀ top c*|t|) (x:=upperCut g u.scale |t|) (by
      dsimp only; rw [show Amp.system b f (w*preUnit ys) = _ from full]
      exact ⟨ground,⟨lu,ru⟩,pre,energy,cut Finset.univ.toList⟩)
  obtain ⟨gr,un,before,comparison,incl⟩ := low
  refine ⟨ha,ys,w,m,?_,?_,?_,?_,path,gr,un,?_,before,comparison,incl⟩
  · intro ht; obtain ⟨len,hw⟩ := zero ht
    exact ⟨List.map_eq_nil_iff.mp len,inj (v.trans (hw.trans (map_one _).symm))⟩
  · intro ht; obtain ⟨len,hd⟩ := nz ht
    refine ⟨by simpa only [List.length_map] using len,map_head α inj ys ?_⟩
    rw [lift_first α _ _ _ (onsite_star φ E)]; exact hd
  · apply lower_paid b f rel ρ; rw [lift_corner]; exact pay
  · apply reflect_unit (α:=α) inj; rw [v]; exact ⟨lw,rw⟩
  · intro S hs; apply reflect_comm (α:=α) inj; rw [full]; exact sym _ (lift_sym b f rel ρ hs)

#print axioms physical_before
end CAR
end RTwo
