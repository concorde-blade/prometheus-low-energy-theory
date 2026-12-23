module

public import ThreeIncrements

public section
namespace RTwo
open ROne Filter Topology
variable {I J K₀ : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K₀] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- Output only: explicit witnesses for the actual preliminary rotations, both
inverse maps, the transport, and the same U in the two conclusions. -/
@[expose] def modelOutcome (u : Uniform) (V₀ top J₀ : ℝ) (r₀ : ℕ) (t q : ℝ)
    (Gs : Geometry J (H →L[ℂ] H)) (B : Finset J → Subring (H →L[ℂ] H))
    {P : K₀ → (H →L[ℂ] H)} (res : Resolution P) (e : K₀ → J → ℝ)
    (T : Finset J → (H →L[ℂ] H)) (self : ∀ X, star (T X) = T X)
    (C : I → (H →L[ℂ] H)) (center : I → J) (ν : I → ℝ) (χ : ℝ → ℝ) : Prop :=
      let l := |t|
      let c := normalPrice u.g V₀ u.d r₀ u.k J₀
      let Ω := commonSet P e T
      let A := bareH P e T t q
      let adj := bare_adj res e T self t q
      let z := chooseSchedule V₀ u.d u.g top u.ht
      ∃ (xs : List (Finset J → (H →L[ℂ] H))) (D E : Finset J → (H →L[ℂ] H))
        (d : FieldTerms B Ω D) (_err : FieldTerms B Ω E),
      let V := preUnit xs
      let L := active (D+E)
      let ad := fun i : Active J => d.adj i.val
      xs.length = u.k ∧ xs.head? = some (t • eliminate res e T) ∧
      PaidTurns Gs B Ω ((res.joint e).good Finset.univ) xs (finalRange u.k u.k r₀) 1 c l ∧
      V ∈ unitary (H →L[ℂ] H) ∧ (∀ z ∈ Ω, Commute z V) ∧
      Reach Gs D (finalRange u.k u.k r₀) ∧ Blocks (res.joint e).good D ∧
      Contact Gs id D 1 (c*l) ∧ Contact Gs id E 1 (2*c*l^(u.k+1)) ∧ Contact Gs id (D+E) 1 (3*c*l) ∧
      V*A*star V = shifted ((∑ j, siteH P e j) + ∑ i, L i) q ∧
      let F := energyFilter (rotated_self adj V) ν χ
      let G := rowsAt Gs center
      ∃ (frame : SiteFrame G C center (Resolution.flags P e) Gs.loc u.m)
        (n : Restricted G C center (res.joint e) u.c (u.refCost l (u.scale*l)))
        (w : Restricted G C center (res.joint e) u.c (u.refCost l u.η))
        (T₁ T₂ : Matrix I I (H →L[ℂ] H)) (W : H →L[ℂ] H),
      n.R = refPath Gs res e label (active D) ad center ν χ (u.scale*l) C ∧
      w.R = refPath Gs res e label (active D) ad center ν χ u.η C ∧
      InverseData G u.w₁ (n.reference frame).matrix T₁ (u.price l (u.scale*l) u.s) ∧
      InverseData G u.w₂ (w.reference frame).matrix T₂ (u.price l u.η u.t) ∧
      let Y := (1+T₁).mulVec (F (u.scale*l) C)
      let L := F u.η Y
      let Z := (1+T₂).mulVec L
      let r := (gather C center).mulVec Z
      let δ := u.finalCost*l^u.k*Real.exp z.b
      Col G.loc u.w₁ (Y-C) (u.yCost*l^u.k) ∧ Col G.loc u.w₂ (Z-C) (u.zCost*l^u.k) ∧
      (∀ i, L i * calcReal (V * shifted A (-minEnergy adj) * star V) (inWindow (u.g-u.scale*l)) = 0) ∧ (∀ j, r j * calcReal (V * shifted A (-minEnergy adj) * star V) (inWindow (u.g-u.scale*l)) = 0) ∧
      star W * W = 1 ∧ W * star W = 1 ∧
      Stops Gs z u.g top δ (Resolution.flags P e) r W ∧ FlowWitness Gs z W (flowFee z V₀ u.d*δ) ∧
      let U := W * V
      let a := u.g-u.scale*l
      let K' := shifted A (-minEnergy adj)
      Ground A (minEnergy adj) ∧ star U * U = 1 ∧ U * star U = 1 ∧
      0 < a ∧ 0 < 1-comparisonFee u V₀ top (anchorFee u.s 1*(3*c)) z*l ∧
      (∀ ψ : H, (1-comparisonFee u V₀ top (anchorFee u.s 1*(3*c)) z*l) * form (star U * (∑ j, siteH P e j) * U) ψ ≤
        form K' ψ) ∧
      (∀ js : List J, let R := retain P e js
                      let B := U*K'*star U
                      (1-R)*U*calcReal K' (inWindow a) = 0 ∧
                      (∀ t, t < a → ∀ x, B x = t • x ↔ R x = x ∧ R (B x) = t • x) ∧
                      (∀ f : ℝ → ℝ, (∀ t, a ≤ t → f t = 0) → calcReal B f = calcReal (padded R B a) f) ∧
                      (∀ b, b < a → U * calcReal K' (closedWindow b) * star U =
                        calcReal (padded R B a) (closedWindow b)))

/-- No analytic increment premise. The remaining scalar quadrature hypotheses
are independent of the lattice, Hamiltonian, and band choices. -/
theorem sampled_model {d k r₀ : ℕ} {g V₀ top J₀ m δ M : ℝ}
    {mesh : ℕ → TimeMesh} {F : Filter ℕ} [F.NeBot] {χ : ℝ → ℝ}
    (limit : ∀ u, Tendsto (fun n => (mesh n).symbol u) F (𝓝 (χ u:ℂ)))
    (origin : χ 0 = 1) (hf : ∀ t, 1 < |t| → χ t = 0)
    (cost : ∀ᶠ n in F, (mesh n).charge δ ≤ M) (hd : 0 < δ) (hM : 0 ≤ M)
    (hg : 0 < g) (hV : 0 ≤ V₀) (hm : 0 ≤ m) (hk : 1 ≤ k) (t q : ℝ) (hl : 0 < |t|) (hj : 0 ≤ J₀)
    (hsmall : |t| < modelRadius (meshScale d k hg hV hm (normalPrice_nonneg g V₀ d r₀ k hj) hd hM) V₀ top J₀ r₀)
    (Gs : Geometry J (H →L[ℂ] H)) (net : Net Gs) (gs : Growth Gs V₀ d)
    (B : Finset J → Subring (H →L[ℂ] H)) (regions : Regions Gs B)
    (outer : ∀ {i r y}, y ∈ Gs.loc i r → Exterior B (ball Gs i r) y)
    (imag : ∀ {X z}, z ∈ B X → clock z ∈ B X)
    (dist : ∀ i j, i ≠ j → 0 < Gs.d i j)
    {P : K₀ → (H →L[ℂ] H)} (res : Resolution P) (e : K₀ → J → ℝ)
    (site : ∀ j, siteH P e j ∈ B {j})
    (T : Finset J → (H →L[ℂ] H)) (empty : T ∅ = 0) (localT : ∀ X, T X ∈ B X)
    (self : ∀ X, star (T X) = T X) (range : ∀ X, T X ≠ 0 → extent Gs X ≤ r₀)
    (bound : ∀ i, (∑ X with i ∈ X, ‖T X‖) ≤ J₀)
    (gt : g ≤ top) (levels : ∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top)
    (full : Exhausts Gs)
    (C : I → (H →L[ℂ] H)) (center : I → J)
    (count : ∀ j, ((Finset.univ.filter fun i => center i = j).card : ℝ) ≤ m)
    (inside : ∀ i, C i ∈ Gs.loc (center i) 0)
    (sumC : ∀ j, ∑ i with center i = j, star (C i)*C i = Resolution.flags P e j)
    (ν : I → ℝ)
    (hν : ∀ i, g ≤ ν i) (hup : ∀ i, ν i ≤ top)
    (eigen : ∀ i, siteH P e (center i) * star (C i) = ν i • star (C i))
    (down : ∀ i, siteH P e (center i) * C i = 0)
    : modelOutcome (meshScale d k hg hV hm (normalPrice_nonneg g V₀ d r₀ k hj) hd hM)
      V₀ top J₀ r₀ t q Gs B res e T self C center ν χ := by
  have ha := normalPrice_nonneg g V₀ d r₀ k hj
  let u := meshScale d k hg hV hm ha hd hM
  have hs := within_threshold u V₀ top J₀ r₀ hsmall
  have size := frame_contract center sumC (res.joint e).unitBound
  obtain ⟨xs,D,E,da,err,len,first,paid,uni,sym,reach,blocks,pd,pe,pf,rot,step⟩ :=
    normal_to_comparison u hk t q hl hj hsmall Gs net gs B regions dist res e site T empty localT
    self range bound gt levels full le_rfl C center count inside sumC ν χ hν hup eigen down hf
  have bounds := three_increments k hg hV hm ha hd hM hl hs limit origin cost res e regions gs
    dist outer imag site da err pd pf pe center ν C inside size down eigen
  exact ⟨xs,D,E,da,err,len,first,paid,uni,sym,reach,blocks,pd,pe,pf,rot,
    step bounds.1 bounds.2.1 bounds.2.2⟩

#print axioms modelOutcome
#print axioms sampled_model
end RTwo
