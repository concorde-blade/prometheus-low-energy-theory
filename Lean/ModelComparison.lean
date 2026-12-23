module

public import ActiveRegions

public section
namespace RTwo
open ROne
variable {I J K₀ : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K₀] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

@[expose] noncomputable def modelRadius (u : Uniform) (V₀ top J₀ : ℝ) (r : ℕ) :=
  min (normalRadius u.g V₀ u.d r u.k J₀) (physicalRadius u V₀ top
    (anchorFee u.s 1*(3*normalPrice u.g V₀ u.d r u.k J₀)) (chooseSchedule V₀ u.d u.g top u.ht))

theorem modelRadius_pos (u : Uniform) (V₀ top : ℝ) {J₀ : ℝ} (h : 0 ≤ J₀) (r : ℕ) :
    0 < modelRadius u V₀ top J₀ r :=
  lt_min (normalRadius_pos (by linarith only [u.heta,u.gap]) _ _ _ _ h) (radius_positive _ _ _ _ _)

/-- The preliminary rotation, its local error and contact price are outputs,
not inputs. Only AFTER this construction are the three analytic increment
estimates requested, on the actual selected interaction. In particular this
implication is not the unconditional spectral theorem. -/
theorem normal_to_comparison (u : Uniform) {V₀ top J₀ : ℝ} {r₀ : ℕ}
    (hk : 1 ≤ u.k) (t q : ℝ) (hl : 0 < |t|) (hj : 0 ≤ J₀)
    (hsmall : |t| < modelRadius u V₀ top J₀ r₀)
    (Gs : Geometry J (H →L[ℂ] H)) (net : Net Gs) (gs : Growth Gs V₀ u.d)
    (B : Finset J → Subring (H →L[ℂ] H)) (regions : Regions Gs B)
    (dist : ∀ i j, i ≠ j → 0 < Gs.d i j)
    {P : K₀ → (H →L[ℂ] H)} (res : Resolution P) (e : K₀ → J → ℝ)
    (site : ∀ j, siteH P e j ∈ B {j})
    (T : Finset J → (H →L[ℂ] H)) (empty : T ∅ = 0) (localT : ∀ X, T X ∈ B X)
    (self : ∀ X, star (T X) = T X) (range : ∀ X, T X ≠ 0 → extent Gs X ≤ r₀)
    (bound : ∀ i, (∑ X with i ∈ X, ‖T X‖) ≤ J₀)
    (gt : u.g ≤ top) (levels : ∀ k j, e k j = 0 ∨ u.g ≤ e k j ∧ e k j ≤ top)
    (full : Exhausts Gs) (capacity : V₀*u.m ≤ u.V)
    (C : I → (H →L[ℂ] H)) (center : I → J)
    (count : ∀ j, ((Finset.univ.filter fun i => center i = j).card : ℝ) ≤ u.m)
    (inside : ∀ i, C i ∈ Gs.loc (center i) 0)
    (sumC : ∀ j, ∑ i with center i = j, star (C i)*C i = Resolution.flags P e j)
    (ν : I → ℝ) (χ : ℝ → ℝ)
    (hν : ∀ i, u.g ≤ ν i) (hup : ∀ i, ν i ≤ top)
    (eigen : ∀ i, siteH P e (center i) * star (C i) = ν i • star (C i))
    (down : ∀ i, siteH P e (center i) * C i = 0) (hf : ∀ t, 1 < |t| → χ t = 0)
    : let l := |t|
      let c := normalPrice u.g V₀ u.d r₀ u.k J₀
      let Ω := commonSet P e T
      let A := bareH P e T t q
      let adj := bare_adj res e T self t q
      let z := chooseSchedule V₀ u.d u.g top u.ht
      ∃ (xs : List (Finset J → (H →L[ℂ] H))) (D E : Finset J → (H →L[ℂ] H))
        (d : FieldTerms B Ω D) (err : FieldTerms B Ω E),
      let V := preUnit xs
      let L := active (D+E)
      let ad := fun i : Active J => d.adj i.val
      let al := fun i : Active J => (d.add err).adj i.val
      xs.length = u.k ∧ xs.head? = some (t • eliminate res e T) ∧
      PaidTurns Gs B Ω ((res.joint e).good Finset.univ) xs (finalRange u.k u.k r₀) 1 c l ∧
      V ∈ unitary (H →L[ℂ] H) ∧ (∀ z ∈ Ω, Commute z V) ∧
      Reach Gs D (finalRange u.k u.k r₀) ∧ Blocks (res.joint e).good D ∧
      Contact Gs id D 1 (c*l) ∧ Contact Gs id E 1 (2*c*l^(u.k+1)) ∧ Contact Gs id (D+E) 1 (3*c*l) ∧
      V*A*star V = shifted ((∑ j, siteH P e j) + ∑ i, L i) q ∧
      ((∀ b, b = u.scale*l ∨ b = u.η →
        Increment (refPath Gs res e label (active D) ad center ν χ b C) u.c (u.refCost l b)) →
       (∀ b, b = u.scale*l ∨ b = u.η →
        Increment (ballPath Gs res e label L al center ν χ b C 0 -
          ballPath Gs res e label (active D) ad center ν χ b C 0) u.c (u.errCost l b)) →
       (∀ Y r m, (∀ i, Y i ∈ Gs.loc (center i) r) → 0 ≤ m → (∀ i, ‖Y i‖ ≤ m) →
        Increment (ballPath Gs res e label L al center ν χ u.η Y r) u.c (u.B*((r:ℝ)+1)^u.p*m)) →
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
                        calcReal (padded R B a) (closedWindow b))))    := by
  have hg : 0 < u.g := by linarith only [u.heta,u.gap]
  have h := lt_min_iff.mp hsmall
  obtain ⟨xs,D,E,len,first,paid,_,uni,sym,d,err,bl,reach,dc,ec,ac,eq⟩ := finite_normal regions gs res e
    site hg (fun a j => (levels a j).imp_right And.left) T empty localT self range bound hj u.k t h.1
  have rot := bare_rotated uni q (d.add err).mem.1 eq
  refine ⟨xs,D,E,d,err,len,first hk,paid,uni,sym,reach,bl,dc,ec,ac,rot,?_⟩
  intro refSize diffSize propSize
  have nonneg := mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (normalPrice_nonneg u.g V₀ u.d r₀ u.k hj)
  exact from_increments u hk hl nonneg zero_lt_one h.2 Gs net gs dist res e
    (site_projection regions res e site) gt levels full capacity C center count inside sumC
    (bareH P e T t q) (preUnit xs) (bare_adj res e T self t q) uni.1 uni.2 ν χ hν hup eigen down hf
    label (active D) (active (D+E)) (fun i => d.adj i.val) (fun i => (d.add err).adj i.val)
    (fun i => i.property) (active_inside regions d.mem) (active_inside regions (d.add err).mem)
    (fun i => bl i.val) (fun i => disjoint_flag regions res e site d.mem i.val)
    (active_contact ac) q rot refSize diffSize propSize

#print axioms modelRadius_pos
#print axioms normal_to_comparison
end RTwo
