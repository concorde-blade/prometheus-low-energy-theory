module

public import FixedIncrements

public section
namespace RTwo
open ROne Symm
variable {I J K₀ : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K₀] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- All termwise symmetries preserving each local ball. -/
@[expose] def localGroup (G : Geometry J (Op H)) (Ω : Set (Op H)) :=
  {S : Op H | S ∈ Ω ∧ S ∈ unitary (Op H) ∧ Preserves G S}

omit [DecidableEq J] [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H] in
theorem commute_bare {P : K₀ → Op H} {e : K₀ → J → ℝ} {T : Finset J → Op H} {S : Op H}
    (hs : S ∈ commonSet P e T) (t q : ℝ) : Commute S (bareH P e T t q) := by
  apply commute_shift; apply (Commute.sum_right _ _ _ (fun j _ => hs.1 j)).add_right
  have c : Commute S (∑ X, T X) := Commute.sum_right _ _ _ (fun X _ => hs.2 X)
  unfold Commute SemiconjBy; rw [smul_mul_assoc,mul_smul_comm,c.eq]

/-- Output only: explicit witnesses for the actual preliminary rotations, both
inverse maps, the transport, and the same U in the two conclusions. -/
@[expose] def fixedOutcome (u : Uniform) (V₀ top J₀ : ℝ) (r₀ : ℕ) (t q : ℝ)
    (Gs : Geometry J (H →L[ℂ] H)) (B : Finset J → Subring (H →L[ℂ] H))
    {P : K₀ → (H →L[ℂ] H)} (res : Resolution P) (e : K₀ → J → ℝ)
    (T : Finset J → (H →L[ℂ] H)) (self : ∀ X, star (T X) = T X)
    (C : I → (H →L[ℂ] H)) (center : I → J) (ν : I → ℝ) (χ : ℝ → ℝ) : Prop :=
      let l := |t|
      let c := normalPrice u.g V₀ u.d r₀ u.k J₀
      let Ω := commonSet P e T
      let Γ := localGroup Gs Ω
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
        (T₁ T₂ : Matrix I I (H →L[ℂ] H)) (W : H →L[ℂ] H) (R : Super H),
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
      R ∈ hull Γ ∧ (∀ S ∈ Γ, ∀ X, Commute S (R X)) ∧
      star W * W = 1 ∧ W * star W = 1 ∧ (∀ S ∈ Γ, Commute S W) ∧
      (Stops Gs z u.g top δ (Resolution.flags P e) (R ∘ r) W ∧ SourceGuard z u.g δ P e (R ∘ r) W) ∧
      FlowWitness (locked Gs Γ) z W (flowFee z V₀ u.d*δ) ∧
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

end RTwo
