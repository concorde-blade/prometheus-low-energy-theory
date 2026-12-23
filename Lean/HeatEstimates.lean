module

public import HeatCharge

public section
namespace RTwo
namespace Thermal
open ROne Symm Stats Spin
variable {H I J K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Nontrivial H] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] {P : K → Op H} {e : K → J → ℝ} {A V W : Op H} {l V₀ top δ C₀ rate : ℝ}
  {a N : ℕ} {z : Schedule C₀ a rate} {C : I → Op H} {ν : I → ℝ} {center : I → J}
  {T₁ T₂ Y Z : Matrix I I (Op H)} {G : Geometry I (Op H)} {Γ : Set (Op H)} {R : Super H}
  {Gs : Geometry J (Op H)}

/-- S47--48 with the physical Gibbs state conjugated by V and by U=W*V,
respectively. The same row column r and rotations must work at every β. -/
@[expose] def TraceBounds (u : Uniform) (z : Schedule C₀ a rate) (V₀ top l : ℝ) (N : ℕ)
    (A V W : Op H) (Q r : J → Op H) (w : ℝ → J → ℝ) : Prop :=
  ∀ β, 0 ≤ β →
    let ρ := gibbs A β
    let σ := W*V*ρ*star (W*V)
    let B := Real.exp (β*(3/8*(u.scale*l))) * (N:ℝ)^2 * ∑ j, w β j
    bill (V*ρ*star V) r ≤ 4*B ∧
    defectMass σ Q ≤ chargeCost z u.g top * (4*B) ∧
    bill σ Q ≤ transportCost z u.d V₀ u.g top * (1+β)^degree u.d * B

set_option maxHeartbeats 900000 in
theorem estimates (u : Uniform) (adj : star A = A) (hl : 0 < l) (small : l < u.threshold)
    (hg : 0 < u.g) (gt : u.g ≤ top) (sp : Resolution P)
    (bands : ∀ k j, e k j = 0 ∨ u.g ≤ e k j ∧ e k j ≤ top)
    (hν : ∀ i, ν i ≤ top) (frame : SiteFrame G C center (Resolution.flags P e) Gs.loc u.m)
    (inv₁ : InverseData G u.w₁ Y T₁ (u.price l (u.scale*l) u.s))
    (inv₂ : InverseData G u.w₂ Z T₂ (u.price l u.η u.t))
    (av : R ∈ hull Γ) (hu : ∀ S ∈ Γ, S ∈ unitary (Op H))
    (ca : ∀ S ∈ Γ, Commute S A) (cv : ∀ S ∈ Γ, Commute S V)
    (growth : Growth Gs V₀ u.d) (vu : V ∈ unitary (Op H)) (wu : W ∈ unitary (Op H))
    (stop : Stops Gs z u.g top δ (Resolution.flags P e) (R ∘ twoRows adj V C center ν (u.scale*l) u.η T₁ T₂) W)
    (guarded : SourceGuard z u.g δ P e (R ∘ twoRows adj V C center ν (u.scale*l) u.η T₁ T₂) W)
    (w : ℝ → J → ℝ) (count : ∀ β, (∑ i, weight β (ν i)) ≤ (N:ℝ)^2 * ∑ j, w β j) :
    TraceBounds u z V₀ top l N A V W (Resolution.flags P e)
      (R ∘ twoRows adj V C center ν (u.scale*l) u.η T₁ T₂) w := by
  intro β hb
  let r := R ∘ twoRows adj V C center ν (u.scale*l) u.η T₁ T₂
  let S := Real.exp (β*(3/8*(u.scale*l))) * (N:ℝ)^2 * ∑ j, w β j
  have ht := hg.le.trans gt
  have row : bill (gibbs (V*A*star V) β) r ≤ 4*S := by
    apply (averaged_rows u adj hl small hb frame.bare.contract ν center inv₁ inv₂ av hu ca cv).trans
    exact (mul_le_mul_of_nonneg_left (count β) (by positivity : 0 ≤ 4*Real.exp (β*(3/8*(u.scale*l))))).trans_eq
      (by unfold S; ring)
  have q := charge sp hg gt bands (gibbs_state (rotated_self adj V) β) guarded
  have t := transported u adj hl small hb ht hν frame.bare.contract frame.frame inv₁ inv₂ av hu ca cv growth wu
    guarded.2.1 stop
  have id : W * V * gibbs A β * star (W * V) = W * gibbs (V*A*star V) β * star W := by
    rw [gibbs_conj adj β vu]; simp only [star_mul,mul_assoc]
  refine ⟨by rw [← gibbs_conj adj β vu]; exact row,?_,?_⟩
  · rw [id]; exact q.trans (mul_le_mul_of_nonneg_left row (chargeCost_nn z hg.le ht))
  · rw [← gibbs_conj adj β (Submonoid.mul_mem _ wu vu)]
    apply t.trans
    have ht' := transportCost_nonneg z u.d u.g growth.1 ht
    apply (mul_le_mul_of_nonneg_left (count β) (by positivity :
      0 ≤ transportCost z u.d V₀ u.g top*(1+β)^degree u.d * Real.exp (β*(3/8*(u.scale*l))))).trans_eq
    ring

#print axioms estimates
end Thermal
end RTwo
