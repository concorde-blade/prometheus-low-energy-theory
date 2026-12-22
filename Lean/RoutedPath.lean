module

public import DetectorFromBalls

public section
namespace RTwo
open ROne
variable {I J K K₀ : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype K₀] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- Choose the two actual inverses and produce S7, S8, and a path for the
very same filtered rows. No universal quantifier over other rotations. -/
theorem path_from_balls (u : Uniform) {V₀ top C₀ : ℝ} {a : ℕ} (z : Schedule C₀ a u.t)
    (ha : 4*u.d ≤ a) (hc : stepFee V₀ u.d u.g top ≤ C₀)
    (hk : 1 ≤ u.k) {l : ℝ} (hl : 0 < l) (hsmall : l < u.cutoff z)
    (Gs : Geometry J (H →L[ℂ] H)) (net : Net Gs) (gs : Growth Gs V₀ u.d)
    {P : K₀ → (H →L[ℂ] H)} (res : Resolution P) (e : K₀ → J → ℝ)
    (site : ∀ j t, (∑ k with e k j = t, P k) ∈ Gs.loc j 0)
    (gt : u.g ≤ top) (levels : ∀ k j, e k j = 0 ∨ u.g ≤ e k j ∧ e k j ≤ top)
    (G : Geometry I (H →L[ℂ] H)) (hg : Exhausts G) (growth : Growth G u.V u.d)
    (C : I → (H →L[ℂ] H)) (center : I → J)
    (frame : SiteFrame G C center (Resolution.flags P e) Gs.loc u.m)
    (p : BasisData K (H →L[ℂ] H)) (ν : I → ℝ) (χ : ℝ → ℝ)
    (hν : ∀ i, u.g ≤ ν i) (hup : ∀ i, ν i ≤ top)
    (eigen : ∀ i, siteH P e (center i) * star (C i) = ν i • star (C i)) (hf : ∀ t, 1 < t → χ t = 0)
    (n : Restricted G C center (res.joint e) u.c (u.refCost l (u.scale*l)))
    (w : Restricted G C center (res.joint e) u.c (u.refCost l u.η))
    (en : Shells G.loc (p.band ν χ (u.scale*l) C - n.R n.H) 0 u.c (u.errCost l (u.scale*l)))
    (ew : Shells G.loc (p.band ν χ u.η C - w.R w.H) 0 u.c (u.errCost l u.η))
    (prop : BallPropagation G.loc (p.band ν χ u.η) u.p u.c u.B)
    : ∃ (T₁ T₂ : Matrix I I (H →L[ℂ] H)) (W : H →L[ℂ] H),
      InverseData G u.w₁ (n.reference frame).matrix T₁ (u.price l (u.scale*l) u.s) ∧
      InverseData G u.w₂ (w.reference frame).matrix T₂ (u.price l u.η u.t) ∧
      let Y := (1+T₁).mulVec (p.band ν χ (u.scale*l) C)
      let L := p.band ν χ u.η Y
      let Z := (1+T₂).mulVec L
      let r := (gather C center).mulVec Z
      let δ := u.finalCost*l^u.k*Real.exp z.b
      Col G.loc u.w₁ (Y-C) (u.yCost*l^u.k) ∧ Col G.loc u.w₂ (Z-C) (u.zCost*l^u.k) ∧
      (∀ i, L i * p.cut (u.g-u.scale*l) = 0) ∧ (∀ j, r j * p.cut (u.g-u.scale*l) = 0) ∧
      star W * W = 1 ∧ W * star W = 1 ∧
      Stops Gs z u.g top δ (Resolution.flags P e) r W ∧ FlowWitness Gs z W (flowFee z V₀ u.d*δ) ∧
      (∀ ψ : H, form (∑ j, siteH P e j) (W ψ) ≤
        (1+flowPrice u z*l) * ((1+|u.schurCost top| * l) * ∑ i, ν i*‖L i ψ‖^2)) ∧
      (∀ js : List J, (1 - (js.map (fun j => 1-Resolution.flags P e j)).prod) *
        (W * p.cut (u.g-u.scale*l)) = 0) := by
  have hg₀ : 0 < u.g := by linarith only [u.gap,u.heta]
  have hν₀ (i : I) := hg₀.trans_le (hν i)
  have hn := (lt_min_iff.mp hsmall).1
  have h1 := (lt_min_iff.mp (lt_min_iff.mp hsmall).2).1.le
  rw [← n.telescope frame] at en
  rw [← w.telescope frame] at ew
  obtain ⟨T₁,T₂,inv₁,inv₂,_,_,yCost,zCost,price,left,hzero⟩ := double_filter u hl hn G hg growth C
    center _ Gs.loc frame p ν χ hν hf (n.reference frame) (w.reference frame) en ew prop
  let Y := (1+T₁).mulVec (p.band ν χ (u.scale*l) C)
  let L := p.band ν χ u.η Y
  let Z := (1+T₂).mulVec L
  let r := (gather C center).mulVec Z
  obtain ⟨x,hr,_,ht⟩ := LayerState.seed u price left (res.joint e).idempotent
    (res.joint e).unitBound (n.qLocal frame)
  obtain ⟨W,hW,hW',cmp,kill,stop,flow,_⟩ := uniform_path z ha hc hg₀ gt net gs res e site levels x
    price.pos (u.small_delta z hk hl hsmall) (fun t _ => ht t)
  rw [hr] at cmp kill stop
  refine ⟨T₁,T₂,W,inv₁,inv₂,yCost,zCost,?_,hzero,hW,hW',stop,flow,?_,kill _ hzero⟩
  · apply p.zero_iff.mp
    simp only [p.coeff_band,p.coeff_mulVec]
    have hz := Filters.narrow p.nonneg hν (mul_pos u.scale_pos hl) hf (p.coeff C)
    rw [one_mul] at hz
    exact Filters.refilter (Filters.left_mix hz (p.kernel (1+T₁))) ν χ u.η
  · intro ψ
    have val := metric_value (p:=res.joint e) res.self hg₀ ψ e r 1
    have nonneg (k : K₀) (j : J) : 0 ≤ e k j := (levels k j).elim (fun h => h.ge) (fun h => hg₀.le.trans h.1)
    rw [show test r 1 = r from by funext j; exact mul_one _] at val
    simp only [defectForm,physical_mass res e u.g nonneg,show (1:H →L[ℂ] H) ψ = ψ from rfl] at val
    have bound := cmp ψ
    rw [← val] at bound
    rw [form,real_inner_eq_re_inner ℂ]
    apply bound.trans
    apply (mul_le_mul_of_nonneg_right (add_le_add le_rfl (flow_linear u z hk hl h1))
      (weighted_pos _ _ _ _ _)).trans
    have hp := flowPrice_nonneg u z
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have eq (i : I) := root_eigen res e u.g (center i) _ (hν₀ i) (eigen i)
    apply (gather_weighted frame (atVector_dual ψ) (res.joint e) e u.g ν (fun i => (hν₀ i).le) eq Z).trans
    apply (wide_linear u hl hn inv₂ (atVector ψ).toLinearMap.toAddMonoidHom (atVector_act ψ) ν
      (hg₀.le.trans gt) hν hup L).trans
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self _) hl.le))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hν₀ i).le (sq_nonneg _))

#print axioms path_from_balls
end RTwo
