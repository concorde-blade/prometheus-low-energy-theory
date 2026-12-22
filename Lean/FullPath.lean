module

public import PhysicalCompare

public section
namespace RTwo
open ROne
variable {I J K K₀ : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype K₀] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- S2 for ordinary commuting nets, downstream of the ball estimates.
The data include an interaction decomposition of the rotated Hamiltonian.
The low cutoff, the detector bands and the form use identical energies;
there is only one W, with the two actual correction matrices retained.
This is not the theorem starting at the unrotated physical model. -/
theorem comparison_from_balls (u : Uniform) {V₀ top D C₀ : ℝ} {a : ℕ} (z : Schedule C₀ a u.t)
    (ha : 4*u.d ≤ a) (hc : stepFee V₀ u.d u.g top ≤ C₀)
    (hk : 1 ≤ u.k) {l : ℝ} (hl : 0 < l) (hD : 0 ≤ D)
    (hsmall : l < physicalRadius u V₀ top D z)
    (Gs : Geometry J (H →L[ℂ] H)) (net : Net Gs) (gs : Growth Gs V₀ u.d)
    (dist : ∀ i j, i ≠ j → 0 < Gs.d i j)
    {P : K₀ → (H →L[ℂ] H)} (res : Resolution P) (e : K₀ → J → ℝ)
    (site : ∀ j t, (∑ k with e k j = t, P k) ∈ Gs.loc j 0)
    (gt : u.g ≤ top) (levels : ∀ k j, e k j = 0 ∨ u.g ≤ e k j ∧ e k j ≤ top)
    (G : Geometry I (H →L[ℂ] H)) (hg : Exhausts G) (growth : Growth G u.V u.d)
    (C : I → (H →L[ℂ] H)) (center : I → J)
    (metricEq : ∀ i j, G.d i j = Gs.d (center i) (center j))
    (frame : SiteFrame G C center (Resolution.flags P e) Gs.loc u.m)
    (p : BasisData K (H →L[ℂ] H)) (ν : I → ℝ) (χ : ℝ → ℝ)
    (hν : ∀ i, u.g ≤ ν i) (hup : ∀ i, ν i ≤ top)
    (eigen : ∀ i, siteH P e (center i) * star (C i) = ν i • star (C i))
    (down : ∀ i, siteH P e (center i) * C i = 0) (hf : ∀ t, 1 < |t| → χ t = 0)
    (n : Restricted G C center (res.joint e) u.c (u.refCost l (u.scale*l)))
    (w : Restricted G C center (res.joint e) u.c (u.refCost l u.η))
    (en : Shells G.loc (p.band ν χ (u.scale*l) C - n.R n.H) 0 u.c (u.errCost l (u.scale*l)))
    (ew : Shells G.loc (p.band ν χ u.η C - w.R w.H) 0 u.c (u.errCost l u.η))
    (prop : BallPropagation G.loc (p.band ν χ u.η) u.p u.c u.B)
    {E : K → (H →L[ℂ] H)} (sp : Resolution E) (al : Aligned p E)
    (T : J → (H →L[ℂ] H)) (q : ℝ) (pert : Col Gs.loc (driveWeight u) T (D*l))
    (energy : spectral E p.E = shifted ((∑ j, siteH P e j) + ∑ j, T j) q)
    (V : H →L[ℂ] H) (hv : star V * V = 1) (hv' : V * star V = 1)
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
      let U := W * V
      let a := u.g-u.scale*l
      let K' := star V * spectral E p.E * V
      let lowProj := star V * spectral E (fun k => if p.E k < a then 1 else 0) * V
      star U * U = 1 ∧ U * star U = 1 ∧ 0 < a ∧ 0 < 1-comparisonFee u V₀ top D z*l ∧
      (∀ ψ : H, (1-comparisonFee u V₀ top D z*l) * form (star U * (∑ j, siteH P e j) * U) ψ ≤
        form K' ψ) ∧
      (∀ js : List J, (1 - (js.map (fun j => 1-Resolution.flags P e j)).prod) * U * lowProj = 0) := by
  have hg₀ : 0 < u.g := by linarith only [u.heta,u.gap]
  obtain ⟨hs,h1,small⟩ := small_band u V₀ top D z hl (lt_min_iff.mp hsmall).1
  obtain ⟨T₁,T₂,W,i₁,i₂,y,zcol,ann,ann',hw,hw',stop,flow,cmp,kill⟩ :=
    path_from_balls u z ha hc hk hl hs Gs net gs res e site gt levels G hg growth C center frame
      p ν χ hν hup eigen (fun t h => hf t (h.trans_le (le_abs_self _))) n w en ew prop
  obtain ⟨ha₀,hc₀⟩ := both_positive u z hl hsmall
  refine ⟨T₁,T₂,W,i₁,i₂,y,zcol,ann,ann',hw,hw',stop,flow,?_,?_,ha₀,hc₀,?_,?_⟩
  · rw [star_mul, ← mul_assoc, mul_assoc (star V), hw, mul_one, hv]
  · rw [star_mul, ← mul_assoc, mul_assoc W, hv', mul_one, hw']
  · intro ψ
    rw [dress_form,dress_form]
    have nonneg (k : K₀) (j : J) : 0 ≤ e k j := (levels k j).elim (fun h => h.ge) (fun h => hg₀.le.trans h.1)
    have pos : 0 ≤ form (spectral E p.E) (V ψ) := by
      rw [spectral_form sp]; exact Finset.sum_nonneg fun k _ => mul_nonneg (p.nonneg k) (sq_nonneg _)
    have bd := detector_from_balls hk hl h1 (lt_min_iff.mp hs).1 small hD net gs dist res e site gt
      levels growth metricEq frame sp al hν hup eigen down hf w ew prop T q pert energy y (V ψ)
    exact combine_compare u z gs.1 (hg₀.le.trans gt) hD hl h1 (free_nonneg res nonneg _) pos (cmp (V ψ)) bd
  · intro js
    rw [← cut_spectral al]; exact low_conjugate hv' (kill js)

#print axioms comparison_from_balls
end RTwo
