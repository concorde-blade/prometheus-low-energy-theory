module

public import FixedPath

public section
namespace RTwo
open ROne Symm
variable {I J K K₀ : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype K₀] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- The comparison is obtained from the symmetrized *constraint* with a
single R in the closed averaging hull. The original lowering rows need not
be invariant or carry one-dimensional representations. -/
theorem fixed_balls (u : Uniform) {V₀ top D C₀ : ℝ} {a : ℕ} (z : Schedule C₀ a u.t)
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
    (Ω : Set (Op H)) (hu : ∀ S ∈ Ω, S ∈ unitary (Op H)) (localS : ∀ S ∈ Ω, Preserves Gs S)
    (c : ∀ S ∈ Ω, ∀ i, Commute S (siteH P e i)) (ck : ∀ S ∈ Ω, Commute S (spectral E p.E))
    : ∃ (T₁ T₂ : Matrix I I (H →L[ℂ] H)) (W : H →L[ℂ] H) (R : Super H),
      InverseData G u.w₁ (n.reference frame).matrix T₁ (u.price l (u.scale*l) u.s) ∧
      InverseData G u.w₂ (w.reference frame).matrix T₂ (u.price l u.η u.t) ∧
      let Y := (1+T₁).mulVec (p.band ν χ (u.scale*l) C)
      let L := p.band ν χ u.η Y
      let Z := (1+T₂).mulVec L
      let r := (gather C center).mulVec Z
      let δ := u.finalCost*l^u.k*Real.exp z.b
      Col G.loc u.w₁ (Y-C) (u.yCost*l^u.k) ∧ Col G.loc u.w₂ (Z-C) (u.zCost*l^u.k) ∧
      (∀ i, L i * p.cut (u.g-u.scale*l) = 0) ∧ (∀ j, r j * p.cut (u.g-u.scale*l) = 0) ∧
      R ∈ hull Ω ∧ (∀ S ∈ Ω, ∀ A, Commute S (R A)) ∧
      star W * W = 1 ∧ W * star W = 1 ∧ (∀ S ∈ Ω, Commute S W) ∧
      (Stops Gs z u.g top δ (Resolution.flags P e) (R ∘ r) W ∧ SourceGuard z u.g δ P e (R ∘ r) W) ∧
      FlowWitness (locked Gs Ω) z W (flowFee z V₀ u.d*δ) ∧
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
  have hν₀ (i : I) := hg₀.trans_le (hν i)
  have hn := (lt_min_iff.mp hs).1
  have hf' (t : ℝ) (h : 1 < t) := hf t (h.trans_le (le_abs_self _))
  have ew' := ew
  rw [← n.telescope frame] at en
  rw [← w.telescope frame] at ew
  obtain ⟨T₁,T₂,inv₁,inv₂,_,_,yCost,zCost,price,left,hzero⟩ := double_filter u hl hn G hg growth C
    center _ Gs.loc frame p ν χ hν hf' (n.reference frame) (w.reference frame) en ew prop
  let Y := (1+T₁).mulVec (p.band ν χ (u.scale*l) C)
  let L := p.band ν χ u.η Y
  let Z := (1+T₂).mulVec L
  let r := (gather C center).mulVec Z
  obtain ⟨x,hr,_,ht⟩ := LayerState.seed u price left (res.joint e).idempotent
    (res.joint e).unitBound (n.qLocal frame)
  let Krot := spectral E p.E
  let F := fun ψ : H => (1+|u.schurCost top| * l)*((1+4*lossFee u V₀ top D*l)*form Krot ψ)
  have nonneg (k : K₀) (j : J) : 0 ≤ e k j := (levels k j).elim (fun h => h.ge) (fun h => hg₀.le.trans h.1)
  have hpos (ψ) : 0 ≤ form Krot ψ := by
    rw [show Krot = spectral E p.E by rfl,spectral_form sp]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (p.nonneg k) (sq_nonneg _)
  have cmp (ψ : H) : weighted (res.joint e) e u.g (atVector ψ) x.row ≤ F ψ := by
    rw [hr]
    have bd := detector_from_balls hk hl h1 hn small hD net gs dist res e site gt
      levels growth metricEq frame sp al hν hup eigen down hf w ew' prop T q pert energy yCost ψ
    apply le_trans _ (mul_le_mul_of_nonneg_left bd (show 0 ≤ 1+|u.schurCost top| * l by positivity))
    have eq (i : I) := root_eigen res e u.g (center i) _ (hν₀ i) (eigen i)
    apply (gather_weighted frame (atVector_dual ψ) (res.joint e) e u.g ν (fun i => (hν₀ i).le) eq Z).trans
    apply (wide_linear u hl hn inv₂ (atVector ψ).toLinearMap.toAddMonoidHom (atVector_act ψ) ν
      (hg₀.le.trans gt) hν hup L).trans
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self _) hl.le))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hν₀ i).le (sq_nonneg _))

  have cx (S) (h : S ∈ Ω) : Commute S (p.cut (u.g-u.scale*l)) := by
    rw [cut_spectral al]; exact commute_functions sp p.E (ck S h) (inWindow _)
  have fi (S) (h : S ∈ Ω) (ψ) : F (star S ψ) = F ψ := by
    dsimp only [F,Krot]; rw [form_invariant (hu S h) (ck S h)]
  obtain ⟨R,W,av,comm,hw,hw',sym,stop,flow,cmp',kill⟩ := fixed_path z ha hc hg₀ gt net gs res e site levels x
    price.pos (u.small_delta z hk hl hs) (fun t _ => ht t) Ω hu localS c (p.cut (u.g-u.scale*l))
    (by rw [hr]; exact hzero) cx F fi cmp
  rw [hr] at stop
  obtain ⟨ha₀,hc₀⟩ := both_positive u z hl hsmall
  refine ⟨T₁,T₂,W,R,inv₁,inv₂,yCost,zCost,?_,hzero,av,comm,hw,hw',sym,stop,flow,?_,?_,ha₀,hc₀,?_,?_⟩
  · apply p.zero_iff.mp
    simp only [p.coeff_band,p.coeff_mulVec]
    have hz := Filters.narrow p.nonneg hν (mul_pos u.scale_pos hl) hf' (p.coeff C)
    rw [one_mul] at hz
    exact Filters.refilter (Filters.left_mix hz (p.kernel (1+T₁))) ν χ u.η
  · rw [star_mul, ← mul_assoc, mul_assoc (star V), hw, mul_one, hv]
  · rw [star_mul, ← mul_assoc, mul_assoc W, hv', mul_one, hw']
  · intro ψ
    rw [dress_form,dress_form]
    have fee := lossFee_nonneg u gs.1 (hg₀.le.trans gt) hD
    have fpos : 0 ≤ F (V ψ) := by have := hpos (V ψ); unfold F; positivity
    exact three_prices (flowPrice_nonneg u z) (abs_nonneg _) (mul_nonneg (by norm_num) fee) hl h1
      (free_nonneg res nonneg _) (hpos (V ψ)) ((cmp' (V ψ)).trans
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl (flow_linear u z hk hl h1)) fpos))
  · intro js
    rw [← cut_spectral al]; exact low_conjugate hv' (kill js)

#print axioms fixed_balls
end RTwo
