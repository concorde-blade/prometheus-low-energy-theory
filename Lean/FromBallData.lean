module

public import FrameBound

public section
namespace RTwo
open ROne
variable {I J K K₀ : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype K₀] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- S2 before the detector estimate. Replaces the input Rule, F and the
joint functional calculus of conditional_window by actual Hilbert-space
constructions. The analytic inputs Restricted, Shells, BallPropagation and
the interacting spectral coordinates are still explicit. Gs is an even or
spin local net: no application to odd input frames is inferred here. -/
theorem transport_from_balls (u : Uniform) {V₀ top C₀ : ℝ} {a : ℕ} (z : Schedule C₀ a u.t)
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
    (V : H →L[ℂ] H) (hv : star V * V = 1) (hv' : V * star V = 1) :
    ∃ (Y : I → (H →L[ℂ] H)) (U : H →L[ℂ] H),
      Col G.loc u.w₁ (Y-C) (u.yCost*l^u.k) ∧
      (∀ i, p.band ν χ u.η Y i * p.cut (u.g-u.scale*l) = 0) ∧
      star U * U = 1 ∧ U * star U = 1 ∧
      (∀ ψ : H, (inner ℂ (U ψ) ((∑ j, siteH P e j) (U ψ))).re ≤
        (1 + (z.total*Real.exp z.total)*(u.finalCost*l^u.k*Real.exp z.b)) *
          ((1+u.schurCost top*l) * ∑ i, ν i*‖(p.band ν χ u.η Y i) (V ψ)‖^2)) ∧
      (∀ js : List J, (1 - (js.map (fun j => 1-Resolution.flags P e j)).prod) * U *
        (star V * p.cut (u.g-u.scale*l) * V) = 0) := by
  have hg₀ : 0 < u.g := by linarith only [u.gap,u.heta]
  have hν₀ (i : I) := hg₀.trans_le (hν i)
  have onsite : OnSite Gs (res.joint e) e := Resolution.single_site net P site
  have bits (i : J) (k : K₀) : (res.joint e).bad i k = flag (e k i) := rfl
  have eq (i : I) := root_eigen res e u.g (center i) _ (hν₀ i) (eigen i)
  obtain ⟨ξ,hξ⟩ := exists_ne (0:H)
  have rule := transport_rule net onsite bits gs res.constants (atVector_act ξ) hg₀ gt levels
    res.self (atVector_dual ξ) ha hc z
  obtain ⟨r,U,rcol,_,⟨Y,Z,rZ,ycol,_,ann,schur⟩,hu,hu',b,k⟩ := conditional_window u z hk hl hsmall
    G hg growth C center _ Gs.loc frame (res.joint e) p ν χ hν hf n w en ew prop (by positivity)
    _ (weighted_pos _ _ _ _) (weighted_cont _ _ _ _) rule V hv hv'
  refine ⟨Y,U,ycol,ann,hu,hu',?_,k⟩
  have htotal := z.total_nonneg
  have hθ := rcol.pos
  have nonneg (k : K₀) (j : J) : 0 ≤ e k j := (levels k j).elim (fun h => h.ge) (fun h => hg₀.le.trans h.1)
  intro ψ
  obtain ⟨X,hX⟩ := probe_all hξ ψ
  change X ξ = ψ at hX
  have cmp := b X
  rw [free_value res.self hg₀ ξ nonneg bits] at cmp
  have a : (U * X) ξ = U ψ := congrArg U hX
  rw [a] at cmp
  apply cmp.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have val : weighted (res.joint e) e u.g (atVector ξ) (test r (V*X)) =
      weighted (res.joint e) e u.g (atVector (V ψ)) r := by rw [← hX]; rfl
  rw [val,rZ]
  apply (gather_weighted frame (atVector_dual (V ψ)) (res.joint e) e u.g ν (fun i => (hν₀ i).le) eq Z).trans
  exact schur H (atVector (V ψ)).toLinearMap.toAddMonoidHom (atVector_act (V ψ)) top
    (hg₀.le.trans gt) hup

#print axioms transport_from_balls
end RTwo
