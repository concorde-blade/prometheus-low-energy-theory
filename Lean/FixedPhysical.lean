module

public import FixedBalls

public section
namespace RTwo
open ROne Symm
variable {I J K₀ : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K₀] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

omit [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H] in
theorem commute_shift {S A : Op H} (h : Commute S A) (q : ℝ) : Commute S (shifted A q) := by
  apply h.add_right; unfold Commute SemiconjBy; rw [mul_smul_comm,smul_mul_assoc,mul_one,one_mul]

/-- S2 on the unrotated energy, with symmetry of W and of the stopping rows. -/
theorem fixed_physical (u : Uniform) {V₀ top D : ℝ}
    (hk : 1 ≤ u.k) {l : ℝ} (hl : 0 < l) (hD : 0 ≤ D)
    (hsmall : l < physicalRadius u V₀ top D (chooseSchedule V₀ u.d u.g top u.ht))
    (Gs : Geometry J (H →L[ℂ] H)) (net : Net Gs) (gs : Growth Gs V₀ u.d)
    (dist : ∀ i j, i ≠ j → 0 < Gs.d i j)
    {P : K₀ → (H →L[ℂ] H)} (res : Resolution P) (e : K₀ → J → ℝ)
    (site : ∀ j t, (∑ k with e k j = t, P k) ∈ Gs.loc j 0)
    (gt : u.g ≤ top) (levels : ∀ k j, e k j = 0 ∨ u.g ≤ e k j ∧ e k j ≤ top)
    (G : Geometry I (H →L[ℂ] H)) (hg : Exhausts G) (growth : Growth G u.V u.d)
    (C : I → (H →L[ℂ] H)) (center : I → J)
    (metricEq : ∀ i j, G.d i j = Gs.d (center i) (center j))
    (frame : SiteFrame G C center (Resolution.flags P e) Gs.loc u.m)
    (A V : H →L[ℂ] H) (adj : star A = A) (hv : star V * V = 1) (hv' : V * star V = 1)
    (ν : I → ℝ) (χ : ℝ → ℝ)
    (hν : ∀ i, u.g ≤ ν i) (hup : ∀ i, ν i ≤ top)
    (eigen : ∀ i, siteH P e (center i) * star (C i) = ν i • star (C i))
    (down : ∀ i, siteH P e (center i) * C i = 0) (hf : ∀ t, 1 < |t| → χ t = 0)
    (n : Restricted G C center (res.joint e) u.c (u.refCost l (u.scale*l)))
    (w : Restricted G C center (res.joint e) u.c (u.refCost l u.η))
    (en : Shells G.loc (energyFilter (rotated_self adj V) ν χ (u.scale*l) C - n.R n.H) 0 u.c (u.errCost l (u.scale*l)))
    (ew : Shells G.loc (energyFilter (rotated_self adj V) ν χ u.η C - w.R w.H) 0 u.c (u.errCost l u.η))
    (prop : BallPropagation G.loc (energyFilter (rotated_self adj V) ν χ u.η) u.p u.c u.B)
    (T : J → (H →L[ℂ] H)) (q : ℝ) (pert : Col Gs.loc (driveWeight u) T (D*l))
    (rot : V*A*star V = shifted ((∑ j, siteH P e j) + ∑ j, T j) q)
    (Γ : Set (Op H)) (unit : ∀ S ∈ Γ, S ∈ unitary (Op H)) (localS : ∀ S ∈ Γ, Preserves Gs S)
    (c : ∀ S ∈ Γ, ∀ i, Commute S (siteH P e i)) (ca : ∀ S ∈ Γ, Commute S A)
    (cv : ∀ S ∈ Γ, Commute S V)
    : let z := chooseSchedule V₀ u.d u.g top u.ht
      let F := energyFilter (rotated_self adj V) ν χ
      ∃ (T₁ T₂ : Matrix I I (H →L[ℂ] H)) (W : H →L[ℂ] H) (R : Super H),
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
      0 < a ∧ 0 < 1-comparisonFee u V₀ top D z*l ∧
      (∀ ψ : H, (1-comparisonFee u V₀ top D z*l) * form (star U * (∑ j, siteH P e j) * U) ψ ≤
        form K' ψ) ∧
      (∀ js : List J, let R := retain P e js
                      let B := U*K'*star U
                      (1-R)*U*calcReal K' (inWindow a) = 0 ∧
                      (∀ t, t < a → ∀ x, B x = t • x ↔ R x = x ∧ R (B x) = t • x) ∧
                      (∀ f : ℝ → ℝ, (∀ t, a ≤ t → f t = 0) → calcReal B f = calcReal (padded R B a) f) ∧
                      (∀ b, b < a → U * calcReal K' (closedWindow b) * star U =
                        calcReal (padded R B a) (closedWindow b))) := by
  let z := chooseSchedule V₀ u.d u.g top u.ht
  let h := rotated_self adj V
  let p := modes h
  let E := modeLines h
  let K' := shifted A (-minEnergy adj)
  obtain ⟨_,sp,al,_,_,me⟩ := mode_spec h
  have eq : spectral E p.E = shifted ((∑ j, siteH P e j) + ∑ j, T j) (q-minEnergy h) := by
    rw [← shift_twice]
    exact me.trans (congrArg (fun X => shifted X (-minEnergy h)) rot)
  have ha : 4*u.d ≤ 20*(u.d+1) := by omega
  have ck (S) (hs : S ∈ Γ) : Commute S (spectral E p.E) := by
    rw [show spectral E p.E = shifted (V*A*star V) (-minEnergy h) from me]
    exact commute_shift (((cv S hs).mul_right (ca S hs)).mul_right (Commute.star_right
      (commute_inverse (unit S hs) (cv S hs)))) _
  obtain ⟨T₁,T₂,W,R,i₁,i₂,y,zc,ann,ann',av,comm,hw,hw',sym,stop,flow,hu,hu',hp,hc,cmp,kill⟩ :=
    fixed_balls u z ha le_rfl hk hl hD hsmall Gs net gs dist res e site gt levels
      G hg growth C center metricEq frame p ν χ hν hup eigen down hf n w en ew prop sp al T _ pert eq V hv hv' Γ unit localS c ck
  have ret := spectral_return adj hv hv'
  have rcut : p.cut (u.g-u.scale*l) = calcReal (V*K'*star V) (inWindow (u.g-u.scale*l)) := by
    have hrot : V*K'*star V = spectral E p.E := by
      dsimp only [K']
      rw [← ret.1,← mul_assoc,← mul_assoc,hv',one_mul,mul_assoc,hv',mul_one]
    rw [hrot,calc_cut sp,cut_spectral al]; rfl
  rw [rcut] at ann ann'
  rw [ret.1] at cmp
  refine ⟨T₁,T₂,W,R,i₁,i₂,y,zc,ann,ann',av,comm,hw,hw',sym,stop,flow,(mode_spec adj).1,hu,hu',hp,hc,cmp,?_⟩
  intro js
  have kl : (1-retain P e js)*(W*V)*calcReal K' (inWindow (u.g-u.scale*l)) = 0 := by
    rw [← ret.2]; exact kill js
  exact ⟨kl,compression_rotated (shifted_self adj _) hu hu' (retain_proj res e js).1
    (retain_proj res e js).2 kl⟩

#print axioms fixed_physical
end RTwo
