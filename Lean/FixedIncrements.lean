module

public import FixedPhysical

public section
namespace RTwo
open ROne Symm
variable {I J K₀ T : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K₀] [Fintype T] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- Use the same finite-ball differences before the symmetric transport. -/
theorem fixed_increments (u : Uniform) {V₀ top J₀ μ : ℝ}
    (hk : 1 ≤ u.k) {l : ℝ} (hl : 0 < l) (hj : 0 ≤ J₀) (hm : 0 < μ)
    (hsmall : l < physicalRadius u V₀ top (anchorFee u.s μ*J₀) (chooseSchedule V₀ u.d u.g top u.ht))
    (Gs : Geometry J (H →L[ℂ] H)) (net : Net Gs) (gs : Growth Gs V₀ u.d)
    (dist : ∀ i j, i ≠ j → 0 < Gs.d i j)
    {P : K₀ → (H →L[ℂ] H)} (res : Resolution P) (e : K₀ → J → ℝ)
    (site : ∀ j t, (∑ k with e k j = t, P k) ∈ Gs.loc j 0)
    (gt : u.g ≤ top) (levels : ∀ k j, e k j = 0 ∨ u.g ≤ e k j ∧ e k j ≤ top)
    (full : Exhausts Gs) (capacity : V₀*u.m ≤ u.V)
    (C : I → (H →L[ℂ] H)) (center : I → J)
    (count : ∀ j, ((Finset.univ.filter fun i => center i = j).card : ℝ) ≤ u.m)
    (inside : ∀ i, C i ∈ Gs.loc (center i) 0)
    (sumC : ∀ j, ∑ i with center i = j, star (C i)*C i = Resolution.flags P e j)
    (A V : H →L[ℂ] H) (adj : star A = A) (hv : star V * V = 1) (hv' : V * star V = 1)
    (ν : I → ℝ) (χ : ℝ → ℝ)
    (hν : ∀ i, u.g ≤ ν i) (hup : ∀ i, ν i ≤ top)
    (eigen : ∀ i, siteH P e (center i) * star (C i) = ν i • star (C i))
    (down : ∀ i, siteH P e (center i) * C i = 0) (hf : ∀ t, 1 < |t| → χ t = 0)
    (X : T → Finset J) (D L : T → (H →L[ℂ] H)) (ad : ∀ t, star (D t) = D t)
    (al : ∀ t, star (L t) = L t) (ne : ∀ t, (X t).Nonempty)
    (sd : ∀ t i r, X t ⊆ ball Gs i r → D t ∈ Gs.loc i r)
    (sl : ∀ t i r, X t ⊆ ball Gs i r → L t ∈ Gs.loc i r)
    (block : ∀ t, Commute (D t) ((res.joint e).good (X t)))
    (outside : ∀ t j, j ∉ X t → Commute (D t) (Resolution.flags P e j))
    (cost : Contact Gs X L μ (J₀*l)) (q : ℝ)
    (rot : V*A*star V = shifted ((∑ j, siteH P e j) + ∑ t, L t) q)
    (refSize : ∀ b, b = u.scale*l ∨ b = u.η →
      Increment (refPath Gs res e X D ad center ν χ b C) u.c (u.refCost l b))
    (diffSize : ∀ b, b = u.scale*l ∨ b = u.η →
      Increment (ballPath Gs res e X L al center ν χ b C 0 -
        ballPath Gs res e X D ad center ν χ b C 0) u.c (u.errCost l b))
    (propSize : ∀ Y r m, (∀ i, Y i ∈ Gs.loc (center i) r) → 0 ≤ m → (∀ i, ‖Y i‖ ≤ m) →
      Increment (ballPath Gs res e X L al center ν χ u.η Y r) u.c (u.B*((r:ℝ)+1)^u.p*m))
    (Γ : Set (Op H)) (unit : ∀ S ∈ Γ, S ∈ unitary (Op H)) (localS : ∀ S ∈ Γ, Preserves Gs S)
    (c : ∀ S ∈ Γ, ∀ i, Commute S (siteH P e i)) (ca : ∀ S ∈ Γ, Commute S A)
    (cv : ∀ S ∈ Γ, Commute S V)
    : let z := chooseSchedule V₀ u.d u.g top u.ht
      let F := energyFilter (rotated_self adj V) ν χ
      let G := rowsAt Gs center
      ∃ (frame : SiteFrame G C center (Resolution.flags P e) Gs.loc u.m)
        (n : Restricted G C center (res.joint e) u.c (u.refCost l (u.scale*l)))
        (w : Restricted G C center (res.joint e) u.c (u.refCost l u.η))
        (T₁ T₂ : Matrix I I (H →L[ℂ] H)) (W : H →L[ℂ] H) (R : Super H),
      n.R = refPath Gs res e X D ad center ν χ (u.scale*l) C ∧
      w.R = refPath Gs res e X D ad center ν χ u.η C ∧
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
      0 < a ∧ 0 < 1-comparisonFee u V₀ top (anchorFee u.s μ*J₀) z*l ∧
      (∀ ψ : H, (1-comparisonFee u V₀ top (anchorFee u.s μ*J₀) z*l) * form (star U * (∑ j, siteH P e j) * U) ψ ≤
        form K' ψ) ∧
      (∀ js : List J, let R := retain P e js
                      let B := U*K'*star U
                      (1-R)*U*calcReal K' (inWindow a) = 0 ∧
                      (∀ t, t < a → ∀ x, B x = t • x ↔ R x = x ∧ R (B x) = t • x) ∧
                      (∀ f : ℝ → ℝ, (∀ t, a ≤ t → f t = 0) → calcReal B f = calcReal (padded R B a) f) ∧
                      (∀ b, b < a → U * calcReal K' (closedWindow b) * star U =
                        calcReal (padded R B a) (closedWindow b)))    := by
  let G := rowsAt Gs center
  have hg : 0 < u.g := by linarith only [u.heta,u.gap]
  have frame := row_frame center net res e u.hm count inside sumC ν (fun i => hg.trans_le (hν i)) eigen
  have onSite : OnSite Gs (res.joint e) e := Resolution.single_site net P site
  have metricEq (i j : I) : G.d i j = Gs.d (center i) (center j) := rfl
  have ref (b : ℝ) (hb : b = u.scale*l ∨ b = u.η) := build_restricted Gs res e X D ad center ν χ b
    net onSite frame block outside sd metricEq (refSize b hb)
  obtain ⟨n,ne',nr⟩ := ref _ (Or.inl rfl)
  obtain ⟨w,we,wr⟩ := ref _ (Or.inr rfl)
  have same (b : ℝ) := filter_shift_eq (rotated_self adj V) (univ_adj res e L al) rot ν χ b
  have pair (b : ℝ) (hb : b = u.scale*l ∨ b = u.η) :
      Shells G.loc (energyFilter (rotated_self adj V) ν χ b C - energyFilter (univ_adj res e D ad) ν χ b C)
        0 u.c (u.errCost l b) := by
    rw [same]; exact pair_shells Gs res e X D ad center ν χ b net frame.matchLoc onSite sd L al sl inside
      (diffSize b hb)
  have en := pair _ (Or.inl rfl); have ew := pair _ (Or.inr rfl)
  rw [← ne'] at en; rw [← we] at ew
  have prop := ball_propagation Gs res e X L al center ν χ u.η net frame.matchLoc onSite sl
    (p:=u.p) (L:=u.B) propSize
  rw [← same] at prop
  obtain ⟨Y,eq,hY⟩ := contact_column Gs X L cost u hm (mul_nonneg hj hl.le) ne sl
  rw [← mul_assoc] at hY
  rw [← eq] at rot
  obtain ⟨T₁,T₂,W,R,inv⟩ := fixed_physical u hk hl (mul_nonneg (anchorFee_pos _ _).le hj)
    hsmall Gs net gs dist res e site gt levels G (rows_exhaust _ _ full)
    (row_growth _ _ gs u.hm capacity count) C center metricEq frame A V adj hv hv' ν χ hν hup
    eigen down hf n w en ew prop Y q hY rot Γ unit localS c ca cv
  exact ⟨frame,n,w,T₁,T₂,W,R,nr,wr,inv⟩

#print axioms fixed_increments
end RTwo
