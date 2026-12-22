module

public import LinearBudget

public section
namespace RTwo
open ROne
variable {I J K K₀ H : Type*} [Fintype I] [Fintype J] [DecidableEq J] [Fintype K]
  [DecidableEq K] [Fintype K₀] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H]
  {u : Uniform} {V top D l : ℝ} {P : K₀ → (H →L[ℂ] H)} {E : K → (H →L[ℂ] H)}
  {G : Geometry I (H →L[ℂ] H)} {Gs : Geometry J (H →L[ℂ] H)} {center : I → J}
  {C Y : I → (H →L[ℂ] H)} {p : BasisData K (H →L[ℂ] H)} {ν : I → ℝ} {χ : ℝ → ℝ}

/-- Ordinary disjoint-commuting net. A graded model cannot simply use this
argument with the odd local subspaces declared to be subrings. -/
theorem detector_from_balls (hk : 1 ≤ u.k) (hl : 0 < l) (h1 : l ≤ 1) (hn : l < u.threshold)
    (small : bandCost u V top D l ≤ 1) (hD : 0 ≤ D)
    (net : Net Gs) (gs : Growth Gs V u.d) (dist : ∀ i j, i ≠ j → 0 < Gs.d i j)
    (res : Resolution P) (e : K₀ → J → ℝ)
    (site : ∀ j t, (∑ k with e k j = t, P k) ∈ Gs.loc j 0)
    (gt : u.g ≤ top) (levels : ∀ k j, e k j = 0 ∨ u.g ≤ e k j ∧ e k j ≤ top)
    (growth : Growth G u.V u.d) (metricEq : ∀ i j, G.d i j = Gs.d (center i) (center j))
    (frame : SiteFrame G C center (Resolution.flags P e) Gs.loc u.m)
    (sp : Resolution E) (al : Aligned p E)
    (hν : ∀ i, u.g ≤ ν i) (hup : ∀ i, ν i ≤ top)
    (eigen : ∀ i, siteH P e (center i) * star (C i) = ν i • star (C i))
    (down : ∀ i, siteH P e (center i) * C i = 0) (hf : ∀ t, 1 < |t| → χ t = 0)
    (w : Restricted G C center (res.joint e) u.c (u.refCost l u.η))
    (ew : Shells G.loc (p.band ν χ u.η C - w.R w.H) 0 u.c (u.errCost l u.η))
    (prop : BallPropagation G.loc (p.band ν χ u.η) u.p u.c u.B)
    (T : J → (H →L[ℂ] H)) (q : ℝ) (pert : Col Gs.loc (driveWeight u) T (D*l))
    (energy : spectral E p.E = shifted ((∑ j, siteH P e j) + ∑ j, T j) q)
    (y : Col G.loc u.w₁ (Y-C) (u.yCost*l^u.k)) (v : H) :
    (∑ i, ν i * ‖p.band ν χ u.η Y i v‖^2) ≤ (1+(4*lossFee u V top D)*l) * form (spectral E p.E) v := by
  have hg : 0 < u.g := by linarith only [u.heta,u.gap]
  have ht := hg.trans_le gt
  have mix := mixed_spin net.sep frame.matchLoc
  have single (j : J) : siteH P e j ∈ Gs.loc j 0 := Resolution.single_site net (e:=e) P site j id
  have a (k : K₀) (j : J) : 0 ≤ e k j := (levels k j).elim (fun h => h.ge) (fun h => hg.le.trans h.1)
  have b (k : K₀) (j : J) : e k j ≤ top := (levels k j).elim (fun h => h.le.trans ht.le) And.right
  have bare := bare_frequency res mix single w.home (fun _ _ h => dist _ _ h.symm) down eigen
  have scalar {i n v} (h : v ∈ G.loc i n) (z : ℝ) : z • v ∈ G.loc i n := by
    rw [frame.matchLoc] at h ⊢; exact net.scalar h z
  have ab (i : I) : |ν i| ≤ top := by rw [abs_of_pos (hg.trans_le (hν i))]; exact hup i
  have size (i : I) : ‖C i‖ ≤ 1 := by simpa using frame.bare.contract i
  have ec := filtered_source u al sp mix gs hk hl h1 ht.le hD scalar ab w.home size _ T q
    single (site_bound res ht a b) bare pert energy prop y
  have dc := wide_difference u hk hl h1 hn w ew prop y
  let σ := fun i j => if center i = center j then (0:ℝ) else 1
  have sgn (i j : I) : |σ i j| ≤ 1 := by unfold σ; split <;> simp
  have apart : Apart G σ (fun i n => (G.loc i n).toAddSubgroup) := by
    intro i j r s h x hx y' hy
    rw [metricEq] at h
    have ne : center i ≠ center j := by
      intro eq; rw [eq,Gs.refl] at h; omega
    change x ∈ G.loc i r at hx; change y' ∈ G.loc j s at hy
    rw [frame.matchLoc] at hx hy
    rw [show σ i j = 1 from ite_eq_right ne,one_smul]; exact (net.sep hx (net.adj hy) h).eq
  have sep (i j : I) (ne : center i ≠ center j) : 0 < G.d i j := (dist _ _ ne).trans_eq (metricEq i j).symm
  have hdec := filter_decreases al u.heta hf hν hup Y
  have decrease : 0 < u.g-u.η := by linarith only [u.heta,u.gap]
  have h := local_detector sp growth u.ht sgn apart decrease p.nonneg frame (fun _ _ eq => ite_eq_left eq)
    sep (fun i n => G.mono i (Nat.zero_le n) (w.home i)) ν hg hν hdec (spin_tail u.ht.le dc)
    (spin_tail u.ht.le ec) small v
  have pos : 0 ≤ form (spectral E p.E) v := by
    rw [spectral_form sp]; exact Finset.sum_nonneg fun k _ => mul_nonneg (p.nonneg k) (sq_nonneg _)
  apply h.trans; rw [mul_assoc 4 (lossFee _ _ _ _) l]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (band_linear u V top D hl h1) (by norm_num))) pos

#print axioms detector_from_balls
end RTwo
