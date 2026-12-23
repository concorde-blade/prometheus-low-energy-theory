module

public import DrivePath

public section
namespace RTwo
namespace Drive
open Set NormedSpace Filter Topology Asymptotics
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
  [CompleteSpace A] [CStarRing A] [StarModule ℝ A] [Nontrivial A]
  {G : ℝ → A} {v : ℝ → ℝ} {a b x y r : ℝ} {X : ℝ → A} {p : ℝ → ℝ}

/-- In particular, there is no jump in the solution at a jump of the control. -/
theorem Track.continuous (f : Track G v a b X p) (ab : a ≤ b) :
    ContinuousOn X (Icc a b) ∧ ContinuousOn p (Icc a b) := by
  obtain ⟨_,_,h,_⟩ := f b (right_mem_Icc.mpr ab)
  obtain ⟨C,n,bound⟩ := (h 0).bound
  suffices ContinuousOn (fun t => (X t,p t)) (Icc a b) from ⟨this.fst,this.snd⟩
  apply Metric.continuousOn_iff.mpr; intro x hx ε pos
  refine ⟨ε/(C+1),by positivity,?_⟩
  intro y hy near
  have small : C*‖y-x‖ < ε := by
    rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at near
    linarith only [near,norm_nonneg (y-x)]
  have e := f.local_estimate (T:=0) (q:=0) (r:=C) hx hy (by simp) (by
    intro t ht; rw [zero_sub,zero_sub,norm_neg,abs_neg]
    exact bound t ⟨(le_min hx.1 hy.1).trans_lt ht.1,ht.2.trans_le (max_le hx.2 hy.2)⟩)
  rw [smul_zero,exp_zero,one_mul,mul_zero,sub_zero] at e
  simp only [Prod.dist_eq,max_lt_iff]; simp only [dist_eq_norm]
  exact ⟨e.1.trans_lt small,e.2.trans_lt small⟩

theorem between_dist {x y t : ℝ} (ht : t ∈ Ioo (min x y) (max x y)) : dist t x ≤ dist y x := by
  rw [Real.dist_eq,Real.dist_eq]; rcases le_total x y with xy|yx
  · rw [min_eq_left xy,max_eq_right xy] at ht
    rw [abs_of_pos (sub_pos.mpr ht.1),abs_of_nonneg (sub_nonneg.mpr xy)]; exact sub_le_sub_right ht.2.le _
  · rw [min_eq_right yx,max_eq_left yx] at ht
    rw [abs_of_neg (sub_neg.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr yx)]
    exact neg_le_neg (sub_le_sub_right ht.1.le _)

theorem Track.small (f : Track G v a b X p) (hx : x ∈ Ioo a b) (sk : star (G x) = -G x)
    (cg : ContinuousAt G x) (cv : ContinuousAt v x) (hr : 0 < r) : ∀ᶠ y in 𝓝 x,
    ‖X y-exp ((y-x) • G x)*X x‖ ≤ r*‖y-x‖ ∧ ‖p y-p x-(y-x)*v x‖ ≤ r*‖y-x‖ := by
  obtain ⟨s,hs,g⟩ := Metric.continuousAt_iff.mp cg r hr
  obtain ⟨u,hu,h⟩ := Metric.continuousAt_iff.mp cv r hr
  filter_upwards [Ioo_mem_nhds hx.1 hx.2,Metric.ball_mem_nhds x hs,Metric.ball_mem_nhds x hu] with y hy ys yu
  apply f.local_estimate ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩ sk
  intro t ht
  have l := between_dist ht
  have i := g (l.trans_lt (Metric.mem_ball.mp ys))
  have j := h (l.trans_lt (Metric.mem_ball.mp yu))
  rw [dist_comm,dist_eq_norm] at i; rw [dist_comm,Real.dist_eq] at j
  exact ⟨i.le,j.le⟩

/-- Both one-sided errors were proved before taking the two-sided derivative.
The ODE is obtained from products, not used to assume product convergence. -/
theorem Track.differential (f : Track G v a b X p) (hx : x ∈ Ioo a b) (sk : star (G x) = -G x)
    (cg : ContinuousAt G x) (cv : ContinuousAt v x) :
    HasDerivAt X (G x * X x) x ∧ HasDerivAt p (v x) x := by
  have first : (fun y => X y - exp ((y-x) • G x)*X x) =o[𝓝 x] (fun y => y-x) := by
    exact isLittleO_iff.mpr fun _ hr => (f.small hx sk cg cv hr).mono fun _ h => h.1
  have d : HasDerivAt (fun y : ℝ => exp ((y-x) • G x)*X x) (G x * X x) x := by
    have w := ((hasDerivAt_exp_smul_const' (G x) (x-x)).scomp (h:=fun y : ℝ => y-x) x
      (show HasDerivAt (fun y : ℝ => y-x) 1 x from (hasDerivAt_id x).sub_const x)).mul_const (X x)
    simpa only [Function.comp_def,sub_self,zero_smul,exp_zero,mul_one,one_smul] using w
  constructor
  · apply hasDerivAt_iff_isLittleO.mpr
    have t := first.add (hasDerivAt_iff_isLittleO.mp d)
    simpa only [sub_self,zero_smul,exp_zero,one_mul,← add_sub_assoc,sub_add_cancel] using t
  · apply hasDerivAt_iff_isLittleO.mpr
    exact isLittleO_iff.mpr fun _ hr => (f.small hx sk cg cv hr).mono fun _ h => h.2

#print axioms Track.continuous
#print axioms Track.differential
end Drive
end RTwo
