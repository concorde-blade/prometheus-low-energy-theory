module

public import ProbeMaxima

public section
namespace RTwo
open ROne Set NormedSpace
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {F : Finset J → A} {a : J → A} {x : A} {S W V : Finset J}
  {w : Weight} {L v t : ℝ} {b : Finset J → ℝ} {i : J} {r : ℕ}

theorem allowed_mono (h : W ⊆ V) : allowed W ⊆ allowed V := by
  intro X hX; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hX).2.trans h⟩

theorem region_diff (a : J → A) (F : Finset J → A) (h : W ⊆ V) :
    regionGen a F V - regionGen a F W = (∑ j ∈ V \ W, a j) + ∑ X ∈ allowed V \ allowed W, F X := by
  rw [Finset.sum_sdiff_eq_sub h,Finset.sum_sdiff_eq_sub (allowed_mono h),regionGen,regionGen]; abel

theorem boundary_weight (w : Weight) (h : ball G i r ⊆ W) {Y : Finset J}
    (hy : Y ∉ allowed W) : w.val r ≤ lrCharge G w i Y := by
  have off : ¬Y ⊆ ball G i r := fun g => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g.trans h⟩)
  obtain ⟨j,hj,n⟩ := Finset.not_subset.mp off
  have z : r ≤ farthest G i Y := (le_of_not_ge (mt mem_ball.mpr n)).trans (Finset.le_sup (f:=G.d i) hj)
  have card : 1 ≤ (Y.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨j,hj⟩
  exact (w.mono z).trans (le_mul_of_one_le_left (w.pos _).le card)

theorem boundary_mass (h : ball G i r ⊆ W) (hb : ∀ X, 0 ≤ b X) (w : Weight) (V : Finset J) :
    (∑ X ∈ allowed V \ allowed W, b X) ≤ massLR G w i b / w.val r := by
  rw [le_div_iff₀ (w.pos _),Finset.sum_mul]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (allowed V \ allowed W))
    (fun X _ _ => mul_nonneg (lr_nonneg G w i X) (hb X)))
  apply Finset.sum_le_sum; intro Y hy; rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (boundary_weight w h (Finset.mem_sdiff.mp hy).2) (hb Y)

theorem boundary_price (w : Weight) (h : ball G i r ⊆ W) (sub : W ⊆ V) (hb : ∀ X, 0 ≤ b X)
    (c : ℝ) (hc : 0 ≤ c) (away : ∀ j, j ∉ W → Commute x (a j))
    (cost : ∀ X, ‖bracket x (F X)‖ ≤ b X*c) :
    ‖bracket x (regionGen a F W-regionGen a F V)‖ ≤ massLR G w i b / w.val r * c := by
  have e : bracket x (∑ j ∈ V \ W, a j) = 0 :=
    sub_eq_zero.mpr (Commute.sum_right _ _ _ (fun j hj => away j (Finset.mem_sdiff.mp hj).2)).eq
  rw [← neg_sub,region_diff _ _ sub,show ∀ y z : A, bracket x (-(y+z)) = -(bracket x y + bracket x z) by
    intro y z; unfold bracket; noncomm_ring,e,zero_add,norm_neg,bracket_sum]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun X _ => cost X)).trans
  rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (boundary_mass h hb w V) hc

variable [NormedAlgebra ℝ A] [StarRing A] (net : Regions G B) (site : ∀ i, a i ∈ B {i})
  (mem : ∀ X, F X ∈ B X)

include net site mem in
theorem evolved_away (u : Sees a F S x) (start : S ⊆ W) (s : ℝ) (j : J) (h : j ∉ W) :
    Commute (evolve (regionGen a F W) s x) (a j) := by
  have z := net.separated (site j) (region_mem net site mem W) (Finset.disjoint_singleton_left.mpr h)
  exact (commute_evolution z (u.1 j (fun hj => h (start hj))).symm s).symm

variable [CompleteSpace A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]
  (sa : ∀ i, star (a i) = -a i) (sf : ∀ X, star (F X) = -F X)

include net site mem sa sf in
/-- A nested-volume LR estimate for arbitrary positive times and arbitrary
submultiplicative radial weights. On-site costs never enter v. -/
theorem nested_lr (u : Sees a F S x) (start : S ⊆ W) (h : ball G i r ⊆ W) (sub : W ⊆ V)
    (p : LRprice G w F L) (hv : 0 < v) (speed : 4*L ≤ v) (ht : 0 ≤ t) :
    ‖evolve (regionGen a F W) t x - evolve (regionGen a F V) t x‖ ≤
      4*‖x‖*(lrCharge G w i S*L)/w.val r * Real.exp (v*t) * t := by
  obtain ⟨b,hb,bd,total⟩ := regional_peaks net site mem sa sf u hv ht p speed i W
  have bz : 0 ≤ massLR G w i b := Finset.sum_nonneg fun X _ => mul_nonneg (lr_nonneg _ _ _ _) (hb X)
  have est (s : ℝ) (hs : s ∈ Ico 0 t) :
      ‖bracket (evolve (regionGen a F W) s x) (regionGen a F W) -
        bracket (evolve (regionGen a F W) s x) (regionGen a F V)‖ ≤
      4*‖x‖*(lrCharge G w i S*L)/w.val r * Real.exp (v*t) := by
    rw [show ∀ a b c : A, bracket a b - bracket a c = bracket a (b-c) by
      intro a b c; unfold bracket; noncomm_ring]
    refine (boundary_price w h sub hb _ (Real.exp_pos _).le (evolved_away net site mem u start s)
      (fun X => bd X s ⟨hs.1,hs.2.le⟩)).trans ?_
    exact mul_le_mul (div_le_div_of_nonneg_right total (w.pos _).le)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hv.le)) (Real.exp_pos _).le
      (div_nonneg (bz.trans total) (w.pos _).le)
  have z := compare_path (region_skew sa sf V) (outgoing_deriv (regionGen a F W) x) ht est
  rw [show evolve (regionGen a F W) 0 x = x by simp [evolve]] at z; exact z

#print axioms boundary_price
#print axioms evolved_away
#print axioms nested_lr
end RTwo
