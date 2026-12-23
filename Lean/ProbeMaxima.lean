module

public import ProbeWeights

public section
namespace RTwo
open ROne Set NormedSpace
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {F : Finset J → A} {a : J → A} {x : A} {S W Y : Finset J}
  {w : Weight} {L v t : ℝ} {b : Finset J → ℝ}

theorem hit_price (a : J → A) (F : Finset J → A) (W Y : Finset J) (hb : ∀ X, 0 ≤ b X)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ X, ‖bracket x (F X)‖ ≤ b X*c) :
    ‖bracket x (regionGen a F W - unhit a F W Y)‖ ≤ touchMass b Y*c := by
  rw [split_unhit,bracket_sum]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun X _ => h X)).trans
  rw [← Finset.sum_mul]; apply mul_le_mul_of_nonneg_right _ hc
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.subset_univ _))
    (fun X _ _ => hb X)

variable [NormedAlgebra ℝ A] [CompleteSpace A]

omit [DecidableEq J] [Fintype J] in
theorem max_probe (G x y : A) (v : ℝ) (ht : 0 ≤ t) :
    ∃ b : ℝ, 0 ≤ b ∧ (∀ s ∈ Icc 0 t, ‖bracket (evolve G s x) y‖ ≤ b*Real.exp (v*s)) ∧
      ∃ s ∈ Icc 0 t, ‖bracket (evolve G s x) y‖ = b*Real.exp (v*s) := by
  have c : Continuous (fun s => evolve G s x) :=
    continuous_iff_continuousAt.mpr (fun s => (outgoing_deriv _ _ s).continuousAt)
  exact damped_max (fun s => ‖bracket (evolve G s x) y‖)
    ((c.mul continuous_const).sub (continuous_const.mul c)).norm (fun _ => norm_nonneg _) v ht

variable [StarRing A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]

omit [Fintype J] in
theorem probe_start (u : Sees a F S x) (sa : ∀ i, star (a i) = -a i) (W Y : Finset J) (t : ℝ) :
    ‖bracket x (evolve (-localTest a W Y) t (F Y))‖ ≤ probeSource F S x Y := by
  by_cases h : Disjoint S Y
  · have comm := commute_evolution (u.localTest W h).neg_right (u.2 Y h) t
    rw [bracket,comm.eq,sub_self,norm_zero,probeSource,ite_eq_left h]
  · have sk : star (-localTest a W Y) = -(-localTest a W Y) := by rw [star_neg,localTest,skew_total _ sa]
    simp only [probeSource,h,ite_false]
    apply (bracket_cost _ _).trans
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (evolve_norm sk t (F Y))
      (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg x)).trans_eq (by ring)

variable (net : Regions G B) (site : ∀ i, a i ∈ B {i}) (mem : ∀ X, F X ∈ B X)
  (sa : ∀ i, star (a i) = -a i) (sf : ∀ X, star (F X) = -F X)
  (u : Sees a F S x) (hv : 0 < v) (ht : 0 ≤ t)

include net site mem sa sf u hv in
theorem peak_inequality (W : Finset J) (hb : ∀ X, 0 ≤ b X)
    (bd : ∀ X, ∀ s ∈ Icc 0 t, ‖bracket (evolve (regionGen a F W) s x) (F X)‖ ≤ b X*Real.exp (v*s))
    (att : ∀ Y, ∃ s ∈ Icc 0 t, ‖bracket (evolve (regionGen a F W) s x) (F Y)‖ = b Y*Real.exp (v*s))
    (Y : Finset J) : b Y ≤ probeSource F S x Y + 2*‖F Y‖*touchMass b Y/v := by
  obtain ⟨z,hz,eq⟩ := att Y
  obtain ⟨far,apart⟩ := unhit_comm net site mem W Y
  have c := moving_probe (B:=regionGen a F W) (unhit_skew sa sf W Y) (skew_total _ sa _) far apart hv hz.1
    (by unfold probeSource; split <;> positivity : 0 ≤ probeSource F S x Y)
    (show 0 ≤ touchMass b Y from Finset.sum_nonneg (fun X _ => hb X)) (probe_start u sa W Y z)
    (fun s hs => hit_price a F W Y hb _ (Real.exp_pos _).le
      (fun X => bd X s ⟨hs.1,hs.2.le.trans hz.2⟩))
  rw [eq] at c; exact (mul_le_mul_iff_left₀ (Real.exp_pos _)).mp c

include net site mem sa sf u hv ht in
/-- A supremum is taken separately for each fixed test, followed by a single
contact contraction. The bound is uniform over the whole time interval. -/
theorem regional_peaks (p : LRprice G w F L) (speed : 4*L ≤ v) (i : J) (W : Finset J) :
    ∃ b : Finset J → ℝ, (∀ X, 0 ≤ b X) ∧
      (∀ X, ∀ s ∈ Icc 0 t, ‖bracket (evolve (regionGen a F W) s x) (F X)‖ ≤ b X*Real.exp (v*s)) ∧
      massLR G w i b ≤ 4*‖x‖*(lrCharge G w i S * L) := by
  choose b hb bd att using (fun X => max_probe (regionGen a F W) x (F X) v ht)
  exact ⟨b,hb,bd,peaks_total p i S x hv speed hb (peak_inequality net site mem sa sf u hv W hb bd att)⟩

#print axioms max_probe
#print axioms peak_inequality
#print axioms regional_peaks
end RTwo
