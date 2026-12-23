module

public import HalfLinePrice

public section
namespace RTwo
namespace Chrono
open Set Drive Filter Topology MeasureTheory CAR ROne Symm Relay
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] {D : Islands J} {B : Finset J → Subring (Op H)} {Γ : Set (Op H)}
  {F : ℝ → Finset J → Op H} {X : ℝ → Op H} {T : Finset (Finset J)} {U : Op H} {a b : ℝ}

/-- The volume factor appears only in finite-volume convergence. -/
theorem spent (net : Support B) (p : Pieces F 0 b) (q : ∀ s : ℝ, 0 < s → nativeField D B Γ (F s))
    (x : Path F (fun s => total T (F s)) 0 b X) (ha : 0 ≤ a) (le : a ≤ b) :
    ‖X b-X a‖ ≤ (Fintype.card J:ℝ) * (∫ s in (0:ℝ)..b, actual D cruise (F s)) -
      (Fintype.card J:ℝ) * (∫ s in (0:ℝ)..a, actual D cruise (F s)) := by
  have h := map_pieces p (actual_cont D cruise)
  have e := Icc_subset_Icc ha (le_refl b)
  apply variation (right_pieces p ⟨ha,le⟩) (x.2.1.mono e) (continuousOn_const.mul ((primitive_cont h).mono e))
  intro t ht c
  have y : t ∈ Ioo 0 b := ⟨ha.trans_lt ht.1,ht.2⟩
  have u := x.unit p (total_cont T) (fun s hs => skew_total _ (q s hs.1).1.adj _) t (Ioo_subset_Icc_self y)
  refine ⟨_,_,x.2.2 t y c,(primitive_deriv h y ((actual_cont D cruise).continuousAt.comp c)).const_mul _,?_⟩
  apply (norm_mul_le _ _).trans; rw [CStarRing.norm_of_mem_unitary u,mul_one]; exact full_size net (q t y.1) _

theorem limit_all_times (net : Support B) (p : ∀ b : ℝ, 0 ≤ b → Pieces F 0 b)
    (q : ∀ s : ℝ, 0 < s → nativeField D B Γ (F s))
    (x : ∀ b : ℝ, 0 ≤ b → Path F (fun s => total T (F s)) 0 b X)
    (fin : IntegrableOn (fun s => actual D cruise (F s)) (Ioi 0))
    {t : ℕ → ℝ} (late : Tendsto t atTop atTop) (lim : Tendsto (fun n => X (t n)) atTop (𝓝 U)) :
    Tendsto X atTop (𝓝 U) := by
  let f s := actual D cruise (F s)
  let N : ℝ := Fintype.card J
  let C := N * ∫ s in Ioi (0:ℝ), f s
  have h : Tendsto (fun b => N*(∫ s in (0:ℝ)..b, f s)) atTop (𝓝 C) :=
    (intervalIntegral_tendsto_integral_Ioi 0 fin tendsto_id).const_mul N
  have price := h.const_sub C
  rw [sub_self] at price
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ price
  filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
  rw [norm_sub_rev]
  apply le_of_tendsto_of_tendsto (lim.sub_const (X a)).norm ((h.comp late).sub_const _)
  filter_upwards [late.eventually (eventually_ge_atTop a)] with n hn
  exact spent net (p _ (ha.trans hn)) q (x _ (ha.trans hn)) ha hn

#print axioms spent
#print axioms limit_all_times
end Chrono
end RTwo
