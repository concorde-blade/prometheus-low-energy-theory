module

public import HalfLineFlow
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

public section
namespace RTwo
namespace Chrono
open Set Drive Filter Topology MeasureTheory CAR ROne Symm Relay
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Islands J} {B : Finset J → Subring (Op H)} {Γ : Set (Op H)} {M : ℝ}
  {F : ℝ → Finset J → Op H} {ys : ℕ → List (Finset J → Op H)}

theorem actual_nn (D : Islands J) (E : Finset J → Op H) : 0 ≤ actual D cruise E := by
  unfold actual
  exact Finset.le_sup' (s:=Finset.univ) (f:=fun o : Option J => o.elim 0 (fun i =>
    ∑ X with i ∈ X, (X.card:ℝ)*cruise.val (X.sup (fun j => X.sup (D.dist j)))*‖E X‖)) (Finset.mem_univ none)

/-- The integral is a genuine finite Lebesgue integral, not just a
bounded sequence of formal costs on selected finite prefixes. -/
theorem whole_cost (m : ∀ n, cells F 0 (ys n)) (late : Tendsto (fun n => (0:ℝ)+(ys n).length) atTop atTop)
    (cap : ∀ n, account D (ys n) ≤ M) :
    IntegrableOn (fun t => actual D cruise (F t)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), actual D cruise (F t)) ≤ M := by
  let f := fun t => actual D cruise (F t)
  have u (n) := integrable (map_pieces (cell_pieces (m n)) (actual_cont D cruise))
  have q (n) : (∫ t in (0:ℝ)..(0+(ys n).length), f t) ≤ M :=
    (integrate_cells (m n) (actual_cont D cruise)).le.trans (cap n)
  have fin : IntegrableOn f (Ioi 0) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded M 0 (fun n => (u n).1) late
    refine Eventually.of_forall fun n => ?_
    simp only [Real.norm_of_nonneg (actual_nn _ _)]
    exact q n
  exact ⟨fin,le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 fin late) (Eventually.of_forall q)⟩

variable [CompleteSpace H]

theorem full_size (net : Support B) {E : Finset J → Op H} (h : nativeField D B Γ E) (T : Finset (Finset J)) :
    ‖total T E‖ ≤ Fintype.card J * actual D cruise E := by
  have paid : PerSite (fun X => ‖E X‖) (actual D cruise E) := by
    rw [← actual_price net 0 (D:=D) (fun X ne i hi j hj => (h.2 X ne i hi j hj).1)]
    intro i; apply le_trans _ (price_valid _ _ _ i); apply Finset.sum_le_sum; intro X hx
    have u : (1:ℝ) ≤ X.card := by exact_mod_cast Finset.card_pos.mpr ⟨i,(Finset.mem_filter.mp hx).2⟩
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le u (cruise.one_le _))
  have w := touching_sum (fun X => norm_nonneg (E X)) paid Finset.univ
  rw [Finset.card_univ,Finset.sum_filter] at w
  have e (X : Finset J) : (if ¬ Disjoint Finset.univ X then ‖E X‖ else 0) = ‖E X‖ := by
    rcases X.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp [h.1.mem.1]
    exact ite_eq_left (Finset.not_disjoint_iff.mpr ⟨i,Finset.mem_univ i,hi⟩)
  simp_rw [e] at w
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    (fun _ _ _ => norm_nonneg _)).trans w)

#print axioms whole_cost
#print axioms full_size
end Chrono
end RTwo
