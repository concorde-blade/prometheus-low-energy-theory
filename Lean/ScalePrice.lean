module

public import AnnularMove

public section
namespace RTwo
open ROne
variable {R n d : ℕ} {V u r ε v : ℝ}

/-- Decay to be spent in the sliding-tail recursion. -/
@[expose] noncomputable def decayAt (u r : ℝ) (R : ℕ) := Real.exp (-(u*r/(64*(R:ℝ))))
@[expose] noncomputable def nodePrice (d n : ℕ) := ((n:ℝ)+1)^d * Real.exp (-(1/16 * Real.sqrt n))

theorem decay_pos (u r : ℝ) (R : ℕ) : 0 < decayAt u r R := Real.exp_pos _

theorem sum_nodes (d : ℕ) (S : Finset ℕ) : (∑ n ∈ S, nodePrice d n) ≤ budget d (1/16) := by
  apply le_trans _ (sum_price d (S.sup id + 1) (by norm_num : (0:ℝ) < 1/16))
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by unfold nodePrice; positivity)
  intro n hn; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn))

theorem spend_depth (hr : 1 ≤ R) (hu : 1 ≤ u) (far : r ≤ (outlet R (n+1):ℝ)) :
    (Real.exp (-(u/4)))^(n+3) ≤ Real.exp (-(1/16 * Real.sqrt n)) * decayAt u r R := by
  have rr : (1:ℝ) ≤ R := by exact_mod_cast hr
  have f : r ≤ (8*(n:ℝ)+36)*(R:ℝ) := by
    apply far.trans; unfold outlet; push_cast; exact le_of_eq (by ring)
  have s : u*r/(64*(R:ℝ)) ≤ u*(8*(n:ℝ)+36)/64 := by
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left f (by linarith)).trans (le_of_eq (by ring))
  have root : Real.sqrt n ≤ (n:ℝ)+1 := by
    apply (Real.sqrt_le_iff).mpr; constructor <;> nlinarith [show 0 ≤ (n:ℝ) by positivity]
  rw [← Real.exp_natCast_mul,decayAt,← Real.exp_add,Real.exp_le_exp]
  push_cast
  nlinarith only [s,root,hu,mul_le_mul_of_nonneg_right hu (show 0 ≤ (n:ℝ) by positivity)]

theorem shell_price (hv : 0 ≤ V) (hr : 1 ≤ R) (hu : 1 ≤ u) (far : r ≤ (outlet R (n+1):ℝ))
    (he : 0 ≤ ε) (ready : 4*ε*volume V d (4*R) ≤ Real.exp (-(u/4)))
    (v0 : 0 ≤ v) (vc : v ≤ 8*(cap V d R)^2) :
    volume V d (centers R (n+1)) * (4*ε*v*(4*ε*volume V d (4*R))^(n+3+1)) ≤
    (128*(cap V d R)^4*ε^2*decayAt u r R) * nodePrice d n := by
  have c := cap_ge hv hr d
  have w : 0 ≤ volume V d (4*R) := by unfold volume; positivity
  have w' := ball_cap hv hr d (by omega : 4*R ≤ 36*R)
  have edge := shell_cap hv hr d n (by unfold centers; nlinarith : centers R (n+1) ≤ (8*n+36)*R)
  have a := (pow_le_pow_left₀ (by positivity) ready (n+3)).trans (spend_depth hr hu far)
  have z := decay_pos u r R
  rw [pow_succ _ (n+3)]
  grw [edge,vc,a,w']
  unfold nodePrice; exact le_of_eq (by ring)

variable {J K A : Type*} [NormedRing A] [Fintype J] {G : Geometry J A}
  {Q : J → A} [StarRing A] [NormedAlgebra ℝ A] [DecidableEq J] [Fintype K]
  [CompleteSpace A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]
  {p : Joint K Q} {e : K → J → ℝ} (net : Net G) (onsite : OnSite G p e)
  (bits : ∀ i k, p.bad i k = flag (e k i)) (growth : Growth G V d)
  (x : LayerState G.loc Q) (hr : 1 ≤ R) (hu : 1 ≤ u) (small : x.size ≤ 1)
  (ready : 4*x.size*volume V d (4*R) ≤ Real.exp (-(u/4)))

include net onsite bits growth hr hu small ready in
/-- A simultaneous bound on arbitrary selections of increments. Sum over
layers at each fixed input row *before* taking any supremum over rows. -/
theorem increments (S : Finset ℕ) {s : ℝ} (keep : ∀ n ∈ S, s ≤ (inlet R n:ℝ))
    (far : ∀ n ∈ S, r ≤ (outlet R (n+1):ℝ)) (j : J) :
    (∑ n ∈ S, ‖approxRow x R p e (n+1) j - approxRow x R p e n j‖) ≤
      4*(cap V d R)^2*x.tail s +
      (128*(cap V d R)^4*x.size^2*decayAt u r R)*budget d (1/16) := by
  have mx := mixer_cost x R p e growth hr small
  have c := cap_ge growth.1 hr d
  have ss : 0 ≤ x.size := x.tail_pos _
  have z := decay_pos u r R
  have vc (n : ℕ) : ‖source x R p e n j‖ ≤ 8*(cap V d R)^2 := by
    apply (mx.apply (fun i => cut_cost x R n i (p.unitBound i)) (by positivity) j).trans
    grw [small]; exact le_of_eq (by ring)
  calc
    _ ≤ ∑ n ∈ S, (‖source x R p e (n+1) j - source x R p e n j‖ +
        (128*(cap V d R)^4*x.size^2*decayAt u r R)*nodePrice d n) := by
      apply Finset.sum_le_sum; intro n hn
      exact (approx_step x R net onsite bits growth n j).trans (add_le_add le_rfl
        (shell_price growth.1 hr hu (far n hn) ss ready (norm_nonneg _) (vc n)))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      exact add_le_add (variation_mul mx (x.tail_pos s) S _ (cut_variation x R S keep) j)
        (mul_le_mul_of_nonneg_left (sum_nodes d S) (by positivity))

#print axioms spend_depth
#print axioms increments
end RTwo
