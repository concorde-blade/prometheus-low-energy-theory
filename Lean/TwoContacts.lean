module

public import BallNet

public section
namespace RTwo
open ROne NormedSpace
variable {J K A : Type*} [NormedRing A] [Fintype J] {G : Geometry J A}
  {Q : J → A} {p : Joint K Q} {e : K → J → ℝ} {V : ℝ} {d R : ℕ} {ε : ℝ}

/-- Contact and adjacent-shell volume majorant; no total cardinality. -/
@[expose] noncomputable def cap (V : ℝ) (d R : ℕ) := (1+V*40^d)*(R:ℝ)^d

theorem cap_ge (hv : 0 ≤ V) (hr : 1 ≤ R) (d : ℕ) : 1 ≤ cap V d R := by
  have h : (1:ℝ) ≤ R := by exact_mod_cast hr
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) (one_le_pow₀ h)

theorem shell_cap (hv : 0 ≤ V) (hr : 1 ≤ R) (d n : ℕ) {r : ℕ} (h : r ≤ (8*n+36)*R) :
    volume V d r ≤ cap V d R*((n:ℝ)+1)^d := by
  have h' : (r:ℝ) ≤ (8*(n:ℝ)+36)*R := by exact_mod_cast h
  have hR : (1:ℝ) ≤ R := by exact_mod_cast hr
  have c : (r:ℝ)+1 ≤ 40*(R:ℝ)*((n:ℝ)+1) := by nlinarith
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c d) hv).trans
  unfold cap; rw [mul_pow,mul_pow]
  linarith only [show 0 ≤ (R:ℝ)^d*((n:ℝ)+1)^d by positivity]

theorem ball_cap (hv : 0 ≤ V) (hr : 1 ≤ R) (d : ℕ) {r : ℕ} (h : r ≤ 36*R) :
    volume V d r ≤ cap V d R := by simpa using shell_cap hv hr d 0 h

/-- Support and bound for one contact with the true sum of local generators. -/
theorem contact_bound (sep : Separated G) (growth : Growth G V d) {b : J → A}
    (support : ∀ i, b i ∈ G.loc i (2*R)) (hb : ∀ i, ‖b i‖ ≤ 2*ε) (he : 0 ≤ ε)
    {j : J} {h : ℕ} {q : A} (hq : q ∈ G.loc j h) :
    bracket q (∑ i, b i) ∈ G.loc j (h+4*R) ∧
    ‖bracket q (∑ i, b i)‖ ≤ volume V d (h+2*R)*(4*ε*‖q‖) := by
  rw [bracket_sum,← Finset.sum_subset (Finset.subset_univ (ball G j (h+2*R))) (by
    intro i _ hi; exact sub_eq_zero.mpr (sep hq (support i) (lt_of_not_ge (mt mem_ball.mpr hi))).eq)]
  constructor
  · apply (G.loc j _).sum_mem; intro i hi
    have a := G.mono j (by omega : h ≤ h+4*R) hq
    have c := G.contain (mem_ball.mp hi) (support i)
    rw [show h+2*R+2*R=h+4*R by omega] at c
    exact (G.loc j _).sub_mem ((G.loc j _).mul_mem a c) ((G.loc j _).mul_mem c a)
  · apply sum_ball growth (by positivity); intro i _
    exact (bracket_cost _ _).trans (mul_le_mul_of_nonneg_right (by linarith only [hb i]) (norm_nonneg _))

theorem double_contact (sep : Separated G) (growth : Growth G V d) (hr : 1 ≤ R) {b : J → A}
    (support : ∀ i, b i ∈ G.loc i (2*R)) (hb : ∀ i, ‖b i‖ ≤ 2*ε) (he : 0 ≤ ε)
    {j : J} {q : A} (hq : q ∈ G.loc j 0) (hn : ‖q‖ ≤ 1) :
    bracket (bracket q (∑ i, b i)) (∑ i, b i) ∈ G.loc j (8*R) ∧
    ‖bracket (bracket q (∑ i, b i)) (∑ i, b i)‖ ≤ 16*(cap V d R)^2*ε^2 := by
  obtain ⟨loc,a⟩ := contact_bound sep growth support hb he hq
  obtain ⟨loc',c⟩ := contact_bound sep growth support hb he loc
  rw [show 0+4*R+4*R=8*R by omega] at loc'
  refine ⟨loc',c.trans ?_⟩
  have v := volume_pos growth (0+2*R)
  have w := volume_pos growth (0+4*R+2*R)
  have u : 0 ≤ cap V d R := zero_le_one.trans (cap_ge growth.1 hr d)
  have b1 := ball_cap growth.1 hr d (by omega : 0+2*R ≤ 36*R)
  have b2 := ball_cap growth.1 hr d (by omega : 0+4*R+2*R ≤ 36*R)
  grw [a,hn,b1,b2]; exact le_of_eq (by ring)

variable [StarRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [CStarRing A] [Nontrivial A]
  [StarModule ℝ A] [Fintype K] (net : Net G) (onsite : OnSite G p e)
  (bits : ∀ i k, p.bad i k = flag (e k i)) (growth : Growth G V d)
  (x : LayerState G.loc Q) (hr : 1 ≤ R)

include growth hr in
omit [NormedAlgebra ℝ A] [CompleteSpace A] [Nontrivial A] [StarModule ℝ A] [Fintype K] in
theorem small_L {j : J} (p : Joint K Q) (e : K → J → ℝ) :
    ‖remainder p e G R (trunc x R) (defects x) j‖ ≤
      3*(cap V d R)^2*(x.size^2 + x.tail ((R:ℝ)/4)) := by
  have t := x.tail_pos ((R:ℝ)/4)
  have s : 0 ≤ x.size := x.tail_pos _
  have v := volume_pos growth (2*R)
  have u := cap_ge growth.1 hr d
  have c := ball_cap growth.1 hr d (by omega : 2*R ≤ 36*R)
  apply (bound_L growth x R p e j).trans
  grw [c,c]
  have a := mul_le_mul_of_nonneg_right u (show 0 ≤ cap V d R * (x.size^2 + x.tail ((R:ℝ)/4)) by positivity)
  linarith only [a,mul_nonneg (sq_nonneg (cap V d R)) t,
    mul_nonneg (sq_nonneg (cap V d R)) (sq_nonneg x.size)]

include net onsite bits growth hr in
theorem updated_cost (j : J) :
    ‖updated x R p e (exp (generator p e G R (trunc x R))) j‖ ≤
      19*(cap V d R)^2*(x.size^2 + x.tail ((R:ℝ)/4)) := by
  have s : 0 ≤ x.size := x.tail_pos _
  have t := x.tail_pos ((R:ℝ)/4)
  let B := generator p e G R (trunc x R)
  have sk : star B = -B := skew _ _ _ _ _
  have a := (second_cost sk (Q j)).trans (double_contact net.sep growth hr (gen_mem onsite bits x R net)
    (norm_piece x R p e) s (q_mem onsite bits j) (p.unitBound j)).2
  have c (v : A) : ‖exp B * v * star (exp B)‖ ≤ ‖v‖ := by
    have u := flow_norm sk 1; rw [one_smul] at u
    apply (norm_mul_le _ _).trans; rw [norm_star,u,mul_one]
    apply (norm_mul_le _ _).trans; rw [u,one_mul]
  apply (norm_mul_le _ _).trans; apply (mul_le_of_le_one_left (norm_nonneg _) (p.unitBound j)).trans
  apply (norm_add_le _ _).trans
  apply (add_le_add ((c _).trans (small_L growth x hr p e (j:=j))) ((c _).trans a)).trans
  linarith only [mul_nonneg (sq_nonneg (cap V d R)) t]

#print axioms double_contact
#print axioms updated_cost
end RTwo
