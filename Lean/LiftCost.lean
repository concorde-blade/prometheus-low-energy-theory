module

public import MassSchur

public section
namespace RTwo
open NormedSpace ROne
variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A] [CStarRing A]
  [Nontrivial A] [CompleteSpace A] [StarModule ℝ A]

theorem comm_exp {B : A} (sk : star B = -B) (m : A) :
    ‖bracket m (exp B)‖ ≤ ‖bracket m B‖ := by
  have h := vary sk m zero_le_one
  have u : exp B ∈ unitary A := by simpa using unit_time sk 1
  have a : bracket m (exp B) = exp B * (evolve B 1 m-m) := by
    rw [bracket,evolve,one_smul,one_smul,← sk,← star_exp,mul_sub,← mul_assoc,← mul_assoc,u.2,one_mul]
  rw [a]; apply (norm_mul_le _ _).trans
  rw [CStarRing.norm_of_mem_unitary u,one_mul]; rwa [mul_one] at h

variable {J K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype J] [Fintype K] {G : Geometry J A} {Q : J → A} {V g top : ℝ} {R d : ℕ}
    {p : Joint K Q} {e : K → J → ℝ} {ev : A →L[ℝ] H}
    (net : Net G) (onsite : OnSite G p e) (bits : ∀ i k, p.bad i k = flag (e k i))
    (growth : Growth G V d) (scalars : ∀ t : ℝ, p.diag (fun _ => t) = t • (1:A))
    (act : ∀ X Y, ‖ev (X*Y)‖ ≤ ‖X‖*‖ev Y‖)
    (hg : 0 < g) (gt : g ≤ top) (levels : ∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top)
    (x : LayerState G.loc Q) (hr : 1 ≤ R)

include net onsite bits growth scalars hg gt levels hr in
theorem root_comm (j : J) :
    ‖bracket (rootMass p e g j) (exp (generator p e G R (trunc x R)))‖ ≤
      cap V d R * (4*x.size*Real.sqrt top) := by
  have h : rootMass p e g j ∈ G.loc j 0 := onsite j (fun t => Real.sqrt (metric g t))
  have s : 0 ≤ x.size := x.tail_pos _
  apply (comm_exp (skew _ _ _ _ _) _).trans
  apply (contact_bound net.sep growth (gen_mem onsite bits x R net) (norm_piece x R p e) s h).2.trans
  exact mul_le_mul (ball_cap growth.1 hr d (by omega))
    (mul_le_mul_of_nonneg_left (root_upper scalars hg gt levels j) (by positivity))
    (by positivity) (zero_le_one.trans (cap_ge growth.1 hr d))

include net onsite bits growth scalars act hg gt levels hr in
theorem charge_site (j : J) (v : A) :
    ‖ev (rootMass p e g j * (Q j * exp (generator p e G R (trunc x R)) * v))‖ ≤
      (1+ratio g top * (4*cap V d R*x.size)) * ‖ev (rootMass p e g j * v)‖ := by
  let m := rootMass p e g j
  let B := generator p e G R (trunc x R)
  let U := exp B
  have u : ‖U‖ = 1 := by simpa only [one_smul] using flow_norm (skew p e G R (trunc x R)) 1
  have mq : m*Q j = Q j*m := (diag_comm p j _).symm
  have id : m * (Q j * U * v) = Q j * (U * (m*v) + bracket m U * v) := by
    rw [← mul_assoc,← mul_assoc,mq]; unfold bracket; noncomm_ring
  change ‖ev (m * (Q j * U * v))‖ ≤ _
  rw [id]
  apply (act _ _).trans; apply (mul_le_of_le_one_left (norm_nonneg _) (p.unitBound j)).trans
  rw [map_add,add_mul,one_mul]
  apply (norm_add_le _ _).trans; apply add_le_add
  · apply (act _ _).trans; rw [u,one_mul]
  · have q := ratio_pos g top
    have b := cap_ge growth.1 hr d
    have s : 0 ≤ x.size := x.tail_pos _
    apply (act _ _).trans
    apply (mul_le_mul_of_nonneg_right (root_comm net onsite bits growth scalars hg gt levels x hr j)
      (norm_nonneg _)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (root_lower scalars act hg gt levels j v) (by positivity))
    have eq : ratio g top * Real.sqrt g = Real.sqrt top := div_mul_cancel₀ _ (Real.sqrt_pos.mpr hg).ne'
    rw [← eq]; exact le_of_eq (by ring)

variable [DecidableEq J] (adj : ∀ f, star (p.diag f) = p.diag f)
  (dual : ∀ X Y Z, inner ℝ (ev (X*Y)) (ev Z) = inner ℝ (ev Y) (ev (star X * Z)))

omit [CStarRing A] [NormedAlgebra ℝ A] [Nontrivial A] [CompleteSpace A] [StarModule ℝ A] [Fintype K] in
theorem lift_action (p : Joint K Q) (e : K → J → ℝ) (R : ℕ) (U : A) (v : J → A) (j : J) :
    (lifted x R p e U).mulVec v j = Q j * U * ((mixer x R p e).mulVec v j) := by
  simp only [lifted,mixer,Matrix.mulVec,Matrix.of_apply,dotProduct,Finset.mul_sum,mul_assoc]

include net onsite bits growth scalars act hg gt levels hr adj dual in
theorem lift_square (v : J → A) :
    weighted p e g ev ((lifted x R p e (exp (generator p e G R (trunc x R)))).mulVec v) ≤
      (1+4*ratio g top * (cap V d R)^2*x.size)^4 * weighted p e g ev v := by
  let κ := ratio g top
  let P := cap V d R
  let y := (mixer x R p e).mulVec v
  let f := 1+4*κ*P^2*x.size
  have b : 1 ≤ P := cap_ge growth.1 hr d
  have a : 0 ≤ κ := ratio_pos g top
  have s : 0 ≤ x.size := x.tail_pos _
  have p2 : P ≤ P^2 := by nlinarith only [b]
  have hf : 0 ≤ f := by unfold f; positivity
  have upper : 1+κ*(4*P*x.size) ≤ f := by
    unfold f; linarith only [mul_le_mul_of_nonneg_right p2 (mul_nonneg a s)]
  have hB := bound_B growth x R p e
  have small : 1 + κ*(volume V d (4*R)*(volume V d (2*R)*(2*x.size))) ≤ f := by
    have v2 := volume_pos growth (2*R)
    have v4 := volume_pos growth (4*R)
    have c : volume V d (2*R) ≤ P := ball_cap growth.1 hr d (by omega)
    have d' : volume V d (4*R) ≤ P := ball_cap growth.1 hr d (by omega)
    grw [d',c]; unfold f; linarith only [show 0 ≤ κ*P^2*x.size by positivity]
  have price : weighted p e g ev y ≤ f^2 * weighted p e g ev v := by
    apply (weighted_mix scalars act hg gt levels adj dual hB G R v).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg a hB.pos)) small 2)
      (weighted_pos _ _ _ _ _)
  calc
    _ ≤ f^2 * weighted p e g ev y := by
      unfold weighted; rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j _
      rw [lift_action,← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (charge_site net onsite bits growth scalars act hg gt levels x hr j (y j)).trans
        (mul_le_mul_of_nonneg_right upper (norm_nonneg _))
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left price (sq_nonneg f)).trans
      change _ ≤ f^4 * _; exact le_of_eq (by ring)

#print axioms root_comm
#print axioms lift_square
end RTwo
