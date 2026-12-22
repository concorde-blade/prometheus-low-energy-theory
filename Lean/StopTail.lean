module

public import StopProduct

public section
namespace RTwo
open ROne Filter Topology
variable {C rate δ V : ℝ} {d a : ℕ} {z : Schedule C a rate}

theorem half_sum (z : Schedule C a rate) (n m : ℕ) :
    Real.exp (-(z.u (m+n)/2)) ≤ Real.exp (-(z.u n/2)) * Real.exp (-(1/4))^m := by
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add,z.u_succ,Nat.cast_succ]
    linarith only [ih,z.one (m+n)]

variable {J K A : Type*} [Fintype J] [NormedRing A] [StarRing A] [CStarRing A] [Nontrivial A]
  {Q : J → A} {F : (J → A) → ℝ} {G : Geometry J A} {p : Joint K Q} {e : K → J → ℝ}

omit [StarRing A] [CStarRing A] [Fintype J] [Nontrivial A] in
theorem squeeze_product (a b c : A) (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) : ‖a*b*c‖ ≤ ‖b‖ := by
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hc).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)))

variable (b : Steps z Q F) (ok : ∀ n, Schedule.Valid z δ b.ε b.T n)

theorem rotation_norm (n : ℕ) : ‖rotations b.D n‖ = 1 :=
  CStarRing.norm_of_mem_unitary (b.unitary n)

omit [Nontrivial A] [CStarRing A] in
include ok in
theorem scale_charge (n : ℕ) : z.charge b.ε n ≤ δ*Real.exp (-(z.u n/2)) := by
  have hp := mul_nonneg z.hc (pow_nonneg (z.radius_pos n).le a)
  have pay : C*(z.radius n)^a ≤ Real.exp (z.u n/2) := by linarith only [hp,z.pay_one n]
  have h := (ok n).size
  apply (mul_le_mul pay h (b.recurrence.pos n) (Real.exp_pos _).le).trans
  rw [mul_left_comm,← Real.exp_add,show z.u n/2 + -z.u n = -(z.u n/2) by ring]

/-- Consecutive rotated constraints are compared by one local commutator;
there is no extensive global jump term in the uniform tail. -/
theorem rotated_step (j : J) (n : ℕ) :
    dist (star (rotations b.D n)*Q j*rotations b.D n)
      (star (rotations b.D (n+1))*Q j*rotations b.D (n+1)) ≤ ‖bracket (Q j) (b.D n)‖ := by
  let W := rotations b.D n
  let D := b.D n
  have id : star (D*W)*Q j*(D*W) - star W*Q j*W = star W *
      (star D * bracket (Q j) D) * W := by
    rw [star_mul,bracket,mul_sub,← mul_assoc (star D) D,show star D * D = 1 from (b.unit n).1,
        one_mul,mul_sub,sub_mul]; simp only [mul_assoc]
  rw [dist_comm,dist_eq_norm,rotations,id]
  have norm : ‖W‖ ≤ 1 := (rotation_norm b n).le
  apply (squeeze_product _ _ _ (by rwa [norm_star]) norm).trans
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (by rw [norm_star]; exact b.contraction n))

include ok in
theorem stop_tail (pos : 0 ≤ δ) {U : A} (lim : Tendsto (rotations b.D) atTop (𝓝 U))
    (j : J) (comm : ∀ m, ‖bracket (Q j) (b.D m)‖ ≤ z.charge b.ε m) (n : ℕ) :
    ‖star U * Q j * U - star (rotations b.D n) * Q j * rotations b.D n‖ ≤
      δ*Real.exp (-(z.u n/2)) / (1-Real.exp (-(1/4))) := by
  let f := fun m => star (rotations b.D (m+n))*Q j*rotations b.D (m+n)
  have conv := lim.comp (tendsto_add_atTop_nat n)
  have tail : Tendsto f atTop (𝓝 (star U*Q j*U)) := (conv.star.mul_const _).mul conv
  have cost (m : ℕ) : dist (f m) (f (m+1)) ≤ δ*Real.exp (-(z.u n/2))*Real.exp (-(1/4))^m := by
    unfold f; rw [Nat.succ_add,mul_assoc δ]
    exact (rotated_step b j (m+n)).trans ((comm _).trans ((scale_charge b ok _).trans
      (mul_le_mul_of_nonneg_left (half_sum z n m) pos)))
  have h := dist_le_of_le_geometric_of_tendsto _ _ (Real.exp_lt_one_iff.mpr (by norm_num : -(1/4:ℝ)<0))
    cost tail 0
  rw [dist_comm,dist_eq_norm,pow_zero,mul_one] at h
  simpa only [f,zero_add] using h

variable [DecidableEq J] [Fintype K] [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A]
  (net : Net G) (onsite : OnSite G p e) (bits : ∀ i k, p.bad i k = flag (e k i))
  (growth : Growth G V d) (ha : 4*d ≤ a) (hc : tailFee V d ≤ C)

include net onsite bits growth ha hc in
theorem constraint_charge (path : Implements G p e b) (j : J) (n : ℕ) :
    ‖bracket (Q j) (b.D n)‖ ≤ z.charge b.ε n := by
  obtain ⟨R,x,hr,eq,size,rep,_⟩ := path n
  have he : 0 ≤ x.size := x.tail_pos _
  have q := contact_bound net.sep growth (gen_mem onsite bits x R net) (norm_piece x R p e) he
    (q_mem onsite bits j)
  rw [Schedule.charge,eq,size,rep]
  apply (comm_exp (skew _ _ _ _ _) _).trans; apply q.2.trans
  have hP := cap_ge growth.1 hr d
  have p4 := pow_le_pow_right₀ hP (by decide : 1 ≤ (4:ℕ)); rw [pow_one] at p4
  have hb := budget_pos d (by norm_num : (0:ℝ)<1/16)
  have h : 4*volume V d (0+2*R) ≤ C*(R:ℝ)^a := by
    apply le_trans _ (fee_at hr ha hc)
    linarith only [ball_cap growth.1 hr d (by omega : 0+2*R ≤ 36*R),p4,hP,
      show 0 ≤ budget d (1/16)*(cap V d R)^4 by positivity]
  have hv := volume_pos growth (0+2*R)
  grw [p.unitBound]; linarith only [mul_le_mul_of_nonneg_right h he]

#print axioms constraint_charge
#print axioms stop_tail
end RTwo
