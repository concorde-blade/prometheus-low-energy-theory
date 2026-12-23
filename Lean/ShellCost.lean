module

public import StretchBudget

public section
namespace RTwo
namespace Relay
open ROne
variable {J A : Type*} [NormedRing A] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {V D : ℝ} {r d : ℕ}

@[expose] noncomputable def shellCap (V : ℝ) (d r : ℕ) := V*((r:ℝ)+2)^d
@[expose] noncomputable def shellUnit (V : ℝ) (d r : ℕ) := 2*(shellCap V d r)^2 * baseWeight r
@[expose] noncomputable def shellFee (V : ℝ) (d r : ℕ) := shellUnit V d r * (2*tailConstant (d*2))

theorem shellUnit_nn (V : ℝ) (d r : ℕ) : 0 ≤ shellUnit V d r := by unfold shellUnit baseWeight; positivity

theorem shellFee_nn (V : ℝ) (d r : ℕ) : 0 ≤ shellFee V d r :=
  mul_nonneg (shellUnit_nn _ _ _) (mul_nonneg (by norm_num) (tailConstant_pos _).le)

theorem shell_count (h : Growth G V d) (i : J) (r n : ℕ) :
    ((ball G i (r+(n+1))).card:ℝ) ≤ shellCap V d r*((n:ℝ)+1)^d := by
  apply (h.2 _ _).trans; rw [shellCap,mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ h.1; apply pow_le_pow_left₀ (by positivity); push_cast
  nlinarith only [Nat.cast_nonneg (α:=ℝ) n,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (Nat.cast_nonneg n)]

variable [DecidableEq J] {U : J → A}

set_option maxHeartbeats 650000 in
theorem shell_price (growth : Growth G V d) (hD : 0 ≤ D) (r n : ℕ)
    (h : ∀ i, ‖U i‖ ≤ 2*D/cruise.val n) :
    LRprice G quarter (bundle (fun i => ball G i (r+(n+1))) U)
      (shellUnit V d r * D * (((n:ℝ)+1)^(d*2)*decay n)) := by
  let t := r+(n+1)
  let c := shellCap V d r*((n:ℝ)+1)^d
  have hv := growth.1
  have cc : 0 ≤ c := by unfold c shellCap; positivity
  have hq := quarter.pos (t+t); have hc := cruise.pos n
  have count (i) : ((ball G i t).card:ℝ) ≤ c := shell_count growth i r n
  apply bundle_lr; intro j
  change (∑ i with j ∈ ball G i t, ((ball G i t).card:ℝ)*quarter.val (extent G (ball G i t))*‖U i‖) ≤ _
  have f : (Finset.univ.filter (fun i => j ∈ ball G i t)) = ball G j t := by
    ext i; simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_ball]; rw [G.symm]
  rw [f]
  have est (i) : ((ball G i t).card:ℝ)*quarter.val (extent G (ball G i t))*‖U i‖ ≤
      c*quarter.val (t+t)*(2*D/cruise.val n) :=
    mul_le_mul (mul_le_mul (count i) (quarter.mono (diameter G i t)) (quarter.pos _).le cc)
      (h i) (norm_nonneg _) (mul_nonneg cc hq.le)
  apply (Finset.sum_le_sum (fun i _ => est i)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (count j) (by positivity)).trans
  calc
    _ = 2*c^2*D*(quarter.val (t+t)/cruise.val n) := by ring
    _ ≤ 2*c^2*D*(baseWeight r*decay n) := mul_le_mul_of_nonneg_left (quarter_bound r n) (by positivity)
    _ = _ := by unfold shellUnit c; rw [pow_mul]; ring

#print axioms shell_price
end Relay
end RTwo
