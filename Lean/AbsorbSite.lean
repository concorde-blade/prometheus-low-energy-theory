module

public import AbsorbScalar

public section
namespace RTwo
namespace Thermal
open ROne Symm Relay SiteReset Spin
variable {β l a c R m y t b E x s g : ℝ} {p k N : ℕ}

@[expose] noncomputable def allowance (p N : ℕ) (a c R m : ℝ) :=
  max a (2*(c+R)) + p + (1+(N:ℝ))*m*2^p

theorem allowance_lower (p N : ℕ) (a c R : ℝ) (hm : 0 ≤ m) : 2*(c+R) ≤ allowance p N a c R m :=
  (le_max_right _ _).trans ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))

theorem small_activity (hb : 0 ≤ β) (small : s*l ≤ g) (w : x ≤ N*weight β g) :
    x*Real.exp (s*(β*l)) ≤ N := by
  apply (mul_le_mul_of_nonneg_right w (Real.exp_pos _).le).trans
  rw [weight,mul_assoc,← Real.exp_add]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _)
    (Real.exp_le_one_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left small hb]))

set_option maxHeartbeats 600000 in
/-- Per-site payment of the entire remainder, even when the activity or l is zero. -/
theorem absorb_site (hb : 1 ≤ β) (hl : 0 ≤ l) (lt : l ≤ 1) (hk : p+1 ≤ k)
    (hr : 0 ≤ R) (hm : 0 ≤ m) (hs : allowance p N a c R m ≤ s) (small : s*l ≤ g)
    (hx : 0 ≤ x) (w : x ≤ N*weight β g) :
    Real.log (1+x*weight β (-(2*(c*l)))) +
      m*β*l^k*(1+β)^p*Real.exp (a*(β*l))*x ≤ Real.log (1+x*weight β (-(s*l))) := by
  have b0 := zero_le_one.trans hb
  let v := m*β*l^k*(1+β)^p*Real.exp (a*(β*l))
  let f := fun d => Real.exp (d*(β*l))
  have pos (d) : 0 < f d := Real.exp_pos _
  have e : weight β (-(2*(c*l))) = f (2*c) := by unfold weight f; congr 1; ring
  have d : weight β (-(s*l)) = f s := by unfold weight f; congr 1; ring
  rw [e,d]
  apply log_slope (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hx (pos _).le))
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hx (pos _).le))
  have u : 1+x*f s ≤ 1+N := add_le_add_right (small_activity b0 small w) _
  have gap := exp_margin (y:=β*l) (mul_nonneg b0 hl) (b:=(1+(N:ℝ))*m*2^p) (by positivity)
    (E:=2*c) ((show 2*c ≤ 2*(c+R) by linarith only [hr]).trans (le_max_right a _)) (le_max_left _ _) hs
  have total : v * (1+N) ≤ f s-f (2*c) := by
    calc
      _ = (1+(N:ℝ))*m*(β*l^k*(1+β)^p)*Real.exp (a*(β*l)) := by unfold v; ring
      _ ≤ (1+(N:ℝ))*m*(2^p*(β*l)^(p+1))*Real.exp (a*(β*l)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (temp_power hb hl lt hk)
          (by positivity)) (Real.exp_pos _).le
      _ ≤ _ := by rw [← mul_assoc _ (2^p)]; exact gap
  change v*x*(1+x*f s) ≤ _
  apply (mul_le_mul_of_nonneg_left u (by unfold v; positivity : 0 ≤ v*x)).trans
  rw [mul_comm v x,mul_assoc,add_sub_add_left_eq_sub,← mul_sub]
  exact mul_le_mul_of_nonneg_left total hx

#print axioms allowance_lower
#print axioms small_activity
#print axioms absorb_site
end Thermal
end RTwo
