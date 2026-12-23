module

public import JoinPrice

public section
namespace RTwo
open ROne
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {F D : Finset J → A} {α β δ L M : ℝ} {r s : ℕ}

@[expose] noncomputable def chains (F D : Finset J → A) : ℕ → Finset J → A
  | 0 => D
  | n+1 => joinAd F (chains F D n)

theorem chains_total (F D : Finset J → A) (n : ℕ) :
    ∑ Z, chains F D n Z = nestedAd (∑ X, F X) (∑ Y, D Y) n := by
  induction n with
  | zero => rw [chains,nestedAd]
  | succ n ih => rw [chains,nestedAd,join_total,ih]

theorem chains_order (f : OrderBound F r) (d : OrderBound D s) (n : ℕ) :
    OrderBound (chains F D n) (n*r+s) := by
  induction n with
  | zero => simpa only [chains,zero_mul,zero_add] using d
  | succ n ih => rw [chains,Nat.succ_mul,add_comm (n*r),add_assoc]; exact join_order f ih

@[expose] noncomputable def speed (α β L : ℝ) := 4 * (α-β)⁻¹ * L * Real.exp 1

theorem speed_nonneg (gap : β < α) (hl : 0 ≤ L) : 0 ≤ speed α β L := by
  unfold speed; have := sub_pos.mpr gap; positivity

theorem uniform_factor (gap : β < α) (hl : 0 ≤ L) {n : ℕ} (hn : 0 < n) :
    (4 * ((α-β)/(n:ℝ))⁻¹ * L)^n ≤ (n.factorial:ℝ) * (speed α β L)^n := by
  have f : 0 < (n.factorial:ℝ) := by positivity
  have t := (div_le_iff₀ f).mp (Real.pow_div_factorial_le_exp (n:ℝ) (by positivity) n)
  rw [show Real.exp (n:ℝ) = Real.exp 1 ^ n by simp] at t
  have nh : (n:ℝ) ≠ 0 := by positivity
  have dh := sub_pos.mpr gap
  have eq : 4 * ((α-β)/(n:ℝ))⁻¹ * L = (n:ℝ) * (4 * (α-β)⁻¹ * L) := by
    rw [inv_div,div_eq_mul_inv]; ring
  rw [eq,mul_pow]; apply (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (4*(α-β)⁻¹*L)^n)).trans_eq
  unfold speed; rw [mul_pow]; ring

variable [StarRing A] [NormedAlgebra ℝ A] (net : Regions G B) (f : Supported B F) (d : Supported B D)
include net f d in
theorem chains_support (n : ℕ) : Supported B (chains F D n) := by
  induction n with
  | zero => exact d
  | succ n ih => exact join_support net f ih

include net f d in
theorem chains_reach (a : Reach G F r) (b : Reach G D s) (n : ℕ) :
    Reach G (chains F D n) (n*r+s) := by
  induction n with
  | zero => simpa only [chains,zero_mul,zero_add] using b
  | succ n ih =>
    rw [chains,Nat.succ_mul,add_comm (n*r),add_assoc]
    exact join_reach net f (chains_support net f d n) a ih

include net f d in
theorem chains_budget (a : AtRate G α F L) (b : AtRate G α D M) (hd : 0 < δ)
    (n : ℕ) (hb : 0 ≤ β) (room : β + (n:ℝ)*δ ≤ α) :
    AtRate G β (chains F D n) ((4 * δ⁻¹ * L)^n * M) := by
  induction n generalizing β with
  | zero => simp only [pow_zero,one_mul,chains]; exact b.lower (by simpa using room)
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ δ,← add_assoc] at room
    have gap : β < β+δ := by linarith only [hd]
    have h := ih (β:=β+δ) (add_nonneg hb hd.le) room
    have ab := (le_add_of_nonneg_right (by positivity : 0 ≤ (n:ℝ)*δ)).trans room
    have bd := join_price net f (chains_support net f d n) hb gap (a.lower ab) h
    rw [add_sub_cancel_left,← mul_assoc,← pow_succ'] at bd; exact bd

include net f d in
/-- Share the same loss α-β among n contacts. The n^n cost is paid by
n! exp(n); no bound on the size or range of D occurs here. -/
theorem chains_price (a : AtRate G α F L) (b : AtRate G α D M) (hb : 0 ≤ β)
    (gap : β < α) (hl : 0 ≤ L) (hm : 0 ≤ M) (n : ℕ) :
    AtRate G β (chains F D n) ((n.factorial:ℝ) * speed α β L ^ n * M) := by
  by_cases zero : n = 0
  · subst n; simpa only [Nat.factorial_zero,Nat.cast_one,pow_zero,one_mul,chains] using b.lower gap.le
  have hn := Nat.pos_of_ne_zero zero
  have he : 0 < (n:ℝ) := by positivity
  have room : β + (n:ℝ)*((α-β)/(n:ℝ)) ≤ α := by rw [mul_div_cancel₀ _ he.ne',add_sub_cancel]
  exact (chains_budget net f d a b (div_pos (sub_pos.mpr gap) he) n hb room).weaken
    (mul_le_mul_of_nonneg_right (uniform_factor gap hl hn) hm)

#print axioms chains_total
#print axioms chains_reach
#print axioms chains_budget
#print axioms chains_price
end RTwo
