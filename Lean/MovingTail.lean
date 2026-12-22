module

public import Schedule
public import Transport

public section
namespace ROne.Schedule
variable {C rate : ℝ} {a : ℕ} {z : Schedule C a rate}
    {δ : ℝ} {ε : ℕ → ℝ} {T : ℕ → ℝ → ℝ} {n : ℕ}

/-- T n s measures the tail starting at physical radius R_n*s. The two
estimates refer to the SAME T. The transport step itself is not assumed to
satisfy the induction conclusion. -/
structure OneStep (z : Schedule C a rate) (ε : ℕ → ℝ) (T : ℕ → ℝ → ℝ) : Prop where
  pos : ∀ n, 0 ≤ ε n
  update : ∀ n, 1 ≤ z.u n → C*(z.radius n)^a * ε n * Real.exp (z.u n/4) ≤ 1 →
    ε (n+1) ≤ C*(z.radius n)^a * ((ε n)^2 + T n (1/4)) ∧
    ∀ s : ℝ, 2048 ≤ s → T (n+1) (s/16384) ≤ C*(z.radius n*s)^a *
      (T n (s/4) + ε n * Real.exp (-(z.u n*s/64)))

structure Valid (z : Schedule C a rate) (δ : ℝ) (ε : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (n : ℕ) : Prop where
  size : ε n ≤ δ * Real.exp (-(z.u n))
  tail : ∀ s : ℝ, 1/8 ≤ s → T n s ≤ δ * Real.exp (-(12*z.u n*Real.sqrt s))

private theorem combine {P k x y α β t : ℝ} (hp : 0 ≤ P) (hd : 0 ≤ δ)
    (pay : 2*P ≤ Real.exp k) (hx : x ≤ δ*Real.exp α) (hy : y ≤ δ*Real.exp β)
    (a1 : k+α ≤ t) (a2 : k+β ≤ t) : P*(x+y) ≤ δ*Real.exp t := by
  have bound (v u : ℝ) (h : v ≤ δ*Real.exp u) (hu : k+u ≤ t) : 2*P*v ≤ δ*Real.exp t := by
    apply le_trans (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*P))
    apply le_trans (mul_le_mul_of_nonneg_right pay (by positivity : 0 ≤ δ*Real.exp u))
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) hd
  linarith only [bound x α hx a1, bound y β hy a2]

theorem Valid.ready (h : Valid z δ ε T n) (hd : δ ≤ 1) :
    C*(z.radius n)^a * ε n * Real.exp (z.u n/4) ≤ 1 := by
  have hp := mul_nonneg z.hc (pow_nonneg (z.radius_pos n).le a)
  have he : ε n ≤ Real.exp (-z.u n) :=
    h.size.trans (mul_le_of_le_one_left (Real.exp_pos _).le hd)
  have pk : C*(z.radius n)^a ≤ Real.exp (z.u n/2) := by linarith only [z.pay_one n,hp]
  calc
    _ ≤ Real.exp (z.u n/2) * Real.exp (-z.u n) * Real.exp (z.u n/4) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact (mul_le_mul_of_nonneg_left he hp).trans (mul_le_mul_of_nonneg_right pk (Real.exp_pos _).le)
    _ ≤ 1 := by rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]; linarith [z.u_pos n]

theorem Valid.next (h : Valid z δ ε T n) (step : OneStep z ε T) (hd : 0 ≤ δ) (h1 : δ ≤ 1) :
    Valid z δ ε T (n+1) := by
  obtain ⟨se,st⟩ := step.update n (z.one n) (h.ready h1)
  have hu := z.u_pos n
  have hc := z.hc
  have hr := z.radius_pos n
  constructor
  · have sq : (ε n)^2 ≤ δ * Real.exp (-(2*z.u n)) := by
      rw [pow_two]
      apply le_trans (mul_le_mul h.size h.size (step.pos n) (by positivity))
      rw [mul_mul_mul_comm, ← Real.exp_add, show -z.u n + -z.u n = -(2*z.u n) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd h1) (Real.exp_pos _).le
    have ht := h.tail (1/4) (by norm_num)
    rw [show Real.sqrt (1/4) = 1/2 by
      rw [show (1:ℝ)/4 = (1/2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]] at ht
    apply se.trans
    rw [z.u_succ]
    exact combine (by positivity) hd (by rw [← mul_assoc]; exact z.pay_one n) sq ht
      (by linarith) (by linarith)
  · intro y hy
    let s := y * 16384
    have hs : 2048 ≤ s := by unfold s; linarith
    have sy : y = s/16384 := by unfold s; ring
    rw [sy, z.u_succ]
    apply (st s hs).trans
    have hs0 : 0 ≤ s := by linarith
    have tail := h.tail (s/4) (by linarith)
    rw [Real.sqrt_div hs0, show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]] at tail
    have small : ε n ≤ δ := h.size.trans (mul_le_of_le_one_right hd
      (Real.exp_le_one_iff.mpr (by linarith)))
    have part := mul_le_mul_of_nonneg_right small (Real.exp_pos (-(z.u n*s/64))).le
    have slack := Transport.radius_slack s hs
    have b1 := mul_le_mul_of_nonneg_left (slack.trans
      (sub_le_sub (min_le_left _ _) (le_refl _))) hu.le
    have b2 := mul_le_mul_of_nonneg_left (slack.trans
      (sub_le_sub (min_le_right _ _) (le_refl _))) hu.le
    exact combine (by positivity) hd (by rw [← mul_assoc]; exact z.pay n (show 1 ≤ s by linarith))
      tail part (by linarith only [b1]) (by linarith only [b2])

/-- All scales from the initial shell estimate and the conditional S14--15
recurrence. No tail at a fixed radius is asserted in the n→∞ limit. -/
theorem all_scales (step : OneStep z ε T) {K : ℝ} (hk : 0 ≤ K) (hδ : K*Real.exp z.b ≤ 1)
    (hs : ε 0 ≤ K) (ht : ∀ s : ℝ, 1/8 ≤ s → T 0 s ≤ K * Real.exp (-(rate * Real.sqrt (z.R*s)))) :
    ∀ n, Valid z (K*Real.exp z.b) ε T n := by
  have hd : 0 ≤ K*Real.exp z.b := by positivity
  intro n
  induction n with
  | zero =>
    constructor
    · simpa only [u, pow_zero, mul_one, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero] using hs
    · intro s h
      apply (ht s h).trans
      simp only [u, pow_zero, mul_one, Real.sqrt_mul z.hr.le, mul_assoc K, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hk
      rw [Real.exp_le_exp]
      linarith only [z.hb, mul_le_mul_of_nonneg_right z.fit (Real.sqrt_nonneg s)]
  | succ n ih => exact ih.next step hd hδ

#print axioms Valid.next
#print axioms all_scales
end ROne.Schedule
