module

public import AbsorbProduct

public section
namespace RTwo
namespace Thermal
open ROne Symm Relay SiteReset
variable {J H : Type*} [Fintype J] {β l a c R m s g : ℝ} {p k N : ℕ}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {A U : Op H} {Q : J → Op H} {w : ℝ → J → ℝ}

/-- The unshifted S3 inequalities. P*heat(P*K*P) takes the true compressed
trace. In particular no zero-energy states of the complementary space count. -/
@[expose] def Ratio (A U : Op H) (Q : J → Op H) (w : ℝ → J → ℝ) (l s : ℝ) : Prop :=
  ∀ β, 1 ≤ β →
    let Z := restricted (U*A*star U) (corner Q Finset.univ) β
    0 < Z ∧ (∏ j, (1+w β j*Real.exp (-s*β*l))) ≤ partition A β / Z ∧
      partition A β / Z ≤ ∏ j, (1+w β j*Real.exp (s*β*l))

omit [Fintype J] in
@[expose] def Activation (w : ℝ → J → ℝ) (g : ℝ) (N : ℕ) :=
  ∀ β, 0 ≤ β → ∀ j, 0 ≤ w β j ∧ w β j ≤ N*weight β g

theorem Before.absorb (data : Before A U Q w k p l c R a m) (act : Activation w g N)
    (hl : 0 ≤ l) (lt : l ≤ 1) (hk : p+1 ≤ k) (hr : 0 ≤ R) (hm : 0 ≤ m)
    (hs : allowance p N a c R m ≤ s) (small : s*l ≤ g) : Ratio A U Q w l s := by
  intro β hb
  have h0 := zero_le_one.trans hb
  obtain ⟨pos,lo,hi⟩ := data β h0
  have nn (j) := (act β h0 j).1
  have w0 := positive_prices nn (2*(c*l+R*l^k))
  have cost : 2*(c*l+R*l^k) ≤ s*l := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ((allowance_lower p N a c R hm).trans hs) hl)
    have z : l^k ≤ l := by simpa only [pow_one] using pow_le_pow_of_le_one hl lt (show 1 ≤ k by omega)
    linarith only [mul_le_mul_of_nonneg_left z hr]
  have low := (price_anti nn h0 cost).trans lo
  have high := (Real.log_le_log_iff (w0.trans_le lo) (positive_prices nn (-(s*l)))).mp
    (hi.trans (absorb_product nn hb hl lt hk hr hm hs small (fun j => (act β h0 j).2)))
  rw [priceProduct,weight,show -β*(s*l) = -s*β*l by ring] at low
  rw [priceProduct,weight,show -β*(-(s*l)) = s*β*l by ring] at high
  exact ⟨pos,low,high⟩

#print axioms Before.absorb
end Thermal
end RTwo
