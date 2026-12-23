module

public import IslandFlow

public section
namespace RTwo
namespace Islands
open ROne Symm Spin Filter Topology PulseGrid NormedSpace Thermal Stats Relay
variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {A U P K B : Op H} {X : ℕ → Op H}
  {l s a : ℝ} {Q : J → Op H} {w : ℝ → J → ℝ}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

theorem restricted_limit (ha : star A = A) (hp : star P = P) (t : Tendsto X along (𝓝 U)) (β : ℝ) :
    Tendsto (fun n => restricted (X n*A*star (X n)) P β) along (𝓝 (restricted (U*A*star U) P β)) := by
  have self (V : Op H) : star (P*(V*A*star V)*P) = P*(V*A*star V)*P := by
    rw [star_mul,star_mul,hp,rotated_self ha]; simp only [mul_assoc]
  simp only [restricted,heat_exp (self _)]
  let +nondep : NormedAlgebra ℚ (Op H) := .restrictScalars ℚ ℝ (Op H)
  have lim := ((((t.mul_const A).mul t.star).const_mul P).mul_const P).const_smul (-β)
  have c : Continuous (tr (H:=H)) := LinearMap.continuous_of_finiteDimensional _
  exact Complex.continuous_re.continuousAt.tendsto.comp (c.continuousAt.tendsto.comp (lim.exp.const_mul P))

/-- Clear the denominator before taking the limit; strict positivity cannot
be inferred by taking a limit of strict inequalities. -/
theorem ratio_limit [Nontrivial H] (ha : star A = A) (hp : star (corner Q Finset.univ) = corner Q Finset.univ)
    (t : Tendsto X along (𝓝 U)) (data : ∀ n, Ratio A (X n) Q w l s) : Ratio A U Q w l s := by
  intro β hb
  let P := corner Q Finset.univ
  let Z := restricted (U*A*star U) P β
  let left := ∏ j, (1+w β j*Real.exp (-s*β*l))
  let right := ∏ j, (1+w β j*Real.exp (s*β*l))
  have lim := restricted_limit ha hp t β
  have lo : left*Z ≤ partition A β := le_of_tendsto (lim.const_mul left)
    (Eventually.of_forall fun n => (le_div_iff₀ (data n β hb).1).mp (data n β hb).2.1)
  have hi : partition A β ≤ right*Z := ge_of_tendsto (lim.const_mul right)
    (Eventually.of_forall fun n => (div_le_iff₀ (data n β hb).1).mp (data n β hb).2.2)
  have pos : 0 < Z := by
    apply lt_of_le_of_ne (ge_of_tendsto lim (Eventually.of_forall fun n => (data n β hb).1.le))
    intro e; change 0 = Z at e; rw [← e,mul_zero] at hi; exact (partition_pos ha β).not_ge hi
  exact ⟨pos,(le_div_iff₀ pos).mpr lo,(div_le_iff₀ pos).mpr hi⟩

omit [FiniteDimensional ℂ H] in
theorem energy_limit (t : Tendsto X along (𝓝 U)) (data : ∀ n, ∀ v, a*form (star (X n)*B*X n) v ≤ form K v)
    (v : H) : a*form (star U*B*U) v ≤ form K v := by
  have c : Continuous (fun Y : Op H => form Y v) := continuous_const.inner (continuous_id.clm_apply continuous_const)
  have e := c.continuousAt.tendsto.comp ((t.star.mul_const B).mul t)
  exact le_of_tendsto (e.const_mul a) (Eventually.of_forall fun n => data n v)

theorem window_limit (t : Tendsto X along (𝓝 U)) (data : ∀ n, (1-P)*X n*calcReal K (inWindow a) = 0) :
    (1-P)*U*calcReal K (inWindow a) = 0 :=
  tendsto_nhds_unique_of_eventuallyEq ((t.const_mul (1-P)).mul_const _) tendsto_const_nhds (Eventually.of_forall data)

#print axioms ratio_limit
#print axioms energy_limit
#print axioms window_limit
end Islands
end RTwo
