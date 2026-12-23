module

public import RingLines

public section
namespace RTwo
namespace SpinRing
open ROne Symm Memory Stats
variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Colors (ZMod N)) ℂ H)

@[expose] noncomputable def witness (l x : ℝ) := if x ≤ 2*l then (-1:ℝ) else 1

omit [NeZero N] in
theorem split_bands {l : ℝ} (hl : 0 ≤ l) (i j : ZMod N) : freq l i < freq l j + Flag.gap l :=
  lt_of_le_of_lt (band hl i).2 ((Flag.gap_large l).trans_le (le_add_of_nonneg_left (band hl j).1))

theorem average_bound (N : ℕ) [NeZero N] (l d : ℝ) {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |average N l d f| ≤ 1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [average,abs_div,abs_of_pos hn,div_le_iff₀ hn,one_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum (fun k _ => hf (freq l k+d))).trans (by simp [ZMod.card])

theorem normalize (N : ℕ) [NeZero N] (l d x : ℝ) (f : ℝ → ℝ) (h : ∀ k : ZMod N, f (freq l k+d) = x) :
    average N l d f = x := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [average,h,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]; field_simp

theorem total_mass (l : ℝ) : 2*(1-mass l) = 8*l^2/(1+4*l^2) := by
  rw [← upper_mass,div_pow,Flag.gap_sq]; ring

theorem response_difference (l : ℝ) (f : ℝ → ℝ) :
    original b l f - effective b l f = (1-mass l)*(average N l (Flag.gap l) f - average N l 0 f) := by
  rw [physical_lines,effective_lines]; ring

theorem sharp_test {l : ℝ} (hl : 0 ≤ l) :
    original b l (witness l) - effective b l (witness l) = 8*l^2/(1+4*l^2) := by
  have lo : average N l 0 (witness l) = -1 := by
    apply normalize; intro k; rw [witness,add_zero,ite_eq_left (band hl k).2]
  have hi : average N l (Flag.gap l) (witness l) = 1 := by
    apply normalize; intro k
    exact ite_eq_right (not_le.mpr ((Flag.gap_large l).trans_le (le_add_of_nonneg_left (band hl k).1)))
  rw [response_difference,lo,hi,← total_mass]; ring

/-- Full variation, not half the variation. The extremizer is a single
threshold; the result is not inferred from a count of eigenvalues. -/
theorem variation {l : ℝ} (hl : 0 ≤ l) :
    IsGreatest {x : ℝ | ∃ f : ℝ → ℝ, (∀ y, |f y| ≤ 1) ∧ |original b l f - effective b l f| = x}
      (8*l^2/(1+4*l^2)) := by
  constructor
  · exact ⟨witness l,fun y => by unfold witness; split <;> simp,by rw [sharp_test b hl,abs_of_nonneg (by positivity)]⟩
  · rintro _ ⟨f,hf,rfl⟩
    have m : 0 ≤ 1-mass l := by rw [← upper_mass]; exact sq_nonneg _
    rw [response_difference,abs_mul,abs_of_nonneg m,← total_mass,mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ m
    exact (abs_sub _ _).trans (by linarith only [average_bound N l (Flag.gap l) hf,average_bound N l 0 hf])

#print axioms split_bands
#print axioms sharp_test
#print axioms variation
end SpinRing
end RTwo
