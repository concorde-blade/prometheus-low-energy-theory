module

public import NetPass

public section
namespace RTwo
namespace CAR
open ROne Symm Thermal Relay Spin NormedSpace

theorem drift_nn (u : Uniform) (vol top : ℝ) : 0 ≤ driftFactor u vol top := by
  have pc := prop_pos u
  have a : 0 ≤ u.initial u.t := mul_nonneg u.he (budget_pos 0 (sub_pos.mpr u.htc)).le
  have d : 0 ≤ u.initial u.s := mul_nonneg u.he (budget_pos 0 (sub_pos.mpr u.hsc)).le
  have f : 0 ≤ u.finalCost := by unfold Uniform.finalCost Uniform.zCost Uniform.yCost; have := u.hm; positivity
  let z := chooseSchedule vol u.d u.g top u.ht
  have fee : 0 ≤ flowFee z vol u.d := by
    unfold flowFee; apply mul_nonneg (by positivity); apply tsum_nonneg; intro i; have := z.radius_pos i; positivity
  exact mul_nonneg fee (mul_nonneg f (Real.exp_pos _).le)

variable {J H : Type*} [Fintype J] [DecidableEq J] [IsEmpty J] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (G : Geometry J (Op H)) (B : Finset J → Subring (Op H))
  (Ω : Set (Op H)) (P : Op H) (r k : ℕ) (c t : ℝ)

omit [IsEmpty J] [DecidableEq J] [CompleteSpace H] in
theorem blank_pre (n : ℕ) : preUnit (List.replicate n (0 : Finset J → Op H)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,preUnit,ih,turn]; simp

theorem blank_paid (n : ℕ) : PaidTurns G B Ω P (List.replicate n 0) r 1 c |t| := by
  intro i S h
  have e : S = 0 := List.eq_of_mem_replicate (List.mem_of_getElem? h)
  subst S
  exact ⟨⟨⟨rfl,fun _ => Subring.zero_mem _⟩,fun _ => by simp,fun _ _ _ => Commute.zero_right _⟩,
    fun _ ne => (ne rfl).elim,fun i => isEmptyElim i,by simp⟩

theorem blank_expansion (a b : ℝ) : localExpansion G B P 1 0 0 t a b := by
  have bill (L) : priced G B 0 L := ⟨⟨rfl,fun _ => Subring.zero_mem _⟩,fun _ => star_zero _,fun i => isEmptyElim i⟩
  exact ⟨⟨_,bill _,by simp [rotate]⟩,⟨_,bill _,by simp [rotate]⟩⟩

omit [DecidableEq J] in
theorem blank_ratio [FiniteDimensional ℂ H] [Nontrivial H] {A : Op H} (ha : star A = A)
    (Q : J → Op H) (w : ℝ → J → ℝ) (l s : ℝ) : Ratio A 1 Q w l s := by
  intro β _
  have p : corner Q Finset.univ = 1 := by simp [corner]
  have z : restricted (1*A*star 1) (corner Q Finset.univ) β = partition A β := by
    rw [p]; simp [restricted,partition]
  have pos := partition_pos ha β
  dsimp only; rw [z,div_self pos.ne']; simpa using pos

#print axioms drift_nn
#print axioms blank_paid
#print axioms blank_expansion
#print axioms blank_ratio
end CAR
end RTwo
