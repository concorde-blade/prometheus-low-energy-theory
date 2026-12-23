module

public import ShellCost

public section
namespace RTwo
namespace Relay
open ROne
variable {J A : Type*} [NormedRing A] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {V D L : ℝ} {r d : ℕ} {x : J → A}

/-- Force the last approximant to be exact, but start with zero. Thus
the outer shell is paid for by the same decaying error as interior shells. -/
theorem telescope (full : ∀ a, a ∈ B Finset.univ) (h : ∀ i, spot G B i r (x i) D) (hd : 0 ≤ D) :
    ∃ (N : ℕ) (v : ℕ → J → A), (∀ i, v 0 i = 0) ∧ (∀ i, v N i = x i) ∧
      ∀ n i, v n i ∈ B (ball G i (r+n)) ∧ ‖x i-v n i‖ ≤ D/cruise.val n := by
  let N := extent G Finset.univ + 1
  choose y hy e using fun n i => (h i).2 n
  let v := fun n i => if n = 0 then (0:A) else if n = N then x i else y n i
  have z : N ≠ 0 := Nat.succ_ne_zero _
  refine ⟨N,v,by simp [v],by simp [v,z],?_⟩
  intro n i
  by_cases b : n = 0
  · subst n; simp only [v,ite_true,sub_zero,cruise.at0,div_one]; exact ⟨(B _).zero_mem,(h i).1⟩
  by_cases c : n = N
  · subst n
    have all : ball G i (r+N) = Finset.univ := by
      apply Finset.eq_univ_of_forall; intro j; apply mem_ball.mpr
      exact (extent_bound G (Finset.mem_univ i) (Finset.mem_univ j)).trans (by unfold N; omega)
    simp only [v,all,ite_eq_right z,ite_true,sub_self,norm_zero]
    exact ⟨full _,div_nonneg hd (cruise.pos _).le⟩
  simpa only [v,ite_eq_right b,ite_eq_right c] using And.intro (hy n i) (e n i)

variable [DecidableEq J] [NormedAlgebra ℝ A] [StarRing A]

omit [DecidableEq J] in
theorem shells (net : Regions G B) (full : ∀ a, a ∈ B Finset.univ)
    (h : ∀ i, spot G B i r (x i) D) (hd : 0 ≤ D) :
    ∃ (N : ℕ) (Y : ℕ → J → A), (∀ i, (∑ n ∈ Finset.range N, Y n i) = x i) ∧
      (∀ n i, Y n i ∈ B (ball G i (r+(n+1)))) ∧ ∀ n i, ‖Y n i‖ ≤ 2*D/cruise.val n := by
  obtain ⟨N,v,z,fin,a⟩ := telescope full h hd
  refine ⟨N,fun n i => v (n+1) i - v n i,fun i => ?_,fun n i => ?_,fun n i => ?_⟩
  · rw [Finset.sum_range_sub (fun n => v n i),fin,z,sub_zero]
  · have sub : ball G i (r+n) ⊆ ball G i (r+(n+1)) := balls_nested (Finset.Subset.refl _) (by omega)
    exact (B _).sub_mem (a _ _).1 (net.mono sub (a _ _).1)
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (x i) _).trans; rw [norm_sub_rev (v (n+1) i)]
    have e := (a (n+1) i).2.trans (div_le_div_of_nonneg_left hd (cruise.pos n) (cruise.mono (Nat.le_succ n)))
    exact (add_le_add e (a n i).2).trans_eq (by ring)

omit [StarRing A] [NormedAlgebra ℝ A] in
theorem price_sum {F : ℕ → Finset J → A} {w : Weight} {c : ℕ → ℝ}
    (p : ∀ n, LRprice G w (F n) (c n)) (N : ℕ) :
    LRprice G w (∑ n ∈ Finset.range N, F n) (∑ n ∈ Finset.range N, c n) := by
  intro i
  apply le_trans _ (Finset.sum_le_sum (s:=Finset.range N) (fun n _ => p n i))
  rw [Finset.sum_comm]; apply Finset.sum_le_sum; intro S _
  rw [Finset.sum_apply,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg (Nat.cast_nonneg _) (w.pos _).le)

set_option maxHeartbeats 600000 in
theorem lift_sum (net : Regions G B) (full : ∀ a, a ∈ B Finset.univ) (growth : Growth G V d)
    (h : ∀ i, spot G B i r (x i) D) (hd : 0 ≤ D) :
    ∃ F, Supported B F ∧ (∑ S, F S) = ∑ i, x i ∧ LRprice G quarter F (shellFee V d r*D) := by
  obtain ⟨N,Y,eq,loc,cost⟩ := shells net full h hd
  let X := fun n i => ball G i (r+(n+1))
  let U := fun n => bundle (X n) (Y n)
  have s (n) : Supported B (U n) := bundle_supp (loc n) (fun i => ⟨i,mem_ball.mpr (by rw [G.refl]; omega)⟩)
  refine ⟨∑ n ∈ Finset.range N, U n,⟨?_,?_⟩,?_,?_⟩
  · rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun n _ => (s n).1
  · intro S; rw [Finset.sum_apply]; exact (B S).sum_mem fun n _ => (s n).2 S
  · simp only [Finset.sum_apply,U]; rw [Finset.sum_comm]; simp only [bundle_sum]
    rw [Finset.sum_comm]; simp only [eq]
  · have b := price_sum (fun n => shell_price growth hd r n (cost n)) N
    intro i; apply (b i).trans; rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (summation (d*2) N) (mul_nonneg (shellUnit_nn _ _ _) hd)).trans_eq
      (by unfold shellFee; ring)

#print axioms telescope
#print axioms lift_sum
end Relay
end RTwo
