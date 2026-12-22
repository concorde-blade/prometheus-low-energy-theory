module

public import LocalFlow

public section
namespace RTwo
open ROne
variable {J A : Type*} [Fintype J] [NormedRing A] {G : Geometry J A} {V : ℝ} {d : ℕ}

/-- Only the elementary locality law for disjoint even local algebras. -/
@[expose] def Separated (G : Geometry J A) : Prop :=
  ∀ {i j : J} {r s : ℕ} {v w : A}, v ∈ G.loc i r → w ∈ G.loc j s → r+s < G.d i j → Commute v w

theorem norm_partial (growth : Growth G V d) {i : J} {r : ℕ} {S : Finset J}
    (hs : S ⊆ ball G i r) {b : ℝ} {f : J → A} (hb : 0 ≤ b)
    (h : ∀ j ∈ S, ‖f j‖ ≤ b) : ‖∑ j ∈ S, f j‖ ≤ volume V d r*b := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hs)).trans (growth.2 i r)) hb

variable [StarRing A] {b : J → A}
omit [Fintype J] in
theorem skew_sum (sk : ∀ i, star (b i) = -b i) (s : Finset J) :
    star (∑ i ∈ s, b i) = -(∑ i ∈ s, b i) := by simp only [star_sum,sk,Finset.sum_neg_distrib]

variable [NormedAlgebra ℝ A] [CompleteSpace A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]
  {R : ℕ} {ε : ℝ} (sep : Separated G) (growth : Growth G V d)
  (sk : ∀ i, star (b i) = -b i) (support : ∀ i, b i ∈ G.loc i (2*R))
  (hb : ∀ i, ‖b i‖ ≤ 2*ε) (he : 0 ≤ ε)

include sep growth sk support hb he in
/-- Finite-depth estimate proved by removing the non-contact part of the
actual generator at each step. All intermediate dynamics may use an arbitrary
subset of centers. No constancy of the number of sites is assumed. -/
theorem path_bound {j : J} {h : ℕ} {q : A} (hq : q ∈ G.loc j h) (S : Finset J) (n : ℕ)
    (k : J) (dist : n = 0 ∨ h+2*R+4*R*(n-1) < G.d j k) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖bracket (evolve (∑ i ∈ S, b i) t q) (b k)‖ ≤
      4*ε*‖q‖*(4*ε*volume V d (4*R))^n := by
  classical
  have hv := volume_pos growth (4*R)
  induction n generalizing k t with
  | zero =>
    rw [pow_zero,mul_one]
    exact (bracket_cost _ _).trans (mul_le_mul (by linarith only [hb k])
      (evolve_norm (skew_sum sk S) _ _) (norm_nonneg _) (by positivity))
  | succ n ih =>
    have far : h+2*R+4*R*n < G.d j k := by simpa using dist
    let T := S \ ball G k (4*R)
    have comm : Commute (∑ i ∈ T, b i) (b k) := by
      apply Commute.sum_left; intro i hi
      have f := lt_of_not_ge (mt mem_ball.mpr (Finset.mem_sdiff.mp hi).2)
      apply sep (support i) (support k); rw [G.symm]; omega
    let L := 4*ε*‖q‖*(4*ε*volume V d (4*R))^n
    have hL : 0 ≤ L := by unfold L; positivity
    have hl : 0 ≤ volume V d (4*R) * L := mul_nonneg hv hL
    apply (change_bracket (skew_sum sk T) comm (sep hq (support k) (by omega)) ht ht' hl ?_).trans
    · rw [pow_succ]
      apply (mul_le_mul_of_nonneg_right (show 2*‖b k‖ ≤ 4*ε by linarith only [hb k]) hl).trans
      exact le_of_eq (by unfold L; ring)
    intro s hs
    rw [← Finset.sum_sdiff_eq_sub (show T ⊆ S from Finset.sdiff_subset),bracket_sum]
    have sub : S \ T ⊆ ball G k (4*R) := by
      intro i hi; obtain ⟨a,c⟩ := Finset.mem_sdiff.mp hi
      exact by_contra fun out => c (Finset.mem_sdiff.mpr ⟨a,out⟩)
    apply norm_partial growth sub hL
    intro i hi
    apply ih i _ hs.1 (hs.2.le.trans ht')
    by_cases n0 : n = 0
    · exact Or.inl n0
    right
    have hi' := mem_ball.mp (sub hi)
    rw [G.symm] at hi'
    have a := G.tri j i k
    have mul : 4*R*n = 4*R*(n-1)+4*R := by
      conv => lhs; rhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [Nat.mul_add,Nat.mul_one]
    omega

include sep growth sk support hb he in
/-- Adjacent truncated dynamics differ only by omitted centers. The price of
those centers is the size of the *outer ball*, not the size of the graph. -/
theorem annular_error {j : J} {h : ℕ} {q : A} (hq : q ∈ G.loc j h) {S T : Finset J}
    {r n : ℕ} (inside : T ⊆ S) (outside : S ⊆ ball G j r)
    (gap : ∀ k ∈ S, k ∉ T → h+2*R+4*R*n < G.d j k) :
    ‖evolve (∑ i ∈ S, b i) 1 q - evolve (∑ i ∈ T, b i) 1 q‖ ≤
      volume V d r * (4*ε*‖q‖*(4*ε*volume V d (4*R))^(n+1)) := by
  classical
  apply change_flow (skew_sum sk T)
  intro s hs
  rw [← Finset.sum_sdiff_eq_sub inside,bracket_sum]
  have := volume_pos growth (4*R)
  apply norm_partial growth (Finset.sdiff_subset.trans outside) (by positivity)
  intro k hk
  obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hk
  exact path_bound sep growth sk support hb he hq S (n+1) k (Or.inr (gap k h1 h2)) hs.1 hs.2.le

#print axioms path_bound
#print axioms annular_error
end RTwo
