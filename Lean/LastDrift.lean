module

public import LastAnchor

public section
namespace RTwo
namespace Relay
open ROne
variable {J A : Type*} [NormedRing A] [Fintype J] [DecidableEq J] {G : Geometry J A}
  {B : Finset J → Subring A} [NormedAlgebra ℝ A] [StarRing A] [CompleteSpace A] [CStarRing A]
  [Nontrivial A] [StarModule ℝ A] {V₀ rate : ℝ} {d₀ : ℕ} {z : Schedule V₀ d₀ rate} {W : A}
  {L D top V : ℝ} {d : ℕ} {F : Finset J → A} {h : J → A}
  (net : Regions G B) (back : ∀ j t, G.loc j t ≤ B (ball G j t))
  (path : FlowWitness G z W L) (hl : 0 ≤ L) (small : 8*L ≤ 1)

include net back path hl small in
theorem last_drift (full : ∀ x, x ∈ B Finset.univ) (growth : Growth G V d)
    (ht : 0 ≤ top) (hd : 0 ≤ D) (ma : ∀ i, h i ∈ B {i}) (bd : ∀ i, ‖h i‖ ≤ top)
    (sa : ∀ i, star (h i) = h i) (s : Supported B F) (p : Contact G id F 1 D)
    (sf : ∀ X, star (F X) = F X) :
    ∃ Ξ, priced G B Ξ (shellFee V d 0*(16*L*Real.exp 4*(top+D))) ∧
      (∑ S, Ξ S) = moveBy W ((∑ i, h i) + ∑ X, F X) := by
  obtain ⟨Y,sum,near⟩ := last_anchor net back path hl small s p
  let Z := fun i => moveBy W (h i) + Y i
  have loc (i) : spot G B i 0 (Z i) (16*L*Real.exp 4*(top+D)) := by
    rw [mul_add]; exact (last_site net back path hl small ma bd i).add (near i)
  have eq : (∑ i, Z i) = moveBy W ((∑ i, h i) + ∑ X, F X) := by
    unfold Z; rw [Finset.sum_add_distrib,sum]
    simp only [moveBy,rotate,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,mul_add,add_mul]; abel
  have adj : star ((1:A)*(∑ i, Z i)*1) = 1*(∑ i, Z i)*1 := by
    rw [one_mul,mul_one,eq]; simp only [moveBy,rotate,star_sub,star_add,star_mul,star_star,
      star_sum,sa,sf,mul_assoc]
  obtain ⟨Ξ,f,e⟩ := herm_lift net full growth loc (by positivity) (star_one _) adj
  rw [one_mul,mul_one,one_mul,mul_one,eq] at e
  exact ⟨Ξ,f,e⟩

@[expose] noncomputable def tailPrice (V : ℝ) (d : ℕ) (top c γ : ℝ) :=
  2*c + shellFee V d 0*(16*|γ| *Real.exp 4*(top+3*c))

theorem tail_nn (V : ℝ) (d : ℕ) {top c : ℝ} (ht : 0 ≤ top) (hc : 0 ≤ c) (γ : ℝ) :
    0 ≤ tailPrice V d top c γ := by
  have s := shellFee_nn V d 0
  unfold tailPrice; positivity

theorem tail_cost (V : ℝ) (d k : ℕ) {top c l : ℝ} (ht : 0 ≤ top) (hc : 0 ≤ c) (hl : 0 ≤ l)
    (lt : l ≤ 1) (γ : ℝ) :
    2*c*l^(k+1) + shellFee V d 0*(16*(γ*l^k)*Real.exp 4*(top+3*c*l)) ≤ tailPrice V d top c γ*l^k := by
  have s := shellFee_nn V d 0
  rw [tailPrice,add_mul _ (shellFee _ _ _ * _)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hl lt (Nat.le_succ _)) (by positivity)
  · have b : 3*c*l ≤ 3*c := mul_le_of_le_one_right (by positivity) lt
    apply le_trans _ (show shellFee V d 0*(16*(|γ| *l^k)*Real.exp 4*(top+3*c)) ≤ _ from le_of_eq (by ring))
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_abs_self γ) (by positivity)) (by norm_num)) (by positivity))
      (add_le_add_right b _) (by positivity) (by positivity)) s

#print axioms last_drift
#print axioms tail_cost
end Relay
end RTwo
