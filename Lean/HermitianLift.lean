module

public import AnchoredTerms

public section
namespace RTwo
namespace Relay
open ROne
variable {J A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
  [Fintype J] [DecidableEq J] {G : Geometry J A} {B : Finset J → Subring A}
  {F : Finset J → A} {L : ℝ}

/-- A concrete S4 representation, with exponent 1/32 and rate 1/4. -/
@[expose] def priced (G : Geometry J A) (B : Finset J → Subring A) (F : Finset J → A) (L : ℝ) :=
  Supported B F ∧ (∀ S, star (F S) = F S) ∧ LRprice G quarter F L

omit [NormedAlgebra ℝ A] in
theorem priced.bill (h : priced G B F L) : Amp.siteBill id (fun S : Finset J => (S.card:ℝ)*‖F S‖) L := by
  intro i; apply le_trans _ (h.2.2 i); apply Finset.sum_le_sum; intro S _
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) (quarter.one_le _)) (norm_nonneg _)

@[expose] noncomputable def herm (x : A) := (1/2:ℝ) • (x+star x)

variable [StarModule ℝ A] [NormedStarGroup A] {P x : A}

omit [NormedStarGroup A] [StarModule ℝ A] in
theorem herm_corner (hp : star P = P) (hx : star (P*x*P) = P*x*P) : P*herm x*P = P*x*P := by
  rw [star_mul,star_mul,hp,← mul_assoc] at hx
  rw [herm,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,hx,← two_smul ℝ,smul_smul]
  norm_num

omit [StarModule ℝ A] in
theorem herm_norm (x : A) : ‖herm x‖ ≤ ‖x‖ := by
  rw [herm,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans
  rw [norm_star]; linarith

theorem herm_priced (net : Regions G B) (s : Supported B F) (c : LRprice G quarter F L) :
    priced G B (fun S => herm (F S)) L := by
  refine ⟨⟨by simp [herm,s.1],fun S => net.scalar ((B S).add_mem (s.2 S) (net.adj (s.2 S))) _⟩,?_,?_⟩
  · intro S; simp only [herm,star_smul,star_add,star_star,star_trivial,add_comm]
  · intro i; apply le_trans _ (c i); apply Finset.sum_le_sum; intro S _
    exact mul_le_mul_of_nonneg_left (herm_norm _) (mul_nonneg (Nat.cast_nonneg _) (quarter.pos _).le)

variable {V D : ℝ} {d r : ℕ} {Y : J → A}

theorem herm_lift (net : Regions G B) (full : ∀ a, a ∈ B Finset.univ) (growth : Growth G V d)
    (a : ∀ i, spot G B i r (Y i) D) (hd : 0 ≤ D) (hp : star P = P)
    (hy : star (P*(∑ i, Y i)*P) = P*(∑ i, Y i)*P) :
    ∃ F, priced G B F (shellFee V d r*D) ∧ P*(∑ S, F S)*P = P*(∑ i, Y i)*P := by
  obtain ⟨F,s,e,c⟩ := lift_sum net full growth a hd
  refine ⟨_,herm_priced net s c,?_⟩
  rw [show (∑ S, herm (F S)) = herm (∑ i, Y i) by
    simp only [herm,← Finset.smul_sum,Finset.sum_add_distrib,← star_sum,e]]
  exact herm_corner hp hy

#print axioms herm_lift
end Relay
end RTwo
