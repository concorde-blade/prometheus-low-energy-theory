module

public import SpinJoint

public section
namespace RTwo
namespace Relay
open ROne Symm Filter Topology NormedSpace
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {G : Geometry J (Op H)} {B : Finset J → Subring (Op H)} {Ω Γ : Set (Op H)}
  {P W : Op H} {C V rate l M T : ℝ} {r a : ℕ} {z : Schedule V a rate} {xs : List (Finset J → Op H)}

/-- Integrated per-site price for the actual generators, at the single
weight exp(r^(1/32)). The limit is in the operator norm in the given volume. -/
@[expose] def Generated (G : Geometry J (Op H)) (B : Finset J → Subring (Op H))
    (Γ : Set (Op H)) (U : Op H) (T : ℝ) : Prop :=
  ∃ (xs : List (Finset J → Op H)) (cost : ℝ) (R : ℕ → ℕ) (Y : ℕ → J → Op H),
    0 ≤ cost ∧
    (∀ (i : ℕ) F, xs[i]? = some F → SkewTerms B Γ F ∧ LRprice G cruise F cost) ∧
    (∀ n i, Y n i ∈ G.loc i (2*R n) ∧ star (Y n i) = -Y n i ∧ ∀ S ∈ Γ, Commute S (Y n i)) ∧
    Tendsto (fun n => rotations (fun j => exp (∑ i, Y j i)) n * preUnit xs) atTop (𝓝 U) ∧
    Summable (fun n => interaction G (R n) (Y n)) ∧
    xs.length*cost + (∑' n, interaction G (R n) (Y n)) ≤ T

theorem generated_path (sub : Γ ⊆ Ω) (pay : PaidTurns G B Ω P xs r 1 C l)
    (flow : FlowWitness (locked G Γ) z W M) (total : M+xs.length*(C*l) ≤ T)
    (hc : 0 ≤ C) (hl : 0 ≤ l) (lt : l ≤ 1) : Generated G B Γ (W*preUnit xs) T := by
  obtain ⟨R,Y,_,localY,lim,summ,cost⟩ := flow
  refine ⟨xs,C*l,R,Y,mul_nonneg hc hl,?_,?_,lim.mul_const _,summ,?_⟩
  · intro i F h
    have s := (pay i F h).1
    refine ⟨⟨s.mem,s.adj,fun S m => s.sym _ (sub m)⟩,?_⟩
    have bound : l^(1+i) ≤ l := by simpa using pow_le_pow_of_le_one hl lt (Nat.le_add_right 1 i)
    intro j; exact (contact_lr (pay.contact i F h) j).trans (mul_le_mul_of_nonneg_left bound hc)
  · intro n i
    obtain ⟨mem,sym⟩ := (mem_locked G Γ).mp (localY n i).1
    exact ⟨mem,(localY n i).2,sym⟩
  · rw [add_comm]; exact (add_le_add_left cost _).trans total

#print axioms generated_path
end Relay
end RTwo
