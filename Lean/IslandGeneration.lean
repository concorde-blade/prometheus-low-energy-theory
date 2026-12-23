module

public import SpinGraph

public section
namespace RTwo
namespace Islands
open ROne Symm Spin Filter Topology PulseGrid Thermal Stats Relay Amp Pin
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {E : J → Type*} [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
  {D : Islands J} {b : OrthonormalBasis (Config E) ℂ H} {C V rate l M T : ℝ} {r a : ℕ}
  {z : Schedule V a rate} {xs : List (Finset J → Op H)} {Ω Γ : Set (Op H)} {P W : Op H}

/-- All generators have actual component supports. Every nonzero term in
the list is on a single component, so the distances in its LRprice are
exactly the original distances, independently of the fill. -/
@[expose] def Generated (D : Islands J) (b : OrthonormalBasis (Config E) ℂ H)
    (Γ : Set (Op H)) (U : Op H) (T : ℝ) : Prop :=
  ∃ (xs : List (Finset J → Op H)) (cost : ℝ) (R : ℕ → ℕ) (Y : ℕ → J → Op H),
    0 ≤ cost ∧
    (∀ (i : ℕ) F, xs[i]? = some F → SkewTerms (algebra b) Γ F ∧
      (∀ X, F X ≠ 0 → D.near X D.width) ∧ (∀ n, LRprice (geometry b (D.fill n)) cruise F cost)) ∧
    (∀ j i, Y j i ∈ algebra b (D.disk i (2*R j)) ∧ star (Y j i) = -Y j i ∧ ∀ S ∈ Γ, Commute S (Y j i)) ∧
    Tendsto (fun n => prefixRot Y n * preUnit xs) atTop (𝓝 U) ∧
    Summable (fun n => D.bill (R n) (Y n)) ∧
    xs.length*cost + (∑' n, D.bill (R n) (Y n)) ≤ T

theorem generate (sub : Γ ⊆ Ω) (pay : ∀ n, PaidTurns (geometry b (D.fill n)) (algebra b) Ω P xs r 1 C l)
    (flow : D.intrinsic b Γ z W M) (total : M+xs.length*(C*l) ≤ T)
    (hc : 0 ≤ C) (hl : 0 ≤ l) (lt : l ≤ 1) : D.Generated b Γ (W*preUnit xs) T := by
  obtain ⟨R,Y,_,localY,lim,summ,cost⟩ := flow
  refine ⟨xs,C*l,R,Y,mul_nonneg hc hl,?_,localY,lim.mul_const _,summ,?_⟩
  · intro i F h
    have s := (pay 0 i F h).1
    refine ⟨⟨s.mem,s.adj,fun S m => s.sym _ (sub m)⟩,?_,?_⟩
    · intro X ne j hj k hk; exact ⟨(paid_near pay i F h X ne j hj k hk).1,D.width_ge j k⟩
    · have bound : l^(1+i) ≤ l := by simpa using pow_le_pow_of_le_one hl lt (Nat.le_add_right 1 i)
      intro n j; exact (contact_lr ((pay n).contact i F h) j).trans (mul_le_mul_of_nonneg_left bound hc)
  · rw [add_comm]; exact (add_le_add_left cost _).trans total

#print axioms generate
end Islands
end RTwo
