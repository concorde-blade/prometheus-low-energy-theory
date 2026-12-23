module

public import CARRoughSupport
public import CARIntrinsic

public section
namespace RTwo
namespace CAR
open ROne Symm
variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {L : Letters J (Op H)} {s x y : Op H} {X Y : Finset J} {p : Bool}

/-- An arbitrary local polynomial need not have definite parity. -/
@[expose] def mixed (L : Letters J (Op H)) (X : Finset J) (x : Op H) : Prop :=
  ∃ e o, Word L X false e ∧ Word L X true o ∧ x = e+o

omit [CompleteSpace H] in
theorem mixed.widen (w : mixed L X x) (h : X ⊆ Y) : mixed L Y x := by
  obtain ⟨e,o,a,b,rfl⟩ := w; exact ⟨_,_,a.widen h,b.widen h,rfl⟩

omit [CompleteSpace H] in
theorem mixed.sum {I : Type*} (t : Finset I) (v : I → Op H) (w : ∀ i ∈ t, mixed L X (v i)) :
    mixed L X (∑ i ∈ t, v i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨0,0,.zero _,.zero _,(zero_add _).symm⟩
  | @insert i t ne ih =>
    obtain ⟨e,o,a,b,q⟩ := w i (Finset.mem_insert_self _ _)
    obtain ⟨f,u,c,d,r⟩ := ih fun j hj => w j (Finset.mem_insert_of_mem hj)
    exact ⟨_,_,a.add c,b.add d,by rw [Finset.sum_insert ne,q,r,add_add_add_comm]⟩

@[expose] noncomputable def parityPart (s : Op H) (p : Bool) (x : Op H) :=
  (1/2:ℝ) • (x + if p then -(s*x*star s) else s*x*star s)

theorem parityPart_sub (s : Op H) (p : Bool) (x y : Op H) :
    parityPart s p (x-y) = parityPart s p x - parityPart s p y := by
  unfold parityPart; rw [mul_sub,sub_mul,← smul_sub]; split <;> congr 1 <;> abel

theorem parityPart_bound [Nontrivial H] (u : s ∈ unitary (Op H)) (p : Bool) (x : Op H) :
    ‖parityPart s p x‖ ≤ ‖x‖ := by
  rw [parityPart,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans
  have a : ‖if p then -(s*x*star s) else s*x*star s‖ ≤ ‖x‖ := by
    split; rw [norm_neg]; exact Amp.rotate_le u x; exact Amp.rotate_le u x
  linarith only [a]

theorem parityPart_fixed (u : s ∈ unitary (Op H)) (w : Swap true p s x) :
    parityPart s p x = x := by
  unfold Swap at w; rw [parityPart,w]
  cases p <;> simp only [Bool.true_and,Bool.false_eq_true,ite_true,ite_false,neg_mul,mul_assoc,u.2,
    mul_one,neg_neg,← two_smul ℝ,smul_smul] <;> norm_num

theorem parityPart_word (u : s ∈ unitary (Op H))
    (sign : ∀ ⦃Y q z⦄, Word L Y q z → Swap true q s z) (p : Bool) (m : mixed L X x) :
    Word L X p (parityPart s p x) := by
  obtain ⟨e,o,a,b,rfl⟩ := m
  have f : s*e = e*s := sign a
  have g : s*o = -(o*s) := sign b
  rw [parityPart,mul_add,f,g,add_mul,neg_mul,mul_assoc,mul_assoc,u.2,mul_one,mul_one]
  cases p
  · rw [ite_eq_right Bool.false_ne_true,show e+o+(e+ -o) = e+e by abel,← two_smul ℝ,smul_smul]
    norm_num; exact a
  · rw [ite_eq_left rfl,show e+o+ -(e+ -o) = o+o by abel,← two_smul ℝ,smul_smul]
    norm_num; exact b

#print axioms parityPart_fixed
#print axioms parityPart_word
#print axioms parityPart_bound
end CAR
end RTwo
