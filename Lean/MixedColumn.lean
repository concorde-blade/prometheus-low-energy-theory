module

public import TransportPhysical
public import CARActions

public section
namespace RTwo
namespace Columns
open CAR ROne Symm
variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {L : Letters J (Op H)} {s u x e o : Op H} {X : Finset J}

theorem extract_even (us : s ∈ unitary (Op H))
    (sign : ∀ ⦃Y p z⦄, Word L Y p z → Swap true p s z)
    (a : Word L X false e) (b : Word L X true o) : parityPart s false (e+o) = e := by
  have f : s*e = e*s := sign a
  have g : s*o = -(o*s) := sign b
  rw [parityPart,ite_eq_right Bool.false_ne_true,mul_add,f,g,add_mul,neg_mul,mul_assoc,mul_assoc,
    us.2,mul_one,mul_one,show e+o+(e+ -o) = e+e by abel,← two_smul ℝ,smul_smul]
  norm_num

/-- A symmetry need not commute with the total parity matrix. Its action
on words suffices to preserve the even part of each mixed layer. -/
theorem extract_symmetry (us : s ∈ unitary (Op H))
    (sign : ∀ ⦃Y p z⦄, Word L Y p z → Swap true p s z) (w : mixed L X x)
    (v : u ∈ unitary (Op H)) (sym : Honors L u) (h : Commute u x) :
    Commute u (parityPart s false x) := by
  obtain ⟨e,o,a,b,rfl⟩ := w
  have f := extract_even us sign (Word.transport v sym a) (Word.transport v sym b)
  rw [← add_mul,← mul_add,h.eq,mul_assoc,v.2,mul_one] at f
  change u * parityPart s false (e+o) = parityPart s false (e+o) * u
  rw [extract_even us sign a b] at f ⊢
  simpa only [mul_assoc,v.1,mul_one] using congrArg (fun y => y*u) f.symm

/-- No parity condition on individual members of the common series. -/
@[expose] def mixedSeries [Fintype J] (D : Islands J) (L : Letters J (Op H)) (Γ : Set (Op H))
    (Y : J → Op H) (c θ : ℝ) : Prop := ∀ i, ∃ Z : ℕ → Op H,
  HasSum Z (Y i) ∧ Summable (fun r => ‖Z r‖) ∧
  (∀ r, mixed L (D.disk i r) (Z r) ∧ ∀ S ∈ Γ, Commute S (Z r)) ∧
  ∀ k : ℕ, (∑' t, ‖Z (t+k)‖) ≤ θ * Real.exp (-(c*Real.sqrt k))

variable [Fintype J] [Nontrivial H] {D : Islands J} {Γ : Set (Op H)} {Y : J → Op H} {c θ : ℝ}

theorem extract_series (us : s ∈ unitary (Op H))
    (sign : ∀ ⦃Z p z⦄, Word L Z p z → Swap true p s z)
    (sym : ∀ u ∈ Γ, u ∈ unitary (Op H) ∧ Honors L u)
    (ev : ∀ i, Commute s (Y i)) (w : mixedSeries D L Γ Y c θ) :
    series D (even L) Γ Y c θ := by
  intro i
  obtain ⟨Z,h,sm,m,t⟩ := w i
  have b (r : ℕ) := parityPart_bound us false (Z r)
  have sum := Summable.of_nonneg_of_le (fun r => norm_nonneg _) b sm
  refine ⟨fun r => parityPart s false (Z r),?_,sum,?_,?_⟩
  · have z : HasSum (fun r => parityPart s false (Z r)) (parityPart s false (Y i)) := by
      simp only [parityPart,Bool.false_eq_true,ite_false]
      exact (h.add ((h.mul_left s).mul_right (star s))).const_smul (1/2:ℝ)
    rw [parityPart_fixed (p:=false) us (ev i).eq] at z; exact z
  · intro r
    exact ⟨parityPart_word us sign false (m r).1,fun u a =>
      extract_symmetry us sign (m r).1 (sym u a).1 (sym u a).2 ((m r).2 u a)⟩
  · intro k
    exact (((summable_nat_add_iff k).mpr sum).tsum_le_tsum (fun n => b (n+k))
      ((summable_nat_add_iff k).mpr sm)).trans (t k)

#print axioms extract_even
#print axioms extract_symmetry
#print axioms extract_series
end Columns
end RTwo
