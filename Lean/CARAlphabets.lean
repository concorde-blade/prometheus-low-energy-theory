module

public import CARSeparate

public section
namespace RTwo
namespace CAR
open Symm ROne
variable {J A : Type*} [Ring A] [Algebra ℂ A] {L R : Letters J A}
  {X : Finset J} {p : Bool} {x : A}

@[expose] def Expands (L R : Letters J A) := ∀ ⦃i p x⦄, L i p x → Word R {i} p x

theorem Word.expand (h : Word L X p x) (e : Expands L R) : Word R X p x := by
  induction h with
  | zero => exact .zero _
  | one => exact .one
  | atom a b => exact (e b).widen (Finset.singleton_subset_iff.mpr a)
  | add _ _ u v => exact .add u v
  | mul _ _ u v => exact .mul u v
  | scale z _ u => exact .scale z u

theorem Word.sum {I : Type*} (s : Finset I) (F : I → A) (m : ∀ i ∈ s, Word L X p (F i)) :
    Word L X p (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]; exact (m i (Finset.mem_insert_self _ _)).add (ih fun j hj => m j (Finset.mem_insert_of_mem hj))

theorem equal_net (f : Expands L R) (g : Expands R L) : even L = even R := by
  funext X; ext x; exact ⟨fun m => (even_iff.mp m).expand f,fun m => (even_iff.mp m).expand g⟩

theorem honors_mono [StarRing A] (f : Expands L R) (g : Expands R L)
    (u : x ∈ unitary A) (h : Honors L x) : Honors R x := fun _ _ _ a => ((g a).transport u h).expand f

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S T : Letters J (Op H)}

theorem equal_group (f : Expands S T) (g : Expands T S) (h : J → Op H) (V : Finset J → Op H) :
    group S h V = group T h V := by
  ext x; exact ⟨fun m => ⟨m.1,m.2.1,honors_mono f g m.2.1 m.2.2⟩,
    fun m => ⟨m.1,m.2.1,honors_mono g f m.2.1 m.2.2⟩⟩

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem sign_entries (ε : D → Bool) (M : Matrix D D ℂ)
    (h : Swap true p (Matrix.diagonal (fun a => (signValue (ε a) : ℂ))) M)
    (a b : D) (ne : p ≠ (ε a ^^ ε b)) : M a b = 0 := by
  have e := congrArg (fun X : Matrix D D ℂ => X a b) h
  cases p <;> cases ha : ε a <;> cases hb : ε b <;>
    simp [ha,hb,Matrix.diagonal_mul,Matrix.mul_diagonal,signValue,neg_eq_self] at ne e ⊢
  all_goals first | exact e | exact neg_eq_self.mp e.symm

theorem matrix_letters (M : Matrix D D ℂ) : M = ∑ a, ∑ b, M a b • Matrix.single a b 1 := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [Matrix.smul_single,smul_eq_mul,mul_one]

#print axioms equal_group
#print axioms sign_entries
#print axioms matrix_letters
end CAR
end RTwo
