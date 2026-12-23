module

public import ResetLower

public section
namespace RTwo
namespace Mixing
open Function Spin
variable {J A : Type*} [DecidableEq J] [Fintype J] {D : J → Type*} [∀ j, Fintype (D j)]

/-- Exchange an independent label with the i-th component of the string. -/
@[expose] def swapLabel (i : J) : Config D × D i ≃ Config D × D i :=
  let f := fun y : Config D × D i => (update y.1 i y.2,y.1 i)
  have h : LeftInverse f f := by intro y; simp only [f,update_self,update_idem,update_eq_self]
  ⟨f,f,h,h⟩

theorem reaverage [AddCommMonoid A] [Module ℝ A] (i : J) (f : Config D → A) :
    (Fintype.card (D i):ℝ) • ∑ y, f y = ∑ y, ∑ a : D i, f (update y i a) := by
  have q := Fintype.sum_equiv (swapLabel (D:=D) i)
    (fun y => f (update y.1 i y.2)) (fun y => f y.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at q
  rw [q]; simp only [Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul,Finset.smul_sum]

variable [Ring A] [Algebra ℝ A] (F : ∀ j, D j → A)

omit [Fintype J] [Algebra ℝ A] [∀ j, Fintype (D j)] in
theorem outside_update {i : J} {js : List J} (absent : i ∉ js) (y : Config D) (a : D i) :
    (js.map (fun j => F j (update y i a j))).prod = (js.map (fun j => F j (y j))).prod := by
  congr 1; apply List.map_congr_left; intro j hj
  rw [update_of_ne (show j ≠ i from fun e => absent (e ▸ hj))]

theorem one_string_step {i : J} {js : List J} (absent : i ∉ js) :
    (Fintype.card (D i):ℝ) • (∑ y : Config D, ((i::js).map fun j => F j (y j)).prod) =
    (∑ a, F i a) * (∑ y : Config D, (js.map fun j => F j (y j)).prod) := by
  rw [reaverage,Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
  simp only [List.map_cons,List.prod_cons,update_self,outside_update F absent,Finset.sum_mul]

theorem partial_strings {js : List J} (nd : js.Nodup) :
    (∏ i ∈ js.toFinset, (Fintype.card (D i):ℝ)) • (∑ y : Config D, (js.map fun j => F j (y j)).prod) =
    (Fintype.card (Config D):ℝ) • (js.map fun j => ∑ a, F j a).prod := by
  induction js with
  | nil => simp only [List.toFinset_nil,Finset.prod_empty,one_smul,List.map_nil,List.prod_nil,
      Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
  | cons i js ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,Finset.prod_insert (by simpa using absent),mul_comm,mul_smul,
      one_string_step F absent,← mul_smul_comm,ih tail,mul_smul_comm,List.map_cons,List.prod_cons]

/-- Product-of-sums for *noncommuting* linear maps or matrices in a fixed
order. No interchange of operators at disjoint sites is used. -/
theorem ordered_strings (sample : Config D) {js : List J} (nd : js.Nodup) (full : ∀ i, i ∈ js) :
    (∑ y : Config D, (js.map fun j => F j (y j)).prod) = (js.map fun j => ∑ a, F j a).prod := by
  have nz : (Fintype.card (Config D):ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty (Config D) from ⟨sample⟩)).ne'
  apply smul_right_injective A nz
  have eq := partial_strings F nd
  rw [show js.toFinset = Finset.univ by ext j; simp [full],← Nat.cast_prod,← Fintype.card_pi] at eq
  exact eq

#print axioms reaverage
#print axioms partial_strings
#print axioms ordered_strings
end Mixing
end RTwo
