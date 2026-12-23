module

public import SpinReset

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne ImageUnits Stats
variable {J H : Type*} {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  (sep : OffSite φ) {S : Finset J}

@[expose] def clean (S : Finset J) (x : Pattern E) : Prop := ∀ j ∈ S, x j = none

/-- The sole off-support condition on an interaction term. -/
@[expose] def remote (S : Finset J) (B : Op H) : Prop :=
  ∀ j ∉ S, ∀ o a, Commute (replace φ E j o a) B

include sep

theorem corner_hit {i : J} (hi : i ∈ S) :
    (1-bad φ E i)*corner (bad φ E) S = corner (bad φ E) S :=
  Product.fold_hit (sector φ E) (measurements φ E) (split_comm φ E sep) (fun _ => none)
    (i:=i) (js:=S.toList) (by simpa using hi)

theorem vacuum_proj (S : Finset J) :
    star (corner (bad φ E) S) = corner (bad φ E) S ∧
      corner (bad φ E) S * corner (bad φ E) S = corner (bad φ E) S := by
  refine ⟨Product.fold_self (sector φ E) (measurements φ E) (split_comm φ E sep) S.toList (fun _ => none),?_⟩
  let P := corner (bad φ E) S
  have f (js : List J) (sub : ∀ i ∈ js, i ∈ S) : (js.map fun i => 1-bad φ E i).prod * P = P := by
    induction js with
    | nil => rw [List.map_nil,List.prod_nil,one_mul]
    | cons i js ih =>
      rw [List.map_cons,List.prod_cons,mul_assoc,ih (fun j h => sub j (List.mem_cons_of_mem _ h))]
      exact corner_hit φ E sep (sub i List.mem_cons_self)
  exact f S.toList (by simp)

variable [DecidableEq J] [Fintype J]

theorem event_clean {x : Pattern E} (hx : clean E S x) :
    event φ E x * corner (bad φ E) S = event φ E x := by
  have h (j : J) (hj : j ∈ S) : (1-bad φ E j)*event φ E x = event φ E x := by
    have a := event_hit φ E sep x j; rw [hx j hj] at a; exact a
  have v (js : List J) (sub : ∀ j ∈ js, j ∈ S) :
      (js.map fun j => 1-bad φ E j).prod * event φ E x = event φ E x := by
    induction js with
    | nil => rw [List.map_nil,List.prod_nil,one_mul]
    | cons i js ih =>
      rw [List.map_cons,List.prod_cons,mul_assoc,ih (fun j a => sub j (List.mem_cons_of_mem _ a))]
      exact h i (sub i List.mem_cons_self)
  have e : corner (bad φ E) S * event φ E x = event φ E x := v S.toList (by simp)
  have k := congrArg star e
  rwa [star_mul,(vacuum_proj φ E sep S).1,(event_resolution φ E sep).adj] at k

theorem event_touched {x : Pattern E} (hx : ¬clean E S x) : event φ E x * corner (bad φ E) S = 0 := by
  unfold clean at hx; push Not at hx
  obtain ⟨j,hj,ne⟩ := hx
  have a := congrArg star (event_hit φ E sep x j)
  rw [star_mul,(event_resolution φ E sep).adj,(measurements φ E j).adj] at a
  conv_lhs => lhs; rw [← a]
  have h : sector φ E j none * corner (bad φ E) S = corner (bad φ E) S := corner_hit φ E sep hj
  conv_lhs => rhs; rw [← h]
  rw [← mul_assoc,mul_assoc (event φ E x),(measurements φ E j).orth _ _ ne,mul_zero,zero_mul]

theorem branch_clean {x : Pattern E} (hx : clean E S x) (a : Copies E x) :
    string φ E x a * corner (bad φ E) S = string φ E x a := by
  have e := partial_start (string_start φ E sep x a) ((event_resolution φ E sep).proj x)
  conv_lhs => lhs; rw [← e]
  rw [mul_assoc,event_clean φ E sep hx,e]

theorem branch_touched {x : Pattern E} (hx : ¬clean E S x) (a : Copies E x) :
    string φ E x a * corner (bad φ E) S = 0 := by
  have e := partial_start (string_start φ E sep x a) ((event_resolution φ E sep).proj x)
  conv_lhs => lhs; rw [← e]
  rw [mul_assoc,event_touched φ E sep hx,mul_zero]

#print axioms vacuum_proj
#print axioms branch_clean
#print axioms branch_touched
end SiteReset
end RTwo
