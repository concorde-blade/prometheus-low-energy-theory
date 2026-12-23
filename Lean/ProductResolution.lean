module

public import SiteBasis

public section
namespace RTwo
namespace Product
open Spin Function
variable {J A : Type*} {D : J → Type*} [NormedRing A]
  (L : ∀ j : J, D j → A)

@[expose] def fold (js : List J) (x : Config D) := (js.map (fun j => L j (x j))).prod

theorem empty (x : Config D) : fold L [] x = 1 := rfl

theorem cons (i : J) (js : List J) (x : Config D) : fold L (i::js) x = L i (x i)*fold L js x := by
  rw [fold,List.map_cons,List.prod_cons]; rfl

theorem fold_unchanged [DecidableEq J] {i : J} {js : List J} (h : i ∉ js) (x : Config D) (v : D i) :
    fold L js (update x i v) = fold L js x := by
  unfold fold; congr 1; apply List.map_congr_left; intro j hj
  rw [update_of_ne (show j ≠ i from fun e => h (e ▸ hj))]

theorem fold_fixed (x : Config D) (Y : A) (h : ∀ i, L i (x i)*Y = Y) (js : List J) :
    fold L js x * Y = Y := by
  induction js with
  | nil => rw [empty,one_mul]
  | cons i js ih => rw [cons,mul_assoc,ih,h]

variable [∀ i, Fintype (D i)]

/-- This spanning argument needs no commutation. Remove one label by
varying that coordinate only and summing its resolution of the identity. -/
theorem fold_detect [DecidableEq J] (one : ∀ j, ∑ a, L j a = 1) (x₀ : Config D) {js : List J}
    (nd : js.Nodup) (Y : A) (kill : ∀ x, fold L js x * Y = 0) : Y = 0 := by
  induction js with
  | nil => simpa only [empty,one_mul] using kill x₀
  | cons i js ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    apply ih tail; intro x
    have h (v : D i) : L i v * (fold L js x * Y) = 0 := by
      have a := kill (update x i v)
      rw [cons,update_self,fold_unchanged L absent,mul_assoc] at a; exact a
    calc
      _ = (∑ a, L i a) * (fold L js x * Y) := by rw [one,one_mul]
      _ = 0 := by rw [Finset.sum_mul]; exact Finset.sum_eq_zero (fun a _ => h a)

variable [StarRing A] (sp : ∀ i, Resolution (L i))
  (far : ∀ i j, i ≠ j → ∀ u v, Commute (L i u) (L j v))

include sp far in
theorem local_comm (i j : J) (u : D i) (v : D j) : Commute (L i u) (L j v) := by
  by_cases h : i = j
  · subst j; by_cases a : u = v
    · subst v; exact Commute.refl _
    · exact ((sp i).orth _ _ a).trans ((sp i).orth _ _ (Ne.symm a)).symm
  · exact far i j h u v

include sp far in
theorem fold_comm (i : J) (u : D i) (js : List J) (x : Config D) : Commute (L i u) (fold L js x) := by
  apply Commute.list_prod_right; intro y hy
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy; exact local_comm L sp far _ _ _ _

include sp far in
theorem fold_self (js : List J) (x : Config D) : star (fold L js x) = fold L js x := by
  induction js with
  | nil => rw [empty,star_one]
  | cons i js ih => rw [cons,star_mul,ih,(sp i).adj,(fold_comm L sp far i (x i) js x).eq]

include sp far in
theorem fold_hit (x : Config D) {js : List J} {i : J} (hi : i ∈ js) :
    L i (x i) * fold L js x = fold L js x := by
  induction js with
  | nil => simp at hi
  | cons j js ih =>
    rw [cons]; rcases List.mem_cons.mp hi with rfl | h
    · rw [← mul_assoc,(sp i).proj]
    · rw [← mul_assoc,(local_comm L sp far i j _ _).eq,mul_assoc,ih h]

variable [Fintype J]

@[expose] noncomputable def cell (x : Config D) := fold L Finset.univ.toList x

include sp far in
theorem cell_hit (i : J) (x : Config D) : L i (x i) * cell L x = cell L x :=
  fold_hit L sp far x (by simp)

include sp far in
theorem cell_orth (x y : Config D) (hne : x ≠ y) : cell L x * cell L y = 0 := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp hne
  have a : cell L x * L i (x i) = cell L x :=
    (fold_comm L sp far i (x i) _ x).symm.eq.trans (cell_hit L sp far i x)
  rw [← a,← cell_hit L sp far i y,mul_assoc,← mul_assoc (L i (x i)),(sp i).orth _ _ h,zero_mul,mul_zero]

include sp far in
theorem joint [DecidableEq J] (x₀ : Config D) : Resolution (cell L) := by
  have id (x : Config D) : cell L x * cell L x = cell L x :=
    fold_fixed L x (cell L x) (fun i => cell_hit L sp far i x) _
  refine ⟨?_,fold_self L sp far _,id,cell_orth L sp far⟩
  apply sub_eq_zero.mp
  apply fold_detect L (fun i => (sp i).full) x₀ Finset.univ.nodup_toList
  intro x; change cell L x * (_-_) = 0
  rw [mul_sub,Finset.mul_sum,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
    (fun _ _ h => cell_orth L sp far x _ h.symm),id,mul_one,sub_self]

#print axioms fold_detect
#print axioms cell_orth
#print axioms joint
end Product
end RTwo
