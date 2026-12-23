module

public import ResetStrings

public section
namespace RTwo
namespace Mixing
open Symm Spin
variable {J A : Type*} [Ring A] [StarRing A]

/-- Initial squares and final squares are treated separately. Each square
may commute with a disjoint factor even when the factors anticommute. -/
theorem square_initial (R : J → A) (sep : ∀ i j, i ≠ j → Commute (star (R i)*R i) (R j))
    {js : List J} (nd : js.Nodup) :
    star (js.map R).prod * (js.map R).prod = (js.map fun i => star (R i)*R i).prod := by
  induction js with
  | nil => simp
  | cons i js ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    have h : Commute (star (R i)*R i) (js.map R).prod := by
      apply Commute.list_prod_right; intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      exact sep i j (fun e => absent (e.symm ▸ hj))
    have k : Commute (star (js.map R).prod) (star (R i)*R i) := by
      simpa only [Commute,SemiconjBy,star_mul,star_star] using congrArg star h.eq
    rw [List.map_cons,List.prod_cons,star_mul,List.map_cons,List.prod_cons,← mul_assoc,
      mul_assoc _ (star (R i)) (R i),k.eq,mul_assoc,ih tail]

theorem square_final (R : J → A) (sep : ∀ i j, i ≠ j → Commute (R i*star (R i)) (R j))
    {js : List J} (nd : js.Nodup) :
    (js.map R).prod * star (js.map R).prod = (js.map fun i => R i*star (R i)).prod := by
  induction js with
  | nil => simp
  | cons i js ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    have k : Commute (js.map (fun j => R j*star (R j))).prod (star (R i)) := by
      apply Commute.list_prod_left; intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      simpa only [Commute,SemiconjBy,star_mul,star_star] using congrArg star (sep j i (fun e => absent (e ▸ hj))).symm.eq
    rw [List.map_cons,List.prod_cons,star_mul,List.map_cons,List.prod_cons,← mul_assoc,
      mul_assoc (R i) _ (star _),ih tail,mul_assoc,k.eq,← mul_assoc]

#print axioms square_initial
#print axioms square_final
end Mixing
end RTwo
