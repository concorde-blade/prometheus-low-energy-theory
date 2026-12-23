module

public import LocalVacuum

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne ImageUnits Stats
variable {J H : Type*} {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  (sep : OffSite φ) {S : Finset J} {B : Op H} {x : Pattern E}
include sep

theorem hit_reverse {i : J} (hi : i ∈ S) :
    corner (bad φ E) S*(1-bad φ E i) = corner (bad φ E) S := by
  have h := congrArg star (corner_hit φ E sep hi)
  rwa [star_mul,(vacuum_proj φ E sep S).1,(free_proj φ E i).1] at h

theorem commute_outside {j : J} (hj : j ∉ S) (o : Outcome E j) (a : Slot E j o) :
    Commute (replace φ E j o a) (corner (bad φ E) S) := by
  apply Commute.list_prod_right; intro Y hY
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hY
  have ne : i ≠ j := fun e => hj (e ▸ Finset.mem_toList.mp hi)
  exact (sector_outside φ E sep ne none o a).symm

theorem outside_sandwich (h : remote φ E S B) (hx : clean E S x) (j : J) (a : Slot E j (x j)) :
    let P := corner (bad φ E) S
    Commute (replace φ E j (x j) a) (P*B*P) := by
  by_cases hj : j ∈ S
  · have z : replace φ E j (x j) a = 1-bad φ E j := by
      have f (o : Outcome E j) (s : Slot E j o) (e : o = none) : replace φ E j o s = 1-bad φ E j := by
        subst o; rfl
      exact f _ _ (hx j hj)
    dsimp only; rw [z]; unfold Commute SemiconjBy
    rw [← mul_assoc,← mul_assoc,corner_hit φ E sep hj,mul_assoc _ (corner _ _),hit_reverse φ E sep hj]
  · have c := commute_outside φ E sep hj (x j) a
    exact (c.mul_right (h j hj _ _)).mul_right c

variable [Fintype J] [DecidableEq J]

theorem full_inside (S : Finset J) :
    corner (bad φ E) Finset.univ * corner (bad φ E) S = corner (bad φ E) Finset.univ :=
  event_clean φ E sep (x:=fun _ => none) (fun _ _ => rfl)

theorem local_range (good : ∀ j, ∃ a, E j a = 0) (nn : ∀ j a, 0 ≤ E j a)
    (S : Finset J) (x : Pattern E) (a : Copies E x) :
    corner (bad φ E) S * string φ E x a = string φ E x a := by
  have p := kernel_corner φ E sep
  have v := kraus_range (reset_kraus φ E sep good nn) p.1 p.2 x a
  have h := congrArg star (full_inside φ E sep S)
  rw [star_mul,p.1,(vacuum_proj φ E sep S).1] at h
  conv_lhs => rhs; rw [← v]
  rw [← mul_assoc,h,v]

/-- Off-support operators are not reordered amongst themselves. In a
clean outcome every on-support factor fixes the local vacuum corner. -/
theorem intertwine_clean (h : remote φ E S B) (hx : clean E S x) (a : Copies E x) :
    string φ E x a * B * corner (bad φ E) S = corner (bad φ E) S * B * string φ E x a := by
  let P := corner (bad φ E) S
  have c (A : Op H) (ok : remote φ E S A) : Commute (string φ E x a) (P*A*P) := by
    apply Commute.list_prod_left; intro T ht
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    exact outside_sandwich φ E sep ok hx _ _
  have q := (c 1 (fun _ _ _ _ => Commute.one_right _)).eq
  have pp : P*P = P := (vacuum_proj φ E sep S).2
  have vp : string φ E x a*P = string φ E x a := branch_clean φ E sep hx a
  rw [mul_one,pp,vp] at q
  have v := (c B h).eq
  rwa [← mul_assoc,← mul_assoc,vp,mul_assoc _ P (string φ E x a),← q] at v

#print axioms outside_sandwich
#print axioms local_range
#print axioms intertwine_clean
end SiteReset
end RTwo
