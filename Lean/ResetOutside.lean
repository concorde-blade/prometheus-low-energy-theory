module

public import ResetSite

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne ImageUnits
variable {J H : Type*} {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  (sep : OffSite φ)

include sep in
theorem diagonal_outside {i j : J} (ne : i ≠ j) (z : D i) (o : Outcome E j) (a : Slot E j o) :
    Commute (proj (φ i) z) (replace φ E j o a) := by
  cases o with
  | none =>
    rw [replace,bad,flag_sum]
    apply (Commute.one_right _).sub_right
    exact Commute.sum_right _ _ _ (fun u _ => sep i j ne z u.val u.val)
  | some u => exact sep i j ne z (show KernelLabel E j from a).val u.val

include sep in
theorem sector_outside {i j : J} (ne : i ≠ j) (y : Outcome E i) (o : Outcome E j) (a : Slot E j o) :
    Commute (sector φ E i y) (replace φ E j o a) := by
  cases y with
  | none =>
    rw [sector,bad,flag_sum]; apply (Commute.one_left _).sub_left
    exact Commute.sum_left _ _ _ (fun u _ => diagonal_outside φ E sep ne u.val o a)
  | some u => exact diagonal_outside φ E sep ne u.val o a

include sep in
theorem final_outside {i j : J} (ne : i ≠ j) (y : Outcome E i) (s : Slot E i y)
    (o : Outcome E j) (a : Slot E j o) :
    Commute (replace φ E i y s * star (replace φ E i y s)) (replace φ E j o a) := by
  cases y with
  | none =>
    rw [replace,(free_proj φ E i).1,(free_proj φ E i).2]
    exact sector_outside φ E sep ne none o a
  | some u =>
    simp only [replace,entry_adj,entry_mul]
    exact diagonal_outside φ E sep ne (show KernelLabel E i from s).val o a

variable [Fintype J] [DecidableEq J]

@[expose] noncomputable def event (x : Pattern E) :=
  (Finset.univ.toList.map (fun j => sector φ E j (x j))).prod
@[expose] noncomputable def string (x : Pattern E) (a : Copies E x) :=
  (Finset.univ.toList.map (fun j => replace φ E j (x j) (a j))).prod

omit [DecidableEq J] in include sep in
theorem string_start (x : Pattern E) (a : Copies E x) :
    star (string φ E x a) * string φ E x a = event φ E x := by
  unfold string event
  rw [square_initial _ _ (Finset.nodup_toList (Finset.univ : Finset J))]
  · simp only [start]
  · intro i j ne; rw [start]; exact sector_outside φ E sep ne _ _ _

include sep in
theorem string_finish (good : ∀ j, ∃ z, E j z = 0) (nn : ∀ j a, 0 ≤ E j a) (x : Pattern E) :
    (∑ a, string φ E x a * star (string φ E x a)) = corner (bad φ E) Finset.univ := by
  let f := fun (i : J) (z : Slot E i (x i)) => replace φ E i (x i) z * star (replace φ E i (x i) z)
  have id (a : Copies E x) : string φ E x a * star (string φ E x a) =
      (Finset.univ.toList.map fun i => f i (a i)).prod :=
    square_final (fun j => replace φ E j (x j) (a j))
      (fun _ _ ne => final_outside φ E sep ne _ _ _ _) (Finset.nodup_toList (Finset.univ : Finset J))
  simp_rw [id]
  rw [ordered_strings f (fun i => sample E good i (x i)) (Finset.nodup_toList (Finset.univ : Finset J)) (by simp)]
  simp only [f,finish φ E nn,corner]

#print axioms sector_outside
#print axioms string_start
#print axioms string_finish
end SiteReset
end RTwo
