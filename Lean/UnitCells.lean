module

public import PieceGraded

public section
namespace RTwo
namespace Chrono
open Set Drive Filter Topology intervalIntegral
variable {B : Type*} {D : ℝ → B} {a : ℝ} {xs : List B}

/-- A list in chronological order, with one unit of time for each field. -/
@[expose] def cells (D : ℝ → B) : ℝ → List B → Prop
  | _, [] => True
  | a, e::ys => (∀ t ∈ Ioc a (a+1), D t = e) ∧ cells D (a+1) ys

theorem lay (xs : List B) (a : ℝ) (seed : ℝ → B) :
    ∃ D, cells D a xs ∧ ∀ t ≤ a, D t = seed t := by
  induction xs generalizing a seed with
  | nil => exact ⟨seed,trivial,fun _ _ => rfl⟩
  | cons e ys ih =>
    obtain ⟨D,q,h⟩ := ih (a+1) (fun t => if t ≤ a then seed t else e)
    exact ⟨D,⟨fun t ht => (h t ht.2).trans (ite_eq_right (not_le.mpr ht.1)),q⟩,
      fun t ht => (h t (by linarith)).trans (ite_eq_left ht)⟩

theorem cell_end (a : ℝ) (e : B) (ys : List B) : a+((e::ys).length:ℝ) = a+1+ys.length := by
  rw [List.length_cons,Nat.cast_add,Nat.cast_one]; ring

theorem from_cell (h : cells D a xs) (t : ℝ) (ht : t ∈ Ioc a (a+xs.length)) : D t ∈ xs := by
  induction xs generalizing a with
  | nil => simp at ht
  | cons e ys ih =>
    rw [cells] at h; rw [cell_end] at ht
    by_cases q : t ≤ a+1
    · exact List.mem_cons.mpr (Or.inl (h.1 t ⟨ht.1,q⟩))
    · exact List.mem_cons.mpr (Or.inr (ih h.2 ⟨not_le.mp q,ht.2⟩))

variable [NormedAddCommGroup B]

theorem constant_cell {e : B} (h : ∀ t ∈ Ioc a (a+1), D t = e) : Pieces D a (a+1) :=
  .part (by linarith) (fun _ => e) continuousOn_const (fun t ht => (h t ⟨ht.1,ht.2.le⟩).symm)

theorem cell_pieces (h : cells D a xs) : Pieces D a (a+xs.length) := by
  induction xs generalizing a with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,add_zero]
    exact .part le_rfl (fun _ => 0) continuousOn_const (by simp)
  | cons e ys ih =>
    rw [cells] at h; rw [cell_end]; exact (constant_cell h.1).join (ih h.2)

theorem integrate_cells (h : cells D a xs) {p : B → ℝ} (cont : Continuous p) :
    (∫ t in a..(a+xs.length), p (D t)) = (xs.map p).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons e ys ih =>
    rw [cells] at h
    have l := constant_cell h.1
    have u := integrable (map_pieces l cont)
    have v := integrable (map_pieces (cell_pieces h.2) cont)
    have w := fundamental l (X:=fun t => t*p e) (by fun_prop)
      (fun t ht _ => by
        rw [h.1 t ⟨ht.1,ht.2.le⟩]; simpa using (hasDerivAt_id' t).mul_const (p e)) u
    rw [cell_end,← integral_add_adjacent_intervals u v,ih h.2,w,List.map_cons,List.sum_cons]; ring

#print axioms integrate_cells
end Chrono
end RTwo
