module

public import LiteralNet

public section
namespace RTwo
namespace Chrono
open Set Filter Topology
variable {B : Type*} {D E : ℝ → B} {xs ys : List B} {a : ℝ}

theorem split_cells : cells D a (xs++ys) ↔ cells D a xs ∧ cells D (a+xs.length) ys := by
  induction xs generalizing a with
  | nil => simp [cells]
  | cons e x ih =>
    rw [List.cons_append,cells,cells,ih,cell_end,and_assoc]

theorem agree_cells (p : cells D a xs) (q : cells E a xs) : EqOn D E (Ioc a (a+xs.length)) := by
  induction xs generalizing a with
  | nil => simp
  | cons e x ih =>
    rw [cells] at p q; rw [cell_end]; intro t ht
    by_cases h : t ≤ a+1
    · exact (p.1 t ⟨ht.1,h⟩).trans (q.1 t ⟨ht.1,h⟩).symm
    exact ih p.2 q.2 ⟨not_le.mp h,ht.2⟩

theorem change_cells (p : cells D a xs) (e : EqOn D E (Ioc a (a+xs.length))) : cells E a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons F x ih =>
    rw [cells] at p ⊢; rw [cell_end] at e
    have r := le_add_of_nonneg_right (a:=a+1) (Nat.cast_nonneg (α:=ℝ) x.length)
    exact ⟨fun t ht => (e ⟨ht.1,ht.2.trans r⟩).symm.trans (p.1 t ht),
      ih p.2 (fun _ ht => e ⟨lt_trans (by linarith) ht.1,ht.2⟩)⟩

open Symm
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (G : Islands J) (x₀ : List (Finset J → Op H)) (R : ℕ → ℕ) (Y : ℕ → J → Op H)

theorem train_length (n : ℕ) : (train G x₀ R Y n).length = x₀.length+n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [train,List.length_append,ih,List.length_singleton,Nat.add_assoc]

theorem horizon : Tendsto (fun n => (0:ℝ)+(train G x₀ R Y n).length) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro n; rw [train_length,Nat.cast_add,zero_add]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem common_cells : ∃ F : ℝ → Finset J → Op H, ∀ n, cells F 0 (train G x₀ R Y n) := by
  let X := train G x₀ R Y
  choose F q _ using fun n => lay (X n) 0 (fun _ => 0)
  have pre {k n : ℕ} (h : k ≤ n) : cells (F n) 0 (X k) := by
    have u (D : ℝ → Finset J → Op H) (j) (l : k ≤ j) : cells D 0 (X j) → cells D 0 (X k) := by
      induction j,l using Nat.le_induction with
      | base => exact id
      | succ j _ ih => intro m; rw [show X (j+1) = X j ++ [stationed G (R j) (Y j)] by rfl] at m
                       exact ih (split_cells.mp m).1
    exact u _ n h (q n)
  choose idx late using fun t : ℝ => ((horizon G x₀ R Y).eventually (eventually_ge_atTop t)).exists
  refine ⟨fun t => F (idx t) t,fun n => change_cells (q n) ?_⟩
  intro t ht
  rcases le_total n (idx t) with h|h
  · exact agree_cells (q n) (pre h) ht
  · exact agree_cells (pre h) (q (idx t)) ⟨ht.1,late t⟩

#print axioms common_cells
end Chrono
end RTwo
