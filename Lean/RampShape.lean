module

public import SchurLimit

public section
namespace RTwo
namespace Ramp

/-- C¹ switch. We need only two applications of the very same divided
 difference multiplier, not differentiability of a measured function. -/
@[expose] def inside (x : ℝ) := 0 < x ∧ x < 1
noncomputable instance (x : ℝ) : Decidable (inside x) := inferInstanceAs (Decidable (0 < x ∧ x < 1))
@[expose] noncomputable def cubic (x : ℝ) := x^2 * (3 - 2*x)
@[expose] noncomputable def rise (x : ℝ) := if x ≤ 0 then 0 else if x < 1 then cubic x else 1
@[expose] noncomputable def mid (x : ℝ) := if inside x then x else 0
@[expose] noncomputable def rev (x : ℝ) := if inside x then 1-x else 0
@[expose] noncomputable def mark (x : ℝ) : ℝ := if inside x then 1 else 0
@[expose] noncomputable def edge (x y : ℝ) := if x ≤ 0 ∧ inside y then cubic y / (y-x) else 0
@[expose] noncomputable def gap (x y : ℝ) := if x ≤ 0 ∧ 1 ≤ y then 1 / (y-x) else 0
@[expose] noncomputable def core (x y : ℝ) :=
  2*(mid x * rev x * mark y) + 2*(mark x * (mid y * rev y)) + mid x * rev y + rev x * mid y
@[expose] noncomputable def corner (x y : ℝ) := edge x y + edge (1-x) (1-y) + gap x y
@[expose] noncomputable def divided (x y : ℝ) := core x y + corner x y + corner y x

theorem cubic_flip (x : ℝ) : cubic (1-x) = 1-cubic x := by unfold cubic; ring

theorem inside_flip (x : ℝ) : inside (1-x) ↔ inside x := by unfold inside; constructor <;> intro h <;> constructor <;> linarith

theorem rise_unit (x : ℝ) : 0 ≤ rise x ∧ rise x ≤ 1 := by
  unfold rise; split
  · norm_num
  split
  · have a : 0 ≤ cubic x := mul_nonneg (sq_nonneg _) (by linarith)
    have b : 0 ≤ cubic (1-x) := mul_nonneg (sq_nonneg _) (by linarith)
    rw [cubic_flip] at b; exact ⟨a,by linarith only [b]⟩
  · norm_num

theorem symmetric (x y : ℝ) : divided x y = divided y x := by unfold divided core; ring

theorem low_pair {x y : ℝ} (hx : x ≤ 0) :
    divided x y * (x-y) = rise x - rise y := by
  have nx : ¬ inside x := fun h => (not_lt.mpr hx) h.1
  have rx : ¬ 1-x ≤ 0 := by linarith only [hx]
  have tx : ¬ 1 ≤ x := by linarith only [hx]
  have eq : divided x y = edge x y + gap x y := by
    simp [divided,core,mid,rev,mark,corner,edge,gap,inside_flip,hx,nx,rx,tx]
  rw [eq,edge,gap,rise,rise,ite_eq_left hx]
  rcases le_or_gt y 0 with a|a
  · have n : ¬ inside y := fun h => (not_lt.mpr a) h.1
    simp [a,n,show ¬ 1 ≤ y by linarith]
  have g : y-x ≠ 0 := by linarith only [a,hx]
  rcases lt_or_ge y 1 with b|b
  · simp only [hx,show inside y from ⟨a,b⟩,and_self,ite_true,not_le.mpr b,true_and,ite_false,
      add_zero,not_le.mpr a,b]; field_simp; ring
  · have n : ¬ inside y := fun h => (not_lt.mpr b) h.2
    simp only [hx,n,true_and,ite_false,b,ite_true,zero_add,not_le.mpr a,not_lt.mpr b]; field_simp; ring

theorem high_pair {x y : ℝ} (hx : 0 < x) (hy : 1 ≤ y) :
    divided x y * (x-y) = rise x - rise y := by
  have ny : ¬ inside y := fun v => (not_lt.mpr hy) v.2
  have lo : ¬ y ≤ 0 := by linarith only [hy]
  have b : 1-y ≤ 0 := by linarith only [hy]
  have eq : divided x y = edge (1-y) (1-x) := by
    simp [divided,core,mid,rev,mark,corner,edge,gap,inside_flip,ny,lo,not_le.mpr hx,b]
  rw [eq,edge,rise,rise,ite_eq_right (not_le.mpr hx),ite_eq_right lo,ite_eq_right (not_lt.mpr hy)]
  simp only [inside_flip]
  rcases lt_or_ge x 1 with q|q
  · rw [ite_eq_left ⟨b,show inside x from ⟨hx,q⟩⟩,ite_eq_left q,cubic_flip,show 1-x-(1-y)=y-x by ring]
    have ne : y-x ≠ 0 := by linarith only [q,hy]
    field_simp; ring
  · simp [show ¬ inside x from fun t => (not_lt.mpr q) t.2,not_lt.mpr q]

theorem ordered {x y : ℝ} (h : x ≤ y) : divided x y * (x-y) = rise x - rise y := by
  rcases le_or_gt x 0 with a|a
  · exact low_pair a
  rcases le_or_gt 1 y with b|b
  · exact high_pair a b
  have p : inside x := ⟨a,h.trans_lt b⟩
  have q : inside y := ⟨a.trans_le h,b⟩
  simp [divided,core,mid,rev,mark,corner,edge,gap,inside_flip,p,q,not_le.mpr q.1,not_le.mpr p.1,
    show ¬ 1-x ≤ 0 by linarith only [p.2],show ¬ 1-y ≤ 0 by linarith only [q.2],rise,p.2,q.2,cubic]; ring

theorem scalar_identity (x y : ℝ) : divided x y * (x-y) = rise x - rise y := by
  rcases le_total x y with h|h
  · exact ordered h
  rw [symmetric]; linarith only [ordered h]

#print axioms rise_unit
#print axioms scalar_identity
end Ramp
end RTwo
