module

public import ThermalDrives
public import Reset

public section
namespace RTwo
namespace Mixing
open Thermal
variable {X I J : Type*} [Fintype X] [Fintype I] [Fintype J]
  {m : X → I → J → ℝ} {d : X → ℝ} {h : J → ℝ} {p : I → ℝ}

/-- Input and output indices may refer to unrelated orthonormal bases. h
is the diagonal of the output projection, not necessarily 0 or 1. -/
@[expose] def Balanced (m : X → I → J → ℝ) (d : X → ℝ) (h : J → ℝ) : Prop :=
  (∀ x, 0 < d x) ∧ (∀ x i j, 0 ≤ m x i j) ∧ (∀ i, (∑ x, ∑ j, m x i j) = 1) ∧
    ∀ x j, (∑ i, m x i j) * d x = h j

@[expose] noncomputable def mean (m : X → I → J → ℝ) (p : I → ℝ) (f : X → I → J → ℝ) :=
  ∑ x, ∑ i, ∑ j, m x i j * p i * f x i j
@[expose] noncomputable def events (m : X → I → J → ℝ) (p : I → ℝ) (x : X) :=
  ∑ i, ∑ j, m x i j * p i
@[expose] noncomputable def output (m : X → I → J → ℝ) (p : I → ℝ) (j : J) :=
  ∑ x, ∑ i, m x i j * p i
@[expose] noncomputable def entropy (p : I → ℝ) := -(∑ i, p i * Real.log (p i))

theorem mean_add (m : X → I → J → ℝ) (p : I → ℝ) (f g : X → I → J → ℝ) :
    mean m p (fun x i j => f x i j + g x i j) = mean m p f + mean m p g := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

theorem mean_sub (m : X → I → J → ℝ) (p : I → ℝ) (f g : X → I → J → ℝ) :
    mean m p (fun x i j => f x i j - g x i j) = mean m p f - mean m p g := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib]

theorem mean_input (b : Balanced m d h) (p f : I → ℝ) :
    mean m p (fun _ i _ => f i) = ∑ i, p i*f i := by
  rw [mean,Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
  simp only [← Finset.sum_mul,b.2.2.1 i,one_mul]

theorem mean_events (m : X → I → J → ℝ) (p : I → ℝ) (f : X → ℝ) :
    mean m p (fun x _ _ => f x) = ∑ x, events m p x*f x := by
  simp only [mean,events,Finset.sum_mul]

theorem mean_output (m : X → I → J → ℝ) (p : I → ℝ) (f : J → ℝ) :
    mean m p (fun _ _ j => f j) = ∑ j, output m p j*f j := by
  simp only [mean,output,Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun j x => ∑ i, m x i j * p i * f j)]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem normalized (b : Balanced m d h) (one : ∑ i, p i = 1) :
    (∑ x, events m p x) = 1 ∧ (∑ j, output m p j) = 1 := by
  have a := mean_input b p (fun _ => 1)
  simp only [mul_one,one] at a
  constructor
  · simpa only [mean_events,mul_one] using a
  · simpa only [mean_output,mul_one] using a

theorem event_cell (b : Balanced m d h) (nn : ∀ i, 0 ≤ p i) (x : X) (i : I) (j : J) :
    m x i j*p i ≤ events m p x ∧ m x i j*p i ≤ output m p j := by
  have pos (x i j) := mul_nonneg (b.2.1 x i j) (nn i)
  constructor
  · apply (Finset.single_le_sum (f:=fun l => m x i l*p i) (fun _ _ => pos _ _ _) (Finset.mem_univ j)).trans
    exact Finset.single_le_sum (f:=fun k => ∑ l, m x k l*p k)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => pos _ _ _)) (Finset.mem_univ i)
  · apply (Finset.single_le_sum (f:=fun k => m x k j*p k) (fun _ _ => pos _ _ _) (Finset.mem_univ i)).trans
    exact Finset.single_le_sum (f:=fun y => ∑ k, m y k j*p k)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => pos _ _ _)) (Finset.mem_univ x)

#print axioms mean_input
#print axioms mean_output
#print axioms event_cell
end Mixing
end RTwo
