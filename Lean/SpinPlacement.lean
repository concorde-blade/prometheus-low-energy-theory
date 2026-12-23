module

public import ProductResolution

public section
namespace RTwo
namespace Spin
open Function
variable {J : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] (i : J)

/-- Place a full one-site matrix in arbitrary initial coordinates. -/
@[expose] noncomputable def placeM (m : Matrix (D i) (D i) ℂ) :=
  ∑ a, ∑ b, m a b • unitM i a b

theorem place_left (m : Matrix (D i) (D i) ℂ) (Y : Matrix (Config D) (Config D) ℂ)
    (x y : Config D) : (placeM i m * Y) x y = ∑ k, m (x i) k * Y (update x i k) y := by
  simp only [placeM,Finset.sum_mul,smul_mul_assoc,Matrix.sum_apply,Matrix.smul_apply,
    unit_left,smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem (x i) (Finset.mem_univ _)]
  · simp
  · intro a _ h; simp [Ne.symm h]

theorem place_entry (m : Matrix (D i) (D i) ℂ) (x y : Config D) :
    placeM i m x y = if update x i (y i) = y then m (x i) (y i) else 0 := by
  have h := place_left i m 1 x y
  rw [mul_one,Finset.sum_eq_single_of_mem (y i) (Finset.mem_univ _),Matrix.one_apply] at h
  · rw [h]; split <;> simp
  · intro a _ na
    have ne : update x i a ≠ y := fun e => na (update_eq_iff.mp e).1
    simp [ne]

theorem place_one : placeM (D:=D) i 1 = 1 := by
  apply Matrix.ext; intro x y
  rw [place_entry,Matrix.one_apply,Matrix.one_apply]
  by_cases h : x = y
  · subst y; simp
  · by_cases s : x i = y i
    · rw [← s,update_eq_self]; simp [h]
    · simp [s,h]

theorem place_mul (m p : Matrix (D i) (D i) ℂ) : placeM i (m*p) = placeM i m * placeM i p := by
  apply Matrix.ext; intro x y
  rw [place_entry,place_left,Matrix.mul_apply]
  simp only [place_entry,update_idem,update_self]; split <;> simp_all

theorem place_scale (c : ℂ) (m : Matrix (D i) (D i) ℂ) : placeM i (c • m) = c • placeM i m := by
  simp only [placeM,Matrix.smul_apply,Finset.smul_sum,smul_assoc]

theorem place_star (m : Matrix (D i) (D i) ℂ) : placeM i (star m) = star (placeM i m) := by
  rw [placeM,placeM,Finset.sum_comm (f:=fun a b => (star m) a b • unitM i a b)]
  simp only [star_sum,star_smul,unit_adjoint]; rfl

@[expose] noncomputable def place : Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Matrix (Config D) (Config D) ℂ where
  toFun := placeM i
  map_zero' := by simp [placeM]
  map_one' := place_one i
  map_add' := by intro m p; simp only [placeM,Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  map_mul' := place_mul i
  map_star' := place_star i
  commutes' := by intro c; rw [Algebra.algebraMap_eq_smul_one,place_scale,place_one,Algebra.algebraMap_eq_smul_one]

#print axioms place_entry
#print axioms place_mul
#print axioms place
end Spin
end RTwo
