module

public import CARLetters

public section
namespace RTwo
namespace CAR
open Symm ImageUnits Aux
variable {J H F : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (ε : ∀ i, D i → Bool)
  {α : Op H →⋆ₐ[ℂ] Op F} {β : Mat J →⋆ₐ[ℂ] Op F}

@[expose] noncomputable def tag (i : J) (p : Bool) : Mat J := if p then gamma i else 1

theorem tag_word (i : J) (p : Bool) : Word gens {i} p (tag i p) := by
  cases p
  · exact .one
  · exact .atom (Finset.mem_singleton_self i) ⟨rfl,rfl⟩

theorem tag_star (i : J) (p : Bool) : star (tag i p) = tag i p := by
  cases p <;> simp [tag,gamma_star]

theorem tag_pair (i : J) (p q r : Bool) : tag i (p ^^ q) * tag i (q ^^ r) = tag i (p ^^ r) := by
  cases p <;> cases q <;> cases r <;> simp [tag,gamma_sq]

@[expose] noncomputable def marker (α : Op H →⋆ₐ[ℂ] Op F) (β : Mat J →⋆ₐ[ℂ] Op F) (i : J) (a b : D i) :=
  α (entry (φ i) a b) * β (tag i (ε i a ^^ ε i b))

variable (k : Cross α β)

theorem marker_inside (i : J) (a b : D i) : marker φ ε α β i a b ∈ joint k (sites φ ε) gens {i} :=
  Balanced.term (site_unit φ ε i a b) (tag_word _ _)

theorem marker_diag (i : J) (a : D i) : marker φ ε α β i a a = α (proj (φ i) a) := by
  simp [marker,tag,proj]

include k

theorem marker_star (i : J) (a b : D i) : star (marker φ ε α β i a b) = marker φ ε α β i b a := by
  rw [marker,star_mul,← map_star,← map_star,tag_star,entry_adj,(k _ _).eq,Bool.xor_comm]; rfl

theorem marker_mul (i : J) (a b c : D i) : marker φ ε α β i a b * marker φ ε α β i b c = marker φ ε α β i a c := by
  rw [marker,marker,k.shuffle,entry_mul,tag_pair]; rfl

theorem marker_zero (i : J) (a b c d : D i) (ne : b ≠ c) :
    marker φ ε α β i a b * marker φ ε α β i c d = 0 := by
  rw [marker,marker,k.shuffle,entry,entry,← map_mul,Matrix.single_mul_single_of_ne _ _ _ _ ne,
    map_zero,map_zero,zero_mul]

omit k

@[expose] noncomputable def placeTwist (α : Op H →⋆ₐ[ℂ] Op F) (β : Mat J →⋆ₐ[ℂ] Op F)
    (i : J) (x : Matrix (D i) (D i) ℂ) := ∑ a, ∑ b, x a b • marker φ ε α β i a b

theorem place_diagonal (i : J) (f : D i → ℂ) :
    placeTwist φ ε α β i (Matrix.diagonal f) = ∑ a, f a • α (proj (φ i) a) := by
  simp [placeTwist,Matrix.diagonal_apply,ite_smul,marker_diag]

theorem place_one (i : J) : placeTwist φ ε α β i 1 = 1 := by
  simpa only [Matrix.diagonal_one,one_smul,← map_sum,(resolve (φ i)).full,map_one] using
    place_diagonal φ ε (α:=α) (β:=β) i (fun _ => 1)

include k

theorem place_star (i : J) (x : Matrix (D i) (D i) ℂ) :
    placeTwist φ ε α β i (star x) = star (placeTwist φ ε α β i x) := by
  rw [placeTwist,placeTwist,Finset.sum_comm (f:=fun a b => (star x) a b • marker φ ε α β i a b)]
  simp only [star_sum,star_smul,marker_star φ ε k]; rfl

theorem place_mul (i : J) (x y : Matrix (D i) (D i) ℂ) :
    placeTwist φ ε α β i (x*y) = placeTwist φ ε α β i x * placeTwist φ ε α β i y := by
  simp only [placeTwist,Finset.sum_mul,Matrix.mul_apply,Finset.sum_smul]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
  symm; rw [Finset.mul_sum,Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
    rw [smul_mul_assoc,mul_smul_comm,marker_mul φ ε k,smul_smul]
  · intro c _ ne; rw [Finset.mul_sum]; apply Finset.sum_eq_zero; intro d _
    rw [smul_mul_assoc,mul_smul_comm,marker_zero φ ε k i a b c d (Ne.symm ne),smul_zero,smul_zero]

/-- A unital star representation of each full matrix algebra, but only
its diagonal (and other even entries) agrees with the untwisted lift. -/
@[expose] noncomputable def twist (k : Cross α β) (i : J) : Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op F where
  toFun := placeTwist φ ε α β i
  map_zero' := by simp [placeTwist]
  map_one' := place_one φ ε i
  map_add' := by intro x y; simp only [placeTwist,Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  map_mul' := place_mul φ ε k i
  map_star' := place_star φ ε k i
  commutes' := by
    intro c
    have h (m : Matrix (D i) (D i) ℂ) : placeTwist φ ε α β i (c • m) = c • placeTwist φ ε α β i m := by
      simp only [placeTwist,Matrix.smul_apply,Finset.smul_sum,smul_assoc]
    rw [Algebra.algebraMap_eq_smul_one,h,place_one,Algebra.algebraMap_eq_smul_one]

#print axioms marker_inside
#print axioms place_mul
#print axioms twist
end CAR
end RTwo
