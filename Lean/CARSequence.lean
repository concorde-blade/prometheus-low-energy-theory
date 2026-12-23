module

public import CARLocks

public section
namespace RTwo
namespace CAR
open Symm ROne Amp NormedSpace
variable {J H F : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  (α : Op H →⋆ₐ[ℂ] Op F)

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] [Fintype J] [DecidableEq J] in
theorem lift_list (Q : J → Op H) (js : List J) :
    α ((js.map fun i => 1-Q i).prod) = (js.map fun i => 1-α (Q i)).prod := by
  induction js with
  | nil => simp
  | cons i js ih => rw [List.map_cons,List.prod_cons,map_mul,ih,map_sub,map_one,List.map_cons,List.prod_cons]

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] [Fintype J] [DecidableEq J] in
theorem lift_corner (Q : J → Op H) (S : Finset J) :
    α (Thermal.corner Q S) = Thermal.corner (α ∘ Q) S := lift_list α _ _

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] [DecidableEq J] in
theorem lift_original (h : J → Op H) (T : Finset J → Op H) (t q : ℝ) :
    α (shifted ((∑ i, h i)+t • ∑ S, T S) q) = shifted ((∑ i, α (h i))+t • ∑ S, α (T S)) q := by
  simp only [shifted,map_add,map_sum,Amp.real_smul,map_one]

omit [DecidableEq J] [Fintype J] in
theorem lift_first (h : J → Op H) (T : Finset J → Op H) (t : ℝ) (adj : ∀ i, star (h i) = h i) :
    α ∘ (t • physicalSW h T) = t • physicalSW (α ∘ h) (α ∘ T) := by
  funext S
  have e : star (∑ i ∈ S, h i) = ∑ i ∈ S, h i := by simp only [star_sum,adj]
  simp only [Pi.smul_apply,physicalSW,Function.comp_apply,sw,Amp.real_smul,map_sub,map_star,map_mul,
    Amp.calc_real α e,map_sum]

omit [FiniteDimensional ℂ F] [DecidableEq J] in
theorem lift_pre (ys : List (Finset J → Op H)) :
    α (preUnit ys) = preUnit (ys.map fun A => α ∘ A) := by
  induction ys with
  | nil => simp [preUnit]
  | cons S ys ih => rw [List.map_cons,preUnit,preUnit,map_mul,ih,turn,turn,Amp.exponential,map_sum]; rfl

omit [FiniteDimensional ℂ F] [DecidableEq J] in
theorem lift_rots (Y : ℕ → J → Op H) (n : ℕ) :
    α (rotations (fun m => exp (∑ i, Y m i)) n) = rotations (fun m => exp (∑ i, α (Y m i))) n := by
  induction n with
  | zero => rw [rotations,rotations,map_one]
  | succ n ih => rw [rotations,rotations,map_mul,ih,Amp.exponential,map_sum]

variable {I : Type*} [Fintype I] [DecidableEq I] (b : OrthonormalBasis I ℂ H)
  (d : OrthonormalBasis (I × Aux.Bits J) ℂ F)
  {h : J → Op H} {T : Finset J → Op H}
  {G : Geometry J (Op F)} {B : Finset J → Subring (Op F)} {P : Op F} {r m : ℕ} {C l : ℝ}

/-- Recover the entire list in the given order, term by term, before
multiplying noncommuting rotations. -/
theorem list_image {xs : List (Finset J → Op F)}
    (p : PaidTurns G B (termsComm (system b d ∘ h) (system b d ∘ T)) P xs r m C l) :
    ∃ ys : List (Finset J → Op H), xs = ys.map fun A => system b d ∘ A := by
  induction xs generalizing m with
  | nil => exact ⟨[],rfl⟩
  | cons A xs ih =>
    obtain ⟨ys,rfl⟩ := ih p.tail
    refine ⟨(slice b d ∘ A)::ys,?_⟩
    rw [List.map_cons]; congr 1; funext S
    exact (rigid_term b d (h:=h) (T:=T) (fun y hy => (p 0 A rfl).1.sym y hy S)).1.symm

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] [DecidableEq J] [Fintype J] in
theorem map_head (inj : Function.Injective α) (ys : List (Finset J → Op H)) {A : Finset J → Op H}
    (h : (ys.map fun B => α ∘ B).head? = some (α ∘ A)) : ys.head? = some A := by
  cases ys with
  | nil => simp at h
  | cons B ys =>
    simp only [List.map_cons,List.head?_cons,Option.some.injEq] at h ⊢
    exact funext (fun S => inj (congrFun h S))

#print axioms lift_first
#print axioms lift_pre
#print axioms lift_rots
#print axioms list_image
end CAR
end RTwo
