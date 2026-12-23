module

public import FreshSlots

public section
namespace RTwo
namespace Memory
open Symm Amp Records

/-- Products act from right to left. Different recordings may use
different partitions; unused indices denote empty bins. -/
inductive Action (J T I H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  | capture (k : T) (f : ℝ → I)
  | localGate (S : Finset J) (O : Op H)

open Action
variable {J T I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : Op H} {B : Finset J → Subring (Op H)} {s : ℕ}

@[expose] def free (k : T) : List (Action J T I H) → Prop
  | [] => True
  | capture j _ :: xs => j ≠ k ∧ free k xs
  | localGate _ _ :: xs => free k xs

@[expose] def fresh : List (Action J T I H) → Prop
  | [] => True
  | capture k _ :: xs => free k xs ∧ fresh xs
  | localGate _ _ :: xs => fresh xs

@[expose] def legal (B : Finset J → Subring (Op H)) (P : Op H) (s : ℕ) : Action J T I H → Prop
  | capture _ _ => True
  | localGate S O => S.card ≤ s ∧ O ∈ B S ∧ Commute P O ∧ O ∈ unitary (Op H)

@[expose] def cost : Action J T I H → ℕ
  | capture _ _ => 0
  | localGate _ _ => 1

variable [Fintype T] [DecidableEq T] [AddGroup I] [DecidableEq I] [FiniteDimensional ℂ H]

/-- The ordinary unnormalized product of projectors and unitary gates
along one history. No division by the probability of an outcome. -/
@[expose] noncomputable def branch (K : Op H) : List (Action J T I H) → (T → I) → Op H
  | [], x => if x = 0 then 1 else 0
  | localGate _ O :: xs, x => O * branch K xs x
  | capture k f :: xs, x => slice K f (x k) * branch K xs (Function.update x k 0)

theorem unused (K : Op H) (xs : List (Action J T I H)) {k : T} (fr : free k xs) (x : T → I) (nz : x k ≠ 0) :
    branch K xs x = 0 := by
  induction xs generalizing x with
  | nil => rw [branch,ite_eq_right (show x ≠ 0 from fun h => nz (congrFun h k))]
  | cons z xs ih =>
    cases z with
    | localGate S O => rw [branch,ih fr x nz,mul_zero]
    | capture j f =>
      rw [free] at fr
      rw [branch,ih fr.2 (Function.update x j 0) (by rw [Function.update_of_ne fr.1.symm]; exact nz),mul_zero]

variable [Fintype I] {F R : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R] [FiniteDimensional ℂ R]
  (φ : Op H →⋆ₐ[ℂ] Op F) (d : OrthonormalBasis (T → I) ℂ R)

@[expose] noncomputable def encode : Action J T I H → Pulse J F R
  | capture k f => .read (fun t => push d (tick k (f t)))
  | localGate S O => .probe S (φ O)

omit [FiniteDimensional ℂ H] in
theorem encoded_count (xs : List (Action J T I H)) :
    ((xs.map (encode φ d)).map Pulse.count).sum = (xs.map cost).sum := by
  have e : (Pulse.count ∘ encode φ d : Action J T I H → ℕ) = cost := by funext x; cases x <;> rfl
  rw [List.map_map,e]

variable {G : ROne.Geometry J (Op H)}

omit [FiniteDimensional ℂ H] in
theorem encoded_law (net : Regions G B) (xs : List (Action J T I H)) (h : ∀ x ∈ xs, legal B P s x) :
    (∀ x ∈ xs.map (encode φ d), Pulse.valid φ B P s x) ∧ (∀ x ∈ xs.map (encode φ d), reversible x) := by
  have y (x) (hx : x ∈ xs) : Pulse.valid φ B P s (encode φ d x) ∧ reversible (encode φ d x) := by
    have z := h x hx
    cases x with
    | capture k f => exact ⟨fun t => push_contract d _,fun t => push_unit d _⟩
    | localGate S O =>
      obtain ⟨sz,loc,c,u⟩ := z
      have hu := unit φ u
      have con : ‖φ O‖ ≤ 1 := by apply complementary_norm (Y:=0); rw [hu.1,mul_zero,add_zero]
      exact ⟨⟨by exact_mod_cast sz,con,fun _ dis _ hy => comm φ (net.separated loc hy dis),comm φ c⟩,hu⟩
  constructor <;> intro x hx <;> obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  · exact (y z hz).1
  · exact (y z hz).2

#print axioms unused
#print axioms encoded_count
#print axioms encoded_law
end Memory
end RTwo
