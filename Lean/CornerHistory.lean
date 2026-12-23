module

public import MeasurementLaw

public section
namespace RTwo
namespace Memory
open Symm Response
variable {I T J H : Type*} [Fintype T] [DecidableEq T] [AddGroup I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {P K M X Y : Op H}
  {B : Finset J → Subring (Op H)} {s : ℕ}

omit [CompleteSpace H] in
theorem gate_on_range (cx : Commute P X) (eq : X*P = Y*P) (on : P*M = M) :
    P*(X*M) = X*M ∧ X*M = P*Y*P*M := by
  have h : P*(X*M) = X*M := by rw [← mul_assoc,cx.eq,mul_assoc,on]
  have p : X*P*M = X*M := by rw [mul_assoc,on]
  have k : P*Y*P*M = P*(X*M) := by rw [mul_assoc P Y,← eq,mul_assoc,p]
  exact ⟨h,h.symm.trans k.symm⟩

variable [FiniteDimensional ℂ H]

/-- The actual reduced branch has the physical P O P at every local
step and the P-corner of the compressed spectral projector at every bin.
The exterior in this auxiliary definition is fixed to zero. -/
@[expose] noncomputable def compressed (K P U : Op H) : List (Action J T I H) → (T → I) → Op H
  | [], x => if x = 0 then P*U else 0
  | .localGate _ O :: xs, x => P*O*P * compressed K P U xs x
  | .capture k f :: xs, x => P*slice (reduced K P U 0) f (x k)*P * compressed K P U xs (Function.update x k 0)

theorem corner_path (hk : star K = K) (hp : star P = P) (idp : P*P = P) (U : Op H)
    (xs : List (Action J T I H)) (ok : ∀ x ∈ xs, legal B P s x) (fill : ℝ) (x : T → I) :
    let Y := branch (reduced K P U fill) xs x * (P*U)
    P*Y = Y ∧ Y = compressed K P U xs x := by
  induction xs generalizing x with
  | nil =>
    dsimp only; rw [branch,compressed]; split
    · rw [one_mul,← mul_assoc,idp]; exact ⟨rfl,rfl⟩
    · simp
  | cons a xs ih =>
    have l (z) := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy)) z
    have h := ok a List.mem_cons_self
    dsimp only; cases a with
    | localGate S O =>
      rw [branch,compressed,mul_assoc,← (l x).2]
      exact gate_on_range h.2.2.1 rfl (l x).1
    | capture k f =>
      rw [branch,compressed,mul_assoc,← (l (Function.update x k 0)).2]
      exact gate_on_range (calc_comm (adj_reduced hk hp U fill) (Amp.reduced_comm P K U fill idp) _)
        (fill_scalar hk hp idp U fill 0 _) (l _).1

theorem corner_probability (hk : star K = K) (hp : star P = P) (idp : P*P = P) (U σ : Op H)
    (xs : List (Action J T I H)) (ok : ∀ x ∈ xs, legal B P s x) (fill : ℝ) (x : T → I) :
    let Y := compressed K P U xs x
    born (reduced K P U fill) (P*U) σ xs x = (Stats.tr (Y*σ*star Y)).re := by
  dsimp only [born]; rw [(corner_path hk hp idp U xs ok fill x).2]

#print axioms corner_path
#print axioms corner_probability
end Memory
end RTwo
