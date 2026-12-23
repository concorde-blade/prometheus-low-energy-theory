module

public import RegisterTests

public section
namespace RTwo
namespace Records
open Symm Response Stats Amp
variable {J H F R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  {φ : Op H →⋆ₐ[ℂ] Op F} {ψ : Op R →⋆ₐ[ℂ] Op F} {P K D U : Op H} {X Y : Op F}
  {G : ROne.Geometry J (Op H)} {B : Finset J → Subring (Op H)} {v a b ε : ℝ} {ρ : Op F}

@[expose] def reversible : Pulse J F R → Prop
  | .read f => ∀ t, f t ∈ unitary (Op R)
  | .probe _ O => O ∈ unitary (Op F)

theorem iso_mul (h : star X*X = 1) (Y : Op F) : star (X*Y)*(X*Y) = star Y*Y := by
  rw [star_mul,← mul_assoc,mul_assoc (star Y),h,mul_one]

variable [FiniteDimensional ℂ H]

theorem transport_isometry (φ : Op H →⋆ₐ[ℂ] Op F) (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : star U*U = 1) (kill : (1-P)*U*calcReal K (inWindow a) = 0) (lt : b < a)
    (support : φ (calcReal K (closedWindow b))*ρ = ρ) : star (φ (P*U))*φ (P*U)*ρ = ρ := by
  have hold : calcReal K (inWindow a)*calcReal K (closedWindow b) = calcReal K (closedWindow b) := by
    rw [calc_mul hk]; congr 1; funext t; by_cases h : t ≤ b
    · simp [closedWindow,inWindow,h,h.trans_lt lt]
    · simp [closedWindow,h]
  have cut : (1-P)*U*calcReal K (closedWindow b) = 0 := by rw [← hold,← mul_assoc,kill,zero_mul]
  have eq : star (P*U)*(P*U)*calcReal K (closedWindow b) = calcReal K (closedWindow b) := by
    rw [star_mul,hp,← mul_assoc,mul_assoc (star U) P P,idp]; exact pull_incl u cut
  have mu := congrArg φ eq; rw [map_mul φ,map_mul φ,map_star φ] at mu
  rw [← support,← mul_assoc,mu]

/-- Successive corner gates can be evaluated on the unprojected
register space after restricting the input. This is not physical
intertwining on the full retained subspace. -/
theorem unpin (hd : star D = D) (idp : P*P = P) (cp : Commute P D)
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (xs : List (Pulse J F R))
    (ok : ∀ x ∈ xs, Pulse.valid φ B P v x) (U : Op H) :
    (xs.map (Pulse.effective φ ψ P D)).prod * φ (P*U) =
      (xs.map (Pulse.physical φ ψ D)).prod * φ (P*U) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have valid := ok x List.mem_cons_self
    have c : Commute (φ P) (Pulse.physical φ ψ D x) := by
      cases x with
      | read f => exact joint_comm hd sep cp f
      | probe S O => exact valid.2.2.2
    have eq : Pulse.effective φ ψ P D x = φ P*Pulse.physical φ ψ D x*φ P := by cases x <;> rfl
    have p := pin_output φ ψ idp D U xs
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,mul_assoc,mul_assoc (Pulse.physical _ _ _ _),
      eq,c.eq,mul_assoc _ (φ P) (φ P),idem φ idp,mul_assoc,p,ih (fun y h => ok y (List.mem_cons_of_mem _ h))]

variable [FiniteDimensional ℂ F]

theorem isometry (hk : star K = K) (sep : ∀ X Y, Commute (ψ Y) (φ X)) (xs : List (Pulse J F R))
    (rev : ∀ x ∈ xs, reversible x) :
    let X := (xs.map (Pulse.physical φ ψ K)).prod
    star X*X = 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have u := rev x List.mem_cons_self
    have h : star (Pulse.physical φ ψ K x)*Pulse.physical φ ψ K x = 1 := by
      cases x with
      | read f => exact joint_iso hk sep (f:=f) u
      | probe S O => exact u.1
    dsimp only [List.map_cons,List.prod_cons]
    rw [List.map_cons,List.prod_cons,iso_mul h]; exact ih fun y t => rev y (List.mem_cons_of_mem _ t)

variable [FiniteDimensional ℂ R]

theorem recorded_states (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : star U*U = 1) (kill : (1-P)*U*calcReal K (inWindow a) = 0) (lt : b < a)
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (xs : List (Pulse J F R))
    (ok : ∀ x ∈ xs, Pulse.valid φ B P v x) (rev : ∀ x ∈ xs, reversible x)
    (d : density ρ) (support : φ (calcReal K (closedWindow b))*ρ = ρ) (fill : ℝ) :
    let T := φ (P*U)
    let X := (xs.map (Pulse.physical φ ψ K)).prod
    let Y := (xs.map (Pulse.effective φ ψ P (reduced K P U fill))).prod * T
    density (T*ρ*star T) ∧ density (output ψ X ρ) ∧ density (output ψ Y ρ) := by
  have on := transport_isometry φ hk hp idp u kill lt support
  refine ⟨d.push on,output_density ψ d ?_,output_density ψ d ?_⟩
  · rw [isometry hk sep xs rev,one_mul]
  · have hd := adj_reduced hk hp U fill
    rw [unpin hd idp (reduced_comm P K U fill idp) sep xs ok,iso_mul (isometry hd sep xs rev),on]

#print axioms transport_isometry
#print axioms unpin
#print axioms recorded_states
end Records
end RTwo
