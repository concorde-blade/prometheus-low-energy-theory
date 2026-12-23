module

public import EchoWords

public section
namespace RTwo
namespace Records
open Symm Response Stats Amp
variable {J H F R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  {φ : Op H →⋆ₐ[ℂ] Op F} {ψ : Op R →⋆ₐ[ℂ] Op F} {P K D U : Op H}
  {G : ROne.Geometry J (Op H)} {B : Finset J → Subring (Op H)} {v a b ε : ℝ} {ρ : Op F}

theorem pin_transport (φ : Op H →⋆ₐ[ℂ] Op F) (idp : P*P = P) (U : Op H) :
    φ P*φ (P*U) = φ (P*U) := by rw [← map_mul φ,← mul_assoc,idp]

theorem cut_test {P Y T : Op F} (hp : star P = P) (h : P*(Y*T) = Y*T) (Z : Op F) :
    star T*(star Y*(P*Z*P)*Y)*T = star (Y*T)*Z*(Y*T) := by
  have e : star (Y*T)*P = star (Y*T) := by simpa only [star_mul,hp] using congrArg star h
  calc
    _ = star (Y*T)*P*Z*(P*(Y*T)) := by simp only [star_mul,mul_assoc]
    _ = _ := by rw [e,h]

variable [FiniteDimensional ℂ H]

theorem pin_output (φ : Op H →⋆ₐ[ℂ] Op F) (ψ : Op R →⋆ₐ[ℂ] Op F) (idp : P*P = P) (D U : Op H)
    (xs : List (Pulse J F R)) :
    let Y := (xs.map (Pulse.effective φ ψ P D)).prod
    φ P*(Y*φ (P*U)) = Y*φ (P*U) := by
  cases xs with
  | nil => simpa only [List.map_nil,List.prod_nil,one_mul] using pin_transport φ idp U
  | cons x xs =>
    have h : φ P * Pulse.effective φ ψ P D x = Pulse.effective φ ψ P D x := by
      cases x <;> rw [Pulse.effective,← mul_assoc,← mul_assoc,idem φ idp]
    simp only [List.map_cons,List.prod_cons,← mul_assoc,h]

theorem reduced_echo (hd : star D = D) (hp : star P = P) (idp : P*P = P)
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (U : Op H) (xs : List (Pulse J F R)) (Z : Op R) :
    let Y := (xs.map (Pulse.effective φ ψ P D)).prod * φ (P*U)
    φ (star U*P)*((Pulse.echo xs Z).map (Pulse.effective φ ψ P D)).prod*φ (P*U) = star Y*ψ Z*Y := by
  have adjT : φ (star U*P) = star (φ (P*U)) := by rw [← map_star φ,star_mul,hp]
  rw [Pulse.effective_echo hd hp sep,adjT]; exact cut_test (adj φ hp) (pin_output φ ψ idp D U xs) _

@[expose] noncomputable def fee (n : ℕ) (ε : ℝ) := min 2 (6*(n:ℝ)^2*ε^2)

theorem fee_nn (n : ℕ) (ε : ℝ) : 0 ≤ fee n ε := by unfold fee; positivity

/-- Uniform contraction tests for the final register. A register-only
operation is a constant spectral operation, not an additional probe. -/
theorem echo_bound (net : Regions G B) (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (sep : ∀ X Y, Commute (ψ Y) (φ X))
    (bounds : ∀ xs : List (Pulse J F R), (∀ x ∈ xs, Pulse.valid φ B P v x) → comparison φ ψ K P U a b ε xs)
    (xs : List (Pulse J F R)) (ok : ∀ x ∈ xs, Pulse.valid φ B P v x) (Z : Op R) (hz : ‖Z‖ ≤ 1) :
    let E := φ (calcReal K (closedWindow b))
    let X := (xs.map (Pulse.physical φ ψ K)).prod
    let Y := (xs.map (Pulse.effective φ ψ P (reduced K P U a))).prod * φ (P*U)
    ‖E*(star X*ψ Z*X-star Y*ψ Z*Y)*E‖ ≤ fee (xs.map Pulse.count).sum ε := by
  have h := (bounds _ (Pulse.valid_echo net hp xs ok Z hz)).2
  rw [Pulse.physical_echo hk sep,reduced_echo (adj_reduced hk hp U a) hp idp sep U,Pulse.twice,
    Nat.cast_mul,Nat.cast_ofNat] at h
  exact h.trans (min_le_min le_rfl (le_of_eq (by ring)))

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ R]

theorem record_distance (net : Regions G B) (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (sep : ∀ X Y, Commute (ψ Y) (φ X))
    (bounds : ∀ xs : List (Pulse J F R), (∀ x ∈ xs, Pulse.valid φ B P v x) → comparison φ ψ K P U a b ε xs)
    (xs : List (Pulse J F R)) (ok : ∀ x ∈ xs, Pulse.valid φ B P v x)
    (d : density ρ) (support : φ (calcReal K (closedWindow b))*ρ = ρ) :
    let X := (xs.map (Pulse.physical φ ψ K)).prod
    let Y := (xs.map (Pulse.effective φ ψ P (reduced K P U a))).prod * φ (P*U)
    traceNorm (output ψ X ρ - output ψ Y ρ) ≤ fee (xs.map Pulse.count).sum ε :=
  read_bound ψ d support (adj φ (calc_self hk _)) (fee_nn _ _) (echo_bound net hk hp idp sep bounds xs ok)

#print axioms echo_bound
#print axioms record_distance
end Records
end RTwo
