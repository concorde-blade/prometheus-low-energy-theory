module

public import ReducedCharge

public section
namespace RTwo
namespace Amp
open Symm Response Reduction

/-- A physical list is specified before selecting any error weights. -/
inductive Pulse (J F R : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] where
  | read (f : ℝ → Op R)
  | probe (S : Finset J) (O : Op F)

namespace Pulse
variable {J H F R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  (φ : Op H →⋆ₐ[ℂ] Op F) (ψ : Op R →⋆ₐ[ℂ] Op F) (B : Finset J → Subring (Op H))
  (P : Op H) (v : ℝ)

@[expose] def valid : Pulse J F R → Prop
  | read f => ∀ t, ‖f t‖ ≤ 1
  | probe S O => (S.card:ℝ) ≤ v ∧ ‖O‖ ≤ 1 ∧ confined φ B S O ∧ Commute (φ P) O

@[expose] def count : Pulse J F R → ℕ
  | read _ => 0
  | probe _ _ => 1

@[expose] noncomputable def weight : Pulse J F R → ℝ
  | read _ => 0
  | probe _ O => residual ψ O

variable [FiniteDimensional ℂ H]

@[expose] noncomputable def physical (K : Op H) : Pulse J F R → Op F
  | read f => jointGate φ ψ K f
  | probe _ O => O

@[expose] noncomputable def effective (D : Op H) : Pulse J F R → Op F
  | read f => φ P * jointGate φ ψ D f * φ P
  | probe _ O => φ P * O * φ P

@[expose] noncomputable def couple (K D : Op H) (x : Pulse J F R) : Gate (Op F) :=
  ⟨physical φ ψ K x,effective φ ψ P D x,weight ψ x⟩

omit [FiniteDimensional ℂ H] in
theorem weight_le (xs : List (Pulse J F R)) (ok : ∀ x ∈ xs, valid φ B P v x) :
    0 ≤ (xs.map (weight ψ)).sum ∧ (xs.map (weight ψ)).sum ≤ ((xs.map count).sum:ℝ) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have h := ok y List.mem_cons_self
    obtain ⟨a,b⟩ := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.cast_add]
    cases y with
    | read f => simpa only [weight,count,Nat.cast_zero,zero_add] using And.intro a b
    | probe S O =>
      rw [weight,count,Nat.cast_one]
      exact ⟨add_nonneg (residual_nn _ _) a,add_le_add ((residual_small ψ O).trans h.2.1) b⟩

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ R] {φ ψ B P v}
  {K U : Op H} {δ j a : ℝ}

theorem to_pair (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (hj : 0 ≤ j)
    (charge : reducedCharge φ B P (reduced K P U a) v j)
    (block : ∀ S O, confined φ B S O → Commute (φ P) O → (S.card:ℝ) ≤ v →
      blocks (φ P) (φ U) O (residual ψ O) δ) (x : Pulse J F R) (ok : valid φ B P v x) :
    pair (φ K) (φ P) (φ U) a δ j (couple φ ψ P K (reduced K P U a) x) := by
  cases x with
  | read f =>
    refine Or.inl ⟨fun t => ψ (f t), register_external φ ψ sep K P U f ok,?_⟩
    simp only [couple,physical,effective,weight,spectralPair,joint_gate φ ψ hk sep,
      joint_gate φ ψ (adj_reduced hk hp U a) sep,corner]
  | probe S O =>
    obtain ⟨size,co,loc,c⟩ := ok
    have z := combine charge hj (reduced_comm P K U a idp) sep loc c size (block _ _ loc c size)
    rw [corner] at z
    exact Or.inr ⟨O,residual ψ O,co,residual_nn _ _,z,rfl⟩

#print axioms weight_le
#print axioms to_pair
end Pulse
end Amp
end RTwo
