module

public import ProbeComparison

public section
namespace RTwo
namespace Amp
open ROne Symm Response
variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {B : Finset J → Subring (Op H)} {K P U : Op H}

/-- All register and total spaces are quantified after the single
physical W, V, K and cutoff have been fixed. Only the mixed-word clause
still takes S37 as an explicit hypothesis. -/
@[expose] def allRegisters.{u,v} (B : Finset J → Subring (Op H)) (K P U : Op H)
    (a l L M : ℝ) : Prop :=
  ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [FiniteDimensional ℂ F] [Nontrivial F]
    (R : Type v) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] (φ : Op H →⋆ₐ[ℂ] Op F) (ψ : Op R →⋆ₐ[ℂ] Op F),
    (∀ X Y, Commute (ψ Y) (φ X)) →
    (∀ b, b < a → ∀ fs : List (ℝ → Op R), (∀ f ∈ fs, ∀ t, ‖f t‖ ≤ 1) →
      let E := φ (calcReal K (closedWindow b))
      let X := (fs.map (jointGate φ ψ K)).prod
      let Y := (fs.map (fun f => φ P * jointGate φ ψ (reduced K P U a) f * φ P)).prod
      E * (X-φ (star U*P)*Y*φ (P*U)) * E = 0) ∧
    (∀ s : ℕ, let δ := blockFee s L M * l
      0 ≤ δ ∧
      (∀ S O, confined φ B S O → Commute (φ P) O → (S.card:ℝ) ≤ (s:ℝ) →
        blocks (φ P) (φ U) O (residual ψ O) δ) ∧
      (∀ j, 0 ≤ j → reducedCharge φ B P (reduced K P U a) s j → ∀ b, b < a →
        ∀ xs : List (Pulse J F R), (∀ x ∈ xs, Pulse.valid φ B P s x) →
        comparison φ ψ K P U a b (Response.rate δ j a b) xs))

variable [Fintype J] [DecidableEq J] {G : Geometry J (Op H)} {W : Op H}
  {Ω Γ : Set (Op H)} {a C β l : ℝ} {xs : List (Finset J → Op H)} {m k : ℕ}
  {V rate : ℝ} {d : ℕ} {z : Schedule V d rate}

universe u v
set_option maxHeartbeats 600000 in
theorem registers_of_path (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (regions : Regions G B) (backwards : ∀ i r, G.loc i r ≤ B (ball G i r)) (uw : W ∈ unitary (Op H))
    (path : FlowWitness (locked G Γ) z W (β*l^k)) (paid : PaidTurns G B Ω P xs m 1 C l)
    (len : xs.length ≤ k) (order : 2 ≤ k) (hc : 0 ≤ C) (hl : 0 ≤ l) (lt : l ≤ 1)
    (kill : (1-P)*(W*preUnit xs)*calcReal K (inWindow a) = 0) :
    allRegisters.{_,_,u,v} B K P (W*preUnit xs) a l (totalScale β C k) |β| := by
  intro F _ _ _ _ _ R _ _ _ _ φ ψ sep
  have u := (unitary (Op H)).mul_mem uw paid.unit
  refine ⟨fun _ h => joint_word φ ψ hk hp idp u kill h sep,?_⟩
  intro s
  have hL : 0 ≤ totalScale β C k := by unfold totalScale; positivity
  have hd := mul_nonneg (blockFee_nn (Nat.cast_nonneg (α:=ℝ) s) hL |β|) hl
  have h (S : Finset J) (O : Op F) (t : confined φ B S O) (c : Commute (φ P) O) (r : (S.card:ℝ) ≤ (s:ℝ)) :=
    response_blocks hp idp regions backwards uw path paid len order hc hl lt sep t c r
  exact ⟨hd,h,fun _ hj charge _ cut => compare_pulses hk hp idp u kill cut sep hd hj charge h⟩

#print axioms registers_of_path
end Amp
end RTwo
