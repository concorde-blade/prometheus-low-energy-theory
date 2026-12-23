module

public import BlankRegister

public section
namespace RTwo
namespace Records
open Symm Response Stats Amp Relay Pin
variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {P K U : Op H} {G : ROne.Geometry J (Op H)} {B : Finset J → Subring (Op H)}
  {g A a b ε l L M C Jp : ℝ} {s : ℕ}

/-- Physical register marginals for any low-window input, allowing
an entangled reference inside the register. The external fill in the
compression is arbitrary and fixed independently of the input. -/
@[expose] def coherent.{u,v} (B : Finset J → Subring (Op H)) (K P U : Op H) (s : ℕ) (b ε : ℝ) : Prop :=
  ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [FiniteDimensional ℂ F] [Nontrivial F] (R : Type v) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [CompleteSpace R] [FiniteDimensional ℂ R] (φ : Op H →⋆ₐ[ℂ] Op F) (ψ : Op R →⋆ₐ[ℂ] Op F),
    (∀ X Y, Commute (ψ Y) (φ X)) → ∀ (xs : List (Pulse J F R)),
    (∀ x ∈ xs, Pulse.valid φ B P s x) → (∀ x ∈ xs, reversible x) →
    ∀ ρ : Op F, density ρ → φ (calcReal K (closedWindow b))*ρ = ρ → ∀ fill : ℝ,
    let T := φ (P*U)
    let X := (xs.map (Pulse.physical φ ψ K)).prod
    let Y := (xs.map (Pulse.effective φ ψ P (reduced K P U fill))).prod * T
    density (T*ρ*star T) ∧ density (output ψ X ρ) ∧ density (output ψ Y ρ) ∧
      traceNorm (output ψ X ρ - output ψ Y ρ) ≤ fee (xs.map Pulse.count).sum ε

universe u v

theorem interior (net : Regions G B) (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : star U*U = 1) (kill : (1-P)*U*calcReal K (inWindow a) = 0) (lt : b < a)
    (h : experiments.{_,_,u,v} B K P U a l L M Jp) (s : ℕ) :
    coherent.{_,_,u,v} B K P U s b (Response.rate (blockFee s L M*l) (probeRate s Jp) a b) := by
  intro F _ _ _ _ _ R _ _ _ _ φ ψ sep xs ok rev ρ d support fill
  obtain ⟨dt,dx,dy⟩ := recorded_states hk hp idp u kill lt sep xs ok rev d support fill
  refine ⟨dt,dx,dy,record_distance net hk hp idp sep (b:=b) ?_ xs ok d support⟩
  exact fun ys valid => ((h F R φ ψ sep s).2 b lt ys valid).refill hk hp idp sep fill

theorem at_edge (net : Regions G B) (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : star U*U = 1) (kill : (1-P)*U*calcReal K (inWindow (reserve g A l)) = 0)
    (h : endpoint.{_,_,u,v} B K P U g A l L M C) (hA : 1 ≤ A) (hl : 0 ≤ l)
    (hb : b ≤ g-A*l) (strict : l = 0 → b < g) (s : ℕ) :
    coherent.{_,_,u,v} B K P U s b (marginFactor s L M C*l) := by
  have lt : b < reserve g A l := by
    rcases hl.eq_or_lt with e|e
    · subst l; simpa [reserve] using strict rfl
    · exact (margin_lower hA e hb).1
  intro F _ _ _ _ _ R _ _ _ _ φ ψ sep xs ok rev ρ d support fill
  obtain ⟨dt,dx,dy⟩ := recorded_states hk hp idp u kill lt sep xs ok rev d support fill
  exact ⟨dt,dx,dy,record_distance net hk hp idp sep (b:=b) (fun ys hy => h F R φ ψ sep s b hb strict ys hy fill)
    xs ok d support⟩

#print axioms interior
#print axioms at_edge
end Records
end RTwo
