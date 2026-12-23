module

public import EffectiveCharges

public section
namespace RTwo
namespace Relay
open ROne Symm Amp Response Pin
variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {B : Finset J → Subring (Op H)} {K P U : Op H}

/-- No commutator estimate is an antecedent. For every finite spectator
and mixed sequence, S37 and both S34 bounds are simultaneous outputs. -/
@[expose] def experiments.{u,v} (B : Finset J → Subring (Op H)) (K P U : Op H)
    (a l L M Jp : ℝ) : Prop :=
  ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [FiniteDimensional ℂ F] [Nontrivial F]
    (R : Type v) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] (φ : Op H →⋆ₐ[ℂ] Op F) (ψ : Op R →⋆ₐ[ℂ] Op F),
    (∀ X Y, Commute (ψ Y) (φ X)) → ∀ s : ℕ,
    let j := probeRate s Jp
    let δ := blockFee s L M * l
    reducedCharge φ B P (reduced K P U a) s j ∧
    ∀ b, b < a → ∀ xs : List (Pulse J F R), (∀ x ∈ xs, Pulse.valid φ B P s x) →
      comparison φ ψ K P U a b (Response.rate δ j a b) xs

universe u v
variable [DecidableEq J] [Fintype J] {G : Geometry J (Op H)} {Q : J → Op H}
  {H₀ T : Op H} {t a b c L M q m : ℝ}

set_option maxHeartbeats 900000 in
theorem mixed (net : Regions G B) (site : ∀ i, Q i ∈ B {i})
    (aq : ∀ i, star (Q i) = Q i) (ip : ∀ i, Q i*Q i = Q i) (null : H₀*pin Q Finset.univ = 0)
    (expansion : localExpansion G B (pin Q Finset.univ) U H₀ T t b c)
    (u : U*star U = 1) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (all : allRegisters.{_,_,u,v} B (shifted (shifted (H₀+t • T) q) (-m)) (pin Q Finset.univ) U a |t| L M) :
    let P := pin Q Finset.univ
    let K := shifted (shifted (H₀+t • T) q) (-m)
    experiments.{_,_,u,v} B K P U a |t| L M (b*|t|) ∧
      ∀ z : ℝ, P*T*P = z • P → experiments.{_,_,u,v} B K P U a |t| L M (c*|t|^2) := by
  constructor
  · intro F _ _ _ _ _ R _ _ _ _ φ ψ sep s
    have e := (effective_charges φ net site aq ip null expansion u hb hc s a q m).1
    exact ⟨e,((all F R φ ψ sep).2 s).2.2 _ (by unfold probeRate; positivity) e⟩
  · intro z hz F _ _ _ _ _ R _ _ _ _ φ ψ sep s
    have e := (effective_charges φ net site aq ip null expansion u hb hc s a q m).2 z hz
    exact ⟨e,((all F R φ ψ sep).2 s).2.2 _ (by unfold probeRate; positivity) e⟩

variable {I T₀ : Type*} [Fintype I] [DecidableEq I] [Fintype T₀] [DecidableEq T₀]
  {F : Type u} {R : Type v} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] [Nontrivial F] [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  [CompleteSpace R] [FiniteDimensional ℂ R] {l Jp : ℝ}

omit [DecidableEq J] [Fintype J] in
theorem concrete_mixed (h : experiments.{_,_,u,v} B K P U a l L M Jp) (b₀ : OrthonormalBasis I ℂ H)
    (c₀ : OrthonormalBasis T₀ ℂ R) (d₀ : OrthonormalBasis (I × T₀) ℂ F) (s : ℕ) (low : b < a)
    (xs : List (Pulse J F R)) (ok : ∀ x ∈ xs, Pulse.valid (system b₀ d₀) B P s x) :
    comparison (system b₀ d₀) (register c₀ d₀) K P U a b
      (Response.rate (blockFee s L M*l) (probeRate s Jp) a b) xs :=
  (h F R _ _ (separated b₀ c₀ d₀) s).2 b low xs ok

#print axioms mixed
#print axioms concrete_mixed
end Relay
end RTwo
