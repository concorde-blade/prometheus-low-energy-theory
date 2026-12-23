module
public import RangeLines

public section
namespace Actual
open RTwo RTwo.Symm RTwo.Response RTwo.Relay RTwo.Amp
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
universe u v
variable {J H : Type*} {F : Type u} {R : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [FiniteDimensional ℂ F] [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  [CompleteSpace R] (φ : Op H →⋆ₐ[ℂ] Op F) (ψ : Op R →⋆ₐ[ℂ] Op F)
  {K P U T : Op H} {a b g A l L M b₁ b₂ : ℝ} {s : ℕ} {B : Finset J → Subring (Op H)}

theorem exact_closed (hk : star K = K) (b : ℝ) : spectralProjection K (Set.Iic b) = calcReal K (closedWindow b) := by
  rw [← orthogonal hk,projector]; congr 1

/-- Inputs and outputs use genuine spectral subspaces. No exterior energy appears. -/
@[expose] noncomputable def discrepancy (K P U : Op H) (b : ℝ) (xs : List (Pulse J F R)) :=
  let E := φ (spectralProjection K (Set.Iic b))
  let X := (xs.map (Pulse.physical φ ψ K)).prod
  let Y := (xs.map (pulseSmall φ ψ P (shrink P (U*K*star U)))).prod
  let V := W (φ P) (φ U)
  ‖E * (X - (V ∘L Y ∘L ContinuousLinearMap.adjoint V)) * E‖

theorem discrepancy_eq (hp : star P = P) (ip : P*P = P) (hk : star K = K)
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (U : Op H) (a b : ℝ) (xs : List (Pulse J F R)) :
    let E := φ (calcReal K (closedWindow b))
    let X := (xs.map (Pulse.physical φ ψ K)).prod
    let Y := (xs.map (Pulse.effective φ ψ P (reduced K P U a))).prod
    discrepancy φ ψ K P U b xs = ‖E * (X-φ (star U*P)*Y*φ (P*U)) * E‖ := by
  dsimp only [discrepancy]
  rw [word_exact φ ψ hp ip hk sep,exact_closed hk]

variable [Nontrivial F] [FiniteDimensional ℂ R]

theorem word_inside {p : ℝ} (hp : star P = P) (ip : P*P = P) (hk : star K = K)
    (ex : experiments.{_,_,u,v} B K P U a l L M p) (hL : 0 ≤ L) (hl : 0 ≤ l) (h : 0 ≤ p)
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (low : b < a) (xs : List (Pulse J F R))
    (ok : ∀ x ∈ xs, Pulse.valid φ B P s x) :
    let S := (xs.map (Pulse.weight ψ)).sum
    let n : ℝ := (xs.map Pulse.count).sum
    let ε := l+p/(a-b)
    discrepancy φ ψ K P U b xs ≤ min 2 ((wordFactor s L M)^2*(S+S^2)*ε^2) ∧
    discrepancy φ ψ K P U b xs ≤ min 2 (3/2*(wordFactor s L M)^2*n^2*ε^2) := by
  dsimp only
  rw [discrepancy_eq φ ψ hp ip hk sep U a b xs]
  exact word_bound ex hL hl h φ ψ sep low xs ok

theorem word_endpoint (hp : star P = P) (ip : P*P = P) (hk : star K = K)
    (ex : endpoint.{_,_,u,v} B K P U g A l L M b₂)
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (edge : b ≤ g-A*l) (strict : l = 0 → b < g)
    (xs : List (Pulse J F R)) (ok : ∀ x ∈ xs, Pulse.valid φ B P s x) :
    let S := (xs.map (Pulse.weight ψ)).sum
    let n : ℝ := (xs.map Pulse.count).sum
    let ε := marginFactor s L M b₂*l
    discrepancy φ ψ K P U b xs ≤ min 2 ((2*S+S^2)*ε^2/2) ∧
    discrepancy φ ψ K P U b xs ≤ min 2 (3*n^2*ε^2/2) := by
  dsimp only
  rw [discrepancy_eq φ ψ hp ip hk sep U 0 b xs]
  exact ex F R φ ψ sep s b edge strict xs ok 0
end Actual
