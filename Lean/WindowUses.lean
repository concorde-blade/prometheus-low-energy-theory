module

public import FillPulses

public section
namespace RTwo
namespace Relay
open Symm Amp Response Lines
universe u v w
variable {J : Type*} {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {G : ROne.Geometry J (Op H)} {B : Finset J → Subring (Op H)}
  {g A a l L M C : ℝ} {K P U : Op H}

/-- The reference compression may carry any dummy exterior value, in
particular the original endpoint even if that very endpoint is tested. -/
@[expose] def endpoint.{i,j} (B : Finset J → Subring (Op H)) (K P U : Op H) (g A l L M C : ℝ) : Prop :=
  ∀ (F : Type i) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [FiniteDimensional ℂ F] [Nontrivial F]
    (R : Type j) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] (φ : Op H →⋆ₐ[ℂ] Op F) (ψ : Op R →⋆ₐ[ℂ] Op F),
    (∀ X Y, Commute (ψ Y) (φ X)) → ∀ (s : ℕ) (b : ℝ), b ≤ g-A*l → (l = 0 → b < g) →
    ∀ xs : List (Pulse J F R), (∀ x ∈ xs, Pulse.valid φ B P s x) → ∀ fill : ℝ,
      comparison φ ψ K P U fill b (marginFactor s L M C*l) xs

theorem endpoint_of_quadratic (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (e : experiments.{_,_,u,v} B K P U (reserve g A l) l L M (C*l^2))
    (hL : 0 ≤ L) (hc : 0 ≤ C) (hA : 1 ≤ A) (hl : 0 ≤ l) : endpoint.{_,_,u,v} B K P U g A l L M C := by
  intro F _ _ _ _ _ R _ _ _ _ φ ψ sep s b hb strict xs ok fill
  obtain ⟨lt,nn,r⟩ := shrinking_rate hL hc hA hl hb strict s M
  have h := (e F R φ ψ sep s).2 b lt xs ok
  exact (h.enlarge (Pulse.weight_le φ ψ B P s xs ok).1 nn r).refill hk hp idp sep fill

@[expose] def lineTests (K P U : Op H) (a : ℝ) : Prop :=
  ∀ x, calcReal K (inWindow a) x = x → ∀ O : Op H,
    let D := reduced K P U a
    let y := (P*(U*O*star U)*P) ((P*U) x)
    (∀ f : ℝ → ℝ, (∀ t, a ≤ t → f t = 0) → calcReal D f y = U (calcReal K f (O x))) ∧
    ∀ t : ℝ, t < a → Lines.mass D y t = Lines.mass K (O x) t

theorem test_lines (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : star U*U = 1) (v : U*star U = 1) (kill : (1-P)*U*calcReal K (inWindow a) = 0) :
    lineTests K P U a := fun _ init O =>
  ⟨filtered_vectors hk hp idp u v kill init O,fun _ lt => exact_line hk hp idp u v kill init O lt⟩

@[expose] def groundTests (B : Finset J → Subring (Op H)) (K P U : Op H) (a g l L M C : ℝ) : Prop :=
  ∀ x : H, K x = 0 → ‖x‖ = 1 →
    let D := reduced K P U a
    let y := (P*U) x
    P (U x) = U x ∧ ‖y‖ = 1 ∧ D y = 0 ∧
    ∀ (s : ℕ) (S : Finset J) (O : Op H), O ∈ B S → ‖O‖ ≤ 1 → Commute P O → S.card ≤ s →
      variation K D (O x) ((P*O*P) y) ≤ min 2 (6*(lineFactor s L M C g*l)^2)

variable [Nontrivial H]

theorem test_ground (h : experiments.{_,_,w,0} B K P U a l L M (C*l))
    (net : Regions G B) (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : star U*U = 1) (kill : (1-P)*U*calcReal K (inWindow a) = 0)
    (hL : 0 ≤ L) (hc : 0 ≤ C) (hg : 0 < g) (hl : 0 ≤ l) (cut : g/2 ≤ a) :
    groundTests B K P U a g l L M C := by
  intro x zero unit
  have ha : 0 < a := lt_of_lt_of_le (by positivity) cut
  obtain ⟨ref,n,red⟩ := ground_reference hk u kill ha zero unit
  refine ⟨ref,n,red,?_⟩
  intro s S O loc con c size
  have z := ground_variation h net hk hp idp loc con c size ha zero unit
  have r := ground_rate hL hc hg hl cut s M
  exact z.trans (min_le_min le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.1 r.2 2) (by norm_num)))

#print axioms endpoint_of_quadratic
#print axioms test_lines
#print axioms test_ground
end Relay
end RTwo
