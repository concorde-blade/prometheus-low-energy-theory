module

public import DriveEquations

public section
namespace RTwo
namespace Drive
open Symm Amp Relay Pin Lines
variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {P K U T : Op H} {B : Finset J → Subring (Op H)}
  {g A a b ε l L M C Jp b₁ b₂ : ℝ} {s : ℕ}

/-- The spectator is incorporated in F. Both equations start at the
identity. The second generator is zero outside the retained space. -/
@[expose] def driven (B : Finset J → Subring (Op H)) (K P U : Op H) (s : ℕ) (b ε : ℝ) : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [FiniteDimensional ℂ F] [Nontrivial F] (φ : Op H →⋆ₐ[ℂ] Op F) (D : ℝ → Op F) (x y : ℝ),
    Pieces D x y → localControl φ B P s D x y →
    ∃ X Y : Op F, ∃ L : ℝ,
      Resolved D (generator (φ K) D) (speed D) x y X L ∧
      Resolved D (generator (φ (P*(U*K*star U)*P)) (trimmed (φ P) D)) (speed D) x y Y L ∧
      0 ≤ L ∧ let E := φ (calcReal K (closedWindow b))
      ‖E*(X-φ (star U*P)*Y*φ (P*U))*E‖ ≤ toll L ε

theorem from_words (hk : star K = K) (hp : star P = P) (idp : P*P = P) (fill : ℝ)
    (w : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [FiniteDimensional ℂ F] [Nontrivial F] (φ : Op H →⋆ₐ[ℂ] Op F) (xs : List (Pulse J F ℂ)),
      (∀ x ∈ xs, Pulse.valid φ B P s x) → comparison φ (silent F) K P U fill b ε xs) :
    driven B K P U s b ε := by
  intro F _ _ _ _ _ φ D x y h loc
  obtain ⟨X,Y,c,fx,fy,nn,fee⟩ := comparison_limit hk hp idp (w F φ) h loc
  obtain ⟨j,k⟩ := resolve_pair hk hp h loc fx fy
  exact ⟨X,Y,c,j,k,nn,fee⟩

@[expose] def inside (B : Finset J → Subring (Op H)) (K P U : Op H) (a l L M Jp : ℝ) : Prop :=
  ∀ (s : ℕ) (b : ℝ), b < a → driven B K P U s b
    (Response.rate (blockFee s L M*l) (probeRate s Jp) a b)

theorem inside_of_words (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (h : experiments.{_,_,0,0} B K P U a l L M Jp) : inside B K P U a l L M Jp := by
  intro s b lt; apply from_words hk hp idp a
  intro F _ _ _ _ _ φ
  exact (h F ℂ φ (silent F) (scalar_sep φ) s).2 b lt

@[expose] def allDrives (B : Finset J → Subring (Op H)) (K P U T : Op H) (g A l L M b₁ b₂ : ℝ) : Prop :=
  (∀ a, a ≤ upperCut g A l → inside B K P U a l L M (b₁*l) ∧
    ∀ z : ℝ, P*T*P = z • P → inside B K P U a l L M (b₂*l^2)) ∧
  ∀ z : ℝ, P*T*P = z • P → ∀ (s : ℕ) (b : ℝ), b ≤ g-A*l → (l = 0 → b < g) →
    driven B K P U s b (marginFactor s L M b₂*l)

theorem drives_of_responses (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (h : allResponses.{_,_,0,0} B K P U T g A l L M b₁ b₂) : allDrives B K P U T g A l L M b₁ b₂ := by
  constructor
  · intro a ha
    obtain ⟨_,lin,quad,_⟩ := h.1 a ha
    exact ⟨inside_of_words hk hp idp lin,fun z hz => inside_of_words hk hp idp (quad z hz)⟩
  · intro z hz s b hb strict
    apply from_words hk hp idp 0
    intro F _ _ _ _ _ φ xs ok
    exact h.2 z hz F ℂ φ (silent F) (scalar_sep φ) s b hb strict xs ok 0

#print axioms from_words
#print axioms inside_of_words
#print axioms drives_of_responses
end Drive
end RTwo
