module

public import CornerHistory

public section
namespace RTwo
namespace Records
open Symm Amp Relay Pin
variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Nontrivial H] {P K U T : Op H} {G : ROne.Geometry J (Op H)} {B : Finset J → Subring (Op H)}
  {g A a b ε l L M C Jp b₁ b₂ : ℝ} {s : ℕ}

/-- Ordinary finite complex matrices suffice for any record size. -/
@[expose] def measured (B : Finset J → Subring (Op H)) (K P U : Op H) (s : ℕ) (b ε : ℝ) :=
  coherent.{_,_,0,0} B K P U s b ε ∧ Memory.joint B K P U s b ε

theorem measured_of_coherent (net : Regions G B) (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (coh : coherent.{_,_,0,0} B K P U s b ε) : measured B K P U s b ε :=
  ⟨coh,Memory.joint_probabilities net hk hp idp coh⟩

@[expose] def readings (B : Finset J → Subring (Op H)) (K P U : Op H) (a l L M Jp : ℝ) :=
  ∀ (s : ℕ) (b : ℝ), b < a → measured B K P U s b
    (Response.rate (blockFee s L M*l) (probeRate s Jp) a b)

theorem reads_inside (net : Regions G B) (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : star U*U = 1) (kill : (1-P)*U*calcReal K (inWindow a) = 0)
    (h : experiments.{_,_,0,0} B K P U a l L M Jp) : readings B K P U a l L M Jp :=
  fun s _ lt => measured_of_coherent net hk hp idp (interior net hk hp idp u kill lt h s)

@[expose] def allRecords (B : Finset J → Subring (Op H)) (K P U T : Op H) (g A l L M b₁ b₂ : ℝ) :=
  (∀ a, a ≤ upperCut g A l → readings B K P U a l L M (b₁*l) ∧
    ∀ z : ℝ, P*T*P = z • P → readings B K P U a l L M (b₂*l^2)) ∧
  ∀ z : ℝ, P*T*P = z • P → ∀ (s : ℕ) (b : ℝ), b ≤ g-A*l → (l = 0 → b < g) →
    measured B K P U s b (marginFactor s L M b₂*l)

theorem records_of_responses (net : Regions G B) (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : star U*U = 1) (hA : 1 ≤ A) (hl : 0 ≤ l) (le : reserve g A l ≤ upperCut g A l)
    (cut : ∀ c, c ≤ upperCut g A l → completeCut K P U c)
    (h : allResponses.{_,_,0,0} B K P U T g A l L M b₁ b₂) : allRecords B K P U T g A l L M b₁ b₂ := by
  constructor
  · intro a ha
    obtain ⟨_,lin,quad,_⟩ := h.1 a ha
    exact ⟨reads_inside net hk hp idp u (cut a ha).1 lin,
      fun z hz => reads_inside net hk hp idp u (cut a ha).1 (quad z hz)⟩
  · intro z hz s b hb strict
    exact measured_of_coherent net hk hp idp (at_edge net hk hp idp u (cut _ le).1 (h.2 z hz) hA hl hb strict s)

#print axioms reads_inside
#print axioms records_of_responses
end Records
end RTwo
