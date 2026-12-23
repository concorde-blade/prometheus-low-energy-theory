module
public import RangeRecords
public import RangeDrive
public import RangeRank
public import RangeCounting

public section
namespace Actual
open RTwo RTwo.Symm RTwo.Relay
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {K P U T : Op H} {B : Finset J → Subring (Op H)}
  {g A l L M b₁ b₂ b ε : ℝ} {s : ℕ}

/-- Only observables, no prerequisites on the constructed unitary. -/
@[expose] def tests (B : Finset J → Subring (Op H)) (K P U : Op H) (s : ℕ) (b ε : ℝ) :=
  coherentOutput B K P U s b ε ∧ histories B K P U s b ε ∧ drivenSmall B K P U s b ε

@[expose] noncomputable def charge (s : ℕ) (L M l p a b : ℝ) :=
  Response.rate (Amp.blockFee s L M*l) (Pin.probeRate s p) a b

theorem run_tests (hp : star P = P) (ip : P*P = P) (hk : star K = K)
    (r : Records.measured B K P U s b ε) (d : Drive.driven B K P U s b ε) : tests B K P U s b ε :=
  ⟨register_output hp ip hk r.1,history_output hp ip hk r.2,drive_output hp ip hk d⟩

theorem all_tests (hp : star P = P) (ip : P*P = P) (hk : star K = K)
    (r : Records.allRecords B K P U T g A l L M b₁ b₂)
    (d : Drive.allDrives B K P U T g A l L M b₁ b₂) :
    (∀ a, a ≤ upperCut g A l → ∀ (s : ℕ) (b : ℝ), b < a →
      tests B K P U s b (charge s L M l (b₁*l) a b) ∧
      ∀ z : ℝ, P*T*P = z • P → tests B K P U s b (charge s L M l (b₂*l^2) a b)) ∧
    (∀ z : ℝ, P*T*P = z • P → ∀ (s : ℕ) (b : ℝ), b ≤ g-A*l → (l = 0 → b < g) →
      tests B K P U s b (marginFactor s L M b₂*l)) := by
  constructor
  · intro a cap s b low
    obtain ⟨r₁,r₂⟩ := r.1 a cap
    obtain ⟨d₁,d₂⟩ := d.1 a cap
    exact ⟨run_tests hp ip hk (r₁ s b low) (d₁ s b low),fun z hz =>
      run_tests hp ip hk (r₂ z hz s b low) (d₂ z hz s b low)⟩
  · intro z hz s b le strict
    exact run_tests hp ip hk (r.2 z hz s b le strict) (d.2 z hz s b le strict)
end Actual
