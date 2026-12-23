module
public import RangeResponses

public section
namespace Actual
open RTwo RTwo.Symm RTwo.Response RTwo.Relay RTwo.Amp RTwo.Stats RTwo.Memory
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {P U K : Op H} {B : Finset J → Subring (Op H)} {s : ℕ} {b ε : ℝ}

theorem density_back {Y : Op (ran P)} (h : density (place P Y)) : density Y := by
  refine ⟨from_effects (faithful_place P ?_) (fun Z => ?_),?_⟩
  · rw [← place_star,h.1.1]
  · rw [← trace_place P,place_mul,place_mul,← place_star]; exact h.1.effect _
  · rw [← trace_place P]; exact h.2

theorem trace_test (hp : star P = P) (ip : P*P = P) (Y : Op (ran P)) (X : Op H) :
    tr (place P Y * X) = tr (Y * shrink P X) := by
  rw [← trace_place P,place_mul,place_shrink hp ip,← mul_assoc,← mul_assoc,place_right hp ip,
    cycle _ P,← mul_assoc,place_left hp ip]

@[expose] noncomputable def input (P U σ : Op H) : Op (ran P) :=
  ContinuousLinearMap.adjoint (W P U) ∘L σ ∘L W P U

theorem input_place (hp : star P = P) (ip : P*P = P) (U σ : Op H) :
    place P (input P U σ) = P*U*σ*star (P*U) := by
  rw [input,W_shrink,place_shrink hp ip,star_mul,hp]; simp only [mul_assoc]

theorem evolved_input (hp : star P = P) (ip : P*P = P) (U σ : Op H) (Y : Op (ran P)) :
    let Z := place P Y * (P*U)
    Z*σ*star Z = place P (Y * input P U σ * star Y) := by
  dsimp only
  rw [place_mul,place_mul,input_place hp ip,← place_star,star_mul]
  simp only [mul_assoc]

variable {T I : Type*} [Fintype T] [DecidableEq T] [AddGroup I] [DecidableEq I]

@[expose] noncomputable def lower (P : Op H) : Action J T I H → Action J T I (ran P)
  | .capture k f => .capture k f
  | .localGate S O => .localGate S (shrink P O)

theorem small_branch (hp : star P = P) (ip : P*P = P) (hk : star K = K) (U : Op H)
    (xs : List (Action J T I H)) (x : T → I) :
    compressed K P U xs x = place P (branch (shrink P (U*K*star U)) (xs.map (lower P)) x) * (P*U) := by
  induction xs generalizing x with
  | nil =>
    rw [compressed,List.map_nil,branch]; split
    · rw [place_one hp ip,← mul_assoc,ip]
    · rw [map_zero,zero_mul]
  | cons a xs ih =>
    rw [List.map_cons]
    cases a with
    | localGate S O => rw [compressed,lower,branch,place_mul,place_shrink hp ip,ih,mul_assoc (P*O*P)]
    | capture k f =>
      rw [compressed,lower,branch,place_mul,Memory.slice,Memory.slice,reduced,
        calc_range hp ip (rotated_self hk U),ih,mul_assoc (place P _)]

/-- Absolute branch mass, including branches of probability zero. -/
theorem born_small (hp : star P = P) (ip : P*P = P) (hk : star K = K) (U σ : Op H)
    (xs : List (Action J T I H)) (ok : ∀ x ∈ xs, legal B P s x) (a : ℝ) (x : T → I) :
    born (reduced K P U a) (P*U) σ xs x =
      born (shrink P (U*K*star U)) 1 (input P U σ) (xs.map (lower P)) x := by
  rw [corner_probability hk hp ip U σ xs ok a x,small_branch hp ip hk,evolved_input hp ip,trace_place]
  simp only [born,mul_one]

/-- The recorded system starts on ran P, not on the full Hilbert space. -/
@[expose] def histories (B : Finset J → Subring (Op H)) (K P U : Op H) (s : ℕ) (b ε : ℝ) :=
  ∀ (T I : Type) [Fintype T] [DecidableEq T] [AddGroup I] [DecidableEq I] [Fintype I],
    ∀ xs : List (Action J T I H), fresh xs → (∀ x ∈ xs, legal B P s x) →
    ∀ σ : Op H, density σ → spectralProjection K (Set.Iic b)*σ = σ →
      laws (born K 1 σ xs) (born (shrink P (U*K*star U)) 1 (input P U σ) (xs.map (lower P)))
        (Records.fee (xs.map Memory.cost).sum ε/2)

theorem history_output (hp : star P = P) (ip : P*P = P) (hk : star K = K)
    (joint : Memory.joint B K P U s b ε) : histories B K P U s b ε := by
  intro T I _ _ _ _ _ xs clean ok σ state win
  rw [exact_closed hk] at win
  have h := joint T I xs clean ok σ state win 0
  rwa [funext (born_small hp ip hk U σ xs ok 0)] at h

/-- Read the final state by all register observables on the actual small joint space. -/
@[expose] def coherentOutput (B : Finset J → Subring (Op H)) (K P U : Op H) (s : ℕ) (b ε : ℝ) : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [FiniteDimensional ℂ F] [Nontrivial F] (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [CompleteSpace R] [FiniteDimensional ℂ R] (φ : Op H →⋆ₐ[ℂ] Op F) (ψ : Op R →⋆ₐ[ℂ] Op F),
    (∀ X Y, Commute (ψ Y) (φ X)) → ∀ (xs : List (Pulse J F R)),
    (∀ x ∈ xs, Pulse.valid φ B P s x) → (∀ x ∈ xs, Records.reversible x) →
    ∀ ρ : Op F, density ρ → φ (spectralProjection K (Set.Iic b))*ρ = ρ →
    let σ := input (φ P) (φ U) ρ
    let X := (xs.map (Pulse.physical φ ψ K)).prod
    let Y := (xs.map (pulseSmall φ ψ P (shrink P (U*K*star U)))).prod
    density σ ∧ density (output ψ X ρ) ∧ ∃ τ : Op R, density τ ∧
      (∀ Z : Op R, tr (τ*Z) = tr ((Y*σ*star Y)*shrink (φ P) (ψ Z))) ∧
      traceNorm (output ψ X ρ - τ) ≤ Records.fee (xs.map Pulse.count).sum ε

theorem register_output (hp : star P = P) (ip : P*P = P) (hk : star K = K)
    (coh : Records.coherent.{_,_,0,0} B K P U s b ε) : coherentOutput B K P U s b ε := by
  intro F _ _ _ _ _ R _ _ _ _ φ ψ sep xs ok rev ρ d win
  rw [exact_closed hk] at win
  obtain ⟨dt,dx,dy,err⟩ := coh F R φ ψ sep xs ok rev ρ d win 0
  have h := Amp.adj φ hp
  have i := Amp.idem φ ip
  refine ⟨density_back ?_,dx,_,dy,?_,err⟩
  · rw [input_place h i,← map_mul]; exact dt
  · intro Z
    have e : place (φ P) (xs.map (pulseSmall φ ψ P (shrink P (U*K*star U)))).prod * (φ P * φ U) =
        (xs.map (Pulse.effective φ ψ P (reduced K P U 0))).prod * φ (P*U) := by
      rw [map_mul φ P U,← mul_assoc _ (φ P) (φ U),place_right h i,
        ← mul_assoc _ (φ P) (φ U),list_exact φ ψ hp ip hk sep]
    rw [output,Stats.read,← e,evolved_input h i,trace_test h i]
end Actual
