module
public import RangeSpectra

public section
namespace Actual
open RTwo RTwo.Symm RTwo.Response RTwo.Relay RTwo.Amp
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {J H F R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  (φ : Op H →⋆ₐ[ℂ] Op F) (ψ : Op R →⋆ₐ[ℂ] Op F) {P U K : Op H}

/-- Amplification of the small system into the small joint space. -/
@[expose] noncomputable def amplify (P : Op H) (Y : Op (ran P)) : Op (ran (φ P)) :=
  shrink (φ P) (φ (place P Y))

theorem expose_amplify (hp : star P = P) (ip : P*P = P) (Y : Op (ran P)) :
    place (φ P) (amplify φ P Y) = φ (place P Y) := by
  rw [amplify,place_shrink (Amp.adj φ hp) (Amp.idem φ ip),← map_mul,place_left hp ip,
    ← map_mul,place_right hp ip]

theorem faithful_place (P : Op H) : Function.Injective (place P) := by
  intro X Y e; rw [← shrink_place P X,e,shrink_place]

theorem amplify_one (hp : star P = P) (ip : P*P = P) : amplify φ P 1 = 1 := by
  apply faithful_place (φ P)
  rw [expose_amplify φ hp ip,place_one hp ip,place_one (Amp.adj φ hp) (Amp.idem φ ip)]

theorem amplify_mul (hp : star P = P) (ip : P*P = P) (X Y : Op (ran P)) :
    amplify φ P (X*Y) = amplify φ P X * amplify φ P Y := by
  apply faithful_place (φ P)
  rw [expose_amplify φ hp ip,place_mul,map_mul,place_mul,expose_amplify φ hp ip,expose_amplify φ hp ip]

theorem amplify_star (hp : star P = P) (ip : P*P = P) (Y : Op (ran P)) :
    amplify φ P (star Y) = star (amplify φ P Y) := by
  apply faithful_place (φ P)
  rw [expose_amplify φ hp ip,← place_star,map_star,← place_star,expose_amplify φ hp ip]

theorem amplify_shrink (hp : star P = P) (ip : P*P = P) (X : Op H) :
    amplify φ P (shrink P X) = shrink (φ P) (φ X) := by
  apply faithful_place (φ P)
  rw [expose_amplify φ hp ip,place_shrink hp ip,map_mul,map_mul,place_shrink (Amp.adj φ hp) (Amp.idem φ ip)]

/-- A literal small-space gate. Its spectral argument is the Hamiltonian on
ran P, not any padded matrix. Repeated energies enter only once. -/
@[expose] noncomputable def readSmall (P : Op H) (B : Op (ran P)) (f : ℝ → Op R) : Op (ran (φ P)) :=
  ∑ i : ↥(bins B), shrink (φ P) (ψ (f i.val)) * amplify φ P (spectralProjection B {i.val})

theorem singleton_bin {A : Op H} (ha : star A = A) (t : ℝ) : spectralProjection A {t} = bin A t := by
  rw [← orthogonal ha,projector,bin]; congr 1

theorem read_column (hp : star P = P) (ip : P*P = P) (hk : star K = K)
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (U : Op H) (a : ℝ) (f : ℝ → Op R) (t : ℝ) :
    let B := shrink P (U*K*star U)
    φ P * (jointGate φ ψ (reduced K P U a) f * φ (place P (bin B t))) =
      place (φ P) (shrink (φ P) (ψ (f t)) * amplify φ P (spectralProjection B {t})) := by
  have d := adj_reduced hk hp U a
  have z := rotated_self hk U
  have e := congrArg φ (padded_column hp ip z a t)
  rw [map_mul,real_smul] at e
  dsimp only
  rw [joint_gate φ ψ d sep,gate_eigen (Amp.adj φ d) e,singleton_bin (shrink_self P z),place_mul,
    expose_amplify φ hp ip,place_shrink (Amp.adj φ hp) (Amp.idem φ ip),mul_assoc (φ P * ψ (f t)),
    ← map_mul,place_left hp ip,mul_assoc (φ P) (ψ (f t))]

theorem read_exact (hp : star P = P) (ip : P*P = P) (hk : star K = K)
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (U : Op H) (a : ℝ) (f : ℝ → Op R) :
    φ P * jointGate φ ψ (reduced K P U a) f * φ P =
      place (φ P) (readSmall φ ψ P (shrink P (U*K*star U)) f) := by
  let B := shrink P (U*K*star U)
  have e := Finset.sum_congr (s₁:=Finset.univ (α:=↥(bins B))) rfl
    (fun i _ => read_column φ ψ hp ip hk sep U a f i.val)
  simp only [← Finset.mul_sum,← map_sum] at e
  rw [bins_full (shrink_self P (rotated_self hk U)),place_one hp ip] at e
  rw [mul_assoc,readSmall]; exact e

@[expose] noncomputable def pulseSmall (P : Op H) (B : Op (ran P)) : Pulse J F R → Op (ran (φ P))
  | .read f => readSmall φ ψ P B f
  | .probe _ O => shrink (φ P) O

theorem pulse_exact (hp : star P = P) (ip : P*P = P) (hk : star K = K)
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (U : Op H) (a : ℝ) (x : Pulse J F R) :
    Pulse.effective φ ψ P (reduced K P U a) x =
      place (φ P) (pulseSmall φ ψ P (shrink P (U*K*star U)) x) := by
  cases x with
  | read f => exact read_exact φ ψ hp ip hk sep U a f
  | probe _ O => exact (place_shrink (Amp.adj φ hp) (Amp.idem φ ip) O).symm

/-- The final factor Q cannot be deleted: for the empty list the ambient product is 1. -/
theorem list_exact (hp : star P = P) (ip : P*P = P) (hk : star K = K)
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (U : Op H) (a : ℝ) (xs : List (Pulse J F R)) :
    (xs.map (Pulse.effective φ ψ P (reduced K P U a))).prod * φ P =
      place (φ P) (xs.map (pulseSmall φ ψ P (shrink P (U*K*star U)))).prod := by
  induction xs with
  | nil => rw [List.map_nil,List.prod_nil,one_mul,List.map_nil,List.prod_nil,place_one (Amp.adj φ hp) (Amp.idem φ ip)]
  | cons x xs ih => rw [List.map_cons,List.prod_cons,mul_assoc,ih,pulse_exact φ ψ hp ip hk sep,
      List.map_cons,List.prod_cons,place_mul]

theorem word_exact (hp : star P = P) (ip : P*P = P) (hk : star K = K)
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (U : Op H) (a : ℝ) (xs : List (Pulse J F R)) :
    φ (star U * P) * (xs.map (Pulse.effective φ ψ P (reduced K P U a))).prod * φ (P * U) =
      W (φ P) (φ U) ∘L (xs.map (pulseSmall φ ψ P (shrink P (U*K*star U)))).prod ∘L
        ContinuousLinearMap.adjoint (W (φ P) (φ U)) := by
  rw [W_place,map_mul,map_star,map_mul,← mul_assoc,mul_assoc _ _ (φ P),list_exact φ ψ hp ip hk sep,
    mul_assoc (star (φ U)) (φ P),place_left (Amp.adj φ hp) (Amp.idem φ ip)]
end Actual
