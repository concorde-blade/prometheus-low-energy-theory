module

public import ProbeWord

public section
namespace RTwo
namespace Amp
open Symm Response Reduction

/-- Works also at n = 0, so that no additive constant is lost. -/
theorem count_cost {n : ℕ} {S : ℝ} (p : 0 ≤ S) (h : S ≤ (n:ℝ)) (ε : ℝ) :
    (2*S+S^2)*ε^2/2 ≤ 3*(n:ℝ)^2*ε^2/2 := by
  have t : (n:ℝ) ≤ (n:ℝ)^2 := by
    by_cases e : n = 0
    · simp [e]
    · have m : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
      nlinarith only [m]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [h,t,pow_le_pow_left₀ p h 2]

variable {J H F R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] [Nontrivial F] [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  [FiniteDimensional ℂ R] {φ : Op H →⋆ₐ[ℂ] Op F} {ψ : Op R →⋆ₐ[ℂ] Op F}
  {B : Finset J → Subring (Op H)} {K P U : Op H} {a b δ j v : ℝ}

@[expose] def comparison (φ : Op H →⋆ₐ[ℂ] Op F) (ψ : Op R →⋆ₐ[ℂ] Op F) (K P U : Op H)
    (a b ε : ℝ) (xs : List (Pulse J F R)) : Prop :=
  let E := φ (calcReal K (closedWindow b))
  let X := (xs.map (Pulse.physical φ ψ K)).prod
  let Y := (xs.map (Pulse.effective φ ψ P (reduced K P U a))).prod
  let S := (xs.map (Pulse.weight ψ)).sum
  let n : ℝ := (xs.map Pulse.count).sum
  let err := ‖E * (X-φ (star U*P)*Y*φ (P*U)) * E‖
  err ≤ min 2 ((2*S+S^2)*ε^2/2) ∧ err ≤ min 2 (3*n^2*ε^2/2)

set_option maxHeartbeats 600000 in
theorem compare_pulses (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : U ∈ unitary (Op H)) (kill : (1-P)*U*calcReal K (inWindow a) = 0) (h : b < a)
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (hd : 0 ≤ δ) (hj : 0 ≤ j)
    (charge : reducedCharge φ B P (reduced K P U a) v j)
    (block : ∀ S O, confined φ B S O → Commute (φ P) O → (S.card:ℝ) ≤ v →
      blocks (φ P) (φ U) O (residual ψ O) δ) (xs : List (Pulse J F R))
    (ok : ∀ x ∈ xs, Pulse.valid φ B P v x) : comparison φ ψ K P U a b (rate δ j a b) xs := by
  let ys := xs.map (Pulse.couple φ ψ P K (reduced K P U a))
  have test (g) (mem : g ∈ ys) : pair (φ K) (φ P) (φ U) a δ j g := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact Pulse.to_pair hk hp idp sep hj charge block x (ok x hx)
  have est := paired_words (adj φ hk) (adj φ hp) (idem φ idp) (unit φ u) (inclusion φ hk kill) h hd hj ys test
  simp only [ys,List.map_map] at est
  have weights := Pulse.weight_le φ ψ B P v xs ok
  unfold comparison; dsimp only; rw [calc_real φ hk,map_mul,map_star,map_mul]
  exact ⟨est,est.trans (min_le_min le_rfl (count_cost weights.1 weights.2 _))⟩

#print axioms compare_pulses
end Amp
end RTwo
