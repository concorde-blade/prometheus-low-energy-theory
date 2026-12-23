module

public import SpinExperiments

public section
namespace RTwo
namespace Relay
open Symm Amp Response Pin
variable {s : ℕ} {L M l Jp a b : ℝ}

@[expose] noncomputable def wordFactor (s : ℕ) (L M : ℝ) := 2*blockFee s L M + 424*(s+1)

theorem rate_dom (hL : 0 ≤ L) (hl : 0 ≤ l) (hp : 0 ≤ Jp) (low : b < a) (s : ℕ) (M : ℝ) :
    let ε := Response.rate (blockFee s L M*l) (probeRate s Jp) a b
    0 ≤ ε ∧ ε ≤ wordFactor s L M * (l+Jp/(a-b)) := by
  have b₀ := blockFee_nn (Nat.cast_nonneg (α:=ℝ) s) hL M
  have p := sub_pos.mpr low
  simp only [Response.rate,probeRate,wordFactor]
  constructor
  · positivity
  · have z := mul_nonneg b₀ (div_nonneg hp p.le)
    have k : 0 ≤ ((s:ℝ)+1)*l := by positivity
    simp only [div_eq_mul_inv] at z ⊢
    linarith only [z,k]

universe u v
variable {J H : Type*} {F : Type u} {R : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] [Nontrivial F] [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  [CompleteSpace R] [FiniteDimensional ℂ R] {B : Finset J → Subring (Op H)} {K P U : Op H}

set_option maxHeartbeats 500000 in
/-- Formula S34 in its usual (S+S²) and n² forms with an explicit
volume-independent coefficient. There is no projection between pulses. -/
theorem word_bound (h : experiments.{_,_,u,v} B K P U a l L M Jp) (hL : 0 ≤ L) (hl : 0 ≤ l) (hp : 0 ≤ Jp)
    (φ : Op H →⋆ₐ[ℂ] Op F) (ψ : Op R →⋆ₐ[ℂ] Op F) (sep : ∀ X Y, Commute (ψ Y) (φ X))
    (low : b < a) (xs : List (Pulse J F R)) (ok : ∀ x ∈ xs, Pulse.valid φ B P s x) :
    let E := φ (calcReal K (closedWindow b))
    let X := (xs.map (Pulse.physical φ ψ K)).prod
    let Y := (xs.map (Pulse.effective φ ψ P (reduced K P U a))).prod
    let S := (xs.map (Pulse.weight ψ)).sum
    let n : ℝ := (xs.map Pulse.count).sum
    let err := ‖E * (X-φ (star U*P)*Y*φ (P*U)) * E‖
    let ε := l+Jp/(a-b)
    err ≤ min 2 ((wordFactor s L M)^2*(S+S^2)*ε^2) ∧
    err ≤ min 2 (3/2*(wordFactor s L M)^2*n^2*ε^2) := by
  have est := (h F R φ ψ sep s).2 b low xs ok
  have w := (Pulse.weight_le φ ψ B P s xs ok).1
  obtain ⟨nn,bound⟩ := rate_dom hL hl hp low s M
  have sqb := pow_le_pow_left₀ nn bound 2
  let S := (xs.map (Pulse.weight ψ)).sum
  let n : ℝ := (xs.map Pulse.count).sum
  have d : 0 ≤ 2*S+S^2 := add_nonneg (mul_nonneg (by norm_num) w) (sq_nonneg _)
  constructor
  · apply est.1.trans; apply min_le_min le_rfl
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sqb d) (by norm_num : (0:ℝ) ≤ 2)).trans
    have y := mul_nonneg (sq_nonneg S) (sq_nonneg (wordFactor s L M*(l+Jp/(a-b))))
    dsimp only [S] at y ⊢; linarith only [y]
  · apply est.2.trans; apply min_le_min le_rfl
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sqb (by positivity : 0 ≤ 3*n^2))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold n; ring)

#print axioms rate_dom
#print axioms word_bound
end Relay
end RTwo
