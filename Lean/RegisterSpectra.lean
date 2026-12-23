module

public import RegisterTensor

public section
namespace RTwo
namespace Amp
open Symm Response Reduction
variable {H F R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  (φ : Op H →⋆ₐ[ℂ] Op F) (ψ : Op R →⋆ₐ[ℂ] Op F) {K P U : Op H} {a b : ℝ}

@[expose] noncomputable def jointGate (A : Op H) (f : ℝ → Op R) :=
  ∑ i : ↥(bins A), φ (bin A i.val) * ψ (f i.val)

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ H] in
theorem adj (hk : star K = K) : star (φ K) = φ K := by rw [← map_star,hk]

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ H] in
theorem idem (id : P*P = P) : φ P * φ P = φ P := by rw [← map_mul,id]

theorem joint_gate (hk : star K = K) (sep : ∀ X Y, Commute (ψ Y) (φ X)) (f : ℝ → Op R) :
    jointGate φ ψ K f = Response.gate (φ K) (fun t => ψ (f t)) := by
  have e : (∑ i : ↥(bins K), φ (bin K i.val)) = 1 := by rw [← map_sum,bins_full hk,map_one]
  calc
    _ = ∑ i : ↥(bins K), Response.gate (φ K) (fun t => ψ (f t)) * φ (bin K i.val) := by
      apply Finset.sum_congr rfl; intro i _
      rw [← (sep _ _).eq,bin,calc_real φ hk]
      exact (on_bin (adj φ hk) (fun t => ψ (f t)) i.val).symm
    _ = _ := by rw [← Finset.mul_sum,e,mul_one]

variable [Nontrivial F] [FiniteDimensional ℂ R]

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] [Nontrivial F] in
theorem register_external (sep : ∀ X Y, Commute (ψ Y) (φ X)) (K P U : Op H)
    (f : ℝ → Op R) (con : ∀ t, ‖f t‖ ≤ 1) : external (φ K) (φ P) (φ U) (fun t => ψ (f t)) :=
  ⟨fun _ => sep _ _,fun _ => sep _ _,fun _ => sep _ _,fun t => (contraction ψ _).trans (con t)⟩

/-- Endpoints are amplified only after constructing U on the original
system. The register operations are expressed on the original atoms. -/
theorem joint_word (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : U ∈ unitary (Op H)) (kill : (1-P)*U*calcReal K (inWindow a) = 0) (h : b < a)
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (fs : List (ℝ → Op R)) (con : ∀ f ∈ fs, ∀ t, ‖f t‖ ≤ 1) :
    let E := φ (calcReal K (closedWindow b))
    let X := (fs.map (jointGate φ ψ K)).prod
    let Y := (fs.map (fun f => φ P * jointGate φ ψ (reduced K P U a) f * φ P)).prod
    E * (X-φ (star U*P)*Y*φ (P*U)) * E = 0 := by
  let lift := fun f : ℝ → Op R => fun t => ψ (f t)
  have ok (g) (hg : g ∈ fs.map lift) : external (φ K) (φ P) (φ U) g := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    exact register_external φ ψ sep K P U f (con f hf)
  have z := spectral_words (adj φ hk) (adj φ hp) (idem φ idp) (unit φ u) (inclusion φ hk kill) h _ ok
  have j : jointGate φ ψ K = Response.gate (φ K) ∘ lift := funext (joint_gate φ ψ hk sep)
  have k (f : ℝ → Op R) : jointGate φ ψ (reduced K P U a) f =
      Response.gate (reduced (φ K) (φ P) (φ U) a) (lift f) := by
    rw [joint_gate φ ψ (adj_reduced hk hp U a) sep,corner]
  dsimp only; simp only [j,k,calc_real φ hk,map_mul,map_star]
  simp only [List.map_map] at z; exact z

#print axioms joint_gate
#print axioms joint_word
end Amp
end RTwo
