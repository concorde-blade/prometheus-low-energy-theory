module

public import CoherentRecords

public section
namespace RTwo
namespace Memory
open Symm Response Stats Amp Records
universe u v
variable {J H : Type*} {F : Type u} {R : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {P K U : Op H} {G : ROne.Geometry J (Op H)} {B : Finset J → Subring (Op H)}
  {b ε : ℝ} {s : ℕ}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F] [Nontrivial F]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R] [FiniteDimensional ℂ R]
  {φ : Op H →⋆ₐ[ℂ] Op F} {ψ : Op R →⋆ₐ[ℂ] Op F} {ρ : Op F}
  {I T : Type*} [Fintype T] [DecidableEq T] [AddGroup I] [DecidableEq I] [Fintype I]
  (d : OrthonormalBasis (T → I) ℂ R)

@[expose] def laws (p q : (T → I) → ℝ) (r : ℝ) : Prop :=
  ((∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) ∧ ((∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1) ∧ tv p q ≤ r

set_option maxHeartbeats 1000000 in
/-- Initial memory is blank. Physical and compressed marginal states
are compared *once*, after all bin measurements have been written. -/
theorem history_law (net : Regions G B) (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (coh : coherent.{_,_,u,v} B K P U s b ε) (sep : ∀ X Y, Commute (ψ Y) (φ X))
    (xs : List (Action J T I H)) (clean : fresh xs) (ok : ∀ x ∈ xs, legal B P s x)
    (st : density ρ) (win : φ (calcReal K (closedWindow b))*ρ = ρ) (init : ψ (lineProj d 0)*ρ = ρ) (fill : ℝ) :
    let σ := marginal φ ρ
    laws (born K 1 σ xs) (born (reduced K P U fill) (P*U) σ xs) (fee (xs.map cost).sum ε/2) := by
  obtain ⟨valid,rev⟩ := encoded_law φ d net xs ok
  obtain ⟨_,x,y,bound⟩ := coh F R φ ψ sep _ valid rev ρ st win fill
  have hd := adj_reduced hk hp U fill
  rw [unpin hd idp (reduced_comm P K U fill idp) sep _ valid] at y bound
  rw [encoded_count] at bound
  have l := distribution (line_resolution d) x
  have r := distribution (line_resolution d) y
  have e := (readout (line_resolution d) _ _).trans (div_le_div_of_nonneg_right bound (by norm_num : (0:ℝ) ≤ 2))
  have a := funext (outcome d hk sep st init xs clean 1)
  have c := funext (outcome d hd sep st init xs clean (P*U))
  rw [map_one φ,mul_one] at a
  dsimp only; rw [← a,← c]
  exact ⟨l,r,e⟩

/-- No register is part of the input to the probability theorem. The
number of slots, the outcome alphabet and the energy bins can vary. -/
@[expose] def joint (B : Finset J → Subring (Op H)) (K P U : Op H) (s : ℕ) (b ε : ℝ) : Prop :=
  ∀ (T I : Type) [Fintype T] [DecidableEq T] [AddGroup I] [DecidableEq I] [Fintype I],
    ∀ xs : List (Action J T I H), fresh xs → (∀ x ∈ xs, legal B P s x) →
    ∀ σ : Op H, density σ → calcReal K (closedWindow b)*σ = σ → ∀ fill : ℝ,
      laws (born K 1 σ xs) (born (reduced K P U fill) (P*U) σ xs) (fee (xs.map cost).sum ε/2)

variable [Nontrivial H]
set_option maxHeartbeats 1000000 in
theorem joint_probabilities (net : Regions G B) (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (coh : coherent.{_,_,0,0} B K P U s b ε) : joint B K P U s b ε := by
  intro T I _ _ _ _ _ xs clean ok σ st win fill
  let N := Fin (Module.finrank ℂ H)
  have fact : 0 < Module.finrank ℂ H := Module.finrank_pos
  let _ : Nonempty N := ⟨⟨0,fact⟩⟩
  let h := stdOrthonormalBasis ℂ H
  let c := EuclideanSpace.basisFun (T → I) ℂ
  let z := EuclideanSpace.basisFun (N × (T → I)) ℂ
  obtain ⟨τ,dens,w,init,m⟩ := blank h c z 0 st win
  have r := history_law c net hk hp idp coh (separated h c z) xs clean ok dens w init fill
  simpa only [m] using r

#print axioms history_law
#print axioms joint_probabilities
end Memory
end RTwo
