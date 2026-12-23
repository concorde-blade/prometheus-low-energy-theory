module

public import CARIntrinsic

public section
namespace RTwo
namespace CAR
open ROne Symm Spin Thermal ImageUnits SiteReset Relay
variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {L : J → Type*} [∀ i, NormedAddCommGroup (L i)] [∀ i, InnerProductSpace ℂ (L i)]
  [∀ i, CompleteSpace (L i)] (ι : ∀ i, Op (L i) →⋆ₐ[ℂ] Op H) (R : ∀ i, Op (L i))
  {g top : ℝ}

theorem product_original (ar : ∀ i, star (R i) = R i) (gr : Graded (localLetters ι R))
    {h : J → Op H} {T : Finset J → Op H} (V : ∀ i, Op (L i)) (unit : ∀ i, V i ∈ unitary (Op (L i)))
    (degree : ∀ i, ∃ p, Swap true p (1 - (2:ℝ) • R i) (V i)) (js : List J)
    (comm : (js.map (fun i => ι i (V i))).prod ∈ termsComm h T) :
    (js.map (fun i => ι i (V i))).prod ∈ group (localLetters ι R) h T := by
  apply products_mem gr (local_stable ι R ar) _ _ _ js comm
  · exact fun i => Amp.unit _ (unit i)
  · intro i; obtain ⟨p,w⟩ := degree i
    exact ⟨p,.atom (Finset.mem_singleton_self _) ⟨V i,w,rfl⟩⟩

variable [Fintype J] [∀ i, FiniteDimensional ℂ (L i)]

theorem geom_eq {B C : Finset J → Subring (Op H)} (s : Support B) (t : Support C)
    (eq : B = C) (ρ : Distances J) : s.geom ρ = t.geom ρ := by subst C; rfl

/-- All inputs to the matrix-unit theorem obtained from the original
non-diagonal site model. Both the local net and symmetry group are exact. -/
theorem inputs (ar : ∀ i, star (R i) = R i) (ir : ∀ i, R i * R i = R i)
    (gr : Graded (localLetters ι R)) (A Q : ∀ i, Op (L i)) (ca : ∀ i, Commute (A i) (R i))
    (ha : ∀ i, star (A i) = A i) (hq : ∀ i, star (Q i) = Q i) (iq : ∀ i, Q i * Q i = Q i)
    (ker : ∀ i, Q i ≠ 1) (hg : 0 < g) (gt : g ≤ top)
    (lo : ∀ i x, g*form (Q i) x ≤ form (A i) x) (hi : ∀ i x, form (A i) x ≤ top*form (Q i) x) :
    let D := fun i => Fin (Module.finrank ℂ (L i))
    ∃ (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (ε : ∀ i, D i → Bool) (E : ∀ i, D i → ℝ)
      (rel : Relations φ ε), (∀ i, ∃ a, E i a = 0) ∧ (∀ i a, E i a = 0 ∨ g ≤ E i a ∧ E i a ≤ top) ∧
      onsite φ E = (fun i => ι i (A i)) ∧ bad φ E = (fun i => ι i (Q i)) ∧ activity E = siteActivity A Q ∧
      even (sites φ ε) = even (localLetters ι R) ∧ group (sites φ ε) = group (localLetters ι R) ∧
      ∀ ρ, trueNet rel ρ = (supports gr (local_stable ι R ar)).geom ρ := by
  choose b E ε ae qe pe good bands using fun i => homogeneous_basis (ha i) (hq i) (iq i) (ker i) hg gt
    (lo i) (hi i) (ar i) (ir i) (ca i)
  have f := forward ι R b ε pe
  have r := backward ι R b ε pe
  refine ⟨frames ι b,ε,E,frame_relations ι R b ε pe gr,good,bands,?_,?_,?_,equal_net f r,?_,?_⟩
  · funext i; exact (frames_diag ι b i (E i)).trans (congrArg _ (ae i))
  · funext i; exact (frames_diag ι b i _).trans (congrArg _ (qe i).symm)
  · funext β i; symm
    exact activity_trace E β i (b i) (fun a => (bands i a).elim (fun h => h.ge) (fun h => hg.le.trans h.1))
      (ae i) (qe i)
  · funext h T; exact equal_group f r h T
  · intro ρ; exact geom_eq _ _ (equal_net f r) ρ

#print axioms product_original
#print axioms inputs
end CAR
end RTwo
