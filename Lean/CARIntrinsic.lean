module

public import CARAlphabets

public section
namespace RTwo
namespace CAR
open ROne Symm ImageUnits
variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {L : J → Type*} [∀ i, NormedAddCommGroup (L i)] [∀ i, InnerProductSpace ℂ (L i)]
  [∀ i, CompleteSpace (L i)] (ι : ∀ i, Op (L i) →⋆ₐ[ℂ] Op H) (R : ∀ i, Op (L i))

/-- Basis-free physical letters: R is the odd projection. This definition
is made before, and independently of, the choice of site Hamiltonians. -/
@[expose] def localLetters : Letters J (Op H) := fun i p x =>
  ∃ a : Op (L i), Swap true p (1 - (2:ℝ) • R i) a ∧ x = ι i a

theorem local_stable (adj : ∀ i, star (R i) = R i) : Stable (localLetters ι R) := by
  intro i p x h
  obtain ⟨a,sa,rfl⟩ := h
  refine ⟨star a,?_,map_star _ _ |>.symm⟩
  have e := congrArg star sa
  apply Swap.flip; cases p <;> simpa [Swap,star_mul,adj] using e

variable [∀ i, FiniteDimensional ℂ (L i)] {D : J → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  (b : ∀ i, OrthonormalBasis (D i) ℂ (L i)) (ε : ∀ i, D i → Bool)
  (eq : ∀ i, spectral (lineProj (b i)) (fun a => signValue (ε i a)) = 1 - (2:ℝ) • R i)

@[expose] noncomputable def frames (i : J) : Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H :=
  (ι i).comp (coord (b i)).symm.toStarAlgHom

theorem frames_diag (i : J) (e : D i → ℝ) : diag (frames ι b i) e = ι i (spectral (lineProj (b i)) e) := by
  rw [diag,← coord_spectral (b i)]
  change ι i ((coord (b i)).symm (coord (b i) _)) = _; rw [(coord (b i)).symm_apply_apply]

include eq

theorem single_letter (i : J) (a c : D i) :
    localLetters ι R i (ε i a ^^ ε i c) (entry (frames ι b i) a c) := by
  refine ⟨(coord (b i)).symm (Matrix.single a c 1),?_,rfl⟩
  rw [← eq i]
  have k := sign_same (J:=Unit) (D:=fun _ => D i) (fun _ => (coord (b i)).symm.toStarAlgHom)
    (fun _ => ε i) () a c
  have r : spectral (lineProj (b i)) (fun a => signValue (ε i a)) =
      (coord (b i)).symm (Matrix.diagonal fun a => (signValue (ε i a) : ℂ)) := by
    rw [← coord_spectral (b i),(coord (b i)).symm_apply_apply]
  rw [r]; exact k

theorem forward : Expands (sites (frames ι b) ε) (localLetters ι R) := by
  rintro i _ _ ⟨a,c,rfl,rfl⟩; exact .atom (Finset.mem_singleton_self _) (single_letter ι R b ε eq i a c)

theorem in_frames {i : J} {p : Bool} {x : Op (L i)} (h : Swap true p (1 - (2:ℝ) • R i) x) :
    Swap true p (Matrix.diagonal fun a => (signValue (ε i a) : ℂ)) (coord (b i) x) := by
  rw [← eq i] at h
  have v := congrArg (coord (b i)) h
  cases p <;> simpa [Swap,coord_spectral] using v

theorem backward : Expands (localLetters ι R) (sites (frames ι b) ε) := by
  rintro i p _ ⟨x,h,rfl⟩
  let M := coord (b i) x
  have a : ι i x = frames ι b i M := by
    change _ = ι i ((coord (b i)).symm (coord (b i) x)); rw [(coord (b i)).symm_apply_apply]
  have m : Swap true p (Matrix.diagonal fun a => (signValue (ε i a) : ℂ)) M := in_frames R b ε eq h
  rw [a,matrix_letters M]; simp only [map_sum,map_smul]
  apply Word.sum; intro u _; apply Word.sum; intro v _
  by_cases e : p = (ε i u ^^ ε i v)
  · rw [e]; exact (site_unit (frames ι b) ε i u v).scale _
  · rw [sign_entries _ _ m u v e,zero_smul]; exact .zero _

theorem frame_relations (gr : Graded (localLetters ι R)) : Relations (frames ι b) ε :=
  fun i j h a c d f => gr h (single_letter ι R b ε eq i a c) (single_letter ι R b ε eq j d f)

#print axioms local_stable
#print axioms forward
#print axioms backward
#print axioms frame_relations
end CAR
end RTwo
