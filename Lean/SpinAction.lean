module

public import SymmetricSpin

public section
namespace RTwo
open ROne Symm
variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Geometry J (Op H)} {S T : Op H}

theorem Symm.Preserves.mul (a : Preserves G S) (b : Preserves G T) : Preserves G (S*T) := by
  intro i r X h
  rw [star_mul,show S*T*X*(star T*star S) = S*(T*X*star T)*star S by simp only [mul_assoc]]
  exact a _ _ _ (b i r X h)

namespace Spin
variable [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [FiniteDimensional ℂ H]
  (b : OrthonormalBasis (Config D) ℂ H) (ρ : Distances J)

theorem single_preserves {i : J} (h : S ∈ algebra b {i}) (u : S ∈ unitary (Op H)) :
    Preserves (geometry b ρ) S := by
  intro j r X hx
  by_cases hi : i ∈ ρ.disk j r
  · have m := algebra_mono b (Finset.singleton_subset_iff.mpr hi) h
    exact (algebra b _).mul_mem ((algebra b _).mul_mem m hx) (algebra_star b m)
  · have c := algebra_separated b h hx (Finset.disjoint_singleton_left.mpr hi)
    rw [c.eq,mul_assoc,u.2,mul_one]; exact hx

variable {L : J → Type*} [∀ j, NormedAddCommGroup (L j)] [∀ j, InnerProductSpace ℂ (L j)]
  [∀ j, CompleteSpace (L j)] [∀ j, FiniteDimensional ℂ (L j)]
  (c : ∀ j, OrthonormalBasis (D j) ℂ (L j)) (V : ∀ j, Op (L j))

@[expose] noncomputable def siteProduct (js : List J) := (js.map (fun j => embed b j (c j) (V j))).prod

theorem siteProduct_unitary (hu : ∀ i, V i ∈ unitary (Op (L i))) (js : List J) :
    siteProduct b c V js ∈ unitary (Op H) ∧ Preserves (geometry b ρ) (siteProduct b c V js) := by
  induction js with
  | nil =>
    change (1:Op H) ∈ unitary (Op H) ∧ Preserves (geometry b ρ) 1
    refine ⟨(unitary _).one_mem,?_⟩; intro i r X h; simpa using h
  | cons i js ih =>
    let φ := embed b i (c i)
    have h : φ (V i) ∈ unitary (Op H) := by
      constructor
      · rw [← map_star,← map_mul,(hu i).1,map_one]
      · rw [← map_star,← map_mul,(hu i).2,map_one]
    exact ⟨(unitary _).mul_mem h ih.1,(single_preserves b ρ (embed_mem b i (c i) (V i)) h).mul ih.2⟩

/-- Every on-site product symmetry is included, even if its factors are
not separately symmetries of the interaction. -/
theorem siteProduct_mem (hu : ∀ i, V i ∈ unitary (Op (L i))) (js : List J) (Ω : Set (Op H))
    (term : siteProduct b c V js ∈ Ω) : siteProduct b c V js ∈ localGroup (geometry b ρ) Ω :=
  ⟨term,siteProduct_unitary b ρ c V hu js⟩

#print axioms single_preserves
#print axioms siteProduct_mem
end Spin
end RTwo
