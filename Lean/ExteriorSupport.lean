module

public import TwoDuhamel

public section
namespace RTwo
open ROne
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {D E F : Finset J → A} {a : J → A} {x : A} {S W V : Finset J}

/-- A sufficient support test for odd or even inputs: commuting with all
exterior even operators. No odd/odd commutation is used. -/
@[expose] def Exterior (B : Finset J → Subring A) (S : Finset J) (x : A) :=
  ∀ X y, y ∈ B X → Disjoint S X → Commute x y

omit [Fintype J] [DecidableEq J] in
theorem Exterior.sees (p : Exterior B S x) (site : ∀ j, a j ∈ B {j}) (mem : ∀ X, F X ∈ B X) :
    Sees a F S x :=
  ⟨fun j hj => p _ _ (site j) (Finset.disjoint_singleton_right.mpr hj),fun X hX => p _ _ (mem X) hX⟩

omit [Fintype J] [DecidableEq J] in
theorem Exterior.up (p : Exterior B S x) (h : S ⊆ W) : Exterior B W x :=
  fun X y hy d => p X y hy (Disjoint.mono_left h d)

@[expose] def confined (E : Finset J → A) (W : Finset J) := ∑ Y ∈ allowed W, E Y

theorem region_source (a : J → A) (D E : Finset J → A) (W : Finset J) :
    regionGen a (D+E) W - regionGen a D W = confined E W := by
  simp only [regionGen,confined,Pi.add_apply,Finset.sum_add_distrib]; abel

variable [NormedAlgebra ℝ A] [StarRing A] (net : Regions G B)

omit [Fintype J] [DecidableEq J] in include net in
theorem exterior_of_mem (h : x ∈ B S) : Exterior B S x := fun _ _ hy d => net.separated h hy d

omit [Fintype J] [DecidableEq J] in include net in
theorem Exterior.evolution (p : Exterior B S x) {y : A} (u : y ∈ B S) (t : ℝ) :
    Exterior B S (evolve y t x) := by
  intro X z hz d
  exact (commute_evolution (net.separated u hz d).symm (p _ _ hz d).symm t).symm

omit [Fintype J] [DecidableEq J] in include net in
theorem Exterior.commutator (p : Exterior B S x) {y : A} (u : y ∈ B S) : Exterior B S (bracket x y) := by
  intro X z hz d
  have q := net.separated u hz d
  have c := p X z hz d
  exact (c.mul_left q).sub_left (q.mul_left c)

include net in
theorem confined_mem (mem : ∀ X, E X ∈ B X) (W : Finset J) : confined E W ∈ B W := by
  apply (B W).sum_mem; intro Y hy; exact net.mono (Finset.mem_filter.mp hy).2 (mem Y)

include net in
theorem Exterior.inner_relay (p : Exterior B S x) (site : ∀ j, a j ∈ B {j})
    (mem : ∀ X, F X ∈ B X) (em : ∀ X, E X ∈ B X) (h : S ⊆ W) (sub : W ⊆ V) (s : ℝ) :
    Exterior B V (bracket (evolve (regionGen a F W) s x) (confined E V)) := by
  have q := Exterior.evolution net (p.up h) (region_mem net site mem W) s
  exact Exterior.commutator net (q.up sub) (confined_mem net em V)

#print axioms Exterior.evolution
#print axioms Exterior.inner_relay
#print axioms region_source
end RTwo
