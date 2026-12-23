module

public import MovingProbe

public section
namespace RTwo
open ROne Set
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {F : Finset J → A} {a : J → A} {x : A} {S W Y : Finset J}

/-- All test and Hamiltonian terms will be even. The initial x need not be.
Only separated pairs occur in this definition. -/
@[expose] def Sees (a : J → A) (F : Finset J → A) (S : Finset J) (x : A) :=
  (∀ j, j ∉ S → Commute x (a j)) ∧ (∀ Y, Disjoint S Y → Commute x (F Y))

@[expose] def allowed (W : Finset J) := Finset.univ.filter (fun X => X ⊆ W)
@[expose] def regionGen (a : J → A) (F : Finset J → A) (W : Finset J) :=
  (∑ j ∈ W, a j) + ∑ X ∈ allowed W, F X
@[expose] def localTest (a : J → A) (W Y : Finset J) := ∑ j ∈ W with j ∈ Y, a j
@[expose] def distant (a : J → A) (F : Finset J → A) (W Y : Finset J) :=
  (∑ j ∈ W with j ∉ Y, a j) + ∑ X ∈ allowed W with Disjoint Y X, F X
@[expose] def unhit (a : J → A) (F : Finset J → A) (W Y : Finset J) :=
  localTest a W Y + distant a F W Y

theorem split_unhit (a : J → A) (F : Finset J → A) (W Y : Finset J) :
    regionGen a F W - unhit a F W Y = ∑ X ∈ allowed W with ¬Disjoint Y X, F X := by
  have s := Finset.sum_filter_add_sum_filter_not W (fun j => j ∈ Y) a
  have z := Finset.sum_filter_add_sum_filter_not (allowed W) (Disjoint Y) F
  unfold regionGen unhit localTest distant
  rw [← s,← z]; abel

omit [Fintype J] in
theorem Sees.localTest (u : Sees a F S x) (W : Finset J) (h : Disjoint S Y) :
    Commute x (RTwo.localTest a W Y) := by
  apply Commute.sum_right; intro j hj
  exact u.1 j (fun t => Finset.disjoint_left.mp h t (Finset.mem_filter.mp hj).2)

theorem Sees.sum (u : Sees a F S x) (h : Disjoint S W) : Commute x (regionGen a F W) := by
  apply Commute.add_right
  · apply Commute.sum_right; intro j hj; exact u.1 j (fun t => Finset.disjoint_left.mp h t hj)
  · apply Commute.sum_right; intro Y hy; exact u.2 Y (Disjoint.mono_right (Finset.mem_filter.mp hy).2 h)

variable [StarRing A]

omit [DecidableEq J] [Fintype J] in
theorem skew_total {ι : Type*} (D : ι → A) (sk : ∀ i, star (D i) = -D i) (s : Finset ι) :
    star (∑ i ∈ s, D i) = -(∑ i ∈ s, D i) := by rw [star_sum]; simp only [sk,Finset.sum_neg_distrib]

theorem region_skew (sa : ∀ i, star (a i) = -a i) (sf : ∀ X, star (F X) = -F X) (W : Finset J) :
    star (regionGen a F W) = -regionGen a F W := by
  rw [regionGen,star_add,skew_total _ sa,skew_total _ sf,neg_add]

theorem unhit_skew (sa : ∀ i, star (a i) = -a i) (sf : ∀ X, star (F X) = -F X) (W Y : Finset J) :
    star (unhit a F W Y) = -unhit a F W Y := by
  simp only [unhit,localTest,distant,star_add,skew_total _ sa,skew_total _ sf,neg_add]

variable [NormedAlgebra ℝ A] (net : Regions G B) (site : ∀ i, a i ∈ B {i}) (mem : ∀ X, F X ∈ B X)

omit [Fintype J] [DecidableEq J] in include net site mem in
theorem sees_of_mem (h : x ∈ B S) : Sees a F S x :=
  ⟨fun j hj => net.separated h (site j) (Finset.disjoint_singleton_right.mpr hj),
    fun Y hy => net.separated h (mem Y) hy⟩

include net site mem in
theorem region_mem (W : Finset J) : regionGen a F W ∈ B W := by
  apply (B W).add_mem
  · apply (B W).sum_mem; intro j hj; exact net.mono (Finset.singleton_subset_iff.mpr hj) (site j)
  · apply (B W).sum_mem; intro X hx; exact net.mono (Finset.mem_filter.mp hx).2 (mem X)

include net site mem in
theorem unhit_comm (W Y : Finset J) :
    Commute (unhit a F W Y-localTest a W Y) (F Y) ∧
    Commute (unhit a F W Y-localTest a W Y) (localTest a W Y) := by
  rw [unhit,add_sub_cancel_left]
  have inside : localTest a W Y ∈ B Y := by
    apply (B Y).sum_mem; intro j hj
    exact net.mono (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hj).2) (site j)
  have z (x : A) (h : x ∈ B Y) : Commute (distant a F W Y) x := by
    have far := sees_of_mem net site mem h
    apply Commute.symm; apply Commute.add_right
    · apply Commute.sum_right; intro j hj; exact far.1 j (Finset.mem_filter.mp hj).2
    · apply Commute.sum_right; intro X hx; exact far.2 X (Finset.mem_filter.mp hx).2
  exact ⟨z _ (mem Y),z _ inside⟩

#print axioms split_unhit
#print axioms region_skew
#print axioms unhit_comm
end RTwo
