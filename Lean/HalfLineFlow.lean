module

public import InfiniteCells

public section
namespace RTwo
namespace Chrono
open Set Drive Filter Topology
variable {B A : Type*} [NormedAddCommGroup B] {D : ℝ → B} {a b : ℝ}

theorem right_pieces (h : Pieces D a b) {t : ℝ} (ht : t ∈ Icc a b) : Pieces D t b := by
  induction h with
  | part ab F c e =>
    exact .part ht.2 F (c.mono (Icc_subset_Icc ht.1 le_rfl)) (fun _ hx => e ⟨ht.1.trans_lt hx.1,hx.2⟩)
  | @join a b c l r il ir =>
    rcases le_total t c with u|u
    · exact (il ⟨ht.1,u⟩).join r
    · exact ir ⟨u,ht.2⟩

variable [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [CStarRing A] [CompleteSpace A]
  [StarModule ℝ A] [Nontrivial A] {f : B → A} {X : ℝ → A}

omit [CStarRing A] [CompleteSpace A] [StarModule ℝ A] [Nontrivial A] [StarRing A] in
theorem Path.left (p : Path D (fun t => f (D t)) 0 b X) (le : a ≤ b) :
    Path D (fun t => f (D t)) 0 a X :=
  ⟨p.1,p.2.1.mono (Icc_subset_Icc le_rfl le),fun t ht => p.2.2 t ⟨ht.1,ht.2.trans_le le⟩⟩

/-- Compatibility on nested intervals gives one path on the entire half-line. -/
theorem global_path (h : ∀ t : ℝ, 0 ≤ t → Pieces D 0 t) (cf : Continuous f)
    (sk : ∀ t : ℝ, 0 < t → star (f (D t)) = -f (D t)) :
    ∃ X, (∀ b : ℝ, 0 ≤ b → Path D (fun t => f (D t)) 0 b X) ∧
      (∀ t : ℝ, 0 ≤ t → X t ∈ unitary A) ∧
      ∀ b : ℝ, 0 ≤ b → ∀ Y, Path D (fun t => f (D t)) 0 b Y → EqOn Y X (Icc 0 b) := by
  choose V p unit uniq using fun t : ℝ => construct (h (max t 0) (le_max_right _ _)) cf
    (fun s hs => sk s hs.1)
  let Z := fun t => V t t
  have local_eq (b : ℝ) : EqOn Z (V b) (Icc 0 b) := by
    intro t ht
    have r := uniq t _ ((p b).left (max_le_max ht.2 le_rfl))
    exact (r ⟨ht.1,le_max_left _ _⟩).symm
  refine ⟨Z,?_,fun t ht => unit t _ ⟨ht,le_max_left _ _⟩,?_⟩
  · intro t ht; have e := local_eq t; have v := (p t).left (le_max_left _ _)
    refine ⟨(e (left_mem_Icc.mpr ht)).trans v.1,v.2.1.congr e,?_⟩
    intro s hs c
    rw [e (Ioo_subset_Icc_self hs)]
    exact (v.2.2 s hs c).congr_of_eventuallyEq (eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2)
      (fun _ hu => e (Ioo_subset_Icc_self hu)))
  · intro t ht Y y; have u := uniq t; rw [max_eq_left ht] at u
    exact (u Y y).trans (local_eq t).symm

#print axioms global_path
end Chrono
end RTwo
