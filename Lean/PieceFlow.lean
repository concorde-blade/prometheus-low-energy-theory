module

public import DriveEquations

public section
namespace RTwo
namespace Chrono
open Set Drive Filter Topology
variable {B E : Type*} [NormedAddCommGroup B] [NormedAddCommGroup E]
  {D : ℝ → B} {a b : ℝ}

theorem map_pieces (h : Pieces D a b) {f : B → E} (u : Continuous f) :
    Pieces (fun s => f (D s)) a b := by
  induction h with
  | part ab F c e => exact .part ab (fun t => f (F t)) (u.comp_continuousOn c) (fun _ ht => congrArg f (e ht))
  | join _ _ l r => exact l.join r

theorem left_pieces (h : Pieces D a b) {t : ℝ} (ht : t ∈ Icc a b) : Pieces D a t := by
  induction h with
  | part ab F c e =>
    exact .part ht.1 F (c.mono (Icc_subset_Icc le_rfl ht.2))
      (fun _ hx => e ⟨hx.1,hx.2.trans_le ht.2⟩)
  | @join a b c l r il ir =>
    rcases le_total t c with u|u
    · exact il ⟨ht.1,u⟩
    · exact l.join (ir ⟨u,ht.2⟩)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] {G X : ℝ → A}

theorem approx_skew {δ : ℝ} (h : Pieces G a b) (sk : ∀ t ∈ Ioo a b, star (G t) = -G t) (pos : 0 < δ) :
    ∃ U c, Tiles G (fun _ => 0) δ a b U c := by
  induction h with
  | @part a b ab F c e =>
    obtain ⟨w,hw,_,near⟩ := narrow δ 0 pos le_rfl c
    apply subdivide (fun x y => ∃ U t, Tiles G (fun _ => 0) δ x y U t) ab hw _
      (fun ⟨_,_,u⟩ ⟨_,_,v⟩ => ⟨_,_,u.join v⟩)
    intro x y ax xy yb len
    rcases xy.eq_or_lt with q|q
    · subst y; exact ⟨_,_,Tiles.zero _ _ _ _⟩
    obtain ⟨u,xu,uy⟩ := exists_between q
    have ut : u ∈ Ioo a b := ⟨ax.trans_lt xu,uy.trans_le yb⟩
    refine ⟨_,_,Tiles.slab (x:=0) xy (sk u ut) ?_⟩
    intro t ht
    have st : t ∈ Ioo a b := ⟨ax.trans_lt ht.1,ht.2.trans_le yb⟩
    rw [← e ut,← e st]
    exact ⟨near u (Ioo_subset_Icc_self ut) t (Ioo_subset_Icc_self st) (by linarith only [uy,ht.1,len])
      (by linarith only [xu,ht.2,len]),by simpa using pos.le⟩
  | join l r il ir =>
    obtain ⟨_,_,u⟩ := il (fun t ht => sk t ⟨ht.1,ht.2.trans_le r.ordered⟩)
    obtain ⟨_,_,v⟩ := ir (fun t ht => sk t ⟨l.ordered.trans_lt ht.1,ht.2⟩)
    exact ⟨_,_,u.join v⟩

/-- Initial value problem on a common partition. At jumps only continuity of
X is required. The construction below also proves unitarity and uniqueness. -/
@[expose] def Path (D : ℝ → B) (G : ℝ → A) (a b : ℝ) (X : ℝ → A) :=
  X a = 1 ∧ ContinuousOn X (Icc a b) ∧
  ∀ t ∈ Ioo a b, ContinuousAt D t → HasDerivAt X (G t*X t) t

variable [CompleteSpace A] [CStarRing A] [StarModule ℝ A] [Nontrivial A]

theorem construct (h : Pieces D a b) {f : B → A} (c : Continuous f)
    (sk : ∀ s ∈ Ioo a b, star (f (D s)) = -f (D s)) :
    ∃ X, Path D (fun s => f (D s)) a b X ∧ (∀ t ∈ Icc a b, X t ∈ unitary A) ∧
      ∀ Y, Path D (fun s => f (D s)) a b Y → EqOn Y X (Icc a b) := by
  choose V p hv using fun n => approx_skew (map_pieces h c) sk (mesh_pos n)
  obtain ⟨U,L,tu,tl⟩ := converge hv
  have z : Integral (fun t => f (D t)) (fun _ => 0) a b U L := ⟨_,_,hv,tu,tl⟩
  obtain ⟨_,X,_,_,_,_,e,u,un⟩ := z.resolve h sk (fun _ t => ⟨c.continuousAt.comp t,continuousAt_const⟩)
  refine ⟨X,⟨e.1,e.2.2.1,fun s hs k => (e.2.2.2.2 s hs k).1⟩,u,?_⟩
  intro Y y
  exact (un Y (fun _ => 0) ⟨y.1,rfl,y.2.1,continuousOn_const,
    fun t ht ct => ⟨y.2.2 t ht ct,hasDerivAt_const t (0:ℝ)⟩⟩).1

theorem Path.unit (h : Pieces D a b) {f : B → A} (c : Continuous f)
    (sk : ∀ s ∈ Ioo a b, star (f (D s)) = -f (D s)) (p : Path D (fun s => f (D s)) a b X)
    (t : ℝ) (ht : t ∈ Icc a b) : X t ∈ unitary A := by
  obtain ⟨_,_,u,r⟩ := construct h c sk
  rw [r X p ht]; exact u t ht

#print axioms left_pieces
#print axioms approx_skew
#print axioms construct
#print axioms Path.unit
end Chrono
end RTwo
