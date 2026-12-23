module

public import CellField

public section
namespace RTwo
namespace Chrono
open CAR ROne Symm Relay Set Drive
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] {D : Islands J} {B : Finset J → Subring (Op H)} {Γ : Set (Op H)}
  {xs : List (Finset J → Op H)} {S W : Finset J} {x : Op H} {r : ℕ}

omit [Nontrivial H] [CompleteSpace H] in
theorem actual_cont (D : Islands J) (w : Weight) : Continuous (actual D w (H:=H)) := by
  unfold actual
  have h := Continuous.finset_sup' (f:=fun (o : Option J) (E : Finset J → Op H) => o.elim 0 (fun i =>
    ∑ X with i ∈ X, (X.card:ℝ)*w.val (X.sup (fun j => X.sup (D.dist j)))*‖E X‖)) Finset.univ_nonempty (by
      intro i _; cases i <;> simp only [Option.elim] <;> fun_prop)
  convert h using 1; funext E; rw [Finset.sup'_apply]

/-- A single schedule realizes all restrictions, including the full region.
At no step is the extensive norm of the total generator used as its price. -/
theorem realize (q : ∀ F ∈ xs, nativeField D B Γ F) :
    let b := (0:ℝ)+xs.length
    ∃ F : ℝ → Finset J → Op H, cells F 0 xs ∧ Pieces F 0 b ∧
      (∫ t in (0:ℝ)..b, actual D cruise (F t)) = account D xs ∧
      ∀ T : Finset (Finset J), ∃ U, Path F (fun t => total T (F t)) 0 b U ∧
        U b = march (total T) xs ∧ U b ∈ unitary (Op H) := by
  obtain ⟨F,m,_⟩ := lay xs 0 (fun _ => 0)
  have h := cell_pieces m
  refine ⟨F,m,h,integrate_cells m (actual_cont D cruise),?_⟩
  intro T
  obtain ⟨U,p,u,_⟩ := construct h (total_cont T) (fun t ht =>
    skew_total _ (q _ (from_cell m t ⟨ht.1,ht.2.le⟩)).1.adj _)
  exact ⟨U,p,path_product m _ p,u _ (right_mem_Icc.mpr h.ordered)⟩

theorem finite_lr (net : Support B) (q : ∀ F ∈ xs, nativeField D B Γ F)
    (cover : ∀ i ∈ S, D.disk i r ⊆ W)
    (start : ∀ Y, Disjoint S Y → ∀ y ∈ B Y, Commute x y) :
    ‖act (preUnit xs) x - act (march (total (allowed W)) xs) x‖ ≤
      ‖x‖ * S.card * Real.exp (2*account D xs) / cruise.val r := by
  obtain ⟨F,m,h,_,get⟩ := realize q
  obtain ⟨U,u,eu,_⟩ := get Finset.univ
  obtain ⟨V,v,ev,_⟩ := get (allowed W)
  let G := net.geom (D.fill r)
  have inside (i) (hi : i ∈ S) : ball G i r ⊆ W := by
    intro j hj; apply cover i hi; rw [← D.small_disk (D.gap_gt r).2.1]; exact (D.fill r).inside.mpr (mem_ball.mp hj)
  have localF (s) (hs : s ∈ Ioo (0:ℝ) (0+xs.length)) := q _ (from_cell m s ⟨hs.1,hs.2.le⟩)
  have est := neighborhood h (fun s hs => (localF s hs).1.adj)
    (fun s hs t ht Y X a => net.sep ((localF s hs).1.mem.2 X) ((localF t ht).1.mem.2 Y) a.symm)
    (fun t ht Y d => start Y d _ ((localF t ht).1.mem.2 Y)) u v inside cruise
  have same : xs.map (price G cruise) = xs.map (actual D cruise) := by
    apply List.map_congr_left; intro E he; exact actual_price net r
      (fun X ne i hi j hj => ((q E he).2 X ne i hi j hj).1) cruise
  rw [eu,ev,march_full,integrate_cells m (price_cont G cruise),same] at est; exact est

theorem finite_back (net : Support B) (q : ∀ F ∈ xs, nativeField D B Γ F)
    (cover : ∀ i ∈ S, D.disk i r ⊆ W)
    (start : ∀ Y, Disjoint S Y → ∀ y ∈ B Y, Commute x y) :
    ‖act (star (preUnit xs)) x - act (star (march (total (allowed W)) xs)) x‖ ≤
      ‖x‖ * S.card * Real.exp (2*account D xs) / cruise.val r := by
  have t := finite_lr net (native_reverse q) cover start
  rw [← march_full,march_back q,march_back q,march_full,cost_reverse] at t; exact t

#print axioms realize
#print axioms finite_lr
#print axioms finite_back
end Chrono
end RTwo
