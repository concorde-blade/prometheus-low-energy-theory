module

public import CellRadius

public section
namespace RTwo
namespace Chrono
open CAR ROne Symm Relay Set Islands
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {D : Islands J} {B : Finset J → Subring (Op H)} {Γ : Set (Op H)}
  {xs : List (Finset J → Op H)} {r : ℕ} {Y : J → Op H} {c : ℝ}

@[expose] noncomputable def stationed (D : Islands J) (r : ℕ) (Y : J → Op H) :=
  bundle (fun i => D.disk i (2*r)) Y

theorem station_field (loc : ∀ i, Y i ∈ B (D.disk i (2*r)) ∧ star (Y i) = -Y i ∧ ∀ S ∈ Γ, Commute S (Y i)) :
    nativeField D B Γ (stationed D r Y) := by
  refine ⟨⟨bundle_supp (fun i => (loc i).1) (fun i => ⟨i,D.inside.mpr ⟨D.eqv.refl i,by rw [D.self]; omega⟩⟩),
    bundle_skew (fun i => (loc i).2.1) _,fun S h X => Commute.sum_right _ _ _ (fun i _ => (loc i).2.2 S h)⟩,?_⟩
  intro X ne i hi j hj
  have ex : ∃ k, D.disk k (2*r) = X := by
    by_contra! none; apply ne; apply Finset.sum_eq_zero; intro k hk; exact (none k (Finset.mem_filter.mp hk).2).elim
  obtain ⟨k,rfl⟩ := ex
  exact ⟨D.eqv.trans (D.eqv.symm (D.inside.mp hi).1) (D.inside.mp hj).1,D.width_ge i j⟩

theorem station_price (net : Support B)
    (loc : ∀ i, Y i ∈ B (D.disk i (2*r)) ∧ star (Y i) = -Y i ∧ ∀ S ∈ Γ, Commute S (Y i)) :
    actual D cruise (stationed D r Y) ≤ D.bill r Y := by
  let n := 2*r
  let G := net.geom (D.fill n)
  have e : (fun i => ball G i (2*r)) = (fun i => D.disk i (2*r)) := funext (D.small_disk (D.gap_gt n).2.1)
  have h := bundle_lr (balls_price G r Y)
  rw [e,D.net_bill_eq net (D.gap_gt n).2.1] at h
  rw [← actual_price net n (D:=D) (fun X ne i hi j hj => ((station_field loc).2 X ne i hi j hj).1)]
  exact price_min (D.bill_pos _ _) h

theorem initial_price (net : Support B) (nn : 0 ≤ c)
    (init : ∀ (i : ℕ) F, xs[i]? = some F → SkewTerms B Γ F ∧
      (∀ X, F X ≠ 0 → D.near X D.width) ∧ (∀ n, LRprice (net.geom (D.fill n)) cruise F c)) :
    (∀ F ∈ xs, nativeField D B Γ F) ∧ account D xs ≤ xs.length*c := by
  induction xs with
  | nil => simp [account]
  | cons E ys ih =>
    have e := init 0 E rfl
    have f : nativeField D B Γ E := ⟨e.1,e.2.1⟩
    have w : actual D cruise E ≤ c := by
      rw [← actual_price net 0 (D:=D) (fun X ne i hi j hj => (e.2.1 X ne i hi j hj).1)]
      exact price_min nn (e.2.2 0)
    obtain ⟨q,u⟩ := ih (fun i y hy => init (i+1) y (by simpa only [List.getElem?_cons_succ] using hy))
    refine ⟨?_,?_⟩
    · intro F h; rcases List.mem_cons.mp h with rfl|t; exact f; exact q _ t
    · rw [account,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact add_le_add u w

#print axioms station_price
#print axioms initial_price
end Chrono
end RTwo
