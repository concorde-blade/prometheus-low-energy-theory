module

public import CellBundle

public section
namespace RTwo
namespace Chrono
open CAR ROne Symm Relay Set Islands NormedSpace Filter Topology
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {D : Islands J} {B : Finset J → Subring (Op H)} {Γ : Set (Op H)}
  {xs : List (Finset J → Op H)} {R : ℕ → ℕ} {Y : ℕ → J → Op H} {U : Op H} {M : ℝ}

@[expose] noncomputable def train (D : Islands J) (xs : List (Finset J → Op H)) (R : ℕ → ℕ)
    (Y : ℕ → J → Op H) : ℕ → List (Finset J → Op H)
  | 0 => xs
  | n+1 => train D xs R Y n ++ [stationed D (R n) (Y n)]

omit [CompleteSpace H] in
theorem train_step (n : ℕ) (T : Finset (Finset J)) :
    march (total T) (train D xs R Y (n+1)) =
    exp (total T (stationed D (R n) (Y n))) * march (total T) (train D xs R Y n) := by
  rw [train,march_append,march,march,one_mul]

omit [CompleteSpace H] in
theorem train_product (n : ℕ) : preUnit (train D xs R Y n) = prefixRot Y n * preUnit xs := by
  induction n with
  | zero => rw [train,prefixRot,rotations,one_mul]
  | succ n ih =>
    rw [← march_full,train_step,march_full,ih,total,stationed,bundle_sum,← mul_assoc]; rfl

theorem train_price (net : Support B) (q : ∀ F ∈ xs, nativeField D B Γ F)
    (loc : ∀ n i, Y n i ∈ B (D.disk i (2*R n)) ∧ star (Y n i) = -Y n i ∧ ∀ S ∈ Γ, Commute S (Y n i))
    (n : ℕ) : (∀ F ∈ train D xs R Y n, nativeField D B Γ F) ∧
      account D (train D xs R Y n) ≤ account D xs + ∑ i ∈ Finset.range n, D.bill (R i) (Y i) := by
  induction n with
  | zero => simpa only [train,Finset.range_zero,Finset.sum_empty,add_zero] using And.intro q (le_refl (account D xs))
  | succ n ih =>
    rw [train,Finset.sum_range_succ,← add_assoc]
    refine ⟨?_,?_⟩
    · intro F h; rcases List.mem_append.mp h with l|r
      · exact ih.1 _ l
      · rw [List.mem_singleton.mp r]; exact station_field (loc n)
    · rw [account,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
      exact add_le_add ih.2 (station_price net (loc n))

/-- One system of nested prefixes, not separately chosen approximants for
individual regions. The estimate is for the original S4 decomposition. -/
theorem scheduled (net : Support B) (z : D.net_Generated net Γ U M) :
    ∃ xs R Y, let X := train D xs R Y
              Tendsto (fun n => preUnit (X n)) atTop (𝓝 U) ∧
              (∀ n, (∀ F ∈ X n, nativeField D B Γ F) ∧ account D (X n) ≤ M) ∧
              (∀ n i, Y n i ∈ B (D.disk i (2*R n)) ∧ star (Y n i) = -Y n i ∧ ∀ S ∈ Γ, Commute S (Y n i)) ∧
              Summable (fun n => D.bill (R n) (Y n)) := by
  obtain ⟨xs,c,R,Y,nn,init,loc,lim,sm,cap⟩ := z
  obtain ⟨q,p⟩ := initial_price net nn init
  refine ⟨xs,R,Y,?_,?_,loc,sm⟩
  · simpa only [train_product] using lim
  · intro n; obtain ⟨f,v⟩ := train_price net q loc n
    exact ⟨f,v.trans ((add_le_add p (sm.sum_le_tsum (Finset.range n) (fun _ _ => D.bill_pos _ _))).trans cap)⟩

#print axioms train_product
#print axioms scheduled
end Chrono
end RTwo
