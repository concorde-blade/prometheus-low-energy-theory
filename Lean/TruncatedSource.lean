module

public import TwoContacts

public section
namespace RTwo
open ROne
variable {J K A : Type*} [NormedRing A] [Fintype J] {G : Geometry J A}
  {Q : J → A} (x : LayerState G.loc Q) (R : ℕ)

/-- Offset three provides room for the first quadratic remainder. -/
@[expose] def inlet (R n : ℕ) := (4*n+8)*R
@[expose] def centers (R n : ℕ) := (8*n+26)*R
@[expose] def outlet (R n : ℕ) := (8*n+28)*R
@[expose] def segmentSet (n : ℕ) := x.H.filter (fun h => h ≤ inlet R n)
@[expose] def tickets (n : ℕ) := segmentSet x R (n+1) \ segmentSet x R n
@[expose] noncomputable def cutRow (n : ℕ) := Q - ∑ h ∈ segmentSet x R n, x.D h

omit [Fintype J] in
theorem inlet_mono : Monotone (inlet R) := fun _ _ h => Nat.mul_le_mul_right _ (by omega)

omit [Fintype J] in
theorem ticket_mem {h n : ℕ} (hm : h ∈ tickets x R n) :
    h ∈ x.H ∧ inlet R n < h ∧ h ≤ inlet R (n+1) := by
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hm
  obtain ⟨c,d⟩ := Finset.mem_filter.mp a
  exact ⟨c,lt_of_not_ge (fun u => b (Finset.mem_filter.mpr ⟨c,u⟩)),d⟩

omit [Fintype J] in
theorem pay_once (S : Finset ℕ) : (S : Set ℕ).PairwiseDisjoint (tickets x R) := by
  have dis {n m} (lt : n < m) : Disjoint (tickets x R n) (tickets x R m) := by
    apply Finset.disjoint_left.mpr; intro h hn hm
    exact (ticket_mem x R hm).2.1.not_ge ((ticket_mem x R hn).2.2.trans (inlet_mono R lt))
  intro n _ m _ ne
  exact (lt_or_gt_of_ne ne).elim dis (fun h => (dis h).symm)

/-- For each fixed input row the increases are charged exactly once. -/
theorem cut_variation (S : Finset ℕ) {s : ℝ} (keep : ∀ n ∈ S, s ≤ (inlet R n:ℝ)) (i : J) :
    ∑ n ∈ S, ‖cutRow x R (n+1) i - cutRow x R n i‖ ≤ x.tail s := by
  calc
    _ ≤ ∑ n ∈ S, ∑ h ∈ tickets x R n, ‖x.D h i‖ := by
      apply Finset.sum_le_sum; intro n _
      have incl : segmentSet x R n ⊆ segmentSet x R (n+1) := fun _ hh =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1,
          (Finset.mem_filter.mp hh).2.trans (inlet_mono R (Nat.le_succ n))⟩
      rw [cutRow,cutRow,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_left,norm_sub_rev,
        Finset.sum_apply,Finset.sum_apply,← Finset.sum_sdiff_eq_sub incl]
      exact norm_sum_le _ _
    _ ≤ _ := by
      rw [← Finset.sum_biUnion (pay_once x R S)]
      apply le_trans _ (sum_cost x i s)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
      intro h hh
      obtain ⟨n,hn,hh⟩ := Finset.mem_biUnion.mp hh
      obtain ⟨a,b,_⟩ := ticket_mem x R hh
      exact Finset.mem_filter.mpr ⟨a,(keep n hn).trans (Nat.cast_le.mpr b.le)⟩

theorem cut_cost (n : ℕ) (i : J) (h : ‖Q i‖ ≤ 1) : ‖cutRow x R n i‖ ≤ 1 + x.size := by
  rw [cutRow,Pi.sub_apply,Finset.sum_apply]
  apply (norm_sub_le _ _).trans; apply add_le_add h
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => norm_nonneg _)).trans (all_cost x i))

omit [Fintype J] in
theorem cut_mem (n : ℕ) (i : J) (h : Q i ∈ G.loc i 0) : cutRow x R n i ∈ G.loc i (inlet R n) := by
  rw [cutRow,Pi.sub_apply,Finset.sum_apply]
  apply (G.loc i _).sub_mem (G.mono i (Nat.zero_le _) h)
  apply (G.loc i _).sum_mem; intro a ha
  obtain ⟨s,t⟩ := Finset.mem_filter.mp ha
  exact G.mono i t (x.support a s i)

theorem variation_mul {X : Matrix J J A} {b t : ℝ} (hX : Bi X b) (ht : 0 ≤ t)
    (S : Finset ℕ) (v : ℕ → J → A) (hv : ∀ i, ∑ n ∈ S, ‖v (n+1) i - v n i‖ ≤ t) (j : J) :
    ∑ n ∈ S, ‖X.mulVec (v (n+1)) j - X.mulVec (v n) j‖ ≤ b*t := by
  calc
    _ ≤ ∑ n ∈ S, ∑ i, ‖X j i‖ * ‖v (n+1) i - v n i‖ := by
      apply Finset.sum_le_sum; intro n _
      rw [← Pi.sub_apply,← Matrix.mulVec_sub]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_mul_le _ _))
    _ ≤ _ := by
      rw [Finset.sum_comm]; apply le_trans _ (mul_le_mul_of_nonneg_right (hX.row j) ht)
      rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro i _; rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _)

variable [DecidableEq J] [StarRing A] (p : Joint K Q) (e : K → J → ℝ)
@[expose] noncomputable def mixer := W p e G R + perturb p e G R (trunc x R)
@[expose] noncomputable def source (n : ℕ) := (mixer x R p e).mulVec (cutRow x R n)

variable {V : ℝ} {d : ℕ}
theorem mixer_cost [NormedStarGroup A] (growth : Growth G V d) (hr : 1 ≤ R) (small : x.size ≤ 1) :
    Bi (mixer x R p e) (4*(cap V d R)^2) := by
  have a := band_bound growth (X:=W p e G R) zero_le_one (W_bound p e G R)
    (fun _ _ h => W_band p e G R h)
  apply (a.add (bound_B growth x R p e)).mono
  have b := cap_ge growth.1 hr d
  have u := volume_pos growth (4*R)
  have v := volume_pos growth (2*R)
  have t : 0 ≤ x.size := x.tail_pos _
  grw [ball_cap growth.1 hr d (by omega : R ≤ 36*R),ball_cap growth.1 hr d (by omega : 4*R ≤ 36*R),
    ball_cap growth.1 hr d (by omega : 2*R ≤ 36*R),small]
  nlinarith only [b]

variable [NormedAlgebra ℝ A] [Fintype K] {p : Joint K Q} {e : K → J → ℝ}
  (net : Net G) (onsite : OnSite G p e) (bits : ∀ i k, p.bad i k = flag (e k i))

include net onsite bits in
theorem mixer_near : Near G (4*R) (mixer x R p e) := by
  constructor
  · intro j k
    rw [mixer,Matrix.add_apply]
    apply (G.loc j _).add_mem
    · by_cases h : G.d j k ≤ 2*R
      · have a := G.contain h (W_mem onsite R j k)
        rwa [show 2*R+2*R=4*R by omega] at a
      rw [W_band p e G R (by omega : R < G.d j k)]; exact (G.loc j _).zero_mem
    simp only [perturb,Matrix.of_apply]
    apply (G.loc j _).sum_mem; intro i hi
    rw [show 4*R=2*R+2*R by omega]
    apply G.contain (mem_ball.mp hi)
    apply (G.loc i _).add_mem
    · split
      · exact (G.loc i _).neg_mem (net.adj (raise_mem onsite bits x R i))
      · exact (G.loc i _).zero_mem
    · split
      · next hk => exact (G.loc i _).mul_mem ((G.loc i _).mul_mem (W_mem onsite R j i)
          (G.mono i (by omega : R/4 ≤ 2*R) (trunc_inside x R i))) (part_mem onsite bits R i hk)
      · exact (G.loc i _).zero_mem
  · intro j k h; rw [mixer,Matrix.add_apply,W_band p e G R (by omega : R < G.d j k),
      band_B x R p e j k h,zero_add]

include net onsite bits in
theorem source_mem (n : ℕ) (j : J) : source x R p e n j ∈ G.loc j (4*R+inlet R n) := by
  have h := mixer_near x R net onsite bits
  apply (G.loc j _).sum_mem; intro i _
  by_cases hi : G.d j i ≤ 4*R
  · exact (G.loc j _).mul_mem (G.mono j (Nat.le_add_right _ _) (h.inside j i))
      (G.contain hi (cut_mem x R n i (q_mem onsite bits i)))
  · change mixer x R p e j i * cutRow x R n i ∈ G.loc j (4*R+inlet R n)
    rw [h.far j i (lt_of_not_ge hi),zero_mul]; exact (G.loc j _).zero_mem

#print axioms cut_variation
#print axioms source_mem
#print axioms mixer_cost
end RTwo
