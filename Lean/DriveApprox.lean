module

public import DriveSubdivision

public section
namespace RTwo
namespace Drive
open Symm Response Amp Lines NormedSpace Set
variable {J H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nontrivial F]
  {φ : Op H →⋆ₐ[ℂ] Op F} {B : Finset J → Subring (Op H)} {K P Z : Op H} {D : ℝ → Op F} {X Y : Op F}
  {S : Finset J} {s : ℕ} {a b c δ p q : ℝ}

/-- The support can move in time. No differentiability, bound on
variation or uniform time modulus is imposed on the control. -/
@[expose] def localControl (φ : Op H →⋆ₐ[ℂ] Op F) (B : Finset J → Subring (Op H)) (P : Op H)
    (s : ℕ) (D : ℝ → Op F) (a b : ℝ) :=
  ∀ t ∈ Ioo a b, star (D t) = D t ∧ Commute (φ P) (D t) ∧
    ∃ S, S.card ≤ s ∧ Amp.confined φ B S (D t)

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ F] [Nontrivial F] in
theorem empty (φ : Op H →⋆ₐ[ℂ] Op F) (B : Finset J → Subring (Op H)) (P K Z : Op H) (D : ℝ → Op F)
    (s : ℕ) (δ a : ℝ) : Coupled φ B P K Z D s δ a a := by
  have nil (R : Op H) : Match φ R D δ a a ([] : List (Pulse J F ℂ)) 1 0 := by
    refine ⟨Tiles.zero _ _ _ _,?_,?_⟩
    · simp only [run,List.map_nil,List.prod_nil]; exact ContinuousLinearMap.norm_id_le
    · simp [run]
  exact ⟨[],1,1,0,by simp,by simp,nil _,nil _⟩

set_option maxHeartbeats 500000 in
theorem continuous_piece (hk : star K = K) (hz : star Z = Z) (ab : a ≤ b)
    (f : ℝ → Op F) (cont : ContinuousOn f (Icc a b)) (eq : EqOn f D (Ioo a b))
    (loc : localControl φ B P s D a b) (pos : 0 < δ) : Coupled φ B P K Z D s δ a b := by
  obtain ⟨R,r⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  have hn : 0 ≤ R := (norm_nonneg _).trans (r a (left_mem_Icc.mpr ab))
  let M := 2*(‖φ K‖+‖φ Z‖)*R
  obtain ⟨w,hw,price,near⟩ := narrow δ M pos (by unfold M; positivity) cont
  apply subdivide (Coupled φ B P K Z D s δ) ab hw _ (fun h k => h.join k)
  intro x y ax xy yb len
  rcases xy.eq_or_lt with e|e
  · subst y; exact empty _ _ _ _ _ _ _ _ _
  obtain ⟨u,xu,uy⟩ := exists_between e
  have ut : u ∈ Ioo a b := ⟨ax.trans_lt xu,uy.trans_le yb⟩
  have uc : u ∈ Icc a b := ⟨ut.1.le,ut.2.le⟩
  obtain ⟨adj,cp,S,size,sup⟩ := loc u ut
  have vary (t) (ht : t ∈ Ioo x y) : ‖D u-D t‖ ≤ δ := by
    have st : t ∈ Ioo a b := ⟨ax.trans_lt ht.1,ht.2.trans_le yb⟩
    rw [← eq ut,← eq st]
    exact near u uc t ⟨st.1.le,st.2.le⟩ (by linarith only [uy,ht.1,len]) (by linarith only [xu,ht.2,len])
  have bd : ‖D u‖ ≤ R := by rw [← eq ut]; exact r u uc
  have pay (n : ℝ) (nn : 0 ≤ n) (p : n ≤ ‖φ K‖ + ‖φ Z‖) : 2*n*‖D u‖*(y-x) ≤ δ := by
    apply le_trans _ price; unfold M; have nonneg := sub_nonneg.mpr xy; gcongr
  exact ⟨_,_,_,_,(control_gate adj sup cp size (y-x)).1,weight_bound adj S (sub_nonneg.mpr xy),
    Match.step φ hk adj S xy vary (pay _ (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))),
    Match.step φ hz adj S xy vary (pay _ (norm_nonneg _) (le_add_of_nonneg_left (norm_nonneg _)))⟩

theorem approximate (hk : star K = K) (hz : star Z = Z) (h : Pieces D a b)
    (loc : localControl φ B P s D a b) (pos : 0 < δ) : Coupled φ B P K Z D s δ a b := by
  induction h with
  | part ab f cont eq => exact continuous_piece hk hz ab f cont eq loc pos
  | join l r il ir =>
    exact (il (fun t ht => loc t ⟨ht.1,ht.2.trans_le r.ordered⟩)).join
      (ir (fun t ht => loc t ⟨l.ordered.trans_lt ht.1,ht.2⟩))

#print axioms continuous_piece
#print axioms approximate
end Drive
end RTwo
