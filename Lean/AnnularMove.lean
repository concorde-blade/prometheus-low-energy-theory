module

public import TruncatedSource

public section
namespace RTwo
open ROne NormedSpace
variable {J K A : Type*} [NormedRing A] [Fintype J] {G : Geometry J A}
  {Q : J → A} [StarRing A] (x : LayerState G.loc Q) (R : ℕ) (p : Joint K Q) (e : K → J → ℝ)

@[expose] noncomputable def turns (i : J) := -genPiece p e G R (trunc x R) i
@[expose] noncomputable def localSum (n : ℕ) (j : J) :=
  ∑ i ∈ ball G j (centers R n), turns x R p e i

theorem turns_skew (i : J) : star (turns x R p e i) = -turns x R p e i := by
  simp only [turns,genPiece,star_sub,star_star,neg_sub]

theorem local_skew (n : ℕ) (j : J) : star (localSum x R p e n j) = -localSum x R p e n j :=
  skew_sum (turns_skew x R p e) _

variable [NormedAlgebra ℝ A] [DecidableEq J]
/-- Compare adjacent truncations of the actual residual, not of a
surrogate unitary. Both the input and the center set grow with n. -/
@[expose] noncomputable def approxRow (n : ℕ) (j : J) :=
  Q j - Q j * evolve (localSum x R p e n j) 1 (source x R p e n j)

omit [NormedAlgebra ℝ A] [DecidableEq J] in
theorem saturate (hr : 1 ≤ R) : ∃ n : ℕ, cutRow x R n = x.row ∧
    ∀ j, localSum x R p e n j = -generator p e G R (trunc x R) := by
  let D := (Finset.univ : Finset J).sup (fun i => (Finset.univ : Finset J).sup (G.d i))
  let n := x.H.sup id + D
  have l : n ≤ inlet R n := le_trans (by omega : n ≤ 4*n+8) (Nat.le_mul_of_pos_right _ hr)
  have m : n ≤ centers R n := le_trans (by omega : n ≤ 8*n+26) (Nat.le_mul_of_pos_right _ hr)
  refine ⟨n,?_,?_⟩
  · have a : segmentSet x R n = x.H := Finset.filter_true_of_mem fun h hh =>
      (show h ≤ x.H.sup id from Finset.le_sup (f:=id) hh).trans ((Nat.le_add_right _ D).trans l)
    rw [cutRow,a]; rfl
  intro j
  have a : ball G j (centers R n) = Finset.univ := by
    apply Finset.eq_univ_of_forall; intro i; apply mem_ball.mpr
    have b : G.d j i ≤ D := (Finset.le_sup (f:=G.d j) (Finset.mem_univ i)).trans
      (Finset.le_sup (f:=fun t => (Finset.univ : Finset J).sup (G.d t)) (Finset.mem_univ j))
    exact b.trans ((Nat.le_add_left _ _).trans m)
  simp only [localSum,a,turns,Finset.sum_neg_distrib,generator]

theorem approx_left (n : ℕ) (j : J) : Q j * approxRow x R p e n j = approxRow x R p e n j := by
  rw [approxRow,mul_sub,← mul_assoc,p.idempotent]

variable {p : Joint K Q} {e : K → J → ℝ} (net : Net G) (onsite : OnSite G p e)
  (bits : ∀ i k, p.bad i k = flag (e k i))

include net onsite bits in
omit [Fintype J] [DecidableEq J] in
theorem site_sep (i j : J) (r : ℕ) (d : r < G.d i j) (v : A) (hv : v ∈ G.loc i r) :
    Q j * v = v * Q j := (net.sep (q_mem onsite bits j) hv (by rwa [G.symm j i,Nat.zero_add])).eq

variable [CompleteSpace A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]

include net onsite bits in
omit [Nontrivial A] in
theorem approx_full (qstar : ∀ j, star (Q j) = Q j) (hr : 1 ≤ R) :
    ∃ n : ℕ, approxRow x R p e n = updated x R p e (exp (generator p e G R (trunc x R))) := by
  obtain ⟨n,cut,full⟩ := saturate x R p e hr
  let B := generator p e G R (trunc x R)
  have sk : star B = -B := skew _ _ _ _ _
  have hu : exp B ∈ unitary A := by simpa using unit_time sk 1
  have step := exact_step x R p e bits qstar (site_sep net onsite bits) (exp B) hu.1 hu.2
  refine ⟨n,?_⟩; funext j
  have h := congrFun step j
  change (Q j - updated x R p e (exp B) j) * exp B =
    ∑ i, (Q j * exp B * mixer x R p e j i) * x.row i at h
  have m : Q j - updated x R p e (exp B) j =
      Q j * (exp B * (mixer x R p e).mulVec x.row j * star (exp B)) := by
    conv_lhs => rw [← mul_one (Q j - _), ← hu.2, ← mul_assoc,h]
    change _ = Q j * (exp B * (∑ i, mixer x R p e j i * x.row i) * star (exp B))
    simp only [mul_assoc,Finset.mul_sum,Finset.sum_mul]
  rw [approxRow,source,cut,full,evolve,one_smul,one_smul,neg_neg]
  change Q j - Q j * (exp B * (mixer x R p e).mulVec x.row j * exp (-B)) = _
  rw [← sk,← star_exp,← m,sub_sub_cancel]

variable [Fintype K]
include net onsite bits in
omit [DecidableEq J] [CStarRing A] [Nontrivial A] [StarModule ℝ A] [CompleteSpace A] in
theorem turns_mem (i : J) : turns x R p e i ∈ G.loc i (2*R) :=
  (G.loc i _).neg_mem (gen_mem onsite bits x R net i)

include net onsite bits in
omit [CStarRing A] [Nontrivial A] [StarModule ℝ A] in
theorem approx_mem (n : ℕ) (j : J) : approxRow x R p e n j ∈ G.loc j (outlet R n) := by
  have l : localSum x R p e n j ∈ G.loc j (outlet R n) := by
    rw [show outlet R n = centers R n+2*R by unfold outlet centers; ring]
    apply (G.loc j _).sum_mem; intro i hi
    exact G.contain (mem_ball.mp hi) (turns_mem x R net onsite bits i)
  have y := G.mono j (show 4*R+inlet R n ≤ outlet R n by unfold inlet outlet; nlinarith)
    (source_mem x R net onsite bits n j)
  have q := G.mono j (Nat.zero_le (outlet R n)) (q_mem onsite bits j)
  rw [approxRow,evolve,one_smul,one_smul]
  exact (G.loc j _).sub_mem q ((G.loc j _).mul_mem q ((G.loc j _).mul_mem
    ((G.loc j _).mul_mem (net.exp_mem ((G.loc j _).neg_mem l)) y) (net.exp_mem l)))

variable {V : ℝ} {d : ℕ} (growth : Growth G V d)
include net onsite bits growth in
theorem approx_step (n : ℕ) (j : J) :
    ‖approxRow x R p e (n+1) j - approxRow x R p e n j‖ ≤
      ‖source x R p e (n+1) j - source x R p e n j‖ + volume V d (centers R (n+1)) *
      (4*x.size*‖source x R p e n j‖*(4*x.size*volume V d (4*R))^(n+3+1)) := by
  have sub : ball G j (centers R n) ⊆ ball G j (centers R (n+1)) := by
    intro k hk; exact mem_ball.mpr ((mem_ball.mp hk).trans (Nat.mul_le_mul_right _ (by omega :
      8*n+26 ≤ 8*(n+1)+26)))
  have gap (k : J) (_ : k ∈ ball G j (centers R (n+1))) (h : k ∉ ball G j (centers R n)) :
      4*R+inlet R n+2*R+4*R*(n+3) < G.d j k := by
    rw [show 4*R+inlet R n+2*R+4*R*(n+3)=centers R n by unfold inlet centers; ring]
    exact lt_of_not_ge (mt mem_ball.mpr h)
  have h := annular_error net.sep growth (turns_skew x R p e) (turns_mem x R net onsite bits)
    (fun i => by rw [turns,norm_neg]; exact norm_piece x R p e i) (show 0 ≤ x.size from x.tail_pos _)
    (source_mem x R net onsite bits n j) sub (Finset.Subset.refl _) gap
  rw [approxRow,approxRow,sub_sub_sub_cancel_left,norm_sub_rev,← mul_sub]
  apply (norm_mul_le _ _).trans; apply (mul_le_of_le_one_left (norm_nonneg _) (p.unitBound j)).trans
  apply (norm_sub_le_norm_sub_add_norm_sub _ (evolve (localSum x R p e (n+1) j) 1 (source x R p e n j)) _).trans
  apply add_le_add _ h
  simpa only [evolve,mul_sub,sub_mul] using evolve_norm (local_skew x R p e (n+1) j) 1
    (source x R p e (n+1) j - source x R p e n j)

#print axioms approx_full
#print axioms approx_step
end RTwo
