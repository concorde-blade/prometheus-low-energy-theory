module

public import CommonLayers

public section
namespace RTwo
open ROne NormedSpace

@[expose] noncomputable def tailFee (V : ℝ) (d : ℕ) := (32+256*budget d (1/16)) * (1+V*40^d)^4

variable {R d a : ℕ} {V C u ε t L P H b : ℝ}

theorem fee_nonneg (V : ℝ) (d : ℕ) : 0 ≤ tailFee V d := by
  have := budget_pos d (by norm_num : (0:ℝ)<1/16); unfold tailFee; positivity

theorem fee_at (hr : 1 ≤ R) (ha : 4*d ≤ a) (hc : tailFee V d ≤ C) :
    (32+256*budget d (1/16))*(cap V d R)^4 ≤ C*(R:ℝ)^a := by
  have hR : (1:ℝ) ≤ R := by exact_mod_cast hr
  rw [cap,mul_pow,← pow_mul,Nat.mul_comm d 4,← mul_assoc]
  exact mul_le_mul hc (pow_le_pow_right₀ hR ha) (by positivity) ((fee_nonneg V d).trans hc)

theorem pay_depth (hP : 1 ≤ P) (hb : 0 ≤ b) (hc : (32+256*b)*P^4 ≤ L) (he : 0 ≤ ε)
    (hu : 1 ≤ u) (hz : L*ε*Real.exp (u/4) ≤ 1) (hH : H ≤ P) :
    ε ≤ 1 ∧ 4*ε*H ≤ Real.exp (-(u/4)) := by
  have p4 := pow_le_pow_right₀ hP (by decide : 1 ≤ (4:ℕ)); rw [pow_one] at p4
  have d : 4*P ≤ L := by linarith only [hc,p4,hP,mul_nonneg hb (by positivity : 0 ≤ P^4)]
  have cost : L*ε ≤ Real.exp (-(u/4)) := by
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]; exact hz
  constructor
  · apply le_trans _ (cost.trans (Real.exp_le_one_iff.mpr (by linarith only [hu])))
    exact le_mul_of_one_le_left he (by linarith only [d,hP])
  · apply le_trans _ cost
    linarith only [mul_le_mul_of_nonneg_right (show 4*H ≤ L by linarith only [d,hH]) he]

theorem pay_near (hP : 1 ≤ P) (hb : 0 ≤ b) (hc : (32+256*b)*P^4 ≤ L) (ht : 0 ≤ t) :
    19*P^2*(ε^2+t)+2*(4*P^2*t+128*P^4*ε^2*b) ≤ L*(ε^2+t) := by
  have p4 := pow_le_pow_right₀ hP (by decide : 2 ≤ (4:ℕ))
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
  linarith only [mul_le_mul_of_nonneg_right p4 ht,mul_le_mul_of_nonneg_right p4 (sq_nonneg ε),
    mul_nonneg (sq_nonneg P) ht,mul_nonneg (sq_nonneg P) (sq_nonneg ε),
    show 0 ≤ P^4*t*b by positivity]

theorem pay_far (hP : 1 ≤ P) (hb : 0 ≤ b) (hc : (32+256*b)*P^4 ≤ L) (ht : 0 ≤ t)
    (he : 0 ≤ ε) (small : ε ≤ 1) (hH : 0 ≤ H) :
    4*P^2*t+128*P^4*ε^2*H*b ≤ L*(t+ε*H) := by
  have p4 := pow_le_pow_right₀ hP (by decide : 2 ≤ (4:ℕ))
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
  grw [show ε^2 ≤ ε by rw [pow_two]; exact mul_le_of_le_one_left he small]
  linarith only [mul_le_mul_of_nonneg_right p4 ht,mul_nonneg (sq_nonneg P) ht,
    show 0 ≤ P^4*t*b by positivity,show 0 ≤ P^4*ε*H by positivity,show 0 ≤ P^4*ε*H*b by positivity]

variable {J K A : Type*} [NormedRing A] [Fintype J] {G : Geometry J A} {Q : J → A}
  [StarRing A] [NormedAlgebra ℝ A] [DecidableEq J] [Fintype K]
  [CompleteSpace A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]
  {p : Joint K Q} {e : K → J → ℝ} (net : Net G) (onsite : OnSite G p e)
  (bits : ∀ i k, p.bad i k = flag (e k i)) (growth : Growth G V d)
  (x : LayerState G.loc Q) (hr : 1 ≤ R) (hu : 1 ≤ u) (ha : 4*d ≤ a) (hc : tailFee V d ≤ C)
  (hz : C*(R:ℝ)^a*x.size*Real.exp (u/4) ≤ 1)

include net onsite bits growth hr hu ha hc hz in
/-- S14 and S15 with the *same* finite decomposition and an explicit price.
The endpoint is the conjugation in S11, not a new choice for each cutoff. -/
theorem common_tails (qstar : ∀ j, star (Q j) = Q j) :
    ∃ y : LayerState G.loc Q, defects y = updated x R p e (exp (generator p e G R (trunc x R))) ∧
      y.size ≤ C*(R:ℝ)^a*(x.size^2+x.tail ((R:ℝ)/4)) ∧
      ∀ r : ℝ, 120*(R:ℝ) ≤ r → y.tail r ≤ C*r^a *
        (x.tail (r/4) + x.size * Real.exp (-(u*r/(64*(R:ℝ)))) ) := by
  have hP := cap_ge growth.1 hr d
  have hb := (budget_pos d (by norm_num : (0:ℝ)<1/16)).le
  have he : 0 ≤ x.size := x.tail_pos _
  have hC := (fee_nonneg V d).trans hc
  have price := fee_at hr ha hc
  obtain ⟨small,depth⟩ := pay_depth hP hb price he hu hz (ball_cap growth.1 hr d (by omega : 4*R ≤ 36*R))
  obtain ⟨N,full⟩ := approx_full x R net onsite bits qstar hr
  obtain ⟨y,rep,near,far⟩ := assemble N (outlet R) (outlet_mono R) _
    (approx_mem x R net onsite bits) (approx_left x R p e)
  refine ⟨y,rep.trans full,?_,?_⟩
  · have ht := x.tail_pos ((R:ℝ)/4)
    apply near _ (by positivity); intro j
    have keep (n : ℕ) (_ : n ∈ Finset.range N) : (R:ℝ)/4 ≤ (inlet R n:ℝ) := by
      unfold inlet; push_cast; nlinarith [show (0:ℝ) ≤ R by positivity]
    have diff := increments net onsite bits growth x hr hu small depth _ keep
      (r:=0) (fun _ _ => Nat.cast_nonneg _) j
    simp only [decayAt,mul_zero,zero_div,neg_zero,Real.exp_zero,mul_one] at diff
    have h := updated_cost net onsite bits growth x hr j
    rw [← full] at h
    exact (add_le_add h (mul_le_mul_of_nonneg_left diff (by norm_num : (0:ℝ) ≤ 2))).trans
      (pay_near hP hb price ht)
  intro r farR
  have r0 : 0 < (R:ℝ) := by positivity
  have rr : (R:ℝ) ≤ r := by linarith only [r0,farR]
  have ht := x.tail_pos (r/4)
  have z := decay_pos u r R
  have first : (outlet R 0:ℝ) < r := by
    unfold outlet; push_cast; linarith only [r0,farR]
  have rpos := r0.trans_le rr
  apply far _ _ first (by positivity); intro j
  let S := (Finset.range N).filter (fun n => r ≤ (outlet R (n+1):ℝ))
  have edge (n : ℕ) (hn : n ∈ S) : r ≤ (outlet R (n+1):ℝ) := (Finset.mem_filter.mp hn).2
  have diff := increments net onsite bits growth x hr hu small depth S
    (fun n hn => far_inlet farR (edge n hn)) edge j
  exact diff.trans ((pay_far hP hb price ht he small z.le).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0.le rr a) hC) (add_nonneg ht (mul_nonneg he z.le))))

include net onsite bits growth hr hu ha hc hz in
/-- The extra representation premise of `actual_move` is discharged here. -/
theorem common_move (qstar : ∀ j, star (Q j) = Q j) :
    ∃ y : LayerState G.loc Q, Move ((Fintype.card J:ℝ)*2) x y (exp (generator p e G R (trunc x R)))
      (lifted x R p e (exp (generator p e G R (trunc x R)))) ∧
      y.size ≤ C*(R:ℝ)^a*(x.size^2+x.tail ((R:ℝ)/4)) ∧
      ∀ r : ℝ, 120*(R:ℝ) ≤ r → y.tail r ≤ C*r^a *
        (x.tail (r/4) + x.size * Real.exp (-(u*r/(64*(R:ℝ)))) ) := by
  obtain ⟨y,rep,h,t⟩ := common_tails net onsite bits growth x hr hu ha hc hz qstar
  exact ⟨y,actual_move x R p e bits qstar (site_sep net onsite bits) y rep,h,t⟩

#print axioms common_tails
#print axioms common_move
end RTwo
