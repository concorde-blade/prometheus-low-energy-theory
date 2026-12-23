module

public import TransportPhysical

public section
namespace RTwo
namespace ShellAudit
open ROne Filter Topology CAR Symm
variable {I J A : Type*} [Fintype J] [NormedRing A] {D : Islands J}
  {j : I → J} {x : I → A} {f : I → Finset J → A} {L c : ℝ}

@[expose] noncomputable def seq (disk : J → ℕ → Finset J) (j : I → J) (x : I → A)
    (f : I → Finset J → A) : ℕ → I → A
  | 0 => x
  | r+1 => fun i => f i (disk (j i) r)

omit [Fintype J] [NormedRing A] in
theorem seq_next (disk : J → ℕ → Finset J) (r : ℕ) (i : I) :
    seq disk j x f (r+1) i = f i (disk (j i) r) := rfl

/-- If a uniform increment estimate holds for all auxiliary separations,
the single jump from the complete component to the entire graph must
vanish. This is an equality of operators, not a small-error estimate. -/
theorem last_jump (hc : 0 < c)
    (h : ∀ n, Increment (seq (D.fill n).disk j x f) c L) (i : I) :
    f i (D.disk (j i) D.width) = f i Finset.univ := by
  have a (n : ℕ) : ‖f i Finset.univ - f i (D.disk (j i) D.width)‖ ≤
      L * Real.exp (-(c*Real.sqrt (D.gap n))) := by
    have w := (D.gap_gt n).1
    have p : D.gap n - 1 + 1 = D.gap n := by omega
    have e : (D.fill n).disk (j i) (D.gap n-1) = D.disk (j i) D.width := by
      rw [D.small_disk (by omega),← D.cap_disk, min_eq_right (by omega)]
    have q := h n (D.gap n) i
    rw [seq_next,D.large_disk (n:=n) le_rfl,← p,seq_next,e,p] at q
    exact q
  have lim : Tendsto (fun k : ℕ => Real.exp (-(c*Real.sqrt k))) atTop (𝓝 0) := by
    simpa using (root_summable 0 hc).tendsto_atTop_zero
  have g : Tendsto D.gap atTop atTop := tendsto_atTop_mono (fun n => (D.gap_gt n).2.1.le) tendsto_id
  have b := ge_of_tendsto ((lim.comp g).const_mul L) (Eventually.of_forall a)
  rw [mul_zero] at b; exact (sub_eq_zero.mp (norm_le_zero_iff.mp b)).symm

theorem true_increment (h : ∀ n, Increment (seq (D.fill n).disk j x f) c L) :
    Increment (seq D.disk j x f) c L := by
  intro r i; have a := h r r i
  rw [seq_next,D.small_disk (D.gap_gt r).2.1] at a
  rw [seq_next]
  cases r with
  | zero => exact a
  | succ r =>
    rw [seq_next,D.small_disk (Nat.lt_trans (Nat.lt_succ_self _) (D.gap_gt (r+1)).2.1)] at a
    exact a

@[expose] noncomputable def shell (D : Islands J) (j : I → J) (x : I → A)
    (f : I → Finset J → A) (r : ℕ) (i : I) := seq D.disk j x f (r+1) i - seq D.disk j x f r i

theorem sum_shell (hc : 0 < c) (h : ∀ n, Increment (seq (D.fill n).disk j x f) c L) (i : I) :
    ∑ r ∈ Finset.range (D.width+1), shell D j x f r i = f i Finset.univ - x i := by
  unfold shell; rw [Finset.sum_range_sub (fun r => seq D.disk j x f r i),seq_next,seq,last_jump hc h]

theorem tail_shell (hc : 0 < c) (hl : 0 ≤ L) (h : ∀ n, Increment (seq (D.fill n).disk j x f) c L)
    (i : I) (k : ℕ) :
    ∑ r ∈ Finset.range (D.width+1) with k ≤ r, ‖shell D j x f r i‖ ≤
      L * budget 0 (c/2) * Real.exp (-(c/2*Real.sqrt k)) := by
  let S := (Finset.range (D.width+1)).filter fun r => k ≤ r
  have v : ∑ r ∈ S, Real.exp (-(c/2*Real.sqrt r)) ≤ budget 0 (c/2) := by
    have a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun r => k ≤ r)
      (Finset.range (D.width+1))) (f:=fun r : ℕ => Real.exp (-(c/2*Real.sqrt r))) (fun _ _ _ => (Real.exp_pos _).le)
    exact a.trans (by simpa using sum_price 0 (D.width+1) (by positivity : 0 < c/2))
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v hl) (Real.exp_pos _).le)
  rw [Finset.mul_sum,Finset.sum_mul]; apply Finset.sum_le_sum; intro r hr
  apply (true_increment h r i).trans
  rw [mul_assoc,← Real.exp_add]; apply mul_le_mul_of_nonneg_left _ hl
  have le := Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.mem_filter.mp hr).2)
  apply Real.exp_le_exp.mpr; linarith only [mul_le_mul_of_nonneg_left le hc.le]

#print axioms last_jump
#print axioms true_increment
#print axioms sum_shell
#print axioms tail_shell
end ShellAudit
end RTwo
