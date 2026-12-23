module

public import RingOperator

public section
namespace RTwo
namespace SpinRing
open ROne Symm Spin Memory Thermal SiteReset Stats
variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Colors (ZMod N)) ℂ H)
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

theorem cost_ket (i : ZMod N) (x : Colors (ZMod N)) :
    flagCost b i * ket b x = if x (i,true) = 1 then ket b x else 0 := by
  rw [flagCost,Memory.cell,local_ket]; split
  · next h => rw [← h,Function.update_eq_self]
  · rfl

theorem exchange_positive (i j : ZMod N) (v : H) : 0 ≤ form (1-exchange b i j) v := by
  let M := 1-exchange b i j
  have p : star M * M = M + M := by
    unfold M; rw [star_sub,star_one,exchange_self,sub_mul,one_mul,mul_sub,mul_one,exchange_square]; abel
  have h := dress_form (1:Op H) M v
  rw [mul_one,p,linear_form] at h
  have e : form (1:Op H) (M v) = ‖M v‖^2 := real_inner_self_eq_norm_sq _
  change 0 ≤ form M v; linarith only [h,e,sq_nonneg ‖M v‖]

theorem normal_positive {l : ℝ} (hl : 0 ≤ l) (v : H) : 0 ≤ form (normal b l) v := by
  rw [normal,linear_form,scalar_form,scalar_form,lap,linear_forms,linear_forms]
  refine add_nonneg (mul_nonneg (Flag.gap_pos _).le (Finset.sum_nonneg fun i _ => ?_))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => exchange_positive b _ _ v))
  rw [projection_form (flag_proj b i).1 (flag_proj b i).2]; exact sq_nonneg _

theorem vacuum_zero (l : ℝ) : normal b l * lineProj b vacuum = 0 := by
  have s (i j : ZMod N) : exchange b i j * ket b vacuum = ket b vacuum := permute_ket b _ _
  rw [Memory.cell]; change normal b l * ket b vacuum = 0
  have p (i : ZMod N) : flagCost b i * ket b vacuum = 0 := by rw [cost_ket]; simp [vacuum]
  simp only [normal,lap,add_mul,smul_mul_assoc,Finset.sum_mul,sub_mul,one_mul,s,p,sub_self,
    Finset.sum_const_zero,smul_zero,add_zero]

theorem normal_ground {l : ℝ} (hl : 0 ≤ l) : Ground (normal b l) 0 := by
  obtain ⟨x,nx,e⟩ := Sharp.range_vector ((line_resolution b).proj vacuum) (line_ne_zero b vacuum)
  refine ⟨⟨x,nx,?_⟩,fun v => by rw [zero_mul]; exact normal_positive b hl v⟩
  have h := congrArg (fun A : Op H => A x) (vacuum_zero b l)
  change normal b l (lineProj b vacuum x) = (0:H) at h; rw [e] at h; rw [zero_smul]; exact h

theorem raw_ground {l : ℝ} (hl : 0 ≤ l) : Ground (raw b l) (N*Flag.bottom l) := by
  have u := turn_unit b l
  have p : Ground (paid b l) 0 := by
    rw [paid_eq]; simpa only [star_star] using (normal_ground b hl).rotate (V:=star (turn b l))
      (by rw [star_star]; exact u.2) (by rw [star_star]; exact u.1)
  have h := p.offset (N*Flag.bottom l)
  rw [paid,shifted,shifted,add_assoc,← add_smul,neg_add_cancel,zero_smul,add_zero,zero_add] at h
  exact h

@[expose] noncomputable def polarized (l : ℝ) := turn b l * lineProj b vacuum * star (turn b l)

theorem polarized_state (l : ℝ) : density (polarized b l) ∧ paid b l * polarized b l = 0 := by
  have sp := line_resolution b
  have p : density (lineProj b vacuum) := by
    refine ⟨⟨sp.adj _,fun v => ?_⟩,tr_line b _⟩
    rw [projection_form (sp.adj _) (sp.proj _)]; exact sq_nonneg _
  refine ⟨p.push (by rw [(turn_unit b _).1,one_mul]),?_⟩
  rw [polarized,← mul_assoc,← mul_assoc,diagonal,mul_assoc _ (normal b l),vacuum_zero,mul_zero,zero_mul]

#print axioms normal_positive
#print axioms raw_ground
#print axioms polarized_state
end SpinRing
end RTwo
