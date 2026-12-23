module

public import RingGround

public section
namespace RTwo
namespace SpinRing
open ROne Symm Memory
variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Colors (ZMod N)) ℂ H)

@[expose] noncomputable def track (a : Fin 2) (j : ZMod N) := ket b (defect j a)

theorem track_pair (a c : Fin 2) (j : ZMod N) : star (track b a 0) * track b c j =
    if j = 0 then (if a = c then lineProj b vacuum else 0) else 0 := by
  simp only [track,pair,defect_eq,ite_and,eq_comm (a:=(0:ZMod N))]

theorem flag_low (j : ZMod N) : (∑ i, flagCost b i) * track b 0 j = 0 := by
  rw [track,Finset.sum_mul]; apply Finset.sum_eq_zero; intro i _
  rw [cost_ket]; simp [defect]

theorem flag_high (j : ZMod N) : (∑ i, flagCost b i) * track b 1 j = track b 1 j := by
  rw [track,Finset.sum_mul,Finset.sum_eq_single j]
  · rw [cost_ket]; simp [defect]
  · intro i _ ne; rw [cost_ket]; simp [defect,ne]
  · simp

theorem bond (a : Fin 2) (j i : ZMod N) :
    (1-exchange b i (i+1)) * track b a j =
      (if i = j then track b a j - track b a (j+1) else 0) +
      (if i = j-1 then track b a j - track b a (j-1) else 0) := by
  rw [sub_mul,one_mul]; simp only [track,exchange_ket]
  by_cases e : i = j
  · subst i; rw [Equiv.swap_apply_left,ite_eq_left rfl]
    split
    · next f => rw [← f,sub_self,add_zero]
    · rw [add_zero]
  rw [ite_eq_right e,zero_add]
  by_cases h : i = j-1
  · rw [ite_eq_left h,h,sub_add_cancel,Equiv.swap_apply_right]
  · rw [ite_eq_right h,Equiv.swap_apply_of_ne_of_ne (Ne.symm e)
      (fun k => h (eq_sub_iff_add_eq.mpr k.symm)),sub_self]

theorem lap_action (a : Fin 2) (j : ZMod N) : lap b * track b a j =
    (2:ℝ) • track b a j - (track b a (j-1) + track b a (j+1)) := by
  simp only [lap,Finset.sum_mul,bond,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,two_smul]
  abel

theorem lower_walk (l : ℝ) : Walk (track b 0) (normal b l) l 0 := by
  intro j; rw [normal,add_mul,smul_mul_assoc,smul_mul_assoc,flag_low,smul_zero,zero_add,lap_action,
    smul_sub,smul_smul,show l/2*2 = l by ring,add_zero]

theorem upper_walk (l : ℝ) : Walk (track b 1) (normal b l) l (Flag.gap l) := by
  intro j; rw [normal,add_mul,smul_mul_assoc,smul_mul_assoc,flag_high,lap_action,smul_sub,smul_smul,
    show l/2*2 = l by ring,add_smul]; abel

theorem wave_ne (a : Fin 2) (k : ZMod N) : wave (track b a) k ≠ 0 := by
  intro h; have p := pick (track b a) (star (track b a 0)) _ (track_pair b a a) k
  rw [h,mul_zero,ite_eq_left rfl] at p; exact line_ne_zero b vacuum p.symm

theorem actual_mode (l : ℝ) (k : ZMod N) :
    ∃ x : H, x ≠ 0 ∧ paid b l x = freq l k • x := by
  let M := wave (track b 0) k
  have ne : ∃ v, M v ≠ 0 := by by_contra! h; apply wave_ne b 0 k; ext v; exact h v
  obtain ⟨v,hv⟩ := ne
  have e := diagonal_walk _ (lower_walk b l) k; rw [add_zero] at e
  have h : paid b l * (turn b l * M) = freq l k • (turn b l * M) := by
    rw [← mul_assoc,diagonal,mul_assoc,show normal b l * M = _ from e,mul_smul_comm]
  refine ⟨(turn b l * M) v,?_,congrArg (fun A : Op H => A v) h⟩
  intro z; apply hv
  have y := congrArg (fun x : H => (star (turn b l)) x) z
  change (star (turn b l) * (turn b l * M)) v = star (turn b l) 0 at y
  rwa [← mul_assoc,(turn_unit b l).1,one_mul,map_zero] at y

#print axioms lap_action
#print axioms lower_walk
#print axioms upper_walk
#print axioms actual_mode
end SpinRing
end RTwo
