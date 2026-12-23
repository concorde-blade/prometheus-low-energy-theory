module

public import RingVariation

public section
namespace RTwo
namespace SpinRing
open ROne Symm Memory Stats Filter Topology Real
variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Colors (ZMod N)) ℂ H)

theorem first_excitation (n : 3 ≤ N) {l : ℝ} (hl : 0 < l) :
    let e := l*(1-cos (2*π/(N:ℝ)))
    0 < e ∧ ∃ x : H, x ≠ 0 ∧ paid b l x = e • x := by
  let _ : Fact (1 < N) := ⟨by omega⟩
  have n1 : (1:ZMod N) ≠ 0 := by intro h; have q := ZMod.val_one N; rw [h,ZMod.val_zero] at q; omega
  have e : freq l (1:ZMod N) = l*(1-cos (2*π/(N:ℝ))) := by rw [freq,momentum,ZMod.val_one,Nat.cast_one,mul_one]
  exact e ▸ (show 0 < freq l (1:ZMod N) ∧ ∃ x : H, x ≠ 0 ∧ paid b l x = freq l (1:ZMod N) • x from
    ⟨first_pos hl n1,actual_mode b l 1⟩)

/-- In every sufficiently large volume there is a strictly positive energy
below any proposed positive gap. The system is the full four-color ring. -/
theorem no_gap {l ε : ℝ} (hl : 0 < l) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ _h : NeZero n,
      let c := EuclideanSpace.basisFun (Colors (ZMod n)) ℂ
      Ground (raw c l) (n * Flag.bottom l) ∧
        ∃ e : ℝ, 0 < e ∧ e < ε ∧ ∃ x, x ≠ 0 ∧ paid c l x = e • x := by
  filter_upwards [eventually_ge_atTop 3,(soft_mode l).eventually (gt_mem_nhds he)] with n h hn
  let _ : NeZero n := ⟨by omega⟩
  let c := EuclideanSpace.basisFun (Colors (ZMod n)) ℂ
  obtain ⟨pos,x⟩ := first_excitation c h hl
  exact ⟨inferInstance,raw_ground c hl.le,_,pos,hn,x⟩

@[expose] def alternating (even : 2 ∣ N) (i : ZMod N) : Fin 2 :=
  let a := ZMod.castHom even (ZMod 2) i
  ⟨a.val, a.val_lt⟩

omit [NeZero N] in
theorem next_color (even : 2 ∣ N) (i : ZMod N) : alternating even i ≠ alternating even (i+1) := by
  intro h; have q := ZMod.val_injective 2 (a₁:=ZMod.castHom even (ZMod 2) i)
    (a₂:=ZMod.castHom even (ZMod 2) (i+1)) (congrArg Fin.val h)
  rw [map_add,map_one] at q; exact (one_ne_zero : (1:ZMod 2) ≠ 0) (add_left_cancel (q.symm.trans (add_zero _).symm))

omit [NeZero N] in
theorem orthogonal_swap (even : 2 ∣ N) (i : ZMod N) :
    plain (alternating even) ≠ plain (alternating even ∘ Equiv.swap i (i+1)) := by
  intro h; apply next_color even i
  simpa [plain] using congrFun h (i,false)

theorem broad (even : 2 ∣ N) (l : ℝ) :
    let V := ket b (plain (alternating even))
    keep b * V = V ∧ tr (star V * V) = 1 ∧
      (tr (star V * (reduced b l * V))).re = (N:ℝ)*l/2 := by
  dsimp only; refine ⟨retain b _ (fun _ => rfl),by rw [pair,ite_eq_left rfl,tr_line],?_⟩
  rw [retained_spin,mul_smul_comm,Finset.mul_sum]
  simp only [mul_sub,pair,ite_eq_right (orthogonal_swap even _),sub_zero,tr_real,
    Finset.sum_const,Finset.card_univ,ZMod.card]
  rw [map_nsmul,ite_true,tr_line,nsmul_eq_mul,mul_one]
  push_cast; simp [Complex.mul_re]; ring

#print axioms first_excitation
#print axioms no_gap
#print axioms broad
end SpinRing
end RTwo
