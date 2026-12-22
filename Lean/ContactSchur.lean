module

public import GradedLocality

public section
namespace RTwo
open ROne
variable {I A : Type*} [Fintype I] [NormedRing A] {G : Geometry I A} {V c a b : ℝ} {d : ℕ}

/-- Shell-counting at actual graph distances, including pseudometric
multiplicity at distance zero and an empty label type. -/
theorem sum_decay (growth : Growth G V d) (hc : 0 < c) (i : I) :
    ∑ j, Real.exp (-(c*Real.sqrt (G.d i j))) ≤ V * budget d c := by
  let N := Finset.univ.sup (G.d i) + 1
  have maps (j : I) (hj : j ∈ Finset.univ) : G.d i j ∈ Finset.range N :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hj))
  rw [← Finset.sum_fiberwise_of_maps_to (g:=G.d i) maps]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_price d N hc) growth.1)
  rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro n _
  let S := Finset.univ.filter fun j => G.d i j = n
  have sub : S ⊆ ball G i n := fun j hj => mem_ball.mpr (Finset.mem_filter.mp hj).2.le
  have card := (Nat.cast_le.mpr (Finset.card_le_card sub)).trans (growth.2 i n)
  calc
    _ = ∑ _j ∈ S, Real.exp (-(c*Real.sqrt n)) := Finset.sum_congr rfl
      (fun _ hj => by rw [(Finset.mem_filter.mp hj).2])
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]; exact mul_le_mul_of_nonneg_right card (Real.exp_pos _).le

@[expose] noncomputable def gradeFee (V : ℝ) (d : ℕ) (c : ℝ) := 4*V*budget d (c/2)

theorem gradeFee_pos (hv : 0 ≤ V) (d : ℕ) (hc : 0 < c) : 0 ≤ gradeFee V d c := by
  have := budget_pos d (by positivity : 0 < c/2); unfold gradeFee; positivity

variable [StarRing A] [NormedAlgebra ℝ A] [NormedStarGroup A] {σ : I → I → ℝ}
  {loc : I → ℕ → AddSubgroup A} {X Y : I → A}
  (growth : Growth G V d) (hc : 0 < c) (sgn : ∀ i j, |σ i j| ≤ 1) (apart : Apart G σ loc)

include growth hc sgn apart in
theorem signed_schur (u : RowTail loc c X a) (v : RowTail loc c Y b) :
    Bi (signed σ X Y) (gradeFee V d c*a*b) := by
  have p := gradeFee_pos growth.1 d hc
  have ha := u.1; have hb := v.1
  have price (i : I) (f : I → A)
      (h : ∀ j, ‖f j‖ ≤ (4*a*b)*Real.exp (-(c/2*Real.sqrt (G.d i j)))) :
      (∑ j, ‖f j‖) ≤ gradeFee V d c*a*b := by
    apply (Finset.sum_le_sum (fun j _ => h j)).trans; rw [← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (sum_decay growth (by positivity : 0 < c/2) i) (by positivity)).trans
    unfold gradeFee; exact le_of_eq (by ring)
  exact ⟨by positivity,fun i => price i _ (signed_decay hc sgn apart u v i),
    fun j => price j _ (fun i => by rw [G.symm j i]; exact signed_decay hc sgn apart u v i j)⟩

omit [Fintype I] [NormedStarGroup A] in
theorem signed_change (σ : I → I → ℝ) (L C : I → A) : signed σ L L - signed σ C C =
    signed σ (L-C) L + signed σ C (L-C) := by
  apply Matrix.ext; intro i j
  simp only [Matrix.sub_apply,Matrix.add_apply,signed,Matrix.of_apply,Pi.sub_apply,star_sub,
    mul_sub,sub_mul,smul_sub]; abel

include growth hc sgn apart in
theorem changed_schur {L C : I → A} (bare : RowTail loc c C 1) (diff : RowTail loc c (L-C) b) :
    Bi (signed σ L L - signed σ C C) (gradeFee V d c * b * (2+b)) := by
  have all : RowTail loc c L (1+b) := by simpa using bare.add diff
  rw [signed_change]
  exact ((signed_schur growth hc sgn apart diff all).add
    (signed_schur growth hc sgn apart bare diff)).mono (le_of_eq (by ring))

omit [StarRing A] [NormedAlgebra ℝ A] [Fintype I] [NormedStarGroup A] in
theorem bare_tail (c : ℝ) (C : I → A) (inside : ∀ i n, C i ∈ loc i n) (size : ∀ i, ‖C i‖ ≤ 1) :
    RowTail loc c C 1 := by
  refine ⟨zero_le_one,size,fun i n => ⟨C i,inside i n,size i,?_⟩⟩
  rw [sub_self,norm_zero]; positivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [Fintype I] in
theorem signed_eq_graded (σ : I → I → ℝ) (X : I → (H →L[ℂ] H)) : signed σ X X = graded σ X := by
  apply Matrix.ext; intro i j; rfl

#print axioms signed_schur
#print axioms changed_schur
end RTwo
