module

public import HeatStop

public section
namespace RTwo
namespace Thermal
open ROne Symm Stats
variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Nontrivial H] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A V W : Op H} {β l V₀ g top δ C₀ rate : ℝ} {d a : ℕ} {z : Schedule C₀ a rate}
  {C : I → Op H} {ν : I → ℝ} {center : I → J} {Q r : J → Op H}
  {T₁ T₂ N M : Matrix I I (Op H)} {G : Geometry I (Op H)} {Γ : Set (Op H)} {R : Super H}
  {Gs : Geometry J (Op H)}

omit [FiniteDimensional ℂ H] [Nontrivial H] [DecidableEq I] [Fintype J] in
theorem fiber_payment (hc : ∀ j, (∑ i with center i = j, star (C i)*C i) = Q j)
    (hb : 0 ≤ β) (ht : ∀ i, ν i ≤ top) (j : J) (ne : Q j ≠ 0) :
    weight β top ≤ ∑ i with center i = j, weight β (ν i) := by
  have exists_row : (Finset.univ.filter fun i => center i = j).Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    intro e; apply ne; rw [← hc j,e,Finset.sum_empty]
  obtain ⟨i,hi⟩ := exists_row
  exact (weight_anti hb (ht i)).trans (Finset.single_le_sum (f:=fun k => weight β (ν k))
    (fun _ _ => (weight_pos _ _).le) hi)

omit [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H] [DecidableEq J] in
theorem enlarge_stop (stop : Stops Gs z g top δ Q r W) (h : δ ≤ 1) : Stops Gs z g top 1 Q r W := by
  intro n; obtain ⟨B,b,m,f⟩ := stop n
  exact ⟨B,b,m,fun j => (f j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h stop_pos.le) (Real.exp_pos _).le)⟩

@[expose] noncomputable def transportCost (z : Schedule C₀ a rate) (d : ℕ) (V₀ g top : ℝ) :=
  4*stopCost z d V₀ g top + stopFactor

theorem transportCost_nonneg (z : Schedule C₀ a rate) (d : ℕ) (g : ℝ) (hv : 0 ≤ V₀) (ht : 0 ≤ top) :
    0 ≤ transportCost z d V₀ g top :=
  add_nonneg (mul_nonneg (by norm_num) (stopCost_nonneg _ _ _ hv ht)) stop_pos.le

set_option maxHeartbeats 600000 in
theorem transported (u : Uniform) (adj : star A = A) (hl : 0 < l) (small : l < u.threshold)
    (hb : 0 ≤ β) (ht : 0 ≤ top) (hν : ∀ i, ν i ≤ top) (hc : ∀ i, ‖star (C i)‖ ≤ 1)
    (frame : ∀ j, (∑ i with center i = j, star (C i)*C i) = Q j)
    (inv₁ : InverseData G u.w₁ M T₁ (u.price l (u.scale*l) u.s))
    (inv₂ : InverseData G u.w₂ N T₂ (u.price l u.η u.t))
    (av : R ∈ hull Γ) (hu : ∀ S ∈ Γ, S ∈ unitary (Op H))
    (ca : ∀ S ∈ Γ, Commute S A) (cv : ∀ S ∈ Γ, Commute S V)
    (growth : Growth Gs V₀ d) (unit : W ∈ unitary (Op H)) (hd : δ ≤ 1)
    (stop : Stops Gs z u.g top δ Q (R ∘ twoRows adj V C center ν (u.scale*l) u.η T₁ T₂) W) :
    bill (gibbs ((W*V)*A*star (W*V)) β) Q ≤
      transportCost z d V₀ u.g top * (1+β)^degree d * Real.exp (β*(3/8*(u.scale*l))) * ∑ i, weight β (ν i) := by
  let K := V*A*star V
  let S := ∑ i, weight β (ν i)
  let E := Real.exp (β*(3/8*(u.scale*l)))
  let p := (1+β)^degree d
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by have := u.scale_pos; positivity)
  have hp : 1 ≤ p := one_le_pow₀ (by linarith only [hb])
  have hs : 0 ≤ S := Finset.sum_nonneg (fun _ _ => (weight_pos _ _).le)
  have small_rows := averaged_rows u adj hl small hb hc ν center inv₁ inv₂ av hu ca cv
  have bound := stopped_bill growth (enlarge_stop stop hd) (gibbs_state (rotated_self adj V) β)
    unit zero_le_one hb ht (fun j => ∑ i with center i = j, weight β (ν i))
    (fun _ => Finset.sum_nonneg (fun _ _ => (weight_pos _ _).le)) (fiber_payment frame hb hν)
  rw [Finset.sum_fiberwise,mul_one] at bound
  rw [show W*V*A*star (W*V) = W*K*star W by unfold K; simp only [star_mul,mul_assoc],
    gibbs_conj (rotated_self adj V) β unit]
  apply bound.trans
  have hh := mul_nonneg (stopCost_nonneg z d u.g growth.1 ht) (zero_le_one.trans hp)
  have pay := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hp hE) (mul_nonneg stop_pos.le hs)
  apply (add_le_add (mul_le_mul_of_nonneg_left small_rows hh) le_rfl).trans
  change stopCost z d V₀ u.g top * p * (4 * E * S) + stopFactor*S ≤ transportCost z d V₀ u.g top * p * E * S
  unfold transportCost; linarith only [pay]

#print axioms fiber_payment
#print axioms enlarge_stop
#print axioms transported
end Thermal
end RTwo
