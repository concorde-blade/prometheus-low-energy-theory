module

public import SquareCharges

public section
namespace RTwo
open ROne
variable {I J H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- Common split for the rough and sharp estimates. -/
theorem split_square (ν : I → ℝ) (hν : ∀ i, 0 ≤ ν i) (L : I → (H →L[ℂ] H)) (v : H)
    (σ : I → I → ℝ) (sgn : ∀ i j, |σ i j| ≤ 1) (D : Matrix I I (H →L[ℂ] H))
    {b c : ℝ} (small : Bi (graded σ L - D) b)
    (bare : ∀ u : I → H, (∑ i, ∑ j, inner ℝ (u i) (D i j (u j))) ≤ c * ∑ i, ‖u i‖^2) :
    ‖detector ν L v‖^2 ≤ (c+b)*(∑ i, ν i^2*‖L i v‖^2) + ∑ i, ν i*form (detector ν L) (L i v) := by
  let u := load ν L v
  have id (i j : I) : direct L i j (u j) = D i j (u j) + (graded σ L-D) i j (u j) +
      swapped σ L i j (u j) := by
    rw [Matrix.sub_apply,graded,Matrix.sub_apply]
    change _ = _ + (direct L i j (u j) - swapped σ L i j (u j) - D i j (u j)) + swapped σ L i j (u j)
    abel
  rw [square_expand,← load_sq,add_mul]
  change (∑ i, ∑ j, inner ℝ (u i) (direct L i j (u j))) ≤ _
  simp only [id,inner_add_right,Finset.sum_add_distrib]
  exact add_le_add (add_le_add (bare u) (bi_charge small u)) (main_cross ν hν L v σ sgn)

/-- S29 for arbitrary rows and signs. The remaining analytic task is the
Schur bound on the graded contact kernel. -/
theorem rough_square (L : I → (H →L[ℂ] H)) (σ : I → I → ℝ) (sgn : ∀ i j, |σ i j| ≤ 1)
    {b : ℝ} (small : Bi (graded σ L) b) (v : H) :
    ‖detector (fun _ => 1) L v‖^2 ≤ b*form (detector (fun _ => 1) L) v +
      ∑ i, form (detector (fun _ => 1) L) (L i v) := by
  have h := split_square (fun _ => 1) (fun _ => zero_le_one) L v σ sgn 0 (b:=b) (c:=0)
    (by simpa using small) (by intro u; simp)
  simpa only [detector_form,one_pow,one_mul,zero_add] using h

variable [Fintype J] [DecidableEq J] [Nontrivial H] {G : Geometry I (H →L[ℂ] H)}
  {Q : J → (H →L[ℂ] H)} {C : I → (H →L[ℂ] H)} {center : I → J}
  {siteLoc : J → ℕ → Subring (H →L[ℂ] H)} {m : ℝ}
  (frame : SiteFrame G C center Q siteLoc m)

include frame in
theorem vector_frame (u : I → H) :
    (∑ j, ‖∑ i with center i = j, star (C i) (u i)‖^2) ≤ ∑ i, ‖u i‖^2 := by
  obtain ⟨ξ,hξ⟩ := exists_ne (0:H)
  choose X hx using fun i => probe_all hξ (u i)
  have h := gather_contract frame (atVector_dual ξ) X
  have id (j : J) : atVector ξ ((gather C center).mulVec X j) =
      ∑ i with center i = j, star (C i) (u i) := by
    rw [gather_apply,map_sum]; apply Finset.sum_congr rfl; intro i _
    exact congrArg (fun v : H => star (C i) v) (hx i)
  simpa only [id,hx] using h

include frame in
theorem bare_square (σ : I → I → ℝ) (same : ∀ i j, center i = center j → σ i j = 0)
    (off : ∀ i j, center i ≠ center j → graded σ C i j = 0) (u : I → H) :
    (∑ i, ∑ k, inner ℝ (u i) (graded σ C i k (u k))) ≤ 1 * ∑ i, ‖u i‖^2 := by
  rw [one_mul,← Finset.sum_fiberwise Finset.univ center (fun i => ∑ k, inner ℝ (u i) (graded σ C i k (u k)))]
  apply le_trans _ (vector_frame frame u)
  apply le_of_eq; apply Finset.sum_congr rfl; intro j _
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  apply Finset.sum_congr rfl; intro i hi
  have a := (Finset.mem_filter.mp hi).2
  rw [inner_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl; intro k _
  by_cases hk : center k = j
  · rw [ite_eq_left hk,graded,Matrix.sub_apply,swapped,Matrix.of_apply,same i k (a.trans hk.symm),
      zero_smul,sub_zero,dual_vec]; rfl
  · rw [ite_eq_right hk,off i k (fun h => hk (h.symm.trans a))]; simp

include frame in
/-- S31. Same-site interactions are kept through the exact frame, with
coefficient one. Cross terms allow either spin or CAR signs. -/
theorem sharp_square (ν : I → ℝ) (hν : ∀ i, 0 ≤ ν i) (L : I → (H →L[ℂ] H))
    (σ : I → I → ℝ) (sgn : ∀ i j, |σ i j| ≤ 1) (same : ∀ i j, center i = center j → σ i j = 0)
    (off : ∀ i j, center i ≠ center j → graded σ C i j = 0)
    {z : ℝ} (small : Bi (graded σ L - graded σ C) z) (v : H) :
    ‖detector ν L v‖^2 ≤ (1+z)*(∑ i, ν i^2*‖L i v‖^2) + ∑ i, ν i*form (detector ν L) (L i v) :=
  split_square ν hν L v σ sgn _ small (bare_square frame σ same off)

#print axioms rough_square
#print axioms sharp_square
end RTwo
