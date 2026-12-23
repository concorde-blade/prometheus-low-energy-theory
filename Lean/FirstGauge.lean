module

public import ConjugationSeries

public section
namespace RTwo
open ROne NormedSpace
variable {A : Type*} [NormedRing A] {q O S : A}

theorem gauge_cancel (gauge : q*S*q = 0) (comm : Commute q O) : q * bracket S O * q = 0 := by
  rw [bracket,mul_sub,sub_mul,← mul_assoc q S O,mul_assoc _ O,← comm.eq,← mul_assoc,gauge,
    zero_mul,← mul_assoc q O,comm.eq,mul_assoc O,mul_assoc O,gauge,mul_zero,sub_zero]

variable {H K J T : Type*} [Fintype K] [Fintype J] [Fintype T] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {P : K → (H →L[ℂ] H)} (res : Resolution P)
  (e : K → J → ℝ) {g : ℝ} (pos : ∀ k j, 0 ≤ e k j) (gap : ∀ k j, e k j = 0 ∨ g ≤ e k j)
  (hg : 0 < g) (X : T → Finset J) (D : T → (H →L[ℂ] H)) (adj : ∀ t, star (D t) = D t)
  (outside : ∀ t j, j ∉ X t → Commute (siteH P e j) (D t))

omit [Fintype T] in include pos in
theorem retain_all (js : List J) (all : ∀ j, j ∈ js) : retain P e js = (res.joint e).good Finset.univ := by
  rw [retain_spectral res,vacuum_spectral res e pos]
  congr 1; funext k
  have iff : boxEnergy e Finset.univ k = 0 ↔ goodLabel e js k = 1 := by
    rw [boxEnergy,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pos k i),good_iff e pos]
    exact ⟨fun h j _ => h j (Finset.mem_univ _),fun h j _ => h j (all j)⟩
  rcases good_bit e js k with h|h <;> simp [iff,h]

include pos gap hg adj outside in
theorem first_gauge (js : List J) (all : ∀ j, j ∈ js) :
    let q := retain P e js
    let V := stageUnit res e X D
    let J₁ := stageSW res e X D
    (∀ s, V s ∈ unitary (H →L[ℂ] H)) ∧ HasDerivAt V J₁ 0 ∧ q*J₁*q = 0 ∧
    HasDerivAt (fun s : ℝ => V s * ((∑ j, siteH P e j) + s • ∑ t, D t) * star (V s))
      (stageDiag res e X D) 0 ∧
    ∀ O, Commute q O → HasDerivAt (fun s : ℝ => q * (V s * O * star (V s)) * q) 0 0 := by
  have sk := stage_skew res e X D
  obtain ⟨first,ga⟩ := stage_first res e pos X D adj gap hg outside
  rw [← retain_all res e pos js all] at ga
  refine ⟨stage_unitary res e X D,?_,ga,?_,?_⟩
  · have d := hasDerivAt_exp_smul_const (stageSW res e X D) (0:ℝ)
    rw [zero_smul,exp_zero,one_mul] at d
    exact d
  · rw [← first]; exact derivative_first sk _ _
  · intro O comm
    have a := ((derivative_first sk O 0).const_mul (retain P e js)).mul_const (retain P e js)
    simp only [smul_zero,add_zero,zero_add,gauge_cancel ga comm] at a
    exact a

#print axioms gauge_cancel
#print axioms first_gauge
end RTwo
