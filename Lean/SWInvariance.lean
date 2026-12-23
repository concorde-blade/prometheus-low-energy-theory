module

public import SiteSW

public section
namespace RTwo
open ROne NormedSpace
variable {K J T H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {P : K → (H →L[ℂ] H)} (res : Resolution P) (e : K → J → ℝ)
  {Z v : H →L[ℂ] H} (pos : ∀ k j, 0 ≤ e k j)

include res in
theorem commute_functions (f : K → ℝ) (h : Commute Z (spectral P f)) (m : ℝ → ℝ) :
    Commute Z (spectral P (m ∘ f)) := by
  have eq (k : K) : Z * spectral P (m ∘ f) * P k = spectral P (m ∘ f) * Z * P k := by
    rw [mul_assoc,spectral_col res,mul_smul_comm,mul_assoc]
    have eig : spectral P f * (Z * P k) = f k • (Z * P k) := by
      rw [← mul_assoc,← h.eq,mul_assoc,spectral_col res,mul_smul_comm]
    exact (spectral_eigen res f _ eig m).symm
  have a := congrArg (fun u : K → (H →L[ℂ] H) => ∑ k, u k) (funext eq)
  simp only [← Finset.mul_sum,res.full,mul_one] at a; exact a

include pos in
theorem symmetry_term (X : Finset J) (hv : star v = v) (h : ∀ j ∈ X, Commute Z (siteH P e j))
    (ha : Commute Z v) : Commute Z (localSW res e X v) ∧ Commute Z (localDiag res e X v) := by
  have eq : Commute Z (localH P e X) := Commute.sum_right _ _ _ h
  rw [localH_spectral] at eq
  have cr : Commute Z (localInv P e X) := commute_functions res _ eq Inv.inv
  have cq : Commute Z ((res.joint e).good X) := by
    rw [vacuum_spectral res e pos]; exact commute_functions res _ eq (fun t => if t = 0 then 1 else 0)
  exact ⟨sw_comm (res.self _) (res.self _) hv cr cq ha,erase_comm (res.self _) hv cq ha⟩

variable [Fintype T] (X : T → Finset J) (D : T → (H →L[ℂ] H)) (adj : ∀ t, star (D t) = D t)

@[expose] noncomputable def stageSW := ∑ t, localSW res e (X t) (D t)
@[expose] noncomputable def stageDiag := ∑ t, localDiag res e (X t) (D t)
@[expose] noncomputable def stageUnit (s : ℝ) := exp (s • stageSW res e X D)

theorem stage_skew : star (stageSW res e X D) = -stageSW res e X D := by
  simp only [stageSW,star_sum,localSW,sw_skew,Finset.sum_neg_distrib]

theorem stage_unitary (s : ℝ) : stageUnit res e X D s ∈ unitary (H →L[ℂ] H) :=
  unit_time (stage_skew res e X D) s

include pos adj in
theorem stage_symmetry (s : ℝ) (h : ∀ j, Commute Z (siteH P e j)) (ha : ∀ t, Commute Z (D t)) :
    Commute Z (stageUnit res e X D s) ∧ Commute Z (stageDiag res e X D) := by
  have c (t : T) := symmetry_term res e pos (X t) (adj t) (fun j _ => h j) (ha t)
  have sg : Commute Z (stageSW res e X D) := Commute.sum_right _ _ _ (fun t _ => (c t).1)
  have sm : Commute Z (s • stageSW res e X D) := by
    unfold Commute SemiconjBy; rw [mul_smul_comm,smul_mul_assoc,sg.eq]
  exact ⟨sm.exp_right,Commute.sum_right _ _ _ (fun t _ => (c t).2)⟩

variable [Fintype J] {g : ℝ} (gap : ∀ k j, e k j = 0 ∨ g ≤ e k j) (hg : 0 < g)
  (outside : ∀ t j, j ∉ X t → Commute (siteH P e j) (D t))

include pos gap hg adj outside in
theorem stage_first :
    (∑ t, D t) + bracket (stageSW res e X D) (∑ j, siteH P e j) = stageDiag res e X D ∧
    (res.joint e).good Finset.univ * stageSW res e X D * (res.joint e).good Finset.univ = 0 := by
  have eq (t : T) := term_global res e pos gap hg (X t) (adj t) (outside t)
  constructor
  · let h := ∑ j, siteH P e j
    have b : bracket (stageSW res e X D) h = ∑ t, bracket (localSW res e (X t) (D t)) h := by
      simp only [bracket,stageSW,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
    rw [b,← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => (eq t).1
  · rw [stageSW,Finset.mul_sum,Finset.sum_mul]; exact Finset.sum_eq_zero (fun t _ => (eq t).2)

#print axioms commute_functions
#print axioms stage_unitary
#print axioms stage_symmetry
#print axioms stage_first
end RTwo
