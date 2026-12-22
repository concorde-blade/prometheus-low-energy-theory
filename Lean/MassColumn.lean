module

public import TailStep
public import WeightedSchur

public section
namespace RTwo
open ROne
variable {J K A H : Type*} [NormedRing A] {Q : J → A} [StarRing A]
  [NormedAlgebra ℝ A] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (p : Joint K Q) (e : K → J → ℝ) (g : ℝ)

/-- Kernel rows are assigned g, while bad rows retain their own energies. -/
@[expose] noncomputable def mass (j : J) := p.diag fun k => metric g (e k j)
@[expose] noncomputable def rootMass (j : J) := p.diag fun k => Real.sqrt (metric g (e k j))

/-- A real continuous linear evaluation, e.g. evaluation at one test vector
in the realification of a complex Hilbert space. -/
@[expose] noncomputable def weighted [Fintype J] (ev : A →L[ℝ] H) (v : J → A) :=
  ∑ j, ‖ev (rootMass p e g j * v j)‖^2

omit [StarRing A] in
theorem weighted_pos [Fintype J] (ev : A →L[ℝ] H) (v : J → A) : 0 ≤ weighted p e g ev v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [StarRing A] in
theorem weighted_cont [Fintype J] (ev : A →L[ℝ] H) : Continuous (weighted p e g ev) := by
  apply continuous_finsetSum; intro j _
  exact (ev.continuous.comp (continuous_const.mul (continuous_apply j))).norm.pow 2

variable {p : Joint K Q} {e : K → J → ℝ} {g top : ℝ} {ev : A →L[ℝ] H}
  (adj : ∀ f, star (p.diag f) = p.diag f)
  (dual : ∀ X Y Z, inner ℝ (ev (X*Y)) (ev Z) = inner ℝ (ev Y) (ev (star X * Z)))
  (hg : 0 < g)

include hg adj in
omit [NormedAlgebra ℝ A] in
theorem mass_square (e : K → J → ℝ) (j : J) :
    star (rootMass p e g j) * rootMass p e g j = mass p e g j := by
  rw [rootMass,adj,p.mul,mass]; congr 1; funext k
  rw [← sq,Real.sq_sqrt (metric_nonneg hg.le _)]

include hg adj dual in
theorem weighted_inner (e : K → J → ℝ) (j : J) (v w : A) :
    inner ℝ (ev (rootMass p e g j * v)) (ev (rootMass p e g j * w)) =
      inner ℝ (ev v) (ev (mass p e g j * w)) := by
  rw [dual,← mul_assoc,mass_square adj hg]

include hg adj dual in
/-- Once Q is imposed, the auxiliary gap g disappears exactly. -/
theorem weighted_Q [Fintype J] (e : K → J → ℝ) (pos : ∀ k j, 0 ≤ e k j)
    (bits : ∀ i k, p.bad i k = flag (e k i)) (X : A) :
    weighted p e g ev (test Q X) = ∑ j, inner ℝ (ev X) (ev (p.diag (fun k => e k j)*X)) := by
  apply Finset.sum_congr rfl; intro j _
  have id : star (Q j) * (mass p e g j * Q j) = p.diag (fun k => e k j) := by
    rw [← p.recover,adj,mass,p.mul,p.mul]; congr 1; funext k
    rcases (pos k j).eq_or_lt with h|h
    · simp [bits,flag,← h]
    · simp [bits,metric,flag,h]
  rw [← real_inner_self_eq_norm_sq,weighted_inner adj dual hg,test,dual,← mul_assoc (mass p e g j),
    ← mul_assoc,id]

variable [Fintype J]
include adj in
omit [NormedAlgebra ℝ A] in
theorem balance_matrix (e : K → J → ℝ) (g : ℝ) (G : Geometry J A) (R : ℕ) (i j : J) :
    star (W p e G R j i) * mass p e g j = mass p e g i * W p e G R i j := by
  simp only [W,Matrix.of_apply,mass,adj,p.mul]
  congr 1; funext k; rw [mul_comm,detailed]

include hg adj dual in
theorem weighted_symm (e : K → J → ℝ) (G : Geometry J A) (R : ℕ) (v w : J → A) :
    (∑ j, inner ℝ (ev (rootMass p e g j * ((W p e G R).mulVec v j)))
      (ev (rootMass p e g j * w j))) =
    ∑ i, inner ℝ (ev (rootMass p e g i * v i))
      (ev (rootMass p e g i * ((W p e G R).mulVec w i))) := by
  simp only [weighted_inner adj dual hg,Matrix.mulVec,dotProduct,map_sum,sum_inner,
    Finset.mul_sum,inner_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [dual,← mul_assoc,balance_matrix adj,mul_assoc]

include hg adj dual in
/-- Pythagoras in the actual evaluated column. No ratio of extreme energies
is charged for the part W of the mixer. -/
theorem weighted_W (e : K → J → ℝ) (G : Geometry J A) (R : ℕ) (v : J → A) :
    weighted p e g ev ((W p e G R).mulVec v) ≤ weighted p e g ev v := by
  let w := (W p e G R).mulVec v
  have h := weighted_symm adj dual hg e G R v w
  have a : (W p e G R).mulVec w = w := by unfold w; rw [Matrix.mulVec_mulVec,W_sq]
  change (∑ j, inner ℝ (ev (rootMass p e g j * w j)) (ev (rootMass p e g j * w j))) = _ at h
  rw [a] at h
  simp only [real_inner_self_eq_norm_sq] at h
  have b := weighted_pos p e g ev (v - w)
  simp only [weighted,Pi.sub_apply,mul_sub,map_sub,norm_sub_sq_real,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,← h] at b
  change weighted p e g ev w ≤ _; unfold weighted; linarith only [b]

#print axioms weighted_W
#print axioms weighted_Q
end RTwo
