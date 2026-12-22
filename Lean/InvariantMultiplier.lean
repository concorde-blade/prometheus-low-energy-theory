module

public import Unperturbed

public section
namespace RTwo
open ROne
variable {K M : Type*} [Fintype K] [AddCommGroup M] [Module ℝ M]

/-- Exact finite spectral interpolation in an invariant subspace. At each
step subtract f(t) and apply L-t, erasing that spectral label. The divided
differences are used only for membership, never for a norm estimate. -/
theorem stable_multiplier (L : M →ₗ[ℝ] M) (S : M → Prop) (zero : S 0)
    (add : ∀ {x y}, S x → S y → S (x+y)) (scalar : ∀ {x}, S x → ∀ a : ℝ, S (a • x))
    (stable : ∀ {x}, S x → S (L x)) (r : K → ℝ) (D : Finset ℝ)
    (v : K → M) (eigen : ∀ i, L (v i) = r i • v i) (allowed : ∀ i, v i ≠ 0 → r i ∈ D)
    (inside : S (∑ i, v i)) (f : ℝ → ℝ) : S (∑ i, f (r i) • v i) := by
  classical
  induction D using Finset.induction_on generalizing v f with
  | empty =>
    have z (i : K) : v i = 0 := by by_contra h; exact Finset.notMem_empty _ (allowed i h)
    simpa only [z,smul_zero,Finset.sum_const_zero] using zero
  | @insert t D _ ih =>
    let y (i : K) := (r i-t) • v i
    have ev (i : K) : L (y i) = r i • y i := by unfold y; rw [map_smul,eigen,smul_comm]
    have good (i : K) (h : y i ≠ 0) : r i ∈ D := by
      have n : v i ≠ 0 := fun a => h (by simp [y,a])
      exact (Finset.mem_insert.mp (allowed i n)).resolve_left (fun a => h (by simp [y,a]))
    have sum : (∑ i, y i) = L (∑ i, v i) + (-t) • (∑ i, v i) := by
      simp only [y,sub_smul,Finset.sum_sub_distrib,← Finset.smul_sum,map_sum,eigen,neg_smul]
      rw [sub_eq_add_neg]
    have mem : S (∑ i, y i) := by rw [sum]; exact add (stable inside) (scalar inside _)
    let g (s : ℝ) := (f s-f t)/(s-t)
    have rep : (∑ i, f (r i) • v i) = f t • (∑ i, v i) + ∑ i, g (r i) • y i := by
      rw [Finset.smul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      by_cases h : r i = t
      · simp [h,y]
      · unfold g y; rw [smul_smul,div_mul_cancel₀ _ (sub_ne_zero.mpr h),← add_smul,add_sub_cancel]
    rw [rep]; exact add (scalar inside _) (ih y ev good mem g)

theorem invariant_sum (L : M →ₗ[ℝ] M) (S : M → Prop) (zero : S 0)
    (add : ∀ {x y}, S x → S y → S (x+y)) (scalar : ∀ {x}, S x → ∀ a : ℝ, S (a • x))
    (stable : ∀ {x}, S x → S (L x)) (r : K → ℝ)
    (v : K → M) (eigen : ∀ i, L (v i) = r i • v i)
    (inside : S (∑ i, v i)) (f : ℝ → ℝ) : S (∑ i, f (r i) • v i) := by
  classical
  exact stable_multiplier L S zero add scalar stable r (Finset.univ.image r) v eigen
    (fun i _ => Finset.mem_image_of_mem r (Finset.mem_univ i)) inside f

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

@[expose] noncomputable def liouville (A₀ : A) : A →ₗ[ℝ] A where
  toFun := bracket A₀
  map_add' x y := by simp only [bracket,mul_add,add_mul]; abel
  map_smul' t x := by simp only [bracket,mul_smul_comm,smul_mul_assoc,smul_sub,RingHom.id_apply]

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H] {B : H →L[ℂ] H}

theorem invariant_filter (adj : star B = B) (ν : I → ℝ) (χ : ℝ → ℝ) (w : ℝ) (X : I → (H →L[ℂ] H))
    (i : I) (S : (H →L[ℂ] H) → Prop) (zero : S 0) (add : ∀ {x y}, S x → S y → S (x+y))
    (scalar : ∀ {x}, S x → ∀ a : ℝ, S (a • x)) (stable : ∀ {x}, S x → S (bracket B x))
    (inside : S (X i)) : S (energyFilter adj ν χ w X i) := by
  obtain ⟨b,e,eq⟩ := finite_resolution B adj
  let P := lineProj b
  let Z := Fin (Module.finrank ℂ H)
  let v (k : Z × Z) := P k.1 * X i * P k.2
  let r (k : Z × Z) := e k.1-e k.2
  have sp := line_resolution b
  have eig (k : Z × Z) : liouville B (v k) = r k • v k := by
    rw [← eq]; exact transition sp e (X i) k.1 k.2
  have h : S (∑ k, v k) := by
    rw [Fintype.sum_prod_type]; simp only [v,P,← Finset.mul_sum,← Finset.sum_mul]
    rw [sp.full,one_mul,mul_one]; exact inside
  have q := invariant_sum (liouville B) S zero add scalar stable r v eig h (fun t => χ ((t+ν i)/w))
  rw [Fintype.sum_prod_type] at q; rw [transition_sum adj ν χ w sp eq]; exact q

#print axioms stable_multiplier
#print axioms invariant_filter
end RTwo
