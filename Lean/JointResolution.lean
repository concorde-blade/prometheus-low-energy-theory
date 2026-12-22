module

public import HilbertTransport

public section
namespace RTwo
open ROne
variable {J K A : Type*} [Fintype K] [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]

/-- Joint spectral projections, allowing arbitrary multiplicities and zero
projections. No bound, functional calculus, or locality estimate is supplied. -/
structure Resolution (P : K → A) : Prop where
  full : ∑ k, P k = 1
  adj : ∀ k, star (P k) = P k
  proj : ∀ k, P k * P k = P k
  orth : ∀ i j, i ≠ j → P i * P j = 0

@[expose] noncomputable def spectral (P : K → A) : (K → ℝ) →+ A where
  toFun f := ∑ k, f k • P k
  map_zero' := by simp
  map_add' := by intro x y; simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]

namespace Resolution
variable {P : K → A} (h : Resolution P)
include h

theorem constants (t : ℝ) : spectral P (fun _ => t) = t • (1:A) := by
  change ∑ k, t • P k = _; rw [← Finset.smul_sum,h.full]

theorem unital : spectral P (fun _ => 1) = 1 := by rw [h.constants,one_smul]

theorem self [StarModule ℝ A] (f : K → ℝ) : star (spectral P f) = spectral P f := by
  change star (∑ k, f k • P k) = ∑ k, f k • P k
  simp only [star_sum,star_smul,star_trivial,h.adj]

theorem multiply (f g : K → ℝ) : spectral P f * spectral P g = spectral P (fun k => f k*g k) := by
  classical
  change (∑ k, f k • P k) * (∑ k, g k • P k) = ∑ k, (f k*g k) • P k
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum,Finset.sum_eq_single i]
  · rw [smul_mul_assoc,mul_smul_comm,h.proj,smul_smul]
  · intro j _ ne; rw [smul_mul_assoc,mul_smul_comm,h.orth i j ne.symm,smul_zero,smul_zero]
  · simp

variable {e : K → J → ℝ} {G : Geometry J A}

omit h in
theorem single_site (net : Net G) (P : K → A)
    (site : ∀ (j : J) t, (∑ k with e k j = t, P k) ∈ G.loc j 0) (j : J) (f : ℝ → ℝ) :
    spectral P (fun k => f (e k j)) ∈ G.loc j 0 := by
  classical
  let s := Finset.univ.image (fun k => e k j)
  have m (k : K) (_ : k ∈ Finset.univ) : e k j ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ k)
  change (∑ k, f (e k j) • P k) ∈ G.loc j 0
  rw [← Finset.sum_fiberwise_of_maps_to (g:=fun k => e k j) m]
  apply (G.loc j 0).sum_mem; intro t _
  have a := net.scalar (site j t) (f t); rw [Finset.smul_sum] at a
  convert a using 1
  apply Finset.sum_congr rfl; intro k hk
  rw [(Finset.mem_filter.mp hk).2]
end Resolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

theorem complementary_norm {X Y : H →L[ℂ] H} (eq : star X * X + star Y * Y = 1) : ‖X‖ ≤ 1 := by
  apply X.opNorm_le_bound zero_le_one; intro v
  have id := congrArg (fun T => inner ℝ (atVector v 1) (atVector v T)) eq
  change inner ℝ (atVector v 1) (atVector v (star X*X+star Y*Y)) = _ at id
  have a (T : H →L[ℂ] H) : inner ℝ (atVector v 1) (atVector v (star T*T)) = ‖T v‖^2 := by
    have z := atVector_dual v T 1 T
    rw [mul_one,real_inner_self_eq_norm_sq] at z; exact z.symm
  simp only [map_add,inner_add_right,a,real_inner_self_eq_norm_sq] at id
  change ‖X v‖^2 + ‖Y v‖^2 = ‖v‖^2 at id
  rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg (‖Y v‖)])

variable {P : K → (H →L[ℂ] H)}
namespace Resolution
variable (h : Resolution P)
include h

theorem contract (f : K → ℝ) (lo : ∀ k, 0 ≤ f k) (hi : ∀ k, f k ≤ 1) : ‖spectral P f‖ ≤ 1 := by
  let g := fun k => Real.sqrt (1-(f k)^2)
  apply complementary_norm (Y:=spectral P g)
  rw [h.self,h.self,h.multiply,h.multiply,← map_add,← h.unital]
  congr 1; funext k; rw [Pi.add_apply,← sq,← sq]
  have v : 0 ≤ 1-(f k)^2 := by nlinarith only [lo k,hi k]
  unfold g; rw [Real.sq_sqrt v,add_sub_cancel]

@[expose] noncomputable def flags (P : K → (H →L[ℂ] H)) (e : K → J → ℝ) (j : J) :=
  spectral P (fun k => flag (e k j))

@[expose] noncomputable def joint (h : Resolution P) (e : K → J → ℝ) : Joint K (flags P e) where
  diag := spectral P
  one := h.unital
  mul := h.multiply
  bound := h.contract
  bad j k := flag (e k j)
  bit j k := by unfold flag; split <;> simp
  recover _ := rfl

end Resolution

#print axioms Resolution.contract
#print axioms Resolution.single_site
end RTwo
