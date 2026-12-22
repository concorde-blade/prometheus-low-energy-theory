module

public import ShellReduction
import all Neumann

public section
namespace RTwo
open ROne
variable {I J A : Type*} [NormedRing A] (Gs : Geometry J A) (center : I → J)

@[expose] def rowsAt : Geometry I A where
  d i j := Gs.d (center i) (center j)
  refl _ := Gs.refl _
  symm _ _ := Gs.symm _ _
  tri _ _ _ := Gs.tri _ _ _
  loc i := Gs.loc (center i)
  contain h := Gs.contain h
  mono _ := Gs.mono _

theorem rows_exhaust (full : Exhausts Gs) : Exhausts (rowsAt Gs center) := by
  obtain ⟨D,h,g⟩ := full
  exact ⟨D,fun _ _ => h _ _,fun _ x => g _ x⟩

variable [Fintype I] [DecidableEq J]

theorem row_growth [Fintype J] {V V₀ m : ℝ} {d : ℕ} (gs : Growth Gs V₀ d) (hm : 0 ≤ m)
    (hv : V₀*m ≤ V) (count : ∀ j, ((Finset.univ.filter fun i => center i = j).card : ℝ) ≤ m) :
    Growth (rowsAt Gs center) V d := by
  have h : Growth (rowsAt Gs center) (V₀*m) d := by
    apply growth_rows center (fun i r => ball Gs (center i) r) gs.1 hm (fun _ _ _ h => mem_ball.mpr ((mem_ball (G:=rowsAt Gs center)).mp h))
      (fun _ r => gs.2 _ r)
    intro i r j _
    apply le_trans _ (count j); apply Nat.cast_le.mpr; apply Finset.card_le_card
    intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2⟩
  exact ⟨h.1.trans hv,fun i r => (h.2 i r).trans (mul_le_mul_of_nonneg_right hv (by positivity))⟩

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : I → (H →L[ℂ] H)} {Q : J → (H →L[ℂ] H)}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

theorem frame_contract (frame : ∀ j, ∑ i with center i = j, star (C i)*C i = Q j)
    (unitQ : ∀ j, ‖Q j‖ ≤ 1) (i : I) : ‖C i‖ ≤ 1 := by
  apply (C i).opNorm_le_bound zero_le_one; intro x
  let S := Finset.univ.filter fun k => center k = center i
  have eq : ∑ k ∈ S, ‖C k x‖^2 = inner ℝ x (Q (center i) x) := by
    rw [← frame,sum_vec,inner_sum]
    apply Finset.sum_congr rfl; intro k _
    change _ = inner ℝ x (star (C k) (C k x))
    rw [real_inner_comm,dual_vec,real_inner_self_eq_norm_sq]
  rw [one_mul]; apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have one : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  apply (Finset.single_le_sum (f:=fun k => ‖C k x‖^2) (fun _ _ => sq_nonneg _) one).trans
  rw [eq,pow_two]; apply (real_inner_le_norm _ _).trans
  exact mul_le_mul_of_nonneg_left (((Q _).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (unitQ _))) (norm_nonneg _)

variable [Fintype K] {P : K → (H →L[ℂ] H)} {G : Geometry J (H →L[ℂ] H)}

theorem row_frame (net : Net G) (res : Resolution P) (e : K → J → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (count : ∀ j, ((Finset.univ.filter fun i => center i = j).card : ℝ) ≤ m)
    (inside : ∀ i, C i ∈ G.loc (center i) 0)
    (frame : ∀ j, ∑ i with center i = j, star (C i)*C i = Resolution.flags P e j)
    (ν : I → ℝ) (hν : ∀ i, 0 < ν i)
    (eigen : ∀ i, siteH P e (center i)*star (C i) = ν i • star (C i)) :
    SiteFrame (rowsAt G center) C center (Resolution.flags P e) G.loc m := by
  have contract := frame_contract center frame (res.joint e).unitBound
  refine ⟨⟨fun i => net.adj (inside i),fun i => by simpa only [norm_star] using contract i⟩,
    fun _ _ => rfl,frame,?_,hm,count⟩
  intro i
  have h := spectral_eigen res (fun k => e k (center i)) (star (C i)) (ν:=ν i) (eigen i) flag
  rw [show flag (ν i) = 1 from ite_eq_left (hν i),one_smul] at h; exact h

#print axioms row_growth
#print axioms frame_contract
#print axioms row_frame
end RTwo
