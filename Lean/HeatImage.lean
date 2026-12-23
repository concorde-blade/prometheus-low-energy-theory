module

public import HeatPaths

public section
namespace RTwo
namespace ImageUnits
open Spin ROne Thermal
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [Nontrivial H] {g top V₀ J₀ : ℝ} {d k r₀ N : ℕ}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

set_option maxHeartbeats 2500000 in
theorem heated_image (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (hk : 1 ≤ k)
    (t q : ℝ) (small : |t| < strictRadius d k r₀ hg hV (sq_nonneg (N:ℝ)) hj top)
    (G : Geometry J (H →L[ℂ] H)) (gs : Growth G V₀ d)
    (B : Finset J → Subring (H →L[ℂ] H)) (regions : Regions G B)
    (restrict : ∀ j r, G.loc j r ≤ B (ball G j r))
    (imag : ∀ {X z}, z ∈ B X → clock z ∈ B X)
    (dist : ∀ i j, i ≠ j → 0 < G.d i j) (full : ∀ x, x ∈ B Finset.univ)
    (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (inside : ∀ i M, φ i M ∈ B {i})
    (dim : ∀ j, Fintype.card (D j) ≤ N) (E : ∀ j, D j → ℝ) (good : ∀ j, ∃ a, E j a = 0)
    (bands : ∀ j u, E j u = 0 ∨ g ≤ E j u ∧ E j u ≤ top)
    (T : Finset J → (H →L[ℂ] H)) (empty : T ∅ = 0) (localT : ∀ X, T X ∈ B X)
    (self : ∀ X, star (T X) = T X) (range : ∀ X, T X ≠ 0 → extent G X ≤ r₀)
    (bound : ∀ i, (∑ X with i ∈ X, ‖T X‖) ≤ J₀) :
    let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
    let c := normalPrice g V₀ d r₀ k J₀
    let h := fun i => diag (φ i) (E i)
    let Q := fun i => diag (φ i) (fun a => flag (E i a))
    PathPlus d k r₀ N hg hV hj top t q G B h Q T
      (HeatData u V₀ top c t q N G B h Q T (activity E)) := by
  dsimp only
  choose x₀ hx using good
  have far := compatible_of_sites φ regions inside
  have sp := lines_resolution φ far x₀
  have he : (fun i => diag (φ i) (E i)) = siteH (lines φ) (levels E) := (funext (line_h φ far x₀ E)).symm
  have qe : (fun i => diag (φ i) (fun a => flag (E i a))) = Resolution.flags (lines φ) (levels E) :=
    (funext (line_q φ far x₀ E)).symm
  rw [he,qe]
  let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
  let z := chooseSchedule V₀ d g top u.ht
  have hz := comparison_nonneg u z hV (hg.le.trans gt)
    (mul_nonneg (anchorFee_pos u.s 1).le
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (normalPrice_nonneg g V₀ d r₀ k hj)))
  have pos := levels_nonneg E hg bands
  unfold PathPlus; dsimp only
  by_cases ht : t = 0
  · subst t
    have gap (x : Config D) (j : J) : levels E x j = 0 ∨ g ≤ levels E x j :=
      (bands j (x j)).imp_right And.left
    have nz := nonzero φ (offsite_of_sites φ regions inside) x₀
    have m := zero_shifted sp pos ⟨x₀,nz,hx⟩ T q
    have adj := bare_adj sp (levels E) T self 0 q
    simp only [abs_zero,mul_zero,sub_zero,zero_pow (by omega : k ≠ 0),zero_mul]
    refine ⟨hz,hg,zero_lt_one,[],1,q,fun _ => ⟨rfl,rfl⟩,fun f => (f rfl).elim,
      ?_,?_,?_,?_,?_,flow_identity _ _,m.1,?_,?_,?_,fun f => (f rfl).elim,?_,?_⟩
    · intro i S hi; simp at hi
    · exact (unitary _).one_mem
    · exact fun _ _ => Commute.one_right _
    · simp
    · simp
    · simp [preUnit]
    · simp [preUnit]
    · intro S _; simp only [preUnit,mul_one]; exact Commute.one_right _
    · intro ψ; unfold bareH at m; simp only [preUnit,mul_one,star_one,one_mul,m.2]; exact le_rfl
    · intro js
      have kill : (1-retain (lines φ) (levels E) js)*1*
          calcReal (shifted (bareH (lines φ) (levels E) T 0 q) (-q)) (inWindow g) = 0 := by
        rw [mul_one,m.2]; exact free_inclusion sp pos gap hg js
      exact kill
  · have site (j : J) : siteH (lines φ) (levels E) j ∈ B {j} := by
      rw [line_h φ far x₀]; exact inside _ _
    have fh := frequency_bound E bands
    obtain ⟨xs,D₁,E₁,da,err,len,first,paid,uni,sym,_,bl,pd,pe,pf,rot,frame,n,w,T₁,T₂,W,R,_,_,inv₁,inv₂,_,_,_,_,av,_,
      left,right,sw,stop,flow,hground,lu,ru,low,price,energy,_⟩ :=
      fixed_model hg hV (sq_nonneg (N:ℝ)) hk t q (abs_pos.mpr ht) hj small G gs B regions
        restrict imag dist sp (levels E) site T empty localT self range bound gt (fun x j => bands j (x j))
        full (lower φ E) (center E) (row_bound E dim) (lower_inside φ E regions inside)
        (lower_frame φ E far x₀ (fun j => ⟨x₀ j,hx j⟩)) (frequency E) (fun i => (fh i).1) (fun i => (fh i).2)
        (lower_up φ E far x₀) (lower_down φ E far x₀)
    rw [← physicalSW_eq sp _ pos] at first
    rw [← retain_all sp _ pos Finset.univ.toList (by simp)] at paid
    refine ⟨hz,low,price,xs,W,_,fun f => (ht f).elim,fun _ => ⟨len,first⟩,paid,uni,sym,left,right,
      flow,hground,lu,ru,fun S hs => (sw S hs).mul_right (sym S hs.1),?_,energy,?_⟩
    · intro _
      have th := estimates (N:=N) u (bare_adj sp (levels E) T self t q) (abs_pos.mpr ht)
        (within_threshold u V₀ top J₀ r₀ small) hg gt sp (fun x j => bands j (x j)) (fun i => (fh i).2)
        frame inv₁ inv₂ av (fun _ s => s.2.1) (fun _ s => commute_bare s.1 t q) (fun S s => sym S s.1)
        gs uni ⟨left,right⟩ stop.1 stop.2 (activity E) (fun β => count_rows E β (fun j => ⟨x₀ j,hx j⟩) dim)
      exact ⟨keep_normal sp pos da err bl pd pe pf rot,_,th⟩
    intro js
    exact spare_window (bare_adj sp (levels E) T self t q) uni.1 uni.2 (fun i => (fh i).1)
      (mul_pos u.scale_pos (abs_pos.mpr ht)) (ρ:=3/8) le_rfl (center:=center E)
      (C:=lower φ E) (η:=u.η) (T₁:=T₁) (T₂:=T₂) av (fun _ s => s.2.1)
      (fun _ s => commute_bare s.1 t q) (fun S s => sym S s.1) stop.1 js

#print axioms heated_image
end ImageUnits
end RTwo
