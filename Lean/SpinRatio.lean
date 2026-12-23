module

public import SpinActivity

public section
namespace RTwo
open ROne Symm Relay Thermal
namespace Spin
noncomputable local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
open ROne
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [Nontrivial H] {g top V₀ J₀ : ℝ} {d k r₀ N : ℕ}
  {L : J → Type*} [∀ j, NormedAddCommGroup (L j)] [∀ j, InnerProductSpace ℂ (L j)]
  [∀ j, CompleteSpace (L j)] [∀ j, FiniteDimensional ℂ (L j)]

open Relay
set_option maxHeartbeats 850000 in
/-- Full S3, S50 and the density estimate for the same witness as the
spectral, response, record and controlled-dynamics conclusions. -/
theorem spin_ratio (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (order : max 3 (degree d+1) ≤ k)
    (t q : ℝ) (small : |t| < jointRadius d k r₀ N hg hV hj top)
    (ρ : Distances J) (growth : ∀ i r, ((ρ.disk i r).card:ℝ) ≤ V₀*((r:ℝ)+1)^d)
    (dim : ∀ j, Module.finrank ℂ (L j) ≤ N)
    (b : OrthonormalBasis (Config D) ℂ H) (c : ∀ j, OrthonormalBasis (D j) ℂ (L j))
    (A Q : ∀ j, L j →L[ℂ] L j)
    (adj : ∀ j, star (A j) = A j) (sa : ∀ j, star (Q j) = Q j)
    (idem : ∀ j, Q j * Q j = Q j) (kernel : ∀ j, Q j ≠ 1)
    (lo : ∀ j x, g*form (Q j) x ≤ form (A j) x)
    (hi : ∀ j x, form (A j) x ≤ top*form (Q j) x)
    (F : ∀ S : Finset J, Block D S) (empty : F ∅ = 0) (self : ∀ S, star (F S) = F S)
    (range : ∀ S, F S ≠ 0 → ρ.size S ≤ r₀)
    (bound : ∀ i, (∑ S with i ∈ S, ‖terms b F S‖) ≤ J₀) :
    let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
    let K := normalPrice g V₀ d r₀ k J₀
    let h := fun j => embed b j (c j) (A j)
    let Q' := fun j => embed b j (c j) (Q j)
    let Z := shifted ((∑ j, h j) + t • ∑ X, terms b F X) q
    let C := common d k r₀ N hg hV hj top
    DrivePlus d k r₀ N hg hV hj top t q (geometry b ρ) (algebra b) h Q' (terms b F)
      (fun V W => HeatData u V₀ top K t q N (geometry b ρ) (algebra b) h Q' (terms b F) (siteActivity A Q) V W ∧
        Before Z (W*V) Q' (siteActivity A Q) k (degree d) |t| K (heatRate u V₀ top K)
          (3/8*u.scale) (Thermal.remainder u V₀ top K N) ∧
        Ratio Z (W*V) Q' (siteActivity A Q) |t| C ∧ DensityBound Z (W*V) Q' |t| C g ∧
        ∀ x, 0 ≤ form (∑ j, h j) x) := by
  obtain ⟨tiny,lt,_,sl⟩ := jointRadius_small small
  obtain ⟨three,degree_le⟩ := max_le_iff.mp order
  obtain ⟨p,ha,cost,xs,W,m,zero,nz,pay,vu,vs,lw,rw,flow,ground,lu,ru,sym,⟨heat,pre⟩,rest⟩ :=
    spin_before hg gt hV hj (show 2 ≤ k by omega) t q tiny ρ growth dim b c A Q adj sa idem kernel lo hi
      F empty self range bound
  let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
  let K := normalPrice g V₀ d r₀ k J₀
  have ht := hg.le.trans gt
  have hc : 0 ≤ K := normalPrice_nonneg g V₀ d r₀ k hj
  obtain ⟨act,pos⟩ := spin_activity b c A Q adj sa idem kernel hg lo hi dim
  obtain ⟨_,dim_le,_,coef⟩ := shared_bounds u V₀ top K N
  have ratio := pre.absorb (s:=common d k r₀ N hg hV hj top) act (abs_nonneg t) lt degree_le
    (heatRate_nn u V₀ ht hc) (Thermal.remainder_nn u hV ht hc N) coef (sl.le.trans (half_le_self hg.le))
  exact ⟨p,ha,cost,xs,W,m,zero,nz,pay,vu,vs,lw,rw,flow,ground,lu,ru,sym,
    ⟨heat,pre,ratio,ratio.density act dim_le,pos⟩,rest⟩

#print axioms spin_ratio
end Spin
end RTwo
