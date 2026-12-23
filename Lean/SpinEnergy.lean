module

public import SpinHamiltonian

public section
namespace RTwo
namespace Spin
open ROne
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [Nontrivial H] {g top V₀ J₀ : ℝ} {d k r₀ N : ℕ}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- Finite spin tensors, in product coordinates of the local eigenbases.
All row spaces, projections, support algebras and time filters are constructed.
The zero-coupling endpoint is included. q is a free additive scalar. -/
theorem tensor_energy_window (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (hk : 1 ≤ k)
    (t q : ℝ) (small : |t| < strictRadius d k r₀ hg hV (sq_nonneg (N:ℝ)) hj top)
    (ρ : Distances J) (growth : ∀ i r, ((ρ.disk i r).card:ℝ) ≤ V₀*((r:ℝ)+1)^d)
    (dim : ∀ j, Fintype.card (D j) ≤ N) (b : OrthonormalBasis (Config D) ℂ H)
    (E : ∀ j, D j → ℝ) (good : ∀ j, ∃ a, E j a = 0)
    (bands : ∀ j u, E j u = 0 ∨ g ≤ E j u ∧ E j u ≤ top)
    (F : ∀ S : Finset J, Block D S) (empty : F ∅ = 0) (self : ∀ S, star (F S) = F S)
    (range : ∀ S, F S ≠ 0 → ρ.size S ≤ r₀)
    (bound : ∀ i, (∑ S with i ∈ S, ‖terms b F S‖) ≤ J₀) :
    let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
    let l := |t|
    let c := normalPrice g V₀ d r₀ k J₀
    let A := hamiltonian b E F t q
    let z := chooseSchedule V₀ d g top u.ht
    let price := comparisonFee u V₀ top (anchorFee u.s 1*(3*c)) z
    let a := g-u.scale*l
    let P := lineProj b
    let G := geometry b ρ
    let Ω := commonSet P (levels E) (terms b F)
    0 ≤ price ∧ 0 < a ∧ 0 < 1-price*l ∧
    ∃ (xs : List (Finset J → (H →L[ℂ] H))) (W : H →L[ℂ] H) (m : ℝ),
    let V := preUnit xs
    (t = 0 → xs = [] ∧ W = 1) ∧
    (t ≠ 0 → xs.length = k ∧ xs.head? = some (t • eliminate (line_resolution b) (levels E) (terms b F))) ∧
    PaidTurns G (algebra b) Ω (((line_resolution b).joint (levels E)).good Finset.univ) xs
      (finalRange k k r₀) 1 c l ∧
    V ∈ unitary (H →L[ℂ] H) ∧ (∀ y ∈ Ω, Commute y V) ∧
    star W * W = 1 ∧ W * star W = 1 ∧
    FlowWitness G z W (flowFee z V₀ d*(u.finalCost*l^k*Real.exp z.b)) ∧
    let U := W * V
    let K := shifted A (-m)
    Ground A m ∧ star U * U = 1 ∧ U * star U = 1 ∧
    (∀ ψ : H, (1-price*l)*form (star U * free b E * U) ψ ≤ form K ψ) ∧
    (∀ js : List J, let R := retain P (levels E) js
                    let Z := U*K*star U
                    (1-R)*U*calcReal K (inWindow a) = 0 ∧
                    (∀ t, t < a → ∀ x, Z x = t • x ↔ R x = x ∧ R (Z x) = t • x) ∧
                    (∀ f : ℝ → ℝ, (∀ t, a ≤ t → f t = 0) → calcReal Z f = calcReal (padded R Z a) f) ∧
                    (∀ r, r < a → U * calcReal K (closedWindow r) * star U =
                      calcReal (padded R Z a) (closedWindow r))) := by
  let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
  let z := chooseSchedule V₀ d g top u.ht
  have hz := comparison_nonneg u z hV (hg.le.trans gt)
    (mul_nonneg (anchorFee_pos u.s 1).le
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (normalPrice_nonneg g V₀ d r₀ k hj)))
  dsimp only
  rw [hamiltonian_eq,free_eq]
  by_cases ht : t = 0
  · subst t
    have pos := levels_nonneg E hg bands
    have gap (x : Config D) (j : J) : levels E x j = 0 ∨ g ≤ levels E x j :=
      (bands j (x j)).imp_right And.left
    have m := zero_shifted (line_resolution b) pos (kernel_exists b E good) (terms b F) q
    have adj := bare_adj (line_resolution b) (levels E) (terms b F) (fun S => tensor_adj S b _ (self S)) 0 q
    simp only [abs_zero,mul_zero,sub_zero,zero_pow (by omega : k ≠ 0),zero_mul]
    refine ⟨hz,hg,zero_lt_one,[],1,q,fun _ => ⟨rfl,rfl⟩,fun f => (f rfl).elim,
      ?_,?_,?_,?_,?_,flow_identity _ _,m.1,?_,?_,?_,?_⟩
    · intro i S hi; simp at hi
    · exact (unitary _).one_mem
    · exact fun _ _ => Commute.one_right _
    · simp
    · simp
    · simp [preUnit]
    · simp [preUnit]
    · intro ψ; simp only [preUnit,mul_one,star_one,one_mul,m.2]; exact le_rfl
    · intro js
      have kill : (1-retain (lineProj b) (levels E) js)*1*
          calcReal (shifted (bareH (lineProj b) (levels E) (terms b F) 0 q) (-q)) (inWindow g) = 0 := by
        rw [mul_one,m.2]; exact free_inclusion (line_resolution b) pos gap hg js
      have rp := retain_proj (line_resolution b) (levels E) js
      refine ⟨?_,?_⟩
      · simpa only [preUnit,mul_one] using kill
      · simpa only [preUnit,mul_one] using compression_rotated (shifted_self adj (-q))
          (U:=1) (by simp) (by simp) rp.1 rp.2 kill
  · have site (j : J) : siteH (lineProj b) (levels E) j ∈ algebra b {j} := by
      rw [site_eq]; exact onSite_mem b _ _
    have fh := frequency_bound E bands
    obtain ⟨_,low,price,xs,W,len,first,paid,uni,sym,left,right,flow,hground,lu,ru,energy,window⟩ :=
      ordinary_energy_window hg hV (sq_nonneg (N:ℝ)) hk t q (abs_pos.mpr ht) hj small
        (geometry b ρ) (metric_growth b ρ hV growth) (algebra b) (region_laws b ρ) (region_reverse b ρ)
        (region_clock b) ρ.pos (line_resolution b) (levels E) site (terms b F) (empty_term b F empty)
        (fun S => tensor_mem S b _) (fun S => tensor_adj S b _ (self S)) (range_terms b F ρ range)
        bound gt (fun x j => bands j (x j)) (algebra_all b) (lower E b) (center E) (row_bound E dim)
        (lower_inside E b) (lower_frame E b good) (frequency E) (fun i => (fh i).1) (fun i => (fh i).2)
        (lower_up E b) (lower_down E b)
    exact ⟨hz,low,price,xs,W,_,fun f => (ht f).elim,fun _ => ⟨len,first⟩,paid,uni,sym,left,right,
      flow,hground,lu,ru,energy,window⟩

#print axioms tensor_energy_window
end Spin
end RTwo
