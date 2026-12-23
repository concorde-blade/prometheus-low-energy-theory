module

public import CARLower

public section
namespace RTwo
namespace CAR
open ROne Symm Spin Thermal ImageUnits SiteReset
variable {J H : Type*} {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {g top V₀ J₀ : ℝ}
  {d k r₀ N : ℕ} (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)

@[expose] noncomputable def onsite (j : J) := diag (φ j) (E j)

theorem onsite_star (j : J) : star (onsite φ E j) = onsite φ E j := by
  rw [onsite,diag_spectral,(resolve _).self]

theorem onsite_norm (hg : 0 < g) (gt : g ≤ top) (bands : ∀ j u, E j u = 0 ∨ g ≤ E j u ∧ E j u ≤ top)
    (j : J) : ‖onsite φ E j‖ ≤ top := by
  rw [onsite,diag_spectral]
  exact site_bound (e:=fun a (_ : Unit) => E j a) (resolve (φ j)) (hg.trans_le gt)
    (fun a _ => (bands j a).elim (fun h => h.ge) (fun h => hg.le.trans h.1))
    (fun a _ => (bands j a).elim (fun h => h.le.trans (hg.le.trans gt)) And.right) ()

theorem onsite_hit (nn : ∀ j a, 0 ≤ E j a) (j : J) : bad φ E j * onsite φ E j = onsite φ E j := by
  rw [bad,onsite,diag_spectral,diag_spectral,(resolve _).multiply]; congr 1; funext a
  rcases (nn j a).eq_or_lt with h|h
  · simp [← h]
  · simp [flag,h]

variable [Fintype J]

theorem raw_star (T : Finset J → Op H) (adj : ∀ S, star (T S) = T S) (t q : ℝ) :
    star (shifted ((∑ i, onsite φ E i)+t • ∑ S, T S) q) = shifted ((∑ i, onsite φ E i)+t • ∑ S, T S) q := by
  apply shifted_self; simp only [star_add,star_sum,star_smul,star_trivial,adj,onsite_star]

variable [DecidableEq J] [FiniteDimensional ℂ H] [Nontrivial H]

set_option maxHeartbeats 2000000 in
/-- Apply the ordered product reset and thermal estimates before discarding
the auxiliary system. No multiplicity condition on the common site representation. -/
theorem image_before (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (hk : 2 ≤ k)
    (t q : ℝ) (small : |t| < experimentRadius d k r₀ N hg hV hj top)
    (G : Geometry J (Op H)) (gs : Growth G V₀ d)
    (B : Finset J → Subring (Op H)) (regions : Regions G B)
    (back : ∀ j n, G.loc j n ≤ B (ball G j n)) (full : ∀ x, x ∈ B Finset.univ)
    (inside : ∀ i M, φ i M ∈ B {i})
    (good : ∀ j, ∃ a, E j a = 0) (bands : ∀ j u, E j u = 0 ∨ g ≤ E j u ∧ E j u ≤ top)
    (T : Finset J → Op H) (self : ∀ X, star (T X) = T X)
    (data : PathPlus d k r₀ N hg hV hj top t q G B (onsite φ E) (bad φ E) T
      (HeatData (strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj) V₀ top (normalPrice g V₀ d r₀ k J₀)
        t q N G B (onsite φ E) (bad φ E) T (activity E))) :
    let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
    let K := normalPrice g V₀ d r₀ k J₀
    let Z := shifted ((∑ i, onsite φ E i)+t • ∑ S, T S) q
    PathPlus d k r₀ N hg hV hj top t q G B (onsite φ E) (bad φ E) T
      (fun V W => Before Z (W*V) (bad φ E) (activity E) k (degree d) |t| K (heatRate u V₀ top K)
        (3/8*u.scale) (Thermal.remainder u V₀ top K N)) := by
  obtain ⟨p,ha,cost,xs,W,m,zero,nz,pay,vu,vs,lw,rw,flow,ground,lu,ru,sym,heat,rest⟩ := data
  refine ⟨p,ha,cost,xs,W,m,zero,nz,pay,vu,vs,lw,rw,flow,ground,lu,ru,sym,?_,rest⟩
  have sep := offsite_of_sites φ regions inside
  have nn (j a) : 0 ≤ E j a := (bands j a).elim (fun h => h.ge) (fun h => hg.le.trans h.1)
  by_cases hz : t = 0
  · obtain ⟨x,w⟩ := zero hz
    simp only [x,w,hz,abs_zero,zero_smul,add_zero,preUnit,one_mul]
    exact before_zero (fun _ hb => free_ratio φ E sep good nn q hb) hk _ _ _ _ _
  obtain ⟨norm,r,tr⟩ := heat hz
  let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
  let z := chooseSchedule V₀ d g top u.ht
  let K := normalPrice g V₀ d r₀ k J₀
  have eq : flowFee z V₀ d*(u.finalCost*|t|^k*Real.exp z.b) = driftFactor u V₀ top*|t|^k := by
    change _ = flowFee z V₀ d*(u.finalCost*Real.exp z.b)*|t|^k; ring
  rw [eq] at flow
  obtain ⟨tiny,speed⟩ := experimentRadius_small small
  have lt : |t| ≤ 1 := le_trans tiny.le ((min_le_left _ _).trans (min_le_left _ _))
  have ht := hg.le.trans gt
  have hc : 0 ≤ K := normalPrice_nonneg g V₀ d r₀ k hj
  have split := last_split regions back full gs ht (fun j => inside j _) (onsite_norm φ E hg gt bands)
    (onsite_star φ E) norm (locked_flow _ _ flow).1 rw hc (abs_nonneg t) lt hk speed
  exact before_absorption (u:=u) (z:=z) (W:=W) (V:=preUnit xs) (C:=K) (l:=|t|)
    (R:=heatRate u V₀ top K) (vol:=V₀) (top:=top) (N:=N) (q:=q) (r:=r)
    φ E sep good nn (remote_sites φ E regions inside) rfl rfl rfl
    (raw_star φ E T self t q) ⟨lu,ru⟩ split tr (heatRate_nn u V₀ ht hc) (abs_nonneg t)

#print axioms onsite_norm
#print axioms onsite_hit
#print axioms image_before
end CAR
end RTwo
