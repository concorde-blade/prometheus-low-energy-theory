module

public import MeshScales

public section
namespace RTwo
open ROne Filter Topology
variable {I J K H : Type*} [Fintype J] [DecidableEq J] [Fintype K] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H]
  {P : K → (H →L[ℂ] H)} {G : Geometry J (H →L[ℂ] H)} {B : Finset J → Subring (H →L[ℂ] H)}
  {Ω : Set (H →L[ℂ] H)} {D E : Finset J → (H →L[ℂ] H)} {χ : ℝ → ℝ}
  {q : ℕ → TimeMesh} {F : Filter ℕ} [F.NeBot] {a δ g V m M l : ℝ} {d k : ℕ}

/-- The three analytic premises in normal_to_comparison for both widths.
The only Fourier data are a common scalar pointwise limit and one absolute moment. -/
theorem three_increments (k : ℕ) (hg : 0 < g) (hV : 0 ≤ V) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hd : 0 < δ) (hM : 0 ≤ M) (hl : 0 < l) (hs : l < (meshScale d k hg hV hm ha hd hM).threshold)
    (limit : ∀ u, Tendsto (fun n => (q n).symbol u) F (𝓝 (χ u:ℂ))) (origin : χ 0 = 1)
    (cost : ∀ᶠ n in F, (q n).charge δ ≤ M)
    (res : Resolution P) (e : K → J → ℝ) (net : Regions G B) (growth : Growth G V d)
    (dist : ∀ i j, i ≠ j → 0 < G.d i j)
    (outer : ∀ {i r y}, y ∈ G.loc i r → Exterior B (ball G i r) y)
    (imag : ∀ {X z}, z ∈ B X → clock z ∈ B X) (site : ∀ j, siteH P e j ∈ B {j})
    (da : FieldTerms B Ω D) (err : FieldTerms B Ω E) (pd : Contact G id D 1 (a*l))
    (pf : Contact G id (D+E) 1 (3*a*l)) (pe : Contact G id E 1 (2*a*l^(k+1)))
    (center : I → J) (ν : I → ℝ) (C : I → (H →L[ℂ] H))
    (inside : ∀ i, C i ∈ G.loc (center i) 0) (size : ∀ i, ‖C i‖ ≤ 1)
    (down : ∀ i, siteH P e (center i) * C i = 0)
    (eigen : ∀ i, siteH P e (center i) * star (C i) = ν i • star (C i)) :
    let u := meshScale d k hg hV hm ha hd hM
    let ad := fun i : Active J => da.adj i.val
    let al := fun i : Active J => (da.add err).adj i.val
    (∀ b, b = u.scale*l ∨ b = u.η →
      Increment (refPath G res e label (active D) ad center ν χ b C) u.c (u.refCost l b)) ∧
    (∀ b, b = u.scale*l ∨ b = u.η →
      Increment (ballPath G res e label (active (D+E)) al center ν χ b C 0 -
        ballPath G res e label (active D) ad center ν χ b C 0) u.c (u.errCost l b)) ∧
    (∀ Y r m, (∀ i, Y i ∈ G.loc (center i) r) → 0 ≤ m → (∀ i, ‖Y i‖ ≤ m) →
      Increment (ballPath G res e label (active (D+E)) al center ν χ u.η Y r) u.c (u.B*((r:ℝ)+1)^u.p*m)) := by
  let u := meshScale d k hg hV hm ha hd hM
  have ext (i : I) := outer (inside i)
  have far (i : I) (j : J) (ne : j ≠ center i) : Commute (C i) (siteH P e j) := by
    exact ext i _ _ (site j) (Finset.disjoint_singleton_right.mpr (mt mem_ball.mp (not_le.mpr (dist _ _ ne.symm))))
  have hk := (speedRatio_pos ha).le
  have sm := meshRate_small a δ
  have rat := meshRate_bound a hd
  have hc := meshRate_pos a hd
  have pa : 0 ≤ a*l := by positivity
  have three : a*l ≤ 3*a*l := by linarith only [pa]
  have pf0 : Contact G id D 1 (3*a*l) := fun i => (pd i).trans three
  refine ⟨?_,?_,?_⟩
  · intro b hb
    have h := mesh_width u hl hs hb
    obtain ⟨hv,vel,speed⟩ := meshVelocity ha hl h
    have inc := reference_increment limit cost hk hd.le sm rat hc (hl.trans_le h) speed res e net growth
      imag site da pd pa hv (le_trans (by linarith only [three]) vel) center ν C ext size down eigen far origin
    have eq : u.refCost l b = 36*V^2*(a*l)/b * coneCost (2*d) (meshRate a δ) * M := by
      change 36*V^2*a * coneCost (2*d) (meshRate a δ) * M * l/b = _; ring
    intro n i; exact (inc n i).trans_eq (congrArg (· * _) eq.symm)
  · intro b hb
    have h := mesh_width u hl hs hb
    obtain ⟨hv,vel,speed⟩ := meshVelocity ha hl h
    have inc := pair_increment limit cost hk hd.le sm rat hc (hl.trans_le h) speed res e net growth
      imag site da err pf0 pf pe (pa.trans three) (by positivity) hv vel center ν C ext size
    have eq : u.errCost l b = 36*V^2*(2*a*l^(k+1))/b * coneCost (2*d) (meshRate a δ) * M := by
      change 36*V^2*(2*a) * coneCost (2*d) (meshRate a δ) * M * l^(k+1)/b = _; ring
    intro n i; exact (inc n i).trans_eq (congrArg (· * _) eq.symm)
  · intro Y r b insideY hb sizeY
    have h := mesh_width u hl hs (Or.inr rfl)
    obtain ⟨hv,vel,speed⟩ := meshVelocity ha hl h
    have inc := propagated_increment limit cost hk hd.le sm rat hc u.heta speed res e net growth
      imag site (da.add err) pf (pa.trans three) hv vel center ν Y (fun i => outer (insideY i)) hb sizeY
    have eq : u.B*((r:ℝ)+1)^u.p*b = 4*b*volume V d r * coneCost 0 (meshRate a δ) * M := by
      change 4*V * coneCost 0 (meshRate a δ) * M * ((r:ℝ)+1)^d*b = _; unfold volume; ring
    intro n i; exact (inc n i).trans_eq (congrArg (· * _) eq.symm)

#print axioms three_increments
end RTwo
