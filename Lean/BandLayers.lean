module

public import MeshEstimate

public section
namespace RTwo
open ROne Filter Topology
variable {I J K H : Type*} [Fintype J] [DecidableEq J] [Fintype K] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H]
  {P : K → (H →L[ℂ] H)} {G : Geometry J (H →L[ℂ] H)} {B : Finset J → Subring (H →L[ℂ] H)}
  {Ω : Set (H →L[ℂ] H)} {D E : Finset J → (H →L[ℂ] H)} {χ : ℝ → ℝ}
  {q : ℕ → TimeMesh} {F : Filter ℕ} [F.NeBot] {v L N V κ w δ c M : ℝ} {d : ℕ}
  (limit : ∀ u, Tendsto (fun n => (q n).symbol u) F (𝓝 (χ u:ℂ)))
  (cost : ∀ᶠ n in F, (q n).charge δ ≤ M)
  (hk : 0 ≤ κ) (hd : 0 ≤ δ) (small : c ≤ 1/12) (rate : 2*c*Real.sqrt (12*κ) ≤ δ) (hc : 0 < c)
  (hw : 0 < w) (speed : v ≤ κ*w)
  (res : Resolution P) (e : K → J → ℝ) (net : Regions G B) (growth : Growth G V d)
  (imag : ∀ {X z}, z ∈ B X → clock z ∈ B X) (site : ∀ j, siteH P e j ∈ B {j})
  (da : FieldTerms B Ω D) (err : FieldTerms B Ω E) (pd : Contact G id D 1 L)
  (pf : Contact G id (D+E) 1 L) (pe : Contact G id E 1 N) (hl : 0 ≤ L) (hn : 0 ≤ N)
  (hv : 0 < v) (velo : 4*L ≤ v) (center : I → J) (ν : I → ℝ)
  (C : I → (H →L[ℂ] H)) (ext : ∀ i, Exterior B (ball G (center i) 0) (C i)) (size : ∀ i, ‖C i‖ ≤ 1)

include limit cost hk hd small rate hc hw speed net growth imag site pd hl hv velo in
theorem propagated_increment {r : ℕ} {m : ℝ} (Y : I → (H →L[ℂ] H))
    (inside : ∀ i, Exterior B (ball G (center i) r) (Y i)) (hm : 0 ≤ m) (hy : ∀ i, ‖Y i‖ ≤ m) :
    Increment (ballPath G res e label (active D) (fun j => da.adj j.val) center ν χ w Y r)
      c (4*m*volume V d r * coneCost 0 c * M) := by
  intro h i
  have vol := volume_pos growth r
  apply sample_limit hw speed hk hd small rate hc (by positivity) _ cost
    (filtered_layer limit G res e D (fun j => da.adj j.val) center ν w Y r h i)
  intro s
  apply (propagated_layer res e net growth imag site da pd hl hv velo (inside i) h (s/w)).trans
  apply le_trans _ (absorb_fixed (w:=w) (by positivity : 0 ≤ 4*m*volume V d r) s v h)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hy i) (by norm_num)) vol) (short_nonneg _ _ _)

include limit cost hk hd small rate hc hw speed net growth imag site pd pf pe hl hn hv velo ext size in
theorem pair_increment :
    Increment (ballPath G res e label (active (D+E)) (fun j => (da.add err).adj j.val) center ν χ w C 0 -
      ballPath G res e label (active D) (fun j => da.adj j.val) center ν χ w C 0)
      c (36*V^2*N/w * coneCost (2*d) c * M) := by
  intro h i
  apply sample_limit hw speed hk hd small rate hc (by positivity) _ cost
    (filtered_pair limit G res e D (fun j => da.adj j.val) center ν w C E
      (fun j => (da.add err).adj j.val) h i)
  intro s
  apply (paired_layer res e net growth imag site da err pd pf pe hl hn hv velo (ext i) h (s/w)).trans
  apply le_trans _ (absorb_time hw hn s h d V v)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (size i)) (sq_nonneg _)) hn) (abs_nonneg _)) (short_nonneg _ _ _)

include limit cost hk hd small rate hc hw speed net growth imag site pd hl hv velo ext size in
theorem reference_increment (down : ∀ i, siteH P e (center i) * C i = 0)
    (eigen : ∀ i, siteH P e (center i) * star (C i) = ν i • star (C i))
    (far : ∀ i j, j ≠ center i → Commute (C i) (siteH P e j)) (origin : χ 0 = 1) :
    Increment (refPath G res e label (active D) (fun j => da.adj j.val) center ν χ w C)
      c (36*V^2*L/w * coneCost (2*d) c * M) := by
  apply (reference_increments res e label center ν C down eigen far G χ origin w (active D) (fun j => da.adj j.val) c _).mpr
  have z := pair_increment limit cost hk hd small rate hc hw speed res e net growth imag site
    (FieldTerms.zero B Ω) da (price_zero _ hl) (by rw [zero_add]; exact pd) pd hl hl hv velo center ν C ext size
  have eq : ballPath G res e label (active (0+D))
      (fun j => ((FieldTerms.zero B Ω).add da).adj j.val) center ν χ w C 0 =
      ballPath G res e label (active D) (fun j => da.adj j.val) center ν χ w C 0 := by
    congr 2; rw [zero_add]
  exact (congrArg (fun U => Increment (U - ballPath G res e label 0 (fun _ => star_zero _) center ν χ w C 0)
    c (36*V^2*L/w * coneCost (2*d) c * M)) eq).mp z

#print axioms propagated_increment
#print axioms pair_increment
#print axioms reference_increment
end RTwo
