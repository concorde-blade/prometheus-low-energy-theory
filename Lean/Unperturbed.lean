module

public import PhysicalWindow

public section
namespace RTwo
open ROne
variable {J K H : Type*} [Fintype J] [Fintype K] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {P : K → (H →L[ℂ] H)} {e : K → J → ℝ} {g : ℝ}

omit [CompleteSpace H] in
theorem total_spectral (P : K → (H →L[ℂ] H)) (e : K → J → ℝ) :
    (∑ j, siteH P e j) = spectral P (fun k => ∑ j, e k j) := by
  unfold siteH; rw [← map_sum]; congr 1; funext k; rw [Finset.sum_apply]

omit [Fintype K] [CompleteSpace H] in
theorem zero_good (pos : ∀ k j, 0 ≤ e k j) (gap : ∀ k j, e k j = 0 ∨ g ≤ e k j)
    (hg : 0 < g) (k : K) : (∑ j, e k j) < g ↔ ∀ j, e k j = 0 := by
  constructor
  · intro h j
    rcases gap k j with hz|hbad
    · exact hz
    exact False.elim ((not_le.mpr h) (hbad.trans (Finset.single_le_sum
      (f:=e k) (fun i _ => pos k i) (Finset.mem_univ j))))
  · intro h; simpa only [h,Finset.sum_const_zero] using hg

variable (sp : Resolution P) (pos : ∀ k j, 0 ≤ e k j) (gap : ∀ k j, e k j = 0 ∨ g ≤ e k j)
  (hg : 0 < g)

include sp pos in
theorem free_ground (good : ∃ k, P k ≠ 0 ∧ ∀ j, e k j = 0) : Ground (∑ j, siteH P e j) 0 := by
  obtain ⟨k,nz,h⟩ := good
  have zero : ∑ j, e k j = 0 := Finset.sum_eq_zero fun j _ => h j
  have m := at_bottom (e:=fun k => ∑ j, e k j) sp k nz (fun i => zero.le.trans
    (Finset.sum_nonneg (fun j _ => pos i j)))
  rw [total_spectral]; rw [zero] at m; exact m

variable [FiniteDimensional ℂ H]
include sp pos gap hg in
theorem free_cut (js : List J) (all : ∀ j, j ∈ js) :
    calcReal (∑ j, siteH P e j) (inWindow g) = retain P e js := by
  rw [total_spectral,calc_cut sp,retain_spectral sp,cutBelow]
  congr 1; funext k
  have iff := (zero_good pos gap hg k).trans (show (∀ j, e k j = 0) ↔ goodLabel e js k = 1 by
    rw [good_iff e pos]; exact ⟨fun h j _ => h j,fun h j => h j (all j)⟩)
  rcases good_bit e js k with h|h <;> simp [iff,h]

include sp pos gap hg in
theorem zero_coupling [Nontrivial H] (good : ∃ k, P k ≠ 0 ∧ ∀ j, e k j = 0)
    (js : List J) (all : ∀ j, j ∈ js) :
    let B := ∑ j, siteH P e j
    let R := retain P e js
    ∃ adj : star B = B, minEnergy adj = 0 ∧ shifted B (-minEnergy adj) = B ∧
      calcReal B (inWindow g) = R ∧
      (∀ t, t < g → ∀ x, B x = t • x ↔ R x = x ∧ R (B x) = t • x) ∧
      (∀ f : ℝ → ℝ, (∀ t, g ≤ t → f t = 0) → calcReal B f = calcReal (padded R B g) f) ∧
      (∀ b, b < g → calcReal B (closedWindow b) = calcReal (padded R B g) (closedWindow b)) := by
  have adj : star (∑ j, siteH P e j) = ∑ j, siteH P e j := by rw [total_spectral,sp.self]
  have m := (mode_spec adj).1.unique (free_ground sp pos good)
  have c := free_cut sp pos gap hg js all
  obtain ⟨hr,idR⟩ := retain_proj sp e js
  exact ⟨adj,m,by simp [shifted,m],c,compression_exact adj hr idR (by rw [c,idR])⟩

#print axioms free_cut
#print axioms zero_coupling
end RTwo
