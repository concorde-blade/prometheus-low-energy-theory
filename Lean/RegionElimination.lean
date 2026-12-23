module

public import RegionSW

public section
namespace RTwo
open ROne NormedSpace
variable {J A : Type*} [NormedRing A] {q : Finset J → A} {D W : Finset J → A}

@[expose] def Blocks (q F : Finset J → A) := ∀ X, Commute (F X) (q X)

theorem Blocks.add (a : Blocks q D) (b : Blocks q W) : Blocks q (D+W) :=
  fun X => (a X).add_left (b X)

variable {K H : Type*} [Fintype K] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {P : K → (H →L[ℂ] H)} {G : Geometry J (H →L[ℂ] H)} {B : Finset J → Subring (H →L[ℂ] H)}
  (net : Regions G B) (res : Resolution P) (e : K → J → ℝ)
  (site : ∀ j, siteH P e j ∈ B {j}) (pos : ∀ k j, 0 ≤ e k j)
  {Ω : Set (H →L[ℂ] H)} {F : Finset J → (H →L[ℂ] H)} {α g L : ℝ} {r : ℕ}
  (gap : ∀ k j, e k j = 0 ∨ g ≤ e k j) (hg : 0 < g)

omit [Fintype J] [DecidableEq J] [Nontrivial H] in
theorem stage_ranges (rf : Reach G F r) : Reach G (eliminate res e F) r ∧ Reach G (diagonalize res e F) r :=
  ⟨fun X h => rf X (fun z => h (stage_zero res e z).1),fun X h => rf X (fun z => h (stage_zero res e z).2)⟩

include pos gap hg in
theorem stage_rates (a : AtRate G α F L) :
    AtRate G α (eliminate res e F) (2/g*L) ∧ AtRate G α (diagonalize res e F) (5*L) := by
  exact ⟨a.scale (by positivity) (fun X => sw_cost (inverse_cost res e pos gap hg X) (Diag.good_bound _ _) _),
    a.scale (by norm_num) (fun _ => eraseRect_cost (Diag.good_bound _ _) _)⟩

omit [DecidableEq J] [Nontrivial H] in include net pos site gap hg in
theorem stage_relation (a : FieldTerms B Ω F) :
    let h := ∑ j, siteH P e j
    let S := eliminate res e F
    let Y := diagonalize res e F
    let q := (res.joint e).good
    Blocks q Y ∧ bracket (∑ X, S X) h = ∑ X, (Y-F) X ∧
    q Finset.univ * (∑ X, S X) * q Finset.univ = 0 := by
  have z := stage_first res e pos id F a.adj gap hg (disjoint_site net e site a.mem)
  refine ⟨fun X => eraseRect_block (a.adj X) (res.self _) ((res.joint e).nested (Finset.Subset.refl X)),?_,z.2⟩
  simp only [Pi.sub_apply,Finset.sum_sub_distrib]
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans z.1)

omit [Fintype J] [DecidableEq J] [Nontrivial H] in
theorem eliminate_smul (s : ℝ) (F : Finset J → (H →L[ℂ] H)) :
    eliminate res e (s • F) = s • eliminate res e F := by
  funext X
  simp only [eliminate,localSW,sw,Pi.smul_apply,mul_smul_comm,smul_mul_assoc,star_smul,star_trivial,smul_sub]

#print axioms stage_rates
#print axioms stage_relation
#print axioms eliminate_smul
end RTwo
