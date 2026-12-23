module

public import ShellBoth

public section
namespace RTwo
namespace ShellAudit
open ROne CAR Symm PulseGrid Thermal SiteReset ImageUnits Spin
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
  {Γ : Set (Op H)} {D : Islands J} {F E : Finset J → Op H} {a l w V : ℝ} {d k : ℕ}
  {B : J → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  (φ : ∀ i, Matrix (B i) (B i) ℂ →⋆ₐ[ℂ] Op H) (ε : ∀ i, B i → Bool) (u : ∀ i, B i → ℝ)

@[expose] def grade (i : Row u) := ε i.fst i.snd.2.val ^^ ε i.fst i.snd.1.val

omit [Fintype J] [DecidableEq J] [FiniteDimensional ℂ H] [Nontrivial H] in
theorem row_word (i : Row u) :
    Word (sites φ ε) {center u i} (grade ε u i) (ImageUnits.lower φ u i) := by
  rw [ImageUnits.lower,← Complex.coe_smul]
  exact (site_unit φ ε i.fst i.snd.2.val i.snd.1.val).scale _

omit [DecidableEq J] [FiniteDimensional ℂ H] [Nontrivial H] in
theorem whole_star (F : Finset J → Op H) (adj : ∀ S, star (F S) = F S) :
    star ((∑ j, onsite φ u j) + ∑ S, F S) = (∑ j, onsite φ u j) + ∑ S, F S := by
  simp only [star_add,star_sum,onsite_star,adj]

set_option maxHeartbeats 2700000 in
/-- S20--S22 for every normalized matrix unit from a paid level to a
kernel level. All rows and both Hamiltonians are written in physical
coordinates; the multiplicity of the local kernel is unrestricted. -/
theorem matrix_rows (rel : Relations φ ε) (good : ∀ i, ∃ x, u i x = 0) (nn : ∀ i x, 0 ≤ u i x)
    (hd : 1 ≤ d) (hv : 0 ≤ V) (growth : ∀ i r, ((D.disk i r).card:ℝ) ≤ V*((r:ℝ)+1)^d)
    (ha : 0 ≤ a) (hl : 0 < l) (one : l ≤ 1) (hw : l ≤ w)
    (m : FieldTerms (even (sites φ ε)) Γ F) (t : FieldTerms (even (sites φ ε)) Γ E)
    (block : ∀ S, Commute (F S) (corner (bad φ u) S))
    (pd : expense D F (a*l)) (pe : expense D E (a*l^(k+1))) :
    let C := ImageUnits.lower φ u
    let R := energyFilter (whole_star φ u F m.adj) (frequency u) window w C
    let T := energyFilter (whole_star φ u (F+E) (m.add t).adj) (frequency u) window w C
    0 < slope a/2 ∧ 0 ≤ price V d a ∧
    ∃ Y Z : ℕ → Row u → Op H,
      (∀ i, (∑ r ∈ Finset.range (D.width+1), Y r i) = R i-C i ∧
        (∑ r ∈ Finset.range (D.width+1), Z r i) = T i-R i) ∧
      (∀ r i, let S := D.disk (center u i) r
        Word (sites φ ε) S (grade ε u i) (Y r i) ∧ Word (sites φ ε) S (grade ε u i) (Z r i) ∧
        Y r i * corner (bad φ u) S = 0) ∧
      ∀ i v, (∑ r ∈ Finset.range (D.width+1) with v ≤ r, ‖Y r i‖) ≤
          price V d a * l/w * Real.exp (-(slope a/2*Real.sqrt v)) ∧
        (∑ r ∈ Finset.range (D.width+1) with v ≤ r, ‖Z r i‖) ≤
          price V d a * l^(k+1)/w * Real.exp (-(slope a/2*Real.sqrt v)) := by
  let x₀ := fun i => (good i).choose
  have far := compatible φ rel.offsite
  have sp := lines_resolution φ far x₀
  have h : siteH (lines φ) (levels u) = onsite φ u := funext (line_h φ far x₀ u)
  have q : Resolution.flags (lines φ) (levels u) = bad φ u := funext (line_q φ far x₀ u)
  have kernel (S) : corner (bad φ u) S = (sp.joint (levels u)).good S := by
    rw [← q]; exact corner_eq sp (fun x i => nn i (x i)) S
  have site (i) : siteH (lines φ) (levels u) i ∈ even (sites φ ε) {i} := by
    rw [h]; exact site_diagonal φ ε i _
  have size := frame_contract (center u) (ImageUnits.lower_frame φ u far x₀ good) (sp.joint (levels u)).unitBound
  have f := both (physical_graded φ ε rel) (physical_star φ ε) hd hv growth ha hl one hw sp (levels u) site
    m t (fun S => by rw [← kernel]; exact block S) pd pe (frequency u) (Spin.positive u) (row_word φ ε u)
    size (ImageUnits.lower_down φ u far x₀) (ImageUnits.lower_up φ u far x₀)
  have eq (A : Finset J → Op H) (adj : ∀ S, star (A S) = A S) :=
    filter_congr (I:=Row u) (univ_adj sp (levels u) A adj) (whole_star φ u A adj) (by rw [h])
  dsimp only at f ⊢
  rw [eq F m.adj,eq (F+E) (m.add t).adj] at f
  simp only [kernel]
  exact f

#print axioms row_word
#print axioms matrix_rows
end ShellAudit
end RTwo
