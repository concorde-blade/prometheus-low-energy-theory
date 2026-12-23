module

public import CompositeCone

public section
namespace RTwo
open ROne
variable {J K H : Type*} [Fintype J] [DecidableEq J] [Fintype K] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {P : K → (H →L[ℂ] H)} {G : Geometry J (H →L[ℂ] H)} {B : Finset J → Subring (H →L[ℂ] H)}
  {Ω : Set (H →L[ℂ] H)} {D E : Finset J → (H →L[ℂ] H)} {x : H →L[ℂ] H}
  {v L N M : ℝ} {W V : Finset J} {i : J} {r : ℕ}
  (res : Resolution P) (e : K → J → ℝ)

@[expose] noncomputable def localTime (P : K → (H →L[ℂ] H)) (e : K → J → ℝ)
    (D : Finset J → (H →L[ℂ] H)) (W : Finset J) (t : ℝ) (x : H →L[ℂ] H) :=
  heis (referenceH P e label (active D) W) t x

@[expose] noncomputable def timePair (P : K → (H →L[ℂ] H)) (e : K → J → ℝ)
    (D E : Finset J → (H →L[ℂ] H)) (W : Finset J) (t : ℝ) (x : H →L[ℂ] H) :=
  localTime P e (D+E) W t x - localTime P e D W t x

omit [CompleteSpace H] [Nontrivial H] [Fintype J] [DecidableEq J] in
theorem clock_add (D E : Finset J → (H →L[ℂ] H)) : clock ∘ (D+E) = clock ∘ D + clock ∘ E := by
  funext X; simp only [clock,Function.comp_apply,Pi.add_apply,smul_add]

omit [Nontrivial H] [Fintype J] [DecidableEq J] in
theorem clock_pair_skew (d : FieldTerms B Ω D) (err : FieldTerms B Ω E) (X : Finset J) :
    star ((clock ∘ D + clock ∘ E) X) = -(clock ∘ D + clock ∘ E) X := by
  rw [← clock_add]; exact clock_skew ((d.add err).adj X)

variable (net : Regions G B) (imag : ∀ {X y}, y ∈ B X → clock y ∈ B X) (site : ∀ j, siteH P e j ∈ B {j})
  (d : FieldTerms B Ω D) (err : FieldTerms B Ω E) (pd : Contact G id D 1 L)
  (pf : Contact G id (D+E) 1 L) (pe : Contact G id E 1 N) (hl : 0 ≤ L) (hn : 0 ≤ N)
  (hv : 0 < v) (speed : 4*L ≤ v)

include res d err pe hn in
theorem pair_small (hw : (W.card:ℝ) ≤ M) (t : ℝ) (x : H →L[ℂ] H) :
    ‖timePair P e D E W t x‖ ≤ |t| * (2*‖x‖*M*N) := by
  unfold timePair localTime heis
  rw [regional_clock e (d.add err).mem.1,regional_clock e d.mem.1,clock_add]
  exact single_crude (a:=clock ∘ siteH P e) (D:=clock ∘ D) (fun j => clock_skew (res.self _))
    (fun X => clock_skew (d.adj X)) (clock_pair_skew d err) (by simp [clock,err.mem.1])
    (clock_cost pe) hn hw t x

include res net imag site d err pd pf pe hl hn hv speed in
/-- The two estimates are on the identical pair of actual restrictions. The
polynomial factor is the size of the larger test ball, not the entire graph. -/
theorem pair_change (u : Exterior B (ball G i 0) x) (sw : ball G i (2*r+r) ⊆ W)
    (sv : ball G i (2*r+r) ⊆ V) (hm : 1 ≤ M) (hw : (W.card:ℝ) ≤ M) (hV : (V.card:ℝ) ≤ M) (t : ℝ) :
    ‖timePair P e D E W t x - timePair P e D E V t x‖ ≤
      min (|t| * (4*‖x‖*M*N)) (|t| * (36*‖x‖*M^2*N*coneFee v t r)) := by
  apply le_min
  · exact (norm_sub_le _ _).trans ((add_le_add (pair_small res e d err pe hn hw t x)
      (pair_small res e d err pe hn hV t x)).trans_eq (by ring))
  unfold timePair localTime heis
  simp only [regional_clock e (d.add err).mem.1,regional_clock e d.mem.1,clock_add]
  have f := clock_cost pf; rw [clock_add] at f
  exact double_cone net (a:=clock ∘ siteH P e) (D:=clock ∘ D) (E:=clock ∘ E)
    (fun j => imag (site j)) (fun X => imag (d.mem.2 X)) (fun X => imag (err.mem.2 X))
    (fun j => clock_skew (res.self _)) (fun X => clock_skew (d.adj X)) (clock_pair_skew d err)
    (by simp [clock,err.mem.1]) (clock_cost pd) f (clock_cost pe) hl hn hv speed hm u sw sv hw hV t

#print axioms pair_small
#print axioms pair_change
end RTwo
