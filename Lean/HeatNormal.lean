module

public import HeatEstimates

public section
namespace RTwo
namespace Thermal
open ROne Symm
variable {J H K : Type*} [Fintype J] [DecidableEq J] [Fintype K] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {P : K → Op H} {e : K → J → ℝ}
  {G : Geometry J (Op H)} {B : Finset J → Subring (Op H)} {D E : Finset J → Op H}
  {A V : Op H} {Ω : Set (Op H)} {c l q : ℝ} {k : ℕ}

/-- Product of input kernel projections on the support of a single term. -/
@[expose] noncomputable def corner (Q : J → Op H) (X : Finset J) :=
  (X.toList.map (fun j => 1-Q j)).prod

omit [Fintype J] [DecidableEq J] in
theorem corner_eq (res : Resolution P) (pos : ∀ k j, 0 ≤ e k j) (X : Finset J) :
    corner (Resolution.flags P e) X = (res.joint e).good X := by
  change retain P e X.toList = _
  rw [retain_spectral res,vacuum_spectral res e pos]
  congr 1; funext k
  have iff : boxEnergy e X k = 0 ↔ goodLabel e X.toList k = 1 := by
    rw [boxEnergy,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pos k i),good_iff e pos]
    simp
  rcases good_bit e X.toList k with h|h <;> simp [iff,h]

/-- Keep the actual preliminary Hamiltonian, not only the support of the
low window. E is the remainder before the final transport W. -/
@[expose] def Normal (G : Geometry J (Op H)) (B : Finset J → Subring (Op H))
    (A V : Op H) (h Q : J → Op H) (k : ℕ) (c l q : ℝ) : Prop :=
  ∃ D E : Finset J → Op H,
    Supported B D ∧ Supported B E ∧ (∀ X, star (D X) = D X) ∧ (∀ X, star (E X) = E X) ∧
    Blocks (corner Q) D ∧ Contact G id D 1 (c*l) ∧ Contact G id E 1 (2*c*l^(k+1)) ∧
    Contact G id (D+E) 1 (3*c*l) ∧
    V*A*star V = shifted ((∑ j, h j) + ∑ X, (D+E) X) q

theorem keep_normal (res : Resolution P) (pos : ∀ k j, 0 ≤ e k j) (d : FieldTerms B Ω D)
    (err : FieldTerms B Ω E) (bl : Blocks (res.joint e).good D)
    (pd : Contact G id D 1 (c*l)) (pe : Contact G id E 1 (2*c*l^(k+1)))
    (pf : Contact G id (D+E) 1 (3*c*l))
    (rot : V*A*star V = shifted ((∑ j, siteH P e j) + ∑ i, active (D+E) i) q) :
    Normal G B A V (siteH P e) (Resolution.flags P e) k c l q := by
  rw [active_sum (d.add err).mem.1] at rot
  refine ⟨D,E,d.mem,err.mem,d.adj,err.adj,?_,pd,pe,pf,rot⟩
  intro X; rw [corner_eq res pos]; exact bl X

variable [FiniteDimensional ℂ H]
/-- Both thermal estimates and the actual pre-transport normal form. Zero
coupling is handled separately; no division by a zero filter width. -/
@[expose] def HeatData (u : Uniform) (V₀ top c t q : ℝ) (N : ℕ) (G : Geometry J (Op H))
    (B : Finset J → Subring (Op H)) (h Q : J → Op H) (T : Finset J → Op H)
    (w : ℝ → J → ℝ) (V W : Op H) : Prop :=
  let A := shifted ((∑ j, h j) + t • ∑ X, T X) q
  let z := chooseSchedule V₀ u.d u.g top u.ht
  t ≠ 0 → Normal G B A V h Q u.k c |t| q ∧
    ∃ r : J → Op H, TraceBounds u z V₀ top |t| N A V W Q r w

#print axioms corner_eq
#print axioms keep_normal
end Thermal
end RTwo
