module

public import BareSplit

public section
namespace RTwo
open ROne
variable {J K H : Type*} [Fintype K] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {P : K → (H →L[ℂ] H)} {G : Geometry J (H →L[ℂ] H)} {B : Finset J → Subring (H →L[ℂ] H)}
  {g V L : ℝ} {d r : ℕ}

@[expose] def commonSet (P : K → (H →L[ℂ] H)) (e : K → J → ℝ) (T : Finset J → (H →L[ℂ] H)) :=
  {z : H →L[ℂ] H | (∀ j, Commute z (siteH P e j)) ∧ ∀ X, Commute z (T X)}

/-- S18–19 at any fixed k. The only local energy denominators enter via g.
The temperature, total norm, many-body gaps and system size are not parameters
of the price or threshold. The preliminary unitary is selected by its actual
generator list, not merely by a spectral embedding property. -/
theorem finite_normal (net : Regions G B) (growth : Growth G V d) (res : Resolution P)
    (e : K → J → ℝ) (site : ∀ j, siteH P e j ∈ B {j}) (hg : 0 < g)
    (levels : ∀ a j, e a j = 0 ∨ g ≤ e a j)
    (T : Finset J → (H →L[ℂ] H)) (empty : T ∅ = 0) (loc : ∀ X, T X ∈ B X)
    (adj : ∀ X, star (T X) = T X) (range : ∀ X, T X ≠ 0 → extent G X ≤ r)
    (bound : ∀ i, (∑ X with i ∈ X, ‖T X‖) ≤ L) (hL : 0 ≤ L)
    (k : ℕ) (t : ℝ) (small : |t| < normalRadius g V d r k L) :
    let Ω := commonSet P e T
    let q := (res.joint e).good
    let C := normalPrice g V d r k L
    let R := finalRange k k r
    let H₀ := ∑ j, siteH P e j
    ∃ (X : List (Finset J → (H →L[ℂ] H))) (D E : Finset J → (H →L[ℂ] H)),
    X.length = k ∧ (0 < k → X.head? = some (t • eliminate res e T)) ∧
    PaidTurns G B Ω (q Finset.univ) X R 1 C |t| ∧
    (∀ i S, X[i]? = some S → Contact G id S 1 (C*|t|^(1+i))) ∧
    preUnit X ∈ unitary (H →L[ℂ] H) ∧ (∀ z ∈ Ω, Commute z (preUnit X)) ∧
    FieldTerms B Ω D ∧ FieldTerms B Ω E ∧ Blocks q D ∧ Reach G D R ∧
    Contact G id D 1 (C*|t|) ∧ Contact G id E 1 (2*C*|t|^(k+1)) ∧
    Contact G id (D+E) 1 (3*C*|t|) ∧
    preUnit X * (H₀ + t • (∑ Z, T Z)) * star (preUnit X) = H₀ + ∑ Z, (D+E) Z := by
  have a : FieldTerms B (commonSet P e T) T := ⟨⟨empty,loc⟩,adj,fun _ h => h.2⟩
  have sym : ∀ z ∈ commonSet P e T, ∀ j, Commute z (siteH P e j) := fun _ h => h.1
  have pos (u j) : 0 ≤ e u j := (levels u j).elim (fun z => z.ge) (fun z => hg.le.trans z)
  have start := initial_split net growth a (r:=r) range bound hL (res.joint e).good k t
  rw [normalRadius,lt_min_iff] at small
  obtain ⟨X,D,F,E,len,first,paid,endp,eq⟩ := normal_iterate net res e site pos sym levels hg
    (barePrice_nonneg V d r k hL) (abs_nonneg t) small.1.le le_rfl k small.2 start
  rw [Nat.add_comm 1 k] at endp
  obtain ⟨d',e',bl,reach,dc,ec,ac,fin⟩ := finish_split endp (abs_nonneg _) small.1.le
    (normalPrice_nonneg g V d r k hL) (∑ j, siteH P e j)
  rw [seed_identity] at eq
  refine ⟨X,D,F+E,len,fun hk => ?_,paid,paid.contact,paid.unit,fun _ hz => paid.symmetry hz,
    d',e',bl,reach,dc,ec,ac,eq.trans fin⟩
  rw [first hk,eliminate_smul]

#print axioms finite_normal
end RTwo
