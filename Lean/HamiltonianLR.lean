module

public import AllTimeLR

public section
namespace RTwo
open ROne NormedSpace
variable {J A : Type*} [Fintype J] [DecidableEq J] [NormedRing A]
  {G : Geometry J A} {B : Finset J → Subring A} {F : Finset J → A} {a : J → A} {L v : ℝ}
  {Ω : Set A} {W : Finset J} {x : A}

theorem active_inside_sum (h : F ∅ = 0) (W : Finset J) :
    inRegion label (active F) W = ∑ X ∈ allowed W, F X := by
  have eq := active_sum (F:=fun X => if X ⊆ W then F X else 0) (by simp [h])
  unfold inRegion allowed; rw [Finset.sum_filter,Finset.sum_filter]; exact eq

variable [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] (net : Regions G B)

omit [Fintype J] [DecidableEq J] in include net in
theorem region_exp {x : A} (p : x ∈ B W) : exp x ∈ B W := by
  apply (net.closed W).mem_of_tendsto (exp_series_hasSum_exp' (𝕂:=ℝ) x)
  exact Filter.Eventually.of_forall (fun s => (B W).sum_mem (fun n _ => net.scalar ((B W).pow_mem p n) _))

omit [Fintype J] [DecidableEq J] in include net in
theorem region_evolution {x y : A} (p : y ∈ B W) (q : x ∈ B W) (t : ℝ) : evolve y t x ∈ B W :=
  (B W).mul_mem ((B W).mul_mem (region_exp net (net.scalar ((B W).neg_mem p) t)) q)
    (region_exp net (net.scalar p t))

variable {K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {P : K → (H →L[ℂ] H)} (res : Resolution P) (e : K → J → ℝ)
  {Gs : Geometry J (H →L[ℂ] H)} {M : Finset J → Subring (H →L[ℂ] H)}
  {D : Finset J → (H →L[ℂ] H)} {Ω' : Set (H →L[ℂ] H)}

@[expose] noncomputable def clock (X : H →L[ℂ] H) := (-Complex.I) • X
@[expose] noncomputable def heis (X : H →L[ℂ] H) (t : ℝ) (Y : H →L[ℂ] H) := evolve (clock X) t Y

theorem clock_skew {X : H →L[ℂ] H} (h : star X = X) : star (clock X) = -clock X := by
  simp [clock,star_smul,h]

omit [CompleteSpace H] in
theorem clock_norm (X : H →L[ℂ] H) : ‖clock X‖ = ‖X‖ := by simp [clock,norm_smul]

omit [CompleteSpace H] in
theorem clock_cost (price : Contact Gs id D 1 L) : Contact Gs id (clock ∘ D) 1 L := by
  intro i; simpa only [Function.comp_apply,clock_norm] using price i

omit [CompleteSpace H] in
theorem regional_clock (h : D ∅ = 0) (W : Finset J) :
    clock (referenceH P e label (active D) W) = regionGen (clock ∘ siteH P e) (clock ∘ D) W := by
  rw [referenceH,active_inside_sum h]; simp only [regionGen,clock,Function.comp_apply,smul_add,Finset.smul_sum]

variable [Nontrivial H] (regions : Regions Gs M)
  (imag : ∀ {X y}, y ∈ M X → clock y ∈ M X) (site : ∀ j, siteH P e j ∈ M {j})
  (d : FieldTerms M Ω' D)

include res regions site imag d in
/-- The Hamiltonians are precisely the active-label restrictions used by the
spectral ball filters. The probe may be odd provided the two separated
commutations hold. No time-dependent version of this estimate is used. -/
theorem hamiltonian_lr {i : J} {h r : ℕ} {V : Finset J} {y : H →L[ℂ] H}
    (u : Sees (siteH P e) D (ball Gs i h) y) (inside : h ≤ r) (hw : ball Gs i r ⊆ V)
    (price : Contact Gs id D 1 L) (hl : 0 ≤ L) (hv : 0 < v) (speed : 4*L ≤ v) (t : ℝ) :
    ‖heis (referenceH P e label (active D) (ball Gs i r)) t y -
      heis (referenceH P e label (active D) V) t y‖ ≤
      4*‖y‖*((ball Gs i h).card:ℝ)*L*|t| * Real.exp (v*|t| + h - r) := by
  have p : Sees (clock ∘ siteH P e) (clock ∘ D) (ball Gs i h) y :=
    ⟨fun j hj => (u.1 j hj).smul_right _,fun X hx => (u.2 X hx).smul_right _⟩
  rw [heis,heis,regional_clock e d.mem.1,regional_clock e d.mem.1]
  exact ball_lr regions (fun j => imag (site j)) (fun X => imag (d.mem.2 X))
    (fun j => clock_skew (res.self (fun k => e k j))) (fun X => clock_skew (d.adj X))
    p inside hw (clock_cost price) hl hv speed t

#print axioms regional_clock
#print axioms hamiltonian_lr
end RTwo
