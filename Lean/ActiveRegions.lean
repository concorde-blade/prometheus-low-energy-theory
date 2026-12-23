module

public import FiniteNormal

public section
namespace RTwo
open ROne
variable {J A : Type*} [Fintype J] [DecidableEq J]

/-- Drop the empty label, also when J itself is empty. -/
abbrev Active (J : Type*) := {X : Finset J // X.Nonempty}
@[expose] def label (X : Active J) := X.val
@[expose] def active (F : Finset J → A) (X : Active J) := F X.val

omit [DecidableEq J] in
theorem active_sum [AddCommMonoid A] {F : Finset J → A} (z : F ∅ = 0) :
    (∑ X : Active J, active F X) = ∑ X, F X := by
  have s := Fintype.sum_subtype_add_sum_subtype Finset.Nonempty F
  have e : (∑ X : {Y : Finset J // ¬Y.Nonempty}, F X.val) = 0 :=
    Finset.sum_eq_zero (fun X _ => by rw [Finset.not_nonempty_iff_eq_empty.mp X.property,z])
  rw [e,add_zero] at s; exact s

variable [NormedRing A] {G : Geometry J A} {μ L : ℝ} {F : Finset J → A}

theorem active_contact (p : Contact G id F μ L) : Contact G label (active F) μ L := by
  intro i
  let v (X : Finset J) := if i ∈ X then (X.card:ℝ) * Real.exp (μ*extent G X)*‖F X‖ else 0
  have eq := active_sum (F:=v) (by simp [v])
  specialize p i; rw [Finset.sum_filter] at p ⊢; exact eq.trans_le p

variable [StarRing A] [NormedAlgebra ℝ A] {B : Finset J → Subring A} (net : Regions G B)

omit [DecidableEq J] in include net in
theorem active_inside (p : Supported B F) (X : Active J) (i : J) (r : ℕ) (h : label X ⊆ ball G i r) :
    active F X ∈ G.loc i r := net.toBall (fun _ hj => mem_ball.mp (h hj)) (p.2 X.val)

variable {K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : K → (H →L[ℂ] H)} {Gs : Geometry J (H →L[ℂ] H)} {M : Finset J → Subring (H →L[ℂ] H)}

omit [Fintype J] [DecidableEq J] in
theorem site_projection (regions : Regions Gs M) (res : Resolution P) (e : K → J → ℝ)
    (site : ∀ j, siteH P e j ∈ M {j}) (j : J) (t : ℝ) : (∑ k with e k j = t, P k) ∈ Gs.loc j 0 := by
  have h := region_calc regions res (fun k => e k j) (site j) (fun x => if x = t then 1 else 0)
  have sub : ∀ u ∈ ({j} : Finset J), Gs.d j u ≤ 0 := by simp [Gs.refl]
  apply regions.toBall sub
  change (∑ k, (if e k j = t then (1:ℝ) else 0) • P k) ∈ M {j} at h
  simpa only [Finset.sum_filter,ite_smul,one_smul,zero_smul] using h

@[expose] noncomputable def bareH (P : K → (H →L[ℂ] H)) (e : K → J → ℝ)
    (T : Finset J → (H →L[ℂ] H)) (t z : ℝ) := shifted ((∑ j, siteH P e j) + t • (∑ X, T X)) z

omit [DecidableEq J] in
theorem bare_adj (res : Resolution P) (e : K → J → ℝ) (T : Finset J → (H →L[ℂ] H))
    (adj : ∀ X, star (T X) = T X) (t z : ℝ) : star (bareH P e T t z) = bareH P e T t z := by
  apply shifted_self; simp only [star_add,star_smul,star_trivial,star_sum,adj,siteH,res.self]

omit [DecidableEq J] in
theorem bare_rotated {e : K → J → ℝ} {T L : Finset J → (H →L[ℂ] H)} {V : H →L[ℂ] H} {t : ℝ}
    (u : V ∈ unitary (H →L[ℂ] H)) (z : ℝ) (empty : L ∅ = 0)
    (eq : V * ((∑ j, siteH P e j) + t • (∑ X, T X)) * star V = (∑ j, siteH P e j) + ∑ X, L X) :
    V * bareH P e T t z * star V = shifted ((∑ j, siteH P e j) + ∑ X, active L X) z := by
  unfold bareH shifted
  rw [mul_add,add_mul,eq,mul_smul_comm,mul_one,smul_mul_assoc,u.2,active_sum empty]

#print axioms active_contact
#print axioms site_projection
#print axioms bare_rotated
end RTwo
