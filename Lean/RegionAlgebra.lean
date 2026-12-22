module

public import InvariantMultiplier

public section
namespace RTwo
open ROne
variable {J K T A : Type*} [NormedRing A] [StarRing A] {Q : J → A} (p : Joint K Q)

theorem preserve_region {D : A} {X S : Finset J} (sub : X ⊆ S) (adj : star D = D)
    (self : ∀ f, star (p.diag f) = p.diag f) (block : Commute D (p.good X))
    (outside : ∀ j, j ∉ X → Commute D (Q j)) : Commute D (p.good S) := by
  have eq : p.good S * (D * p.good S) = D * p.good S := by
    apply Diag.good_fixes; intro j hj
    by_cases h : j ∈ X
    · have a : p.good X * (D*p.good S) = D*p.good S := by
        rw [← mul_assoc,← block.eq,mul_assoc,p.nested sub]
      rw [← a,← mul_assoc,(Diag.kill p h).1,zero_mul]
    · rw [← mul_assoc,← (outside j h).eq,mul_assoc,(Diag.kill p hj).1,mul_zero]
  have b := congrArg star eq
  have he : star (p.good S) = p.good S := self _
  rw [star_mul,star_mul,he,adj] at b
  rw [← mul_assoc] at eq
  exact eq.symm.trans b

variable [Fintype J] [DecidableEq J] [Fintype T]

/-- Region restriction really drops exactly the interactions that are not
contained in S. Empty support causes no special rule. -/
@[expose] def inRegion (X : T → Finset J) (D : T → A) (S : Finset J) := ∑ t with X t ⊆ S, D t

omit [Fintype J] in
theorem inRegion_adj (X : T → Finset J) (D : T → A) (adj : ∀ t, star (D t) = D t) (S : Finset J) :
    star (inRegion X D S) = inRegion X D S := by simp only [inRegion,star_sum,adj]

omit [Fintype J] in
theorem inRegion_good (X : T → Finset J) (D : T → A) (adj : ∀ t, star (D t) = D t)
    (self : ∀ f, star (p.diag f) = p.diag f) (block : ∀ t, Commute (D t) (p.good (X t)))
    (outside : ∀ t j, j ∉ X t → Commute (D t) (Q j)) (S : Finset J) :
    Commute (inRegion X D S) (p.good S) := by
  exact Commute.sum_left _ _ _ fun t ht => preserve_region p (Finset.mem_filter.mp ht).2
    (adj t) self (block t) (outside t)

omit [StarRing A] [DecidableEq J] [Fintype T] in
theorem local_part [Fintype K] {G : Geometry J A} {e : K → J → ℝ}
    (onsite : OnSite G p e) (bits : ∀ i k, p.bad i k = flag (e k i))
    (i : J) (r : ℕ) {j : J} (hj : j ∈ ball G i r) : p.part (ball G i r) j ∈ G.loc i r := by
  apply diag_mem onsite; intro a b h
  have he : p.number (ball G i r) a = p.number (ball G i r) b := by
    apply Finset.sum_congr rfl; intro k hk; rw [bits,bits,h k (mem_ball.mp hk)]
  rw [bits,bits,h j (mem_ball.mp hj),he]

omit [DecidableEq J] [Fintype J] [Fintype T] in
theorem bare_kills {c : A} (adj : ∀ f, star (p.diag f) = p.diag f) (j : J)
    (range : Q j * star c = star c) {S : Finset J} (hj : j ∈ S) : c * p.good S = 0 := by
  have h := congrArg star range
  have hq : star (Q j) = Q j := by rw [← p.recover j,adj]
  rw [star_mul,star_star,hq] at h
  rw [← h,mul_assoc,(Diag.kill p hj).1,mul_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype K] {P : K → (H →L[ℂ] H)} {Gs : Geometry J (H →L[ℂ] H)}

@[expose] noncomputable def referenceH (P : K → (H →L[ℂ] H)) (e : K → J → ℝ)
    (X : T → Finset J) (D : T → (H →L[ℂ] H)) (S : Finset J) :=
  (∑ j ∈ S, siteH P e j) + inRegion X D S

variable (res : Resolution P) (e : K → J → ℝ) (X : T → Finset J) (D : T → (H →L[ℂ] H))
  (adj : ∀ t, star (D t) = D t)

omit [Fintype J] in include res adj in
theorem referenceH_adj (S : Finset J) : star (referenceH P e X D S) = referenceH P e X D S := by
  rw [referenceH,star_add,inRegion_adj X D adj,star_sum]
  simp only [siteH,res.self]

omit [Fintype J] in include adj in
theorem referenceH_preserves (block : ∀ t, Commute (D t) ((res.joint e).good (X t)))
    (outside : ∀ t j, j ∉ X t → Commute (D t) (Resolution.flags P e j)) (S : Finset J) :
    Commute (referenceH P e X D S) ((res.joint e).good S) := by
  apply Commute.add_left _ (inRegion_good _ X D adj res.self block outside S)
  apply Commute.sum_left; intro j _
  unfold Commute SemiconjBy siteH Joint.good
  change spectral P _ * spectral P _ = spectral P _ * spectral P _
  rw [res.multiply,res.multiply]; congr 1; funext k; exact mul_comm _ _

omit [CompleteSpace H] in
theorem referenceH_local (support : ∀ t i r, X t ⊆ ball Gs i r → D t ∈ Gs.loc i r)
    (hlocal : ∀ j, siteH P e j ∈ Gs.loc j 0) (i : J) (r : ℕ) :
    referenceH P e X D (ball Gs i r) ∈ Gs.loc i r := by
  apply (Gs.loc i r).add_mem
  · apply (Gs.loc i r).sum_mem; intro j hj
    simpa only [Nat.add_zero] using Gs.contain (mem_ball.mp hj) (hlocal j)
  · exact (Gs.loc i r).sum_mem fun t ht => support t i r (Finset.mem_filter.mp ht).2

omit [CompleteSpace H] in
theorem referenceH_global (S : Finset J) (full : S = Finset.univ) :
    referenceH P e X D S = (∑ j, siteH P e j) + ∑ t, D t := by
  subst S; simp [referenceH,inRegion]

#print axioms preserve_region
#print axioms local_part
#print axioms referenceH_preserves
end RTwo
