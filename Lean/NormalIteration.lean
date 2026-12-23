module

public import FiniteTurns

public section
namespace RTwo
open ROne
variable {J K H : Type*} [Fintype J] [DecidableEq J] [Fintype K] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {P : K → (H →L[ℂ] H)} {G : Geometry J (H →L[ℂ] H)} {B : Finset J → Subring (H →L[ℂ] H)}
  {Ω : Set (H →L[ℂ] H)} {D F E : Finset J → (H →L[ℂ] H)} {g C l : ℝ} {r k m : ℕ}

/-- Realization of the induction by the ordered product of the actual
exponentials. The final finite-range residue has gained n powers. -/
theorem normal_iterate (net : Regions G B) (res : Resolution P) (e : K → J → ℝ)
    (site : ∀ j, siteH P e j ∈ B {j}) (pos : ∀ a j, 0 ≤ e a j)
    (sym : ∀ z ∈ Ω, ∀ j, Commute z (siteH P e j)) (gap : ∀ a j, e a j = 0 ∨ g ≤ e a j) (hg : 0 < g)
    (hc : 0 ≤ C) (hl : 0 ≤ l) (lt : l ≤ 1) (hm : 1 ≤ m) (n : ℕ)
    (small : l < rotationRadius g k n C)
    (valid : ValidSplit G B Ω (res.joint e).good D F E r k m (2+n) C l) :
    ∃ X D' F' E', X.length = n ∧ (0 < n → X.head? = some (eliminate res e F)) ∧
    PaidTurns G B Ω ((res.joint e).good Finset.univ) X (finalRange k n r) m (finalPrice g k n C) l ∧
    ValidSplit G B Ω (res.joint e).good D' F' E' (finalRange k n r) k (m+n) 2 (finalPrice g k n C) l ∧
    preUnit X * fieldH (∑ j, siteH P e j) D F E * star (preUnit X) = fieldH (∑ j, siteH P e j) D' F' E' := by
  induction n generalizing C m r D F E with
  | zero =>
    refine ⟨[],D,F,E,rfl,by simp,?_,?_,?_⟩
    · intro i S h; simp at h
    · simpa only [finalRange,finalPrice,Nat.cast_zero,add_zero] using valid
    · simp [preUnit]
  | succ n ih =>
    rw [rotationRadius,lt_min_iff] at small
    rw [Nat.cast_succ,← add_assoc] at valid
    obtain ⟨hs,rs,bs,ga,Y,Z,v,step⟩ := normal_step net res e site pos sym gap hg hc hl lt
      (le_add_of_nonneg_right (by positivity) : (2:ℝ) ≤ 2+n) hm small.1 valid
    have cn := advance_nonneg hc g k
    obtain ⟨xs,D',F',E',len,_,paid,done,last⟩ := ih cn (Nat.le.step hm) small.2 v
    refine ⟨eliminate res e F::xs,D',F',E',by simp [len],fun _ => rfl,?_,?_,?_⟩
    · exact paid.cons hs (rs.enlarge ((Nat.le_add_left _ _).trans (finalRange_ge k n _)))
        (bs.weaken (mul_le_mul_of_nonneg_right (finalPrice_ge g k n cn) (by positivity))) ga
    · rw [show m+n.succ = m+1+n by omega]; exact done
    · rw [preUnit,star_mul,← mul_assoc, mul_assoc (preUnit xs) (turn _) _,
        mul_assoc (preUnit xs) _ (star (turn _)),step,last]

#print axioms normal_iterate
end RTwo
