module

public import RotationBudget

public section
namespace RTwo
open ROne
variable {J A : Type*} [NormedRing A] [StarRing A] [Fintype J] [DecidableEq J]

/-- Internal induction invariant. The input at step one is D=E=0, F=λT.
F is the finite range part still to be eliminated, not a bound on the total error. -/
@[expose] def ValidSplit (G : Geometry J A) (B : Finset J → Subring A) (Ω : Set A)
    (q : Finset J → A) (D F E : Finset J → A) (r k m : ℕ) (α C l : ℝ) :=
  FieldTerms B Ω D ∧ FieldTerms B Ω F ∧ FieldTerms B Ω E ∧ Blocks q D ∧
  Reach G D r ∧ Reach G F r ∧ AtRate G α D (C*l) ∧ AtRate G α F (C*l^m) ∧ AtRate G α E (C*l^(k+1))

@[expose] def fieldH (H : A) (D F E : Finset J → A) := H + (∑ X, (D+F) X) + ∑ X, E X

omit [StarRing A] [DecidableEq J] in
theorem update_split (D F W Y E : Finset J → A) (H : A) :
    H + (∑ X, (D+F) X) + (∑ X, (W-F) X) + (∑ X, Y X) + (∑ X, E X) = fieldH H (D+W) Y E := by
  simp only [fieldH,Pi.add_apply,Pi.sub_apply,Finset.sum_add_distrib,Finset.sum_sub_distrib]; abel

variable {K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] {P : K → (H →L[ℂ] H)} {G : Geometry J (H →L[ℂ] H)}
  {B : Finset J → Subring (H →L[ℂ] H)} {Ω : Set (H →L[ℂ] H)}
  {D F E : Finset J → (H →L[ℂ] H)} {g C l β : ℝ} {r k m : ℕ}

/-- An actual SW stage. The discarded high powers are controlled at every site;
the finite part passed to the next stage gains one power of l. -/
theorem normal_step (net : Regions G B) (res : Resolution P) (e : K → J → ℝ)
    (site : ∀ j, siteH P e j ∈ B {j}) (pos : ∀ a j, 0 ≤ e a j)
    (sym : ∀ z ∈ Ω, ∀ j, Commute z (siteH P e j)) (gap : ∀ a j, e a j = 0 ∨ g ≤ e a j) (hg : 0 < g)
    (hc : 0 ≤ C) (hl : 0 ≤ l) (lt : l ≤ 1) (hb : 2 ≤ β) (hm : 1 ≤ m) (small : l < stageRadius g C)
    (valid : ValidSplit G B Ω (res.joint e).good D F E r k m (β+1) C l) :
    let S := eliminate res e F
    let W := diagonalize res e F
    let q := (res.joint e).good Finset.univ
    let h := ∑ j, siteH P e j
    SkewTerms B Ω S ∧ Reach G S r ∧ AtRate G 2 S (advance g C k*l^m) ∧ q*(∑ X, S X)*q = 0 ∧
    ∃ Y Z, ValidSplit G B Ω (res.joint e).good (D+W) Y Z (k*r+r) k (m+1) β (advance g C k) l ∧
    turn S * fieldH h D F E * star (turn S) = fieldH h (D+W) Y Z := by
  obtain ⟨d,f,u,b,rd,rf,ad,af,ae⟩ := valid
  obtain ⟨s,w⟩ := stage_regions net res e site pos f sym
  obtain ⟨rs,rw'⟩ := stage_ranges res e rf
  obtain ⟨as',aw⟩ := stage_rates res e pos gap hg af
  obtain ⟨bw,eq,ga⟩ := stage_relation net res e site pos gap hg f
  have a := mul_le_mul_of_nonneg_left (weak_power hl lt hm) hc
  have x : AtRate G (β+1) (D+F) (6*C*l) := (ad.add af).weaken (by linarith only [a,mul_nonneg hc hl])
  have y : AtRate G (β+1) (diagonalize res e F - F) (6*C*l) := (aw.sub af).weaken (by linarith only [a])
  have nextD := (ad.add aw).weaken (show C*l + 5*(C*l^m) ≤ advance g C k*l by
    apply le_trans _ (mul_le_mul_of_nonneg_right (six_le g C k) hl); linarith only [a])
  have nextS := as'.weaken (show 2/g*(C*l^m) ≤ advance g C k*l^m by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (gen_le g C k) (by positivity))
  have inc : β < β+1 := by linarith
  obtain ⟨Y,Z,yf,zf,yr,yp,zp,h⟩ := rotated_error net s (d.add f) (w.sub f) u eq rs (rd.add rf) (rw'.sub rf)
    as' x y ae (by linarith only [hb] : 0 ≤ β) inc (by positivity) (by positivity) (by positivity)
    (valid_rotation hg hc hl lt hm small) k
  exact ⟨s,rs,nextS.lower (hb.trans inc.le),ga,Y,Z,
    ⟨d.add w,yf,zf,b.add bw,(rd.add rw').enlarge (Nat.le_add_left _ _),yr,nextD.lower inc.le,
      yp.weaken (next_price hl g C β m k),zp.weaken (next_error hg hc hl lt hm β k)⟩,
    h.trans (update_split _ _ _ _ _ _)⟩

#print axioms normal_step
end RTwo
