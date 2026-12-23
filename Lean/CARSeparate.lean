module

public import CARProducts

public section
namespace RTwo
namespace CAR
open ROne Symm
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {A Q R : Op H} {top g : ℝ}

/-- R is the local odd projection. The auxiliary spectral tag is used only
on this one site. It does not require a many-body spectral gap. -/
theorem separate [Fintype I] {P : I → Op H} {E : I → ℝ} (res : Resolution P)
    (eq : spectral P E = A) (nn : ∀ i, 0 ≤ E i) (bounded : ∀ i, E i ≤ top)
    (ar : star R = R) (idem : R*R = R) (c : Commute A R) :
    calcReal (A + (top+1) • R) (fun t => if top < t then 1 else 0) = R := by
  let B := A + (top+1) • R
  let f (t : ℝ) : ℝ := if top < t then 1 else 0
  have adj : star B = B := by unfold B; rw [star_add,star_smul,star_trivial (top+1),ar,← eq,res.self]
  have col (i : I) : calcReal B f * P i = R * P i := by
    have a : A * P i = E i • P i := by rw [← eq,spectral_col res]
    have p : B * (R*P i) = (E i + (top+1)) • (R*P i) := by
      unfold B; rw [add_mul,← mul_assoc,c.eq,mul_assoc,a,mul_smul_comm,smul_mul_assoc,← mul_assoc R,idem,add_smul (E i) (top+1)]
    have q : B * (P i - R*P i) = E i • (P i - R*P i) := by
      rw [mul_sub,p]; have bl : B * P i = E i • P i + (top+1) • (R*P i) := by unfold B; rw [add_mul,a,smul_mul_assoc]
      rw [bl,add_smul (E i) (top+1),smul_sub]; abel
    have x := calc_eigen adj f p
    have y := calc_eigen adj f q
    rw [show f (E i+(top+1)) = 1 from ite_eq_left (by linarith only [nn i]),one_smul] at x
    rw [show f (E i) = 0 from ite_eq_right (not_lt.mpr (bounded i)),zero_smul,mul_sub,x,sub_eq_zero] at y
    exact y
  simpa only [← Finset.mul_sum,res.full,mul_one] using Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => col i)

@[expose] def signValue (p : Bool) : ℝ := if p then -1 else 1

/-- Simultaneous parity and energy eigenbasis. The excitation indicator,
parity labels and energy bands are outputs even at degenerate levels. -/
theorem homogeneous_basis (ha : star A = A) (hq : star Q = Q) (iq : Q*Q = Q) (ker : Q ≠ 1)
    (hg : 0 < g) (gt : g ≤ top) (lo : ∀ x, g*form Q x ≤ form A x) (hi : ∀ x, form A x ≤ top*form Q x)
    (ar : star R = R) (ir : R*R = R) (c : Commute A R) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H) (E : Fin (Module.finrank ℂ H) → ℝ)
      (ε : Fin (Module.finrank ℂ H) → Bool),
      spectral (lineProj b) E = A ∧ Q = spectral (lineProj b) (fun a => flag (E a)) ∧
      spectral (lineProj b) (fun a => signValue (ε a)) = 1 - (2:ℝ) • R ∧
      (∃ a, E a = 0) ∧ ∀ a, E a = 0 ∨ g ≤ E a ∧ E a ≤ top := by
  obtain ⟨v,e,eq,_,_,bands⟩ := site_basis ha hq iq ker hg lo hi
  have tag := separate (top:=top) (line_resolution v) eq
    (fun i => (bands i).elim (fun h => h.ge) (fun h => hg.le.trans h.1))
    (fun i => (bands i).elim (fun h => h.le.trans (hg.le.trans gt)) And.right) ar ir c
  obtain ⟨b,t,tb⟩ := finite_resolution (A + (top+1) • R) (by rw [star_add,star_smul,star_trivial (top+1),ar,ha])
  let f (i) : ℝ := if top < t i then 1 else 0
  let E (i) := t i - (top+1)*f i
  let ε (i) := decide (top < t i)
  let P := lineProj b
  have sp := line_resolution b
  have re : spectral P f = R := by rw [← tb,real_of_resolution sp] at tag; exact tag
  have ae : spectral P E = A := by
    change (∑ i, (t i - (top+1)*f i) • P i) = _
    simp only [sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum]
    change spectral P t - (top+1) • spectral P f = A
    rw [re,show spectral P t = _ from tb,add_sub_cancel_right]
  have pe : spectral P (fun i => signValue (ε i)) = 1 - (2:ℝ) • R := by
    have id (i) : signValue (ε i) = 1 - 2 * f i := by by_cases h : top < t i <;> norm_num [signValue,ε,f,h]
    change (∑ i, signValue (ε i) • P i) = _
    simp only [id,sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,one_smul]
    change (∑ i, P i) - (2:ℝ) • spectral P f = _
    rw [re,show ∑ i, P i = 1 from sp.full]
  obtain ⟨pos,hit⟩ := site_range sp ae (line_ne_zero b) hq iq hg lo hi
  have ind := site_indicator sp ae pos hit hq iq hg lo
  exact ⟨b,E,ε,ae,ind,pe,site_levels sp ae (line_ne_zero b) pos ind ker lo hi⟩

#print axioms separate
#print axioms homogeneous_basis
end CAR
end RTwo
