module

public import PieceDuhamel
public import TwoDuhamel
public import AllDrives

public section
namespace RTwo
namespace Chrono
open Set Drive Symm NormedSpace intervalIntegral
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- S23 without an assumption on the sign of the elapsed time. -/
theorem difference (B C x : A) (t : ℝ) :
    evolve B t x - evolve C t x = ∫ s in (0:ℝ)..t, relaySource B C x t s := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have c : Continuous (relaySource B C x t) := by unfold relaySource evolve bracket; fun_prop
  have r := integral_eq_sub_of_hasDerivAt (a:=0) (b:=t) (f:=relay B C x t)
    (f':=relaySource B C x t) (fun s _ => relay_deriv B C x t s) (c.intervalIntegrable _ _)
  simpa only [relay,sub_self,sub_zero,show ∀ x y : A, evolve x 0 y = y by simp [evolve]] using r.symm

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem small_source (D E O : Op H) (t : ℝ) :
    heis (D+E) t O - heis D t O =
      ∫ s in (0:ℝ)..t, Complex.I • heis D (t-s) (bracket E (heis (D+E) s O)) := by
  rw [heis,heis,difference]; apply integral_congr; intro s _
  have e : clock (D+E) - clock D = (-Complex.I) • E := by rw [clock,clock,smul_add,add_sub_cancel_left]
  simp only [relaySource,e,heis]
  have f (x : Op H) : bracket x ((-Complex.I) • E) = Complex.I • bracket E x := by
    rw [bracket,bracket,mul_smul_comm,smul_mul_assoc,neg_smul,neg_smul,smul_sub]; abel
  rw [f]; simp only [evolve,mul_smul_comm,smul_mul_assoc]

variable {D : ℝ → Op H} {a b L : ℝ} {U : Op H} {G : ℝ → Op H}

/-- Identify the additive clock obtained from the common product mesh
with the literal integral of the physical control norm. -/
theorem integrated_speed (h : Pieces D a b) (z : Resolved D G (Drive.speed D) a b U L) :
    L = ∫ t in a..b, ‖D t‖ := by
  obtain ⟨_,_,p,_,e,_,path,_⟩ := z
  have q := fundamental h (Y:=Drive.speed D) path.2.2.2.1 (fun t ht c => (path.2.2.2.2 t ht c).2)
    (integrable (map_pieces h continuous_norm))
  rw [e,path.2.1,sub_zero] at q; exact q.symm

variable [FiniteDimensional ℂ H] {K P B : Op H} {M : Finset J → Subring (Op H)}
  {s : ℕ} {c ε : ℝ}

/-- An elimination lemma on the very drive predicate returned by the
uniform theorem. No new choice of spectral embedding is made. -/
theorem literal_drive (z : driven M K P U s c ε)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [FiniteDimensional ℂ F] [Nontrivial F] (φ : Op H →⋆ₐ[ℂ] Op F) (D : ℝ → Op F)
    (h : Pieces D a b) (ok : localControl φ M P s D a b) :
    let L := ∫ t in a..b, ‖D t‖
    ∃ X Y : Op F,
      Resolved D (Drive.generator (φ K) D) (Drive.speed D) a b X L ∧
      Resolved D (Drive.generator (φ (P*(U*K*star U)*P)) (trimmed (φ P) D)) (Drive.speed D) a b Y L ∧
      let W := φ (calcReal K (closedWindow c))
      ‖W*(X-φ (star U*P)*Y*φ (P*U))*W‖ ≤ min 2 ((2*L+L^2)*ε^2/2) := by
  obtain ⟨X,Y,p,u,v,_,e⟩ := z F φ D a b h ok
  rw [← integrated_speed h u]; exact ⟨X,Y,u,v,e⟩

#print axioms difference
#print axioms small_source
#print axioms integrated_speed
#print axioms literal_drive
end Chrono
end RTwo
