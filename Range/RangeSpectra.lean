module
public import RangeCalculus

public section
namespace Actual
open RTwo RTwo.Symm RTwo.Response RTwo.Relay RTwo.Stats
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {A K P U : Op H}

/-- A direct definition using no chosen basis and no ordering of repeated levels. -/
@[expose] noncomputable def levels (A : Op H) (I : Set ℝ) : Submodule ℂ H :=
  Submodule.span ℂ {x | ∃ t ∈ I, A x = t • x}

@[expose] noncomputable def spectralProjection (A : Op H) (I : Set ℝ) : Op H :=
  (levels A I).starProjection

theorem eval_vector (ha : star A = A) {x : H} {t : ℝ} (eig : A x = t • x) (f : ℝ → ℝ) :
    calcReal A f x = f t • x := by
  obtain ⟨v,e,rfl⟩ := finite_resolution A ha
  have sp := line_resolution v
  rw [real_of_resolution sp]
  change (∑ i, f (e i) • lineProj v i) x = f t • x
  rw [sum_vec]
  have a (i) : (e i-t) • lineProj v i x = 0 := by
    rw [sub_smul,sub_eq_zero]
    change ((e i • lineProj v i):Op H) x = _
    rw [← spectral_row sp i e]; change lineProj v i (spectral (lineProj v) e x) = _
    rw [eig,← Complex.coe_smul,map_smul,Complex.coe_smul]
  calc
    _ = ∑ i, f t • lineProj v i x := by
      apply Finset.sum_congr rfl; intro i _
      change f (e i) • lineProj v i x = _
      rcases smul_eq_zero.mp (a i) with h|h
      · rw [sub_eq_zero.mp h]
      · rw [h,smul_zero,smul_zero]
    _ = _ := by rw [← Finset.smul_sum,resolve_vec sp]

theorem selected (ha : star A = A) (I : Set ℝ) : ran (projector A I) = levels A I := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change projector A I x ∈ levels A I
    have sp := bins_resolution ha
    have e := congrArg (projector A I) (resolve_vec sp x)
    rw [← e,map_sum]; apply Submodule.sum_mem; intro i _
    change (projector A I * bin A i.val) x ∈ _
    rw [projector,times_bin ha]
    by_cases h : i.val ∈ I
    · rw [Set.indicator_of_mem h,one_smul]
      apply Submodule.subset_span; exact ⟨i.val,h,congrArg (fun T : Op H => T x) (bin_eigen ha i.val)⟩
    · rw [Set.indicator_of_notMem h,zero_smul]; exact (levels A I).zero_mem
  · apply Submodule.span_le.mpr; rintro x ⟨t,ht,e⟩
    refine ⟨x,?_⟩
    change projector A I x = x
    rw [projector,eval_vector ha e,Set.indicator_of_mem ht,one_smul]

theorem idem_projector (ha : star A = A) (I : Set ℝ) : projector A I * projector A I = projector A I := by
  rw [projector,calc_mul ha]; congr 1; funext t; by_cases h : t ∈ I <;> simp [h]

theorem orthogonal (ha : star A = A) (I : Set ℝ) : projector A I = spectralProjection A I := by
  have e := congrArg (fun V : Submodule ℂ H => V.starProjection) (selected ha I)
  refine Eq.trans ?_ e
  ext x : 1; symm
  have h := iq (P:=projector A I) (calc_self ha _) (idem_projector ha I) x
  rw [proj,incl,Submodule.adjoint_subtypeL] at h; exact h

theorem trace_selected (ha : star A = A) (I : Set ℝ) :
    tr (projector A I) = (Module.finrank ℂ (levels A I) : ℂ) := by
  have eq := trace_place (projector A I) 1
  rwa [place_one (P:=projector A I) (calc_self ha _) (idem_projector ha I),dimension,selected ha I] at eq

/-- One identity of embedded projections gives the dimension statement too. -/
theorem matching {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [FiniteDimensional ℂ F] {B : Op F} (ha : star A = A) (hb : star B = B) (I : Set ℝ)
    (eq : tr (projector A I) = tr (projector B I)) :
    Module.finrank ℂ (levels A I) = Module.finrank ℂ (levels B I) := by
  rw [trace_selected ha,trace_selected hb] at eq
  exact_mod_cast eq

theorem low_spaces (hp : star P = P) (idp : P*P = P) (hk : star K = K) (u : U ∈ unitary (Op H))
    (I : Set ℝ) (low : U*projector K I*star U = P*projector (P*(U*K*star U)*P) I*P) :
    let B := shrink P (U*K*star U)
    spectralProjection K I = W P U ∘L spectralProjection B I ∘L ContinuousLinearMap.adjoint (W P U) ∧
      Module.finrank ℂ (levels K I) = Module.finrank ℂ (levels B I) := by
  have hb := shrink_self P (rotated_self hk U)
  dsimp only
  constructor
  · rw [← orthogonal hk,← orthogonal hb]; exact exact_low hp idp hk u I low
  · apply matching hk hb I
    rw [exact_low hp idp hk u I low,W_place,cycle,← mul_assoc,u.2,one_mul,trace_place]

/-- Both sides are now defined on their own sector spaces, even if one is zero. -/
theorem sector_spaces {Γ : Set (Op H)} {a : ℝ} (hp : star P = P) (idp : P*P = P)
    (hk : star K = K) (u : U ∈ unitary (Op H)) (sectors : Sector.Exact Γ K P U a)
    (S : Op H) (mem : S ∈ Algebra.adjoin ℂ Γ) (hs : star S = S) (is : S*S = S)
    (I : Set ℝ) (hi : I ⊆ Set.Iio a) :
    let X := S*P
    let B := shrink X (U*K*star U)
    U * place S (spectralProjection (shrink S K) I) * star U = place X (spectralProjection B I) ∧
      Module.finrank ℂ (levels (shrink S K) I) = Module.finrank ℂ (levels B I) := by
  obtain ⟨_,cp,_,e,_⟩ := sectors S mem hs is
  obtain ⟨hx,ix,_⟩ := Sector.nested hs is hp idp cp (U*K*star U)
  have q := e I hi
  rw [projected hs is hk,projected hx ix (rotated_self hk U)] at q
  have ha := shrink_self S hk
  have hb := shrink_self (S*P) (rotated_self hk U)
  dsimp only
  constructor
  · rw [← orthogonal ha,← orthogonal hb]; exact q
  · apply matching ha hb I
    have trq := congrArg tr q
    rwa [cycle,← mul_assoc,u.1,one_mul,trace_place,trace_place] at trq
end Actual
