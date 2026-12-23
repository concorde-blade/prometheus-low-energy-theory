module
public import RangeRegisters

public section
namespace Actual
open RTwo RTwo.Symm RTwo.Response RTwo.Relay RTwo.Lines
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u
variable {J : Type*} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {P A K U : Op H}

/-- Full variation between spectral measures on two genuinely different Hilbert spaces. -/
@[expose] noncomputable def distance {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [FiniteDimensional ℂ F] (A : Op H) (B : Op F) (x : H) (y : F) :=
  ∑ t ∈ bins A ∪ bins B, |‖spectralProjection A {t} x‖^2 - ‖spectralProjection B {t} y‖^2|

theorem incl_eval (hp : star P = P) (ip : P*P = P) (ha : star A = A) (a : ℝ) (f : ℝ → ℝ)
    (y : ran P) : calcReal (padded P A a) f (incl P y) = incl P (calcReal (shrink P A) f y) := by
  have e : P (incl P y) = incl P y := by rw [← iq hp ip,qi]
  rw [exterior hp ip ha]
  change incl P (calcReal (shrink P A) f (proj P (incl P y))) + f a • (incl P y - P (incl P y)) = _
  rw [qi,e,sub_self,smul_zero,add_zero]

theorem incl_mass (hp : star P = P) (ip : P*P = P) (ha : star A = A) (a : ℝ) (y : ran P) (t : ℝ) :
    Lines.mass (padded P A a) (incl P y) t = Lines.mass (shrink P A) y t := by
  rw [Lines.mass,Lines.mass,bin,bin,incl_eval hp ip ha]; rfl

theorem incl_variation (hp : star P = P) (ip : P*P = P) (ha : star A = A) (hk : star K = K)
    (a : ℝ) (x : H) (y : ran P) :
    variation K (padded P A a) x (incl P y) = distance K (shrink P A) x y := by
  let D := padded P A a
  let B := shrink P A
  let f (t : ℝ) := |Lines.mass K x t - Lines.mass B y t|
  let L := bins K ∪ bins D
  let R := bins K ∪ bins B
  have e (t : ℝ) : Lines.mass D (incl P y) t = Lines.mass B y t := incl_mass hp ip ha a y t
  have m {T : Type u} [NormedAddCommGroup T] [InnerProductSpace ℂ T] [CompleteSpace T]
      [FiniteDimensional ℂ T] {Z : Op T} (hz : star Z = Z) (v : T) (t : ℝ) (h : t ∉ bins Z) :
      Lines.mass Z v t = 0 := by simp [Lines.mass,missing hz h]
  have hb := shrink_self P ha
  have hd := padded_self a hp ha
  have left : ∑ t ∈ L, f t = ∑ t ∈ L ∪ R, f t := by
    apply Finset.sum_subset Finset.subset_union_left; intro t _ h
    have k : t ∉ bins K := fun u => h (Finset.mem_union_left _ u)
    have d : t ∉ bins D := fun u => h (Finset.mem_union_right _ u)
    unfold f; rw [← e t,m hk _ _ k,m hd _ _ d,sub_zero,abs_zero]
  have right : ∑ t ∈ R, f t = ∑ t ∈ L ∪ R, f t := by
    apply Finset.sum_subset Finset.subset_union_right; intro t _ h
    have k : t ∉ bins K := fun u => h (Finset.mem_union_left _ u)
    have b : t ∉ bins B := fun u => h (Finset.mem_union_right _ u)
    unfold f; rw [m hk _ _ k,m hb _ _ b,sub_zero,abs_zero]
  calc
    _ = ∑ t ∈ L, f t := Finset.sum_congr rfl (fun t _ => by unfold f; rw [e t])
    _ = ∑ t ∈ R, f t := left.trans right.symm
    _ = _ := by
      unfold distance; apply Finset.sum_congr rfl; intro t _
      rw [singleton_bin hk,singleton_bin hb]; rfl

theorem probe_vector (hp : star P = P) (ip : P*P = P) (U O : Op H) (x : H) :
    (P*O*P) ((P*U) x) = incl P (shrink P O (ContinuousLinearMap.adjoint (W P U) x)) := by
  rw [Wstar]
  change P (O ((P*P) (U x))) = incl P (proj P (O (incl P (proj P (U x)))))
  rw [ip,iq hp ip,iq hp ip]

theorem dressed_line {a : ℝ} (hp : star P = P) (ip : P*P = P) (hk : star K = K)
    (cut : completeCut K P U a) (x : H) (init : spectralProjection K (Set.Iio a) x = x)
    (O : Op H) (t : ℝ) (low : t < a) :
    ‖spectralProjection (shrink P (U*K*star U)) {t}
      (shrink P (U*O*star U) (ContinuousLinearMap.adjoint (W P U) x))‖^2 =
      ‖spectralProjection K {t} (O x)‖^2 := by
  rw [← orthogonal hk,projector] at init
  have e : calcReal K (inWindow a) x = x := by
    have h : (Set.Iio a).indicator (fun _ => (1:ℝ)) = inWindow a := by
      funext r; by_cases q : r < a <;> simp [inWindow,q]
    rwa [← h]
  have h := (cut.2.2.2.2.2.2 x e O).2 t low
  rw [probe_vector hp ip,reduced,incl_mass hp ip (rotated_self hk U)] at h
  rw [singleton_bin (shrink_self P (rotated_self hk U)),singleton_bin hk]; exact h

theorem ground_lines {B : Finset J → Subring (Op H)} {a g l L M C : ℝ} (hp : star P = P) (ip : P*P = P)
    (hk : star K = K) (test : groundTests B K P U a g l L M C) (x : H) (zero : K x = 0) (unit : ‖x‖ = 1)
    (s : ℕ) (S : Finset J) (O : Op H) (loc : O ∈ B S) (co : ‖O‖ ≤ 1) (pres : Commute P O) (sz : S.card ≤ s) :
    distance K (shrink P (U*K*star U)) (O x) (shrink P O (ContinuousLinearMap.adjoint (W P U) x)) ≤
      min 2 (6*(lineFactor s L M C g*l)^2) := by
  have h := (test x zero unit).2.2.2 s S O loc co pres sz
  rwa [probe_vector hp ip,reduced,incl_variation hp ip (rotated_self hk U) hk] at h
end Actual
