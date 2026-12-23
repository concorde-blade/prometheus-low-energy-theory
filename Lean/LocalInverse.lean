module

public import FromIncrements

public section
namespace RTwo
open ROne
variable {J K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {P : K → (H →L[ℂ] H)} (res : Resolution P) (e : K → J → ℝ)
  {g : ℝ} (pos : ∀ k j, 0 ≤ e k j) (gap : ∀ k j, e k j = 0 ∨ g ≤ e k j)

@[expose] noncomputable def boxEnergy (e : K → J → ℝ) (X : Finset J) (k : K) := ∑ j ∈ X, e k j

@[expose] noncomputable def localH (P : K → (H →L[ℂ] H)) (e : K → J → ℝ) (X : Finset J) :=
  ∑ j ∈ X, siteH P e j

@[expose] noncomputable def localInv (P : K → (H →L[ℂ] H)) (e : K → J → ℝ) (X : Finset J) :=
  spectral P (fun k => (boxEnergy e X k)⁻¹)

omit [Fintype K] [CompleteSpace H] in include pos gap in
theorem local_gap (X : Finset J) (k : K) : boxEnergy e X k = 0 ∨ g ≤ boxEnergy e X k := by
  by_cases h : ∀ j ∈ X, e k j = 0
  · exact Or.inl (Finset.sum_eq_zero h)
  push Not at h; obtain ⟨j,hj,ne⟩ := h
  exact Or.inr (((gap k j).resolve_left ne).trans (Finset.single_le_sum
    (f:=e k) (fun i _ => pos k i) hj))

include pos in
theorem counting_zero (X : Finset J) (k : K) :
    (res.joint e).number X k = 0 ↔ boxEnergy e X k = 0 := by
  rw [Joint.number,boxEnergy,Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (res.joint e).nonneg j k),
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ => pos k j)]
  apply forall_congr'; intro j; apply forall_congr'; intro _
  change flag (e k j) = 0 ↔ _
  rcases (pos k j).eq_or_lt with h|h
  · simp [flag,← h]
  · simp [flag,h,h.ne']

include pos in
theorem vacuum_spectral (X : Finset J) : (res.joint e).good X =
    spectral P (fun k => if boxEnergy e X k = 0 then 1 else 0) := by
  unfold Joint.good; simp only [counting_zero res e pos]; rfl

omit [CompleteSpace H] in
theorem localH_spectral (P : K → (H →L[ℂ] H)) (X : Finset J) :
    localH P e X = spectral P (boxEnergy e X) := by
  unfold localH siteH; rw [← map_sum]; congr 1; funext k; rw [Finset.sum_apply]; rfl

include res pos in
theorem inverse_identities (X : Finset J) :
    let q := (res.joint e).good X
    localH P e X * localInv P e X = 1-q ∧ localH P e X * q = 0 ∧ localInv P e X*q = 0 := by
  dsimp only; rw [vacuum_spectral res e pos,localH_spectral,localInv,res.multiply,res.multiply,
    res.multiply,← res.unital,← map_sub,← map_zero (spectral P)]
  refine ⟨?_,?_,?_⟩ <;> congr 1 <;> funext k <;> by_cases h : boxEnergy e X k = 0 <;> simp [h]

include res pos gap in
theorem inverse_cost (hg : 0 < g) (X : Finset J) : ‖localInv P e X‖ ≤ 1/g := by
  let f (k : K) := g * (boxEnergy e X k)⁻¹
  have lo (k : K) : 0 ≤ f k := mul_nonneg hg.le (inv_nonneg.mpr
    (Finset.sum_nonneg (fun j _ => pos k j)))
  have hi (k : K) : f k ≤ 1 := by
    rcases local_gap e pos gap X k with h|h
    · simp [f,h]
    · rw [show f k = g/boxEnergy e X k from (div_eq_mul_inv _ _).symm]; exact (div_le_one
        (hg.trans_le h)).mpr h
  have eq : spectral P f = g • localInv P e X := by
    change (∑ k, f k • P k) = g • (∑ k, (boxEnergy e X k)⁻¹ • P k)
    simp only [Finset.smul_sum,smul_smul,f]
  have bd := res.contract f lo hi
  rw [eq,norm_smul,Real.norm_of_nonneg hg.le,mul_comm] at bd
  exact (le_div_iff₀ hg).mpr bd

variable [Fintype J] {G : Geometry J (H →L[ℂ] H)}
include pos in
theorem inverse_supported (onsite : OnSite G (res.joint e) e) {X : Finset J} {i : J} {r : ℕ}
    (sub : X ⊆ ball G i r) : localInv P e X ∈ G.loc i r ∧ (res.joint e).good X ∈ G.loc i r := by
  have eq (a b : K) (h : ∀ j, G.d i j ≤ r → e a j = e b j) : boxEnergy e X a = boxEnergy e X b :=
    Finset.sum_congr rfl (fun j hj => h j (mem_ball.mp (sub hj)))
  rw [vacuum_spectral res e pos]
  exact ⟨diag_mem onsite (f:=fun k => (boxEnergy e X k)⁻¹) (fun a b h => by rw [eq a b h]),
    diag_mem onsite (f:=fun k => if boxEnergy e X k = 0 then 1 else 0) (fun a b h => by rw [eq a b h])⟩

#print axioms inverse_identities
#print axioms inverse_cost
#print axioms inverse_supported
end RTwo
