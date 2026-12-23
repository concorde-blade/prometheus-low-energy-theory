module

public import CARTrace

public section
namespace RTwo
namespace CAR
open ROne Symm Spin Thermal ImageUnits SiteReset Aux
variable {J H F : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
  {D : J → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F] [Nontrivial F]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (ε : ∀ i, D i → Bool)
  {α : Op H →⋆ₐ[ℂ] Op F} {β : Mat J →⋆ₐ[ℂ] Op F} (k : Cross α β)
  {g top V₀ J₀ : ℝ} {d n r₀ N : ℕ}

set_option maxHeartbeats 2000000 in
theorem extended_before (rel : Relations φ ε)
    (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (hk : 2 ≤ n)
    (t q : ℝ) (small : |t| < experimentRadius d n r₀ N hg hV hj top)
    (ρ : Distances J) (growth : ∀ i r, ((ρ.disk i r).card:ℝ) ≤ V₀*((r:ℝ)+1)^d)
    (dim : ∀ j, Fintype.card (D j) ≤ N) (E : ∀ j, D j → ℝ) (good : ∀ j, ∃ a, E j a = 0)
    (bands : ∀ j u, E j u = 0 ∨ g ≤ E j u ∧ E j u ≤ top)
    (T : Finset J → Op H) (empty : T ∅ = 0) (loc : ∀ X, T X ∈ even (sites φ ε) X)
    (self : ∀ X, star (T X) = T X) (range : ∀ X, T X ≠ 0 → ρ.size X ≤ r₀)
    (bound : ∀ i, (∑ X with i ∈ X, ‖T X‖) ≤ J₀) :
    let u := strictScale d n r₀ hg hV (sq_nonneg (N:ℝ)) hj
    let c := normalPrice g V₀ d r₀ n J₀
    let A := shifted ((∑ i, onsite φ E i)+t • ∑ S, T S) q
    let G := (rel.extend k).geom ρ
    let B := extension φ ε k
    PathPlus d n r₀ N hg hV hj top t q G B (α ∘ onsite φ E) (α ∘ bad φ E) (α ∘ T)
      (fun V W => Before (α A) (W*V) (α ∘ bad φ E) (activity E) n (degree d) |t| c
        (heatRate u V₀ top c) (3/8*u.scale) (Thermal.remainder u V₀ top c N)) := by
  have s := rel.extend k
  have th := extended_path φ ε k rel hg gt hV hj (show 1 ≤ n by omega) t q (experimentRadius_small small).1
    ρ growth dim E good bands T empty loc self range bound
  have he : onsite (twist φ ε k) E = α ∘ onsite φ E := funext fun i => twist_diag φ ε k i _
  have qe : bad (twist φ ε k) E = α ∘ bad φ E := funext fun i => twist_diag φ ε k i _
  have pre := image_before (twist φ ε k) E hg gt hV hj hk t q small (s.geom ρ) ⟨hV,growth⟩
    (extension φ ε k) (s.regions ρ) (s.reverse ρ) (cap_full _) (twist_inside φ ε k)
    good bands (α ∘ T) (fun X => by simp only [Function.comp_apply,← map_star,self]) (by rw [he,qe]; exact th)
  rw [he,qe] at pre; dsimp only; rw [lift_original]; exact pre

#print axioms extended_before
end CAR
end RTwo
