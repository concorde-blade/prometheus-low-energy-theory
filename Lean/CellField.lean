module

public import CellProduct
public import NetGeneration

public section
namespace RTwo
namespace Chrono
open CAR ROne Symm Relay NormedSpace
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {D : Islands J} {B : Finset J → Subring (Op H)} {Γ : Set (Op H)}
  {F : Finset J → Op H} {xs : List (Finset J → Op H)} {T : Finset (Finset J)}

@[expose] def nativeField (D : Islands J) (B : Finset J → Subring (Op H)) (Γ : Set (Op H))
    (F : Finset J → Op H) := SkewTerms B Γ F ∧ ∀ X, F X ≠ 0 → D.near X D.width

@[expose] noncomputable def account (D : Islands J) (xs : List (Finset J → Op H)) :=
  (xs.map (actual D cruise)).sum

@[expose] def backwards (xs : List (Finset J → Op H)) := xs.reverse.map Neg.neg

omit [DecidableEq J] in
theorem native_neg (q : nativeField D B Γ F) : nativeField D B Γ (-F) := by
  exact ⟨⟨⟨by rw [Pi.neg_apply,q.1.mem.1,neg_zero],fun X => (B X).neg_mem (q.1.mem.2 X)⟩,
    fun X => by rw [Pi.neg_apply,star_neg,q.1.adj],fun S h X => (q.1.sym S h X).neg_right⟩,
    fun X n => q.2 X (fun e => n (by rw [Pi.neg_apply,e,neg_zero]))⟩

omit [DecidableEq J] in
theorem native_reverse (q : ∀ F ∈ xs, nativeField D B Γ F) :
    ∀ F ∈ backwards xs, nativeField D B Γ F := by
  intro E h; obtain ⟨F,hf,rfl⟩ := List.mem_map.mp h
  exact native_neg (q F (List.mem_reverse.mp hf))

omit [CompleteSpace H] in
theorem cost_reverse (D : Islands J) (xs : List (Finset J → Op H)) :
    account D (backwards xs) = account D xs := by
  have h : actual D cruise ∘ (Neg.neg : (Finset J → Op H) → _) = actual D cruise := by
    funext F; simp only [Function.comp_apply,actual,Pi.neg_apply,norm_neg]
  rw [account,backwards,List.map_map,h,List.map_reverse,List.sum_reverse,account]

omit [Fintype J] [DecidableEq J] [CompleteSpace H] in
theorem march_append (xs ys : List (Finset J → Op H)) (T : Finset (Finset J)) :
    march (total T) (xs++ys) = march (total T) ys * march (total T) xs := by
  induction xs with
  | nil => rw [List.nil_append,march,mul_one]
  | cons _ _ ih => rw [List.cons_append,march,march,ih,mul_assoc]

omit [DecidableEq J] in
theorem march_back (q : ∀ F ∈ xs, nativeField D B Γ F) (T : Finset (Finset J)) :
    march (total T) (backwards xs) = star (march (total T) xs) := by
  induction xs with
  | nil => simp [backwards,march]
  | cons E ys ih =>
    have e : backwards (E::ys) = backwards ys ++ [-E] := by simp [backwards]
    have s : star (total T E) = total T (-E) := by
      simp only [total,star_sum,(q E List.mem_cons_self).1.adj,Pi.neg_apply]
    rw [e,march_append,ih (fun F h => q F (List.mem_cons_of_mem _ h)),march,march,march,one_mul,
      star_mul,star_exp,s]

omit [DecidableEq J] [CompleteSpace H] in
theorem march_full (xs : List (Finset J → Op H)) : march (total Finset.univ) xs = preUnit xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [march,preUnit,ih]; rfl

variable [FiniteDimensional ℂ H]

theorem march_mem (net : Support B) (q : ∀ F ∈ xs, nativeField D B Γ F) (W : Finset J) :
    march (total (allowed W)) xs ∈ B W := by
  induction xs with
  | nil => exact (B W).one_mem
  | cons E ys ih =>
    rw [march]; apply (B W).mul_mem (ih (fun F h => q F (List.mem_cons_of_mem _ h)))
    apply region_exp (net.regions (D.fill 0)); apply (B W).sum_mem; intro X hx
    exact net.mono (Finset.mem_filter.mp hx).2 ((q E List.mem_cons_self).1.mem.2 X)

#print axioms cost_reverse
#print axioms march_back
#print axioms march_mem
end Chrono
end RTwo
