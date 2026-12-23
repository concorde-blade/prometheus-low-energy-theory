module

public import RecordGates

public section
namespace RTwo
namespace Amp.Pulse
open Symm Response
variable {J H F R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  {φ : Op H →⋆ₐ[ℂ] Op F} {ψ : Op R →⋆ₐ[ℂ] Op F} {P K D : Op H}
  {G : ROne.Geometry J (Op H)} {B : Finset J → Subring (Op H)} {v : ℝ}

@[expose] noncomputable def flip : Pulse J F R → Pulse J F R
  | read f => read (fun t => star (f t))
  | probe S O => probe S (star O)

@[expose] noncomputable def echo (xs : List (Pulse J F R)) (Z : Op R) := xs.reverse.map flip ++ read (fun _ => Z) :: xs

theorem valid_flip (net : Regions G B) (hp : star P = P) (x : Pulse J F R) (ok : valid φ B P v x) :
    valid φ B P v (flip x) := by
  cases x with
  | read f => exact fun t => (norm_star (f t)).le.trans (ok t)
  | probe S O =>
    obtain ⟨r,c,w,e⟩ := ok
    refine ⟨r,(norm_star O).le.trans c,?_,?_⟩
    · intro T d Y hy; apply Commute.star_left
      rw [← map_star φ]; exact w _ d _ (net.adj hy)
    · apply Commute.star_right; rw [← map_star φ,hp]; exact e

theorem valid_echo (net : Regions G B) (hp : star P = P) (xs : List (Pulse J F R))
    (ok : ∀ x ∈ xs, valid φ B P v x) (Z : Op R) (hz : ‖Z‖ ≤ 1) :
    ∀ x ∈ echo xs Z, valid φ B P v x := by
  intro x hx; rcases List.mem_append.mp hx with h|h
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact valid_flip net hp y (ok y (List.mem_reverse.mp hy))
  · rcases List.mem_cons.mp h with rfl|h
    · exact fun _ => hz
    · exact ok x h

theorem twice (xs : List (Pulse J F R)) (Z : Op R) :
    ((echo xs Z).map count).sum = 2*(xs.map count).sum := by
  have h : (count ∘ flip : Pulse J F R → ℕ) = count := by funext x; cases x <;> rfl
  rw [echo,List.map_append,List.map_map,h,List.map_reverse,List.sum_append,List.sum_reverse,
    List.map_cons,count,List.sum_cons,zero_add,two_mul]

theorem flip_prod (X : Pulse J F R → Op F) (rev : ∀ x, X (flip x) = star (X x)) (xs : List (Pulse J F R)) :
    ((xs.reverse.map flip).map X).prod = star (xs.map X).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.reverse_cons,List.map_append,List.map_append,List.prod_append,ih]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,rev,star_mul]

theorem echo_prod (X : Pulse J F R → Op F) (rev : ∀ x, X (flip x) = star (X x)) (xs : List (Pulse J F R))
    (Z : Op R) : ((echo xs Z).map X).prod = star (xs.map X).prod * X (read (fun _ => Z)) * (xs.map X).prod := by
  rw [echo,List.map_append,List.prod_append,List.map_cons,List.prod_cons,flip_prod X rev,mul_assoc]

variable [FiniteDimensional ℂ H]

theorem physical_echo (hk : star K = K) (sep : ∀ X Y, Commute (ψ Y) (φ X)) (xs : List (Pulse J F R)) (Z : Op R) :
    let X := (xs.map (physical φ ψ K)).prod
    ((echo xs Z).map (physical φ ψ K)).prod = star X*ψ Z*X := by
  have rev (x : Pulse J F R) : physical φ ψ K (flip x) = star (physical φ ψ K x) := by
    cases x with
    | read f => exact (joint_star hk sep f).symm
    | probe S O => rfl
  rw [echo_prod _ rev,physical,joint_constant φ ψ hk]

theorem effective_echo (hd : star D = D) (hp : star P = P) (sep : ∀ X Y, Commute (ψ Y) (φ X))
    (xs : List (Pulse J F R)) (Z : Op R) :
    let Y := (xs.map (effective φ ψ P D)).prod
    ((echo xs Z).map (effective φ ψ P D)).prod = star Y*(φ P*ψ Z*φ P)*Y := by
  have rev (x : Pulse J F R) : effective φ ψ P D (flip x) = star (effective φ ψ P D x) := by
    cases x with
    | read f => rw [flip,effective,effective,star_mul,star_mul,← map_star φ,hp,joint_star hd sep,mul_assoc]
    | probe S O => rw [flip,effective,effective,star_mul,star_mul,← map_star φ,hp,mul_assoc]
  rw [echo_prod _ rev,effective,joint_constant φ ψ hd]

#print axioms valid_echo
#print axioms twice
#print axioms physical_echo
#print axioms effective_echo
end Amp.Pulse
end RTwo
