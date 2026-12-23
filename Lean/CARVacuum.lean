module

public import CAREmpty

public section
namespace RTwo
namespace CAR
open ROne Symm Thermal Relay Spin
variable {J H : Type*} [Fintype J] [DecidableEq J] [IsEmpty J] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
  {V rate : ℝ} {d k : ℕ}

set_option maxHeartbeats 900000 in
/-- The empty graph has no auxiliary sites. Do not pass to a full algebra
on the empty set: use zero generators, zero interaction and the scalar shift. -/
theorem blank_tuple (G : Geometry J (Op H)) (B : Finset J → Subring (Op H)) (Ω Γ : Set (Op H))
    (h Q : J → Op H) (T : Finset J → Op H) (w : ℝ → J → ℝ) (empty : T ∅ = 0)
    (z : Schedule V d rate) (hk : 2 ≤ k) (γ : ℝ) (nn : 0 ≤ γ) (r₀ : ℕ) (c C t q r b₁ b₂ : ℝ) :
    let H₀ := ∑ j, h j
    let P := corner Q Finset.univ
    let Z := shifted (H₀+t • ∑ S, T S) q
    ∃ (xs : List (Finset J → Op H)) (W : Op H) (m : ℝ),
      (t = 0 → xs = [] ∧ W = 1) ∧ (t ≠ 0 → xs.length = k ∧ xs.head? = some (t • physicalSW h T)) ∧
      PaidTurns G B Ω P xs (finalRange k k r₀) 1 c |t| ∧
      FlowWitness (locked G Γ) z W (γ*|t|^k) ∧ Ground Z m ∧
      (∀ S ∈ Γ, Commute S (W*preUnit xs)) ∧
      (∀ v, (1-C*|t|)*form (star (W*preUnit xs)*H₀*(W*preUnit xs)) v ≤ form (shifted Z (-m)) v) ∧
      (1-P)*(W*preUnit xs)*calcReal (shifted Z (-m)) (inWindow r) = 0 ∧
      Ratio Z (W*preUnit xs) Q w |t| C ∧ W*preUnit xs ∈ B Finset.univ ∧
      localExpansion G B P (W*preUnit xs) H₀ (∑ S, T S) t b₁ b₂ := by
  have tz : T = 0 := by funext S; rw [Subsingleton.elim S (∅ : Finset J)]; exact empty
  have first : physicalSW h T = 0 := by funext X; simp [tz,physicalSW,sw]
  have hs : (∑ j, h j) = 0 := by simp
  have ts : (∑ S, T S) = 0 := by simp [tz]
  have hz : shifted ((∑ j, h j)+t • ∑ S, T S) q = shifted (0 : Op H) q := by rw [hs,ts,smul_zero,add_zero]
  have gc : Ground (0:Op H) 0 := by
    obtain ⟨x,nx⟩ := exists_ne (0:H); exact ⟨⟨x,nx,by simp⟩,fun _ => by simp [form]⟩
  have ground : Ground (shifted (0:Op H) q) q := by simpa only [zero_add] using gc.offset q
  have corner_eq : corner Q Finset.univ = 1 := by simp [corner]
  let n := if t = 0 then 0 else k
  refine ⟨List.replicate n 0,1,q,?_,?_,blank_paid _ _ _ _ _ _ _ _,?_,hz.symm ▸ ground,?_⟩
  · intro e; simp [n,e]
  · intro e; obtain ⟨l,eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [n,e,first,eq,List.replicate_succ]
  · obtain ⟨R,Y,a,m,lim,sm,cost⟩ := flow_identity (locked G Γ) z
    exact ⟨R,Y,a,m,lim,sm,cost.trans (by positivity)⟩
  · rw [blank_pre,one_mul,hz,hs,ts,shift_twice,sub_self,corner_eq]
    refine ⟨fun _ _ => Commute.one_right _,fun v => by simp [shifted,form],by simp,
      blank_ratio (shifted_self (star_zero _) _) Q w _ _,(B _).one_mem,blank_expansion G B 1 t b₁ b₂⟩

#print axioms blank_tuple
end CAR
end RTwo
