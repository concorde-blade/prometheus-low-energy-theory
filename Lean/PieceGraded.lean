module

public import PieceLR
public import PieceDuhamel
public import CARRoughSplit

public section
namespace RTwo
namespace Chrono
open Set Drive ROne CAR Symm
open scoped Classical
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {D : Islands J} {E : Finset J → Op H} {a b : ℝ} {F : ℝ → Finset J → Op H}
  {L : Letters J (Op H)} {S W : Finset J}

/-- Only within-component distances enter the cost. -/
@[expose] noncomputable def actual (D : Islands J) (w : Weight) (E : Finset J → Op H) :=
  Finset.univ.sup' Finset.univ_nonempty (fun o : Option J => o.elim 0 (fun i =>
    ∑ X with i ∈ X, (X.card:ℝ)*w.val (X.sup (fun j => X.sup (D.dist j)))*‖E X‖))

theorem actual_price {B : Finset J → Subring (Op H)} (net : Support B) (n : ℕ)
    (near : ∀ X, E X ≠ 0 → ∀ i ∈ X, ∀ j ∈ X, D.same i j) (w : Weight) :
    price (net.geom (D.fill n)) w E = actual D w E := by
  unfold price actual; congr 1; funext o; cases o with
  | none => rfl
  | some i =>
    simp only [Option.elim]; apply Finset.sum_congr rfl; intro X _
    by_cases z : E X = 0
    · simp [z]
    have e : extent (net.geom (D.fill n)) X = X.sup (fun j => X.sup (D.dist j)) := by
      apply Finset.sup_congr rfl; intro j hj; apply Finset.sup_congr rfl; intro k hk
      change (if D.same j k then D.dist j k else D.gap n) = _
      rw [ite_eq_left (near X z j hj k hk)]
    rw [e]

variable [Nontrivial H]

set_option maxHeartbeats 1500000 in
/-- S4--6 on the physical graded algebra. The same path works at every
radius and for mixed-parity observables. Its existence is an output.
Neither a decay estimate nor controlled derivatives at jumps are inputs. -/
theorem intrinsic (D : Islands J) (gr : Graded L) (st : Stable L) (h : Pieces F a b)
    (sk : ∀ s ∈ Ioo a b, ∀ X, star (F s X) = -F s X)
    (loc : ∀ s ∈ Ioo a b, ∀ X, F s X ∈ even L X)
    (near : ∀ s ∈ Icc a b, ∀ X, F s X ≠ 0 → ∀ i ∈ X, ∀ j ∈ X, D.same i j) :
    let G := fun s => total Finset.univ (F s)
    ∃ U, Path G G a b U ∧ (∀ t ∈ Icc a b, U t ∈ unitary (Op H)) ∧
      (∀ X, Path G G a b X → EqOn X U (Icc a b)) ∧
      (∀ x : Op H, act (U b) x = x + (∫ s in a..b, bracket (G s) x) +
        ∫ t in a..b, ∫ s in a..t, pull U b t (bracket (G t) (bracket (G s) x))) ∧
      ∀ W : Finset J, let K := fun s => total (allowed W) (F s)
      ∃ V, Path K K a b V ∧ (∀ t ∈ Icc a b, V t ∈ unitary (Op H)) ∧
        (∀ Y, Path K K a b Y → EqOn Y V (Icc a b)) ∧
        ∀ (S : Finset J) (r : ℕ) (x : Op H), (∀ i ∈ S, D.disk i r ⊆ W) → mixed L S x →
          ∀ {μ ξ : ℝ} (hm : 0 ≤ μ) (hx : 0 < ξ) (one : ξ ≤ 1),
          let I := ∫ s in a..b, actual D (s4 hm hx one) (F s)
          ‖act (U b) x - act (V b) x‖ ≤ S.card * ‖x‖ * Real.exp (2*I - μ*(r:ℝ)^ξ) := by
  let net := supports gr st
  have get (T : Finset (Finset J)) := ordered_expansion (map_pieces h (total_cont T))
    (fun s hs => skew_total _ (sk s hs) _)
  obtain ⟨U,u,uu,eu,e⟩ := get Finset.univ
  refine ⟨U,u,uu,eu,e,?_⟩
  intro W
  obtain ⟨V,v,uv,ev,_⟩ := get (allowed W)
  refine ⟨V,v,uv,ev,?_⟩
  intro S r x cover m μ ξ hm hx one
  let G := net.geom (D.fill r)
  have inside (i) (hi : i ∈ S) : ball G i r ⊆ W := by
    intro j hj; apply cover i hi; rw [← D.small_disk (D.gap_gt r).2.1]; exact (D.fill r).inside.mpr (mem_ball.mp hj)
  have sep (s) (hs : s ∈ Ioo a b) (t) (ht : t ∈ Ioo a b) (Y X) (d : Disjoint Y X) :=
    net.sep (loc s hs X) (loc t ht Y) d.symm
  obtain ⟨x₀,x₁,p,q,rfl⟩ := m
  have start (s) (hs : s ∈ Ioo a b) (Y) (d : Disjoint S Y) : Commute (x₀+x₁) (F s Y) := by
    have l := even_iff.mp (loc s hs Y)
    exact ((disjoint_even gr l p d.symm).add_right (disjoint_even gr l q d.symm)).symm
  have lift (T : Finset (Finset J)) (X : ℝ → Op H)
      (w : Path (fun s => total T (F s)) (fun s => total T (F s)) a b X) :
      Path F (fun s => total T (F s)) a b X :=
    ⟨w.1,w.2.1,fun s hs cs => w.2.2 s hs ((total_cont T).continuousAt.comp cs)⟩
  have m := neighborhood h sk sep start (lift _ _ u) (lift _ _ v) inside (s4 hm hx one)
  have eq : (∫ s in a..b, price G (s4 hm hx one) (F s)) = ∫ s in a..b, actual D (s4 hm hx one) (F s) := by
    apply intervalIntegral.integral_congr; rw [uIcc_of_le h.ordered]; exact fun s hs => actual_price net r (near s hs) _
  rw [eq] at m
  apply m.trans_eq; dsimp only [s4]; rw [Real.exp_sub,mul_div_assoc,mul_comm ‖x₀+x₁‖]

#print axioms actual_price
#print axioms intrinsic
end Chrono
end RTwo
