module

public import NetBill

public section
namespace RTwo
namespace Islands
open CAR ROne Symm Spin Filter Topology PulseGrid NormedSpace
variable {J : Type*} [Fintype J] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {𝓑 : Finset J → Subring (Op H)}
  {V rate M : ℝ} {d : ℕ} {z : Schedule V d rate} {Γ : Set (Op H)} {U : ℕ → Op H}
  (D : Islands J) (b : Support 𝓑)

/-- No metric completion in the support or in the price of the limit path. -/
@[expose] def net_intrinsic (𝓑 : Finset J → Subring (Op H)) (Γ : Set (Op H)) (z : Schedule V d rate) (W : Op H) (M : ℝ) : Prop :=
  ∃ (R : ℕ → ℕ) (Y : ℕ → J → Op H), (∀ j, z.radius j = (R j:ℝ)) ∧
    (∀ j i, Y j i ∈ 𝓑 (D.disk i (2*R j)) ∧ star (Y j i) = -Y j i ∧ ∀ S ∈ Γ, Commute S (Y j i)) ∧
    Tendsto (prefixRot Y) atTop (𝓝 W) ∧ Summable (fun j => D.bill (R j) (Y j)) ∧
    (∑' j, D.bill (R j) (Y j)) ≤ M

theorem net_algebra_limit {f : ℕ → Op H} {x : Op H} (t : Tendsto f along (𝓝 x)) (i : J) (r : ℕ)
    (loc : ∀ n, f n ∈ (b.geom (D.fill n)).loc i r) : x ∈ 𝓑 (D.disk i r) := by
  apply ((b.regions (D.fill 0)).closed _).mem_of_tendsto t
  apply along_top; filter_upwards [D.limit_disk i r] with n eq
  rw [← eq]; exact loc n

variable [Nontrivial H]
set_option maxHeartbeats 900000 in
theorem net_flow_limit (flow : ∀ n, FlowWitness (locked (b.geom (D.fill n)) Γ) z (U n) M) :
    ∃ W, Tendsto U along (𝓝 W) ∧ W ∈ unitary (Op H) ∧ D.net_intrinsic 𝓑 Γ z W M := by
  unfold FlowWitness at flow
  choose R' X rad' loc lim sm cost using flow
  let R := R' 0
  have rad (j) : z.radius j = (R j:ℝ) := rad' 0 j
  have unique : R' = fun _ => R := by
    funext n j; exact Nat.cast_injective (R:=ℝ) ((rad' n j).symm.trans (rad j))
  rw [unique] at loc sm cost
  let G n := b.geom (D.fill n)
  have sk (n j i) := (loc n j i).2
  have summ (n) : Summable (fun j => interaction (G n) (R j) (X n j)) := sm n
  have bill' (n) : (∑' j, interaction (G n) (R j) (X n j)) ≤ M := cost n
  have bound (j i n) : ‖X n j i‖ ≤ M := (plain_entry (G n) (R j) (X n j) i).trans
    (((summ n).le_tsum j (fun _ _ => interaction_pos _ _ _)).trans (bill' n))
  choose Y t using fun j i => op_limit (fun n => X n j i) (bound j i)
  have un (n : ℕ) : U n ∈ unitary (Op H) := by
    have path : Tendsto (prefixRot (X n)) along (𝓝 (U n)) := (lim n).mono_left along_top
    exact unit_limit path (prefix_unit (sk n))
  obtain ⟨W,u⟩ := op_limit U (fun n => (CStarRing.norm_of_mem_unitary (un n)).le)
  refine ⟨W,u,unit_limit u un,R,Y,rad,?_,limit_path rad sk lim summ bill' t u,D.net_bill_limit b t summ bill'⟩
  intro j i
  have m (n) := (mem_locked (G n) Γ).mp (loc n j i).1
  exact ⟨D.net_algebra_limit b (t j i) i (2*R j) (fun n => (m n).1),skew_limit (t j i) (fun n => sk n j i),
    fun S hs => comm_limit (t j i) (fun n => (m n).2 S hs)⟩

#print axioms net_flow_limit
end Islands
end RTwo
