module

public import ContactColumn

public section
namespace RTwo
open ROne
variable {I J K T A : Type*} [NormedRing A]

/-- A concrete difference path starts at zero. Its increments, rather than
the values at every radius, pay the decay price. -/
@[expose] def Increment (x : ℕ → I → A) (c L : ℝ) :=
  ∀ h i, ‖x (h+1) i - x h i‖ ≤ L * Real.exp (-(c*Real.sqrt h))

theorem shells_by_path {loc : I → ℕ → Subring A} (mono : ∀ i, Monotone (loc i))
    {x : ℕ → I → A} {c L : ℝ} {r : ℕ} (start : x 0 = 0)
    (inside : ∀ h i, x (h+1) i ∈ loc i (r+h)) (bound : Increment x c L) (N : ℕ) :
    Shells loc (x (N+1)) r c L := by
  have prev (h : ℕ) (i : I) : x h i ∈ loc i (r+h) := by
    cases h with
    | zero => rw [start]; exact (loc i _).zero_mem
    | succ h => exact mono i (by omega : r+h ≤ r+(h+1)) (inside h i)
  refine ⟨N+1,fun h => x (h+1)-x h,?_,fun h _ i => (loc i _).sub_mem (inside h i) (prev h i),
    fun h _ i => bound h i⟩
  rw [Finset.sum_range_sub,start,sub_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H] {B : H →L[ℂ] H}

theorem filter_shift (adj : star B = B) (t : ℝ) (ν : I → ℝ) (χ : ℝ → ℝ) (w : ℝ) :
    energyFilter (shifted_self adj t) ν χ w = energyFilter adj ν χ w := by
  obtain ⟨b,e,eq⟩ := finite_resolution B adj
  have sp := line_resolution b
  have h : spectral (lineProj b) (fun k => e k - (-t)) = shifted B t := by
    rw [spectral_shift sp,eq,neg_neg]
  ext X i : 2
  rw [transition_sum _ _ _ _ sp h,transition_sum _ _ _ _ sp eq]
  simp only [sub_sub_sub_cancel_right]

theorem filter_shift_eq {A : H →L[ℂ] H} (ha : star A = A) (hb : star B = B) {t : ℝ}
    (eq : A = shifted B t) (ν : I → ℝ) (χ : ℝ → ℝ) (w : ℝ) :
    energyFilter ha ν χ w = energyFilter hb ν χ w := by
  rw [filter_congr (I:=I) ha (shifted_self hb t) eq,filter_shift]

variable [Fintype J] [DecidableEq J] [Fintype K] [Fintype T]
  {P : K → (H →L[ℂ] H)} (Gs : Geometry J (H →L[ℂ] H)) (res : Resolution P)
  (e : K → J → ℝ) (X : T → Finset J) (D : T → (H →L[ℂ] H)) (adj : ∀ t, star (D t) = D t)
  (center : I → J) (ν : I → ℝ) (χ : ℝ → ℝ) (w : ℝ)

@[expose] noncomputable def ballPath (Y : I → (H →L[ℂ] H)) (r : ℕ) : ℕ → I → (H →L[ℂ] H)
  | 0 => 0
  | h+1 => fun i => energyFilter (referenceH_adj res e X D adj (ball Gs (center i) (r+h))) ν χ w Y i

variable {G : Geometry I (H →L[ℂ] H)} (net : Net Gs)
  (matchLoc : ∀ i r, G.loc i r = Gs.loc (center i) r) (onsite : OnSite Gs (res.joint e) e)
  (support : ∀ t i r, X t ⊆ ball Gs i r → D t ∈ Gs.loc i r)

include net matchLoc onsite support in
theorem ballPath_local {r : ℕ} {Y : I → (H →L[ℂ] H)} (mem : ∀ i, Y i ∈ G.loc i r) (h : ℕ) (i : I) :
    ballPath Gs res e X D adj center ν χ w Y r (h+1) i ∈ G.loc i (r+h) := by
  have hy := mem i; rw [matchLoc] at hy ⊢
  rw [ballPath]
  exact (filter_inside _ ν χ w i _ net.scalar (referenceH_local e X D support
    (fun j => onsite j id) _ _) (Gs.mono _ (by omega : r ≤ r+h) hy) (Commute.zero_right _) (mul_zero _)).1

theorem ballPath_end {N : ℕ} (full : ∀ j, ball Gs j N = Finset.univ) (Y : I → (H →L[ℂ] H)) (r : ℕ) :
    ballPath Gs res e X D adj center ν χ w Y r (N+1) = energyFilter (univ_adj res e D adj) ν χ w Y := by
  funext i; rw [ballPath]
  have h : ball Gs (center i) (r+N) = Finset.univ := by
    apply Finset.eq_univ_of_forall; intro j
    have a : j ∈ ball Gs (center i) N := by rw [full]; exact Finset.mem_univ _
    exact mem_ball.mpr ((mem_ball.mp a).trans (Nat.le_add_left _ _))
  have eq := filter_congr (I:=I) (referenceH_adj res e X D adj (ball Gs (center i) (r+N)))
    (univ_adj res e D adj) (referenceH_global e X D _ h)
  exact congrArg (fun F => F ν χ w Y i) eq

include net matchLoc onsite support in
theorem ball_propagation {p : ℕ} {c L : ℝ}
    (bound : ∀ Y r m, (∀ i, Y i ∈ G.loc i r) → 0 ≤ m → (∀ i, ‖Y i‖ ≤ m) →
      Increment (ballPath Gs res e X D adj center ν χ w Y r) c (L*((r:ℝ)+1)^p*m)) :
    BallPropagation G.loc (energyFilter (univ_adj res e D adj) ν χ w) p c L := by
  intro Y r m mem pos size
  obtain ⟨N,hN⟩ := reaches_all Gs
  rw [← ballPath_end Gs res e X D adj center ν χ w hN]
  exact shells_by_path G.mono (by rw [ballPath])
    (ballPath_local Gs res e X D adj center ν χ w net matchLoc onsite support mem) (bound Y r m mem pos size) N

include net matchLoc onsite support in
theorem pair_shells {c L : ℝ} (F : T → (H →L[ℂ] H)) (af : ∀ t, star (F t) = F t)
    (sf : ∀ t i r, X t ⊆ ball Gs i r → F t ∈ Gs.loc i r)
    {Y : I → (H →L[ℂ] H)} (mem : ∀ i, Y i ∈ G.loc i 0)
    (bound : Increment (ballPath Gs res e X F af center ν χ w Y 0 -
      ballPath Gs res e X D adj center ν χ w Y 0) c L) :
    Shells G.loc (energyFilter (univ_adj res e F af) ν χ w Y -
      energyFilter (univ_adj res e D adj) ν χ w Y) 0 c L := by
  obtain ⟨N,hN⟩ := reaches_all Gs
  let x := ballPath Gs res e X F af center ν χ w Y 0 - ballPath Gs res e X D adj center ν χ w Y 0
  have endEq : x (N+1) = energyFilter (univ_adj res e F af) ν χ w Y -
      energyFilter (univ_adj res e D adj) ν χ w Y := by
    rw [show x (N+1) = _ from Pi.sub_apply _ _ _,ballPath_end Gs res e X F af center ν χ w hN,
      ballPath_end Gs res e X D adj center ν χ w hN]
  rw [← endEq]; refine shells_by_path G.mono (by simp [ballPath]) ?_ bound N
  intro h i; exact (G.loc i _).sub_mem (ballPath_local Gs res e X F af center ν χ w net matchLoc onsite sf mem h i)
    (ballPath_local Gs res e X D adj center ν χ w net matchLoc onsite support mem h i)

#print axioms filter_shift
#print axioms ball_propagation
#print axioms pair_shells
end RTwo
