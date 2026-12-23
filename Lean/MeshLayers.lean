module

public import TimeMesh

public section
namespace RTwo
open ROne Filter Topology
variable {I J K H : Type*} [DecidableEq J] [Fintype J] [Fintype K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Nontrivial H]
  {q : ℕ → TimeMesh} {F : Filter ℕ} {χ : ℝ → ℝ}
  (limit : ∀ u, Tendsto (fun n => (q n).symbol u) F (𝓝 (χ u:ℂ)))
  {P : K → (H →L[ℂ] H)} (G : Geometry J (H →L[ℂ] H)) (res : Resolution P) (e : K → J → ℝ)
  (D : Finset J → (H →L[ℂ] H)) (a : ∀ j : Active J, star (active D j) = active D j)
  (center : I → J) (ν : I → ℝ) (w : ℝ) (x : I → (H →L[ℂ] H))

include limit in
theorem filtered_layer (r h : ℕ) (i : I) :
    let Y := ballPath G res e label (active D) a center ν χ w x r
    Tendsto (fun n => (q n).applyAt (ν i) w (fun t =>
      timeLayer G (center i) r (fun W => localTime P e D W t (x i)) h)) F
      (𝓝 (Y (h+1) i - Y h i)) := by
  have step (m : ℕ) := TimeMesh.mesh_filter limit
    (referenceH_adj res e label (active D) a (ball G (center i) (r+m))) ν w x i
  cases h with
  | zero => simp only [timeLayer,ballPath,Pi.zero_apply,sub_zero]; exact step 0
  | succ h =>
    simp only [timeLayer,ballPath,TimeMesh.apply_sub]
    exact (step (h+1)).sub (step h)

include limit in
theorem filtered_pair (E : Finset J → (H →L[ℂ] H))
    (b : ∀ j : Active J, star (active (D+E) j) = active (D+E) j) (h : ℕ) (i : I) :
    let Y := ballPath G res e label (active (D+E)) b center ν χ w x 0 -
      ballPath G res e label (active D) a center ν χ w x 0
    Tendsto (fun n => (q n).applyAt (ν i) w (fun t =>
      timeLayer G (center i) 0 (fun W => timePair P e D E W t (x i)) h)) F
      (𝓝 (Y (h+1) i - Y h i)) := by
  have eq (t : ℝ) : timeLayer G (center i) 0 (fun W => timePair P e D E W t (x i)) h =
      timeLayer G (center i) 0 (fun W => localTime P e (D+E) W t (x i)) h -
      timeLayer G (center i) 0 (fun W => localTime P e D W t (x i)) h := by
    cases h <;> simp only [timeLayer,timePair]; abel
  have z := (filtered_layer limit G res e (D+E) b center ν w x 0 h i).sub
    (filtered_layer limit G res e D a center ν w x 0 h i)
  simp only [Pi.sub_apply,eq,TimeMesh.apply_sub]
  rw [sub_sub_sub_comm]; exact z

#print axioms filtered_layer
#print axioms filtered_pair
end RTwo
