module

public import MeshLayers
public import ConeLoss

public section
namespace RTwo
open ROne Filter Topology
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {p h : ℕ} {ν κ w v c δ L M : ℝ} {f : ℝ → A} {y : A}
  (hw : 0 < w) (speed : v ≤ κ*w) (hk : 0 ≤ κ) (hd : 0 ≤ δ)
  (small : c ≤ 1/12) (rate : 2*c*Real.sqrt (12*κ) ≤ δ) (hc : 0 < c)
  (hm : 0 ≤ M) (bound : ∀ s, ‖f (s/w)‖ ≤ M*(1+|s|)*(((h:ℝ)+1)^p * shortCone v (s/w) h))

include hw speed hk hd small rate hc hm bound in
theorem sample_bound (ν : ℝ) (q : TimeMesh) :
    ‖q.applyAt ν w f‖ ≤ M * coneCost p c * q.charge δ * Real.exp (-(c*Real.sqrt h)) := by
  unfold TimeMesh.applyAt TimeMesh.charge
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum; intro j _
  rw [norm_smul,norm_smul,phase_norm,one_mul]
  apply (mul_le_mul_of_nonneg_left ((bound (q.time j)).trans (mul_le_mul_of_nonneg_left
    (weighted_cone hw speed hk hd small rate hc p h (q.time j)) (by positivity))) (norm_nonneg _)).trans
  exact le_of_eq (by ring)

include hw speed hk hd small rate hc hm bound in
theorem sample_limit {F : Filter ℕ} [F.NeBot] {q : ℕ → TimeMesh}
    (cost : ∀ᶠ n in F, (q n).charge δ ≤ L)
    (limit : Tendsto (fun n => (q n).applyAt ν w f) F (𝓝 y)) :
    ‖y‖ ≤ M * coneCost p c * L * Real.exp (-(c*Real.sqrt h)) := by
  refine le_of_tendsto limit.norm (cost.mono fun n hn => ?_)
  exact (sample_bound hw speed hk hd small rate hc hm bound ν (q n)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn
      (mul_nonneg hm (coneCost_pos p hc).le)) (Real.exp_pos _).le)

variable {d : ℕ} {V N : ℝ}

theorem absorb_time (hw : 0 < w) (hn : 0 ≤ N) (s : ℝ) (h d : ℕ) (V v : ℝ) :
    |s/w| * (36*(volume V d h)^2*N) * shortCone v (s/w) h ≤
    (36*V^2*N/w)*(1+|s|)*(((h:ℝ)+1)^(2*d) * shortCone v (s/w) h) := by
  rw [abs_div,abs_of_pos hw,volume,mul_pow,mul_comm 2 d,pow_mul]
  have b := mul_le_mul_of_nonneg_left (show |s| ≤ 1+|s| by linarith) (by positivity : 0 ≤ 36*V^2*N/w)
  have z := mul_le_mul_of_nonneg_right b (mul_nonneg (sq_nonneg (((h:ℝ)+1)^d)) (short_nonneg v (s/w) h))
  exact le_trans (le_of_eq (by ring)) (z.trans (le_of_eq (by ring)))

theorem absorb_fixed (hm : 0 ≤ M) (s v : ℝ) (h : ℕ) :
    M * shortCone v (s/w) h ≤ M*(1+|s|)*(((h:ℝ)+1)^0 * shortCone v (s/w) h) := by
  rw [pow_zero,one_mul]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hm (by simp)) (short_nonneg _ _ _)

#print axioms sample_limit
#print axioms absorb_time
end RTwo
