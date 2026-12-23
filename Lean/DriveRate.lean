module

public import DriveRestriction

public section
namespace RTwo
namespace Drive
open Symm Response Amp Lines Set Filter Topology

@[expose] noncomputable def toll (L ε : ℝ) := min 2 ((2*L+L^2)*ε^2/2)

theorem toll_mono {S L : ℝ} (ε : ℝ) (h : 0 ≤ S) (e : S ≤ L) : toll S ε ≤ toll L ε := by
  apply min_le_min le_rfl
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact add_le_add (by linarith only [e]) (pow_le_pow_left₀ h e 2)

variable {A : Type*} [NormedRing A] {E W V X Y : A} {x y : ℕ → A} {p : ℕ → ℝ} {L ε : ℝ}

theorem pass_bound (tx : Tendsto x atTop (𝓝 X)) (ty : Tendsto y atTop (𝓝 Y)) (tp : Tendsto p atTop (𝓝 L))
    (h : ∀ n, ‖E*(x n-W*y n*V)*E‖ ≤ toll (p n) ε) : ‖E*(X-W*Y*V)*E‖ ≤ toll L ε := by
  have left := (((tx.sub ((ty.const_mul W).mul_const V)).const_mul E).mul_const E).norm
  have right : Tendsto (fun n => toll (p n) ε) atTop (𝓝 (toll L ε)) :=
    tendsto_const_nhds.min ((((tp.const_mul 2).add (tp.pow 2)).mul_const (ε^2)).div_const 2)
  exact le_of_tendsto_of_tendsto left right (Eventually.of_forall h)

variable {J H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {φ : Op H →⋆ₐ[ℂ] Op F} {B : Finset J → Subring (Op H)} {K P U : Op H} {D : ℝ → Op F}
  {s : ℕ} {fill a b e : ℝ}

theorem priced (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (xs : List (Pulse J F ℂ)) (ok : ∀ x ∈ xs, Pulse.valid φ B P s x)
    (h : comparison φ (silent F) K P U fill e ε xs) (cost : (xs.map (Pulse.weight (silent F))).sum ≤ L) :
    let E := φ (calcReal K (closedWindow e))
    ‖E*(run φ K xs - φ (star U*P)*run φ (reduced K P U fill) xs*φ (P*U))*E‖ ≤ toll L ε := by
  have u := Records.unpin (adj_reduced hk hp U fill) idp (reduced_comm P K U fill idp) (scalar_sep φ) xs ok U
  have z := h.1
  rw [mul_assoc (φ (star U*P)) _ (φ (P*U)),u,← mul_assoc (φ (star U*P))] at z
  exact z.trans (toll_mono ε (Pulse.weight_le φ (silent F) B P s xs ok).1 cost)

variable [Nontrivial F] [FiniteDimensional ℂ F]

/-- The drive bound compares *actual* two-corner generators. The
intermediate arbitrary scalar fill is absent from the conclusion. -/
theorem comparison_limit (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (w : ∀ xs : List (Pulse J F ℂ), (∀ x ∈ xs, Pulse.valid φ B P s x) →
      comparison φ (silent F) K P U fill e ε xs)
    (h : Pieces D a b) (loc : localControl φ B P s D a b) :
    ∃ X Y : Op F, ∃ L : ℝ,
      Integral (generator (φ K) D) (speed D) a b X L ∧
      Integral (generator (φ (P*(U*K*star U)*P)) (trimmed (φ P) D)) (speed D) a b Y L ∧ 0 ≤ L ∧
      let E := φ (calcReal K (closedWindow e))
      ‖E*(X-φ (star U*P)*Y*φ (P*U))*E‖ ≤ toll L ε := by
  obtain ⟨X,Y,L,xs,p,hx,hy,nn,tx,ty,tp,valid,cost⟩ := product_formula hk (adj_reduced hk hp U fill) h loc
  refine ⟨X,padUnit (φ P) Y,L,hx,(restrict_flow hk hp idp loc hy).2,nn,?_⟩
  dsimp only
  rw [mul_assoc (φ (star U*P)) _ (φ (P*U)),right_pin φ idp,← mul_assoc (φ (star U*P))]
  exact pass_bound tx ty tp (fun n => priced hk hp idp (xs n) (valid n) (w _ (valid n)) (cost n))

#print axioms pass_bound
#print axioms priced
#print axioms comparison_limit
end Drive
end RTwo
