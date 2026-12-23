module
public import RangeResponses

public section
namespace Actual
open RTwo RTwo.Symm RTwo.Drive Set
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4500
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {Q : Op F} {a b c L ε : ℝ} {D : ℝ → Op F} {v : ℝ → ℝ}

/-- Extend the propagator by the identity. This extension is multiplicative but not linear. -/
@[expose] noncomputable def extend (Q : Op F) (Y : Op (ran Q)) := place Q Y + (1-Q)

theorem extend_one (hq : star Q = Q) (iq₀ : Q*Q = Q) : extend Q 1 = 1 := by
  rw [extend,place_one hq iq₀,add_sub_cancel]

theorem extend_mul (hq : star Q = Q) (iq₀ : Q*Q = Q) (Y Z : Op (ran Q)) :
    extend Q (Y*Z) = extend Q Y * extend Q Z := by
  have e : (1-Q)*(1-Q) = 1-Q := by rw [one_sub_mul,mul_one_sub,iq₀,sub_self,sub_zero]
  rw [extend,extend,extend,place_mul,add_mul,mul_add,mul_add,e,mul_one_sub,place_right hq iq₀,
    sub_self,add_zero,one_sub_mul,place_left hq iq₀,sub_self,zero_add]

theorem shrink_extend (hq : star Q = Q) (iq₀ : Q*Q = Q) (Y : Op (ran Q)) :
    shrink Q (extend Q Y) = Y := by
  have e : shrink Q Q = 1 := (congrArg (shrink Q) (place_one hq iq₀).symm).trans (shrink_place Q 1)
  rw [extend,map_add,shrink_place,map_sub,shrink_one,e,sub_self,add_zero]

theorem unit_of_extend (hq : star Q = Q) (iq₀ : Q*Q = Q) {Y : Op (ran Q)}
    (u : extend Q Y ∈ unitary (Op F)) : Y ∈ unitary (Op (ran Q)) := by
  have s : extend Q (star Y) = star (extend Q Y) := by
    rw [extend,extend,star_add,place_star,star_sub,star_one,hq]
  constructor
  · rw [← shrink_extend hq iq₀ (star Y * Y),extend_mul hq iq₀,s,u.1,shrink_one]
  · rw [← shrink_extend hq iq₀ (Y * star Y),extend_mul hq iq₀,s,u.2,shrink_one]

theorem shrink_run (Q : Op F) (Y : Op (ran Q)) (X : Op F) :
    shrink Q (place Q Y * X) = Y * shrink Q X := by
  ext x : 1
  change proj Q (incl Q (Y (proj Q (X (incl Q x))))) = _
  rw [qi]; rfl

theorem shrink_path {G : ℝ → Op (ran Q)} {X : ℝ → Op F} {p : ℝ → ℝ}
    (path : Evolution D (fun t => place Q (G t)) v a b X p) :
    Evolution D G v a b (fun t => shrink Q (X t)) p := by
  let : FiniteDimensional ℝ (Op F) := FiniteDimensional.trans ℝ ℂ _
  let f := (shrink Q).toContinuousLinearMap
  obtain ⟨x0,p0,cx,cp,d⟩ := path
  refine ⟨by dsimp only; rw [x0,shrink_one],p0,f.continuous.comp_continuousOn cx,cp,?_⟩
  intro t ht ct; obtain ⟨dx,dp⟩ := d t ht ct
  refine ⟨?_,dp⟩
  rw [← shrink_run]; exact f.hasFDerivAt.comp_hasDerivAt t dx

theorem extend_path (hq : star Q = Q) (iq₀ : Q*Q = Q) {G Y : ℝ → Op (ran Q)} {p : ℝ → ℝ}
    (path : Evolution D G v a b Y p) :
    Evolution D (fun t => place Q (G t)) v a b (fun t => extend Q (Y t)) p := by
  let : FiniteDimensional ℝ (Op (ran Q)) := FiniteDimensional.trans ℝ ℂ _
  let f := (place Q).toContinuousLinearMap
  obtain ⟨y0,p0,cy,cp,d⟩ := path
  refine ⟨by dsimp only; rw [y0,extend_one hq iq₀],p0,(f.continuous.comp_continuousOn cy).add (continuousOn_const (c:=1-Q)),cp,?_⟩
  intro t ht ct; obtain ⟨dy,dp⟩ := d t ht ct
  refine ⟨?_,dp⟩
  have e : place Q (G t) * extend Q (Y t) = place Q (G t*Y t) := by
    rw [extend,mul_add,mul_one_sub,place_right hq iq₀,sub_self,add_zero,place_mul]
  rw [e]; exact (f.hasFDerivAt.comp_hasDerivAt t dy).add_const (1-Q)

/-- A zero dimensional retained space is permitted. The differential equation
is imposed at the continuity points of D, never at an arbitrary jump value. -/
@[expose] def uniquePath (Q : Op F) (D : ℝ → Op F) (G : ℝ → Op (ran Q)) (v : ℝ → ℝ)
    (a b : ℝ) (U : Op (ran Q)) (L : ℝ) : Prop :=
  ∃ Y p, Y b = U ∧ p b = L ∧ Evolution D G v a b Y p ∧
    (∀ t ∈ Icc a b, Y t ∈ unitary (Op (ran Q))) ∧
    ∀ Z q, Evolution D G v a b Z q → EqOn Z Y (Icc a b) ∧ EqOn q p (Icc a b)

theorem shrink_resolved (hq : star Q = Q) (iq₀ : Q*Q = Q) {G : ℝ → Op (ran Q)} {U : Op F}
    (res : Resolved D (fun t => place Q (G t)) v a b U L) :
    uniquePath Q D G v a b (shrink Q U) L := by
  obtain ⟨_,X,p,hx,hp,_,path,uni,only⟩ := res
  have small := shrink_path path
  refine ⟨fun t => shrink Q (X t),p,congrArg (shrink Q) hx,hp,small,?_,?_⟩
  · intro t ht; apply unit_of_extend hq iq₀
    have e : extend Q (shrink Q (X t)) = X t := (only _ _ (extend_path hq iq₀ small)).1 ht
    exact e.symm ▸ uni t ht
  · intro Z q eq
    obtain ⟨w,k⟩ := only _ _ (extend_path hq iq₀ eq)
    refine ⟨fun t ht => ?_,k⟩
    exact (shrink_extend hq iq₀ (Z t)).symm.trans (congrArg (shrink Q) (w ht))

theorem place_clock (Q : Op F) (Y : Op (ran Q)) : place Q (clock Y) = clock (place Q Y) := by
  ext x : 1
  change incl Q ((-Complex.I) • Y (proj Q x)) = (-Complex.I) • incl Q (Y (proj Q x))
  rw [map_smul]

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {P K U : Op H} {B : Finset J → Subring (Op H)} {s : ℕ}

theorem generator_small (φ : Op H →⋆ₐ[ℂ] Op F) (hp : star P = P) (ip : P*P = P) (K U : Op H) (D : ℝ → Op F) :
    Drive.generator (φ (P*(U*K*star U)*P)) (trimmed (φ P) D) =
      fun t => place (φ P) (Drive.generator (amplify φ P (shrink P (U*K*star U))) (fun r => shrink (φ P) (D r)) t) := by
  funext t
  rw [Drive.generator,Drive.generator,place_clock,map_add,expose_amplify φ hp ip,place_shrink hp ip,
    place_shrink (Amp.adj φ hp) (Amp.idem φ ip),trimmed]

omit [FiniteDimensional ℂ H] in
theorem drive_lift (φ : Op H →⋆ₐ[ℂ] Op F) (hp : star P = P) (ip : P*P = P) (U : Op H) (Y : Op F) :
    φ (star U*P) * Y * φ (P*U) = W (φ P) (φ U) ∘L shrink (φ P) Y ∘L ContinuousLinearMap.adjoint (W (φ P) (φ U)) := by
  rw [W_place,place_shrink (Amp.adj φ hp) (Amp.idem φ ip),map_mul φ,map_mul φ,map_star]
  simp only [mul_assoc]

/-- The cost is the literal integral of the original physical norm. -/
@[expose] def drivenSmall (B : Finset J → Subring (Op H)) (K P U : Op H) (s : ℕ) (c ε : ℝ) : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [FiniteDimensional ℂ F] [Nontrivial F] (φ : Op H →⋆ₐ[ℂ] Op F) (D : ℝ → Op F) (a b : ℝ),
    Pieces D a b → localControl φ B P s D a b →
    let Q := φ P
    let V := W Q (φ U)
    let L := ∫ t in a..b, ‖D t‖
    let G := Drive.generator (amplify φ P (shrink P (U*K*star U))) (fun t => shrink Q (D t))
    ∃ (X : Op F) (Y : Op (ran Q)),
      Resolved D (Drive.generator (φ K) D) (Drive.speed D) a b X L ∧
      uniquePath Q D G (Drive.speed D) a b Y L ∧
      let E := φ (spectralProjection K (Set.Iic c))
      ‖E * (X - (V ∘L Y ∘L ContinuousLinearMap.adjoint V)) * E‖ ≤ min 2 ((2*L+L^2)*ε^2/2)

theorem drive_output (hp : star P = P) (ip : P*P = P) (hk : star K = K)
    (live : driven B K P U s c ε) : drivenSmall B K P U s c ε := by
  intro F _ _ _ _ _ φ D a b h ok
  obtain ⟨X,Y,rx,ry,est⟩ := Chrono.literal_drive live φ D h ok
  rw [generator_small φ hp ip] at ry
  refine ⟨X,shrink (φ P) Y,rx,shrink_resolved (Amp.adj φ hp) (Amp.idem φ ip) ry,?_⟩
  rw [drive_lift φ hp ip] at est
  dsimp only; rw [exact_closed hk]; exact est
end Actual
