module

public import UniversalAverage

public section
namespace RTwo
namespace Symm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : Set (Op H)} {R : Super H} (hr : R ∈ hull Ω) {X Y S : Op H}

omit [CompleteSpace H] in
theorem eval_cont (X : Op H) : Continuous (fun T : Super H => T X) :=
  continuous_id.clm_apply continuous_const

theorem commute_inverse (hu : S ∈ unitary (Op H)) (h : Commute S X) : Commute (star S) X := by
  calc
    star S * X = star S * (X*S) * star S := by rw [mul_assoc,mul_assoc,hu.2,mul_one]
    _ = X * star S := by rw [← h.eq,← mul_assoc,hu.1,one_mul]

theorem conjugate_fixed (hu : S ∈ unitary (Op H)) (h : Commute S X) : adjointAction S X = X := by
  rw [adjointAction_apply,h.eq,mul_assoc,hu.2,mul_one]

theorem mix_same {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (x : A) : mix x x = x := by
  rw [mix,← two_smul ℝ x,smul_smul]; norm_num

include hr

theorem preserve (F : Set (Op H)) (closed : IsClosed F) (mem : X ∈ F)
    (half : ∀ U ∈ F, ∀ V ∈ F, mix U V ∈ F)
    (rot : ∀ S ∈ Ω, ∀ U ∈ F, adjointAction S U ∈ F) : R X ∈ F := by
  apply (mem_hull Ω).mp hr {T | T X ∈ F}
  exact ⟨closed.preimage (eval_cont X),mem,fun A a B b => half (A X) a (B X) b,
    fun S s A a => rot S s (A X) a⟩

theorem fixed (hu : ∀ S ∈ Ω, S ∈ unitary (Op H)) (hx : ∀ S ∈ Ω, Commute S X) : R X = X := by
  apply preserve hr {U | U = X} (isClosed_eq continuous_id continuous_const) rfl
  · intro U h V k; change U = X at h; change V = X at k; subst U V; exact mix_same X
  · intro S hs U h; change U = X at h; subst U; exact conjugate_fixed (hu _ hs) (hx _ hs)

theorem keep_left (hy : ∀ S ∈ Ω, Commute S Y) (h : Y * X = X) : Y * R X = R X := by
  apply preserve hr {U | Y * U = U} (isClosed_eq (continuous_const.mul continuous_id) continuous_id) h
  · intro U hu V hv; change Y * U = U at hu; change Y * V = V at hv
    change Y * mix U V = mix U V; rw [mix,mul_smul_comm,mul_add,hu,hv]
  · intro S hs U hu; change Y * U = U at hu
    change Y * (S * U * star S) = S * U * star S
    rw [← mul_assoc,← mul_assoc,← (hy S hs).eq,mul_assoc S Y,hu]

theorem keep_zero (hu : ∀ S ∈ Ω, S ∈ unitary (Op H)) (hy : ∀ S ∈ Ω, Commute S Y)
    (h : X * Y = 0) : R X * Y = 0 := by
  apply preserve hr {U | U * Y = 0} (isClosed_eq (continuous_id.mul continuous_const) continuous_const) h
  · intro U h V k; change U * Y = 0 at h; change V * Y = 0 at k
    change mix U V * Y = 0; rw [mix,smul_mul_assoc,add_mul,h,k,add_zero,smul_zero]
  · intro S hs U h; change U * Y = 0 at h
    change S * U * star S * Y = 0
    rw [mul_assoc,(commute_inverse (hu _ hs) (hy _ hs)).eq,← mul_assoc,mul_assoc S U,h,mul_zero,zero_mul]

theorem inside (B : Subring (Op H)) (closed : IsClosed (B : Set (Op H)))
    (sm : ∀ U ∈ B, ∀ t : ℝ, t • U ∈ B) (localS : ∀ S ∈ Ω, ∀ U ∈ B, S * U * star S ∈ B)
    (h : X ∈ B) : R X ∈ B :=
  preserve hr B closed h (fun _ a _ b => sm _ (B.add_mem a b) _) localS

#print axioms fixed
#print axioms keep_left
#print axioms keep_zero
#print axioms inside
end Symm
end RTwo
