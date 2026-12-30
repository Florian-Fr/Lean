module

public import TopComb.Hedetniemi.Height.Transfer
public import Mathlib.Analysis.Quaternion

/-!
# Quaternionic trivialization of the sign-four bundle

Left multiplication by unit quaternions trivializes four sign lines over `S³`; it induces
homeomorphisms of the nullhomotopy families that conjugate the involutions
(`familyTrivialization`, `familyTrivialization_conjugates`) and commute with precomposition
(`untwist_precompose`).
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section
open Set Topology Metric
open scoped Quaternion unitInterval
namespace TopComb.Hedetniemi.Height

/-- The unit sphere `S³` of `ℝ⁴`, the parameter space of the quaternionic trivialization. -/
abbrev ParameterSphere := Metric.sphere (0 : W 4) 1
/-- The linear isometry between the quaternions and `ℝ⁴`. -/
abbrev qe := Quaternion.linearIsometryEquivTuple
/-- The unit quaternion corresponding to a point of `S³`. -/
def qVec (z : ParameterSphere) : ℍ := qe.symm z.1

@[simp] theorem norm_qVec (z : ParameterSphere) : ‖qVec z‖=1 := by
  rw [qVec,LinearIsometryEquiv.norm_map,mem_sphere_zero_iff_norm.mp z.2]

theorem qVec_continuous : Continuous qVec := qe.symm.continuous.comp continuous_subtype_val

@[simp] theorem qVec_neg (z : ParameterSphere) : qVec (-z) = -qVec z := by simp [qVec]

/-- Left multiplication by the unit quaternion of `z` on `ℝ⁴`. -/
def twistVec (z : ParameterSphere) (v : W 4) : W 4 :=
  qe (qVec z * qe.symm v)

/-- Left multiplication by the conjugate of the unit quaternion of `z` on `ℝ⁴`. -/
def untwistVec (z : ParameterSphere) (v : W 4) : W 4 :=
  qe (star (qVec z) * qe.symm v)

@[simp] theorem norm_twistVec (z : ParameterSphere) (v : W 4) : ‖twistVec z v‖=‖v‖ := by
  rw [twistVec,LinearIsometryEquiv.norm_map,norm_mul,norm_qVec,LinearIsometryEquiv.norm_map,one_mul]

@[simp] theorem norm_untwistVec (z : ParameterSphere) (v : W 4) : ‖untwistVec z v‖=‖v‖ := by
  rw [untwistVec,LinearIsometryEquiv.norm_map,norm_mul,Quaternion.norm_star,norm_qVec,
      LinearIsometryEquiv.norm_map,one_mul]

@[simp] theorem twistVec_zero (z : ParameterSphere) : twistVec z 0=0 := by simp [twistVec]

@[simp] theorem untwistVec_zero (z : ParameterSphere) : untwistVec z 0=0 := by simp [untwistVec]

@[simp] theorem untwistVec_twistVec (z : ParameterSphere) (v : W 4) :
    untwistVec z (twistVec z v)=v := by
  unfold untwistVec twistVec
  rw [LinearIsometryEquiv.symm_apply_apply,← mul_assoc,Quaternion.star_mul_self,
    Quaternion.normSq_eq_norm_mul_self,norm_qVec,mul_one]
  rw [Quaternion.coe_one,one_mul,LinearIsometryEquiv.apply_symm_apply]

@[simp] theorem twistVec_untwistVec (z : ParameterSphere) (v : W 4) :
    twistVec z (untwistVec z v)=v := by
  unfold twistVec untwistVec
  rw [LinearIsometryEquiv.symm_apply_apply,← mul_assoc,Quaternion.self_mul_star,
    Quaternion.normSq_eq_norm_mul_self,norm_qVec,mul_one]
  rw [Quaternion.coe_one,one_mul,LinearIsometryEquiv.apply_symm_apply]

theorem twistVec_neg (z : ParameterSphere) (v : W 4) :
    twistVec (-z) v = -twistVec z v := by rw [twistVec,twistVec,qVec_neg,neg_mul,map_neg]

theorem untwistVec_neg_neg (z : ParameterSphere) (v : W 4) :
    untwistVec (-z) (-v) = untwistVec z v :=
        by rw [untwistVec,untwistVec,qVec_neg,star_neg,map_neg,neg_mul_neg]

theorem twistVec_continuous : Continuous (fun q : ParameterSphere × W 4 => twistVec q.1 q.2) :=
  qe.continuous.comp ((qVec_continuous.comp continuous_fst).mul
    (qe.symm.continuous.comp continuous_snd))

theorem untwistVec_continuous : Continuous (fun q : ParameterSphere × W 4 => untwistVec q.1 q.2) :=
  qe.continuous.comp (((qVec_continuous.comp continuous_fst).star).mul
    (qe.symm.continuous.comp continuous_snd))

/-- The actual norm-preserving quaternionic changes of coordinates on
the mixed sphere, identity on the fixed circle. -/
def twistSphere (z : ParameterSphere) (x : ModelSphere 4) : ModelSphere 4 :=
  ⟨(x.1.1,twistVec z x.1.2),by
    rw [mem_sphere_zero_iff_norm,Prod.norm_def,norm_twistVec]
    exact mem_sphere_zero_iff_norm.mp x.2⟩

/-- The map of the model sphere applying `untwistVec z` to the sign coordinates. -/
def untwistSphere (z : ParameterSphere) (x : ModelSphere 4) : ModelSphere 4 :=
  ⟨(x.1.1,untwistVec z x.1.2),by
    rw [mem_sphere_zero_iff_norm,Prod.norm_def,norm_untwistVec]
    exact mem_sphere_zero_iff_norm.mp x.2⟩

theorem twistSphere_continuous :
    Continuous (fun q : ParameterSphere × ModelSphere 4 => twistSphere q.1 q.2) :=
  (((continuous_subtype_val.comp continuous_snd).fst).prodMk
    (twistVec_continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd).snd))).subtype_mk _

theorem untwistSphere_continuous :
    Continuous (fun q : ParameterSphere × ModelSphere 4 => untwistSphere q.1 q.2) :=
  (((continuous_subtype_val.comp continuous_snd).fst).prodMk
    (untwistVec_continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd).snd))).subtype_mk _

@[simp] theorem twistSphere_inclusion (z : ParameterSphere) (x : FixedCircle) :
    twistSphere z (inclusion x) = inclusion x := by
  apply Subtype.ext
  simp [twistSphere,inclusion]

@[simp] theorem untwistSphere_inclusion (z : ParameterSphere) (x : FixedCircle) :
    untwistSphere z (inclusion x) = inclusion x := by
  apply Subtype.ext
  simp [untwistSphere,inclusion]

@[simp] theorem untwistSphere_twistSphere (z : ParameterSphere) (x : ModelSphere 4) :
    untwistSphere z (twistSphere z x) = x := by
  apply Subtype.ext
  simp [untwistSphere,twistSphere]

@[simp] theorem twistSphere_untwistSphere (z : ParameterSphere) (x : ModelSphere 4) :
    twistSphere z (untwistSphere z x) = x := by
  apply Subtype.ext
  simp [untwistSphere,twistSphere]

theorem twistSphere_neg (z : ParameterSphere) (x : ModelSphere 4) :
    twistSphere (-z) x = reflect (twistSphere z x) := by
  apply Subtype.ext
  simp [twistSphere,reflect,twistVec_neg]

theorem untwistSphere_neg_reflect (z : ParameterSphere) (x : ModelSphere 4) :
    untwistSphere (-z) (reflect x) = untwistSphere z x := by
  apply Subtype.ext
  simp [untwistSphere,reflect,untwistVec_neg_neg]

variable {p : FixedCircle} {b : C(FixedCircle,FixedCircle)}

/-- The map of the nullhomotopy family composing with `twistSphere z`. -/
def twistNull (z : ParameterSphere) (H : NullSpace p b 4) : NullSpace p b 4 := by
  refine ⟨⟨twistSphere z ∘ H.1,twistSphere_continuous.comp
    (continuous_const.prodMk H.1.continuous)⟩,?_,?_,?_⟩
  · intro x
    change twistSphere z (H.1 (x,0)) = _
    rw [H.2.1,twistSphere_inclusion]
  · intro x
    change twistSphere z (H.1 (x,1)) = _
    rw [H.2.2.1,twistSphere_inclusion]
  · intro t
    change twistSphere z (H.1 (p,t)) = _
    rw [H.2.2.2,twistSphere_inclusion]

/-- The map of the nullhomotopy family composing with `untwistSphere z`. -/
def untwistNull (z : ParameterSphere) (H : NullSpace p b 4) : NullSpace p b 4 := by
  refine ⟨⟨untwistSphere z ∘ H.1,untwistSphere_continuous.comp
    (continuous_const.prodMk H.1.continuous)⟩,?_,?_,?_⟩
  · intro x
    change untwistSphere z (H.1 (x,0)) = _
    rw [H.2.1,untwistSphere_inclusion]
  · intro x
    change untwistSphere z (H.1 (x,1)) = _
    rw [H.2.2.1,untwistSphere_inclusion]
  · intro t
    change untwistSphere z (H.1 (p,t)) = _
    rw [H.2.2.2,untwistSphere_inclusion]

theorem twistNull_continuous :
    Continuous (fun q : ParameterSphere × NullSpace p b 4 => twistNull q.1 q.2) := by
  unfold twistNull
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact twistSphere_continuous.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_eval.comp ((continuous_subtype_val.comp
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))

theorem untwistNull_continuous :
    Continuous (fun q : ParameterSphere × NullSpace p b 4 => untwistNull q.1 q.2) := by
  unfold untwistNull
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact untwistSphere_continuous.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_eval.comp ((continuous_subtype_val.comp
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))

@[simp] theorem untwistNull_twistNull (z : ParameterSphere) (H : NullSpace p b 4) :
    untwistNull z (twistNull z H)=H := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro v
  exact untwistSphere_twistSphere z (H.1 v)

@[simp] theorem twistNull_untwistNull (z : ParameterSphere) (H : NullSpace p b 4) :
    twistNull z (untwistNull z H)=H := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro v
  exact twistSphere_untwistSphere z (H.1 v)

theorem twistNull_neg (z : ParameterSphere) (H : NullSpace p b 4) :
    twistNull (-z) H = flip (twistNull z H) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro v
  exact twistSphere_neg z (H.1 v)

theorem untwistNull_neg_flip (z : ParameterSphere) (H : NullSpace p b 4) :
    untwistNull (-z) (flip H) = untwistNull z H := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro v
  exact untwistSphere_neg_reflect z (H.1 v)

/-- Untwisting the associated mapping space: the homeomorphism conjugates
the diagonal antipodal/reflection action to the antipodal/trivial action.
The exact conjugation identity is `untwistNull_neg_flip`. -/
def familyTrivialization : ParameterSphere × NullSpace p b 4 ≃ₜ ParameterSphere × NullSpace p
    b 4 where
  toFun q := (q.1,untwistNull q.1 q.2)
  invFun q := (q.1,twistNull q.1 q.2)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := continuous_fst.prodMk untwistNull_continuous
  continuous_invFun := continuous_fst.prodMk twistNull_continuous

theorem familyTrivialization_conjugates (z : ParameterSphere) (H : NullSpace p b 4) :
    familyTrivialization (-z,flip H) =
      (-z,(familyTrivialization (z,H)).2) := by
  change (-z,untwistNull (-z) (flip H))=(-z,untwistNull z H)
  rw [untwistNull_neg_flip]

/-- Trivialization commutes exactly with precomposition on the domain.
This is the naturality required to identify the restricted maps as a
product of the identity with the nonequivariant precomposition. -/
theorem untwist_precompose (u : C(FixedCircle,FixedCircle)) (hu : u p=p)
    (z : ParameterSphere) (H : NullSpace p b 4) :
    untwistNull z (precomposeNull p u b hu H) =
      precomposeNull p u b hu (untwistNull z H) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro v
  rfl

end TopComb.Hedetniemi.Height
