module

public import TopComb.Hedetniemi.Height.Transfer
public import TauCeti.Analysis.CayleyDickson.Quaternion

/-!
# Octonionic trivialization of 128 sign lines

Sixteen orthogonal octonion blocks trivialize 128 sign lines over `S⁷` by norm-preserving maps,
with inverse given by left multiplication by the conjugate. The induced homeomorphisms of
nullhomotopy families conjugate the involutions (`Oct.familyTrivialization_conjugates`).
-/

@[expose] public section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 2000000
noncomputable section
open Set Topology Metric TauCeti Module
open scoped unitInterval
namespace TopComb.Hedetniemi.Height.Oct

/-- The unit sphere `S⁷` of `ℝ⁸`, the parameter space of the octonionic trivialization. -/
abbrev ParameterSphere := Metric.sphere (0 : W 8) 1
/-- The real octonions. -/
abbrev O := DivisionOctonionReal
/-- Sixteen orthogonal blocks of octonions, a real inner product space of dimension 128. -/
abbrev Blocks := PiLp 2 (fun _ : Fin 16 => O)

theorem blocks_finrank : finrank ℝ Blocks=128 := by
  rw [(WithLp.linearEquiv 2 ℝ (Fin 16 → O)).finrank_eq,Module.finrank_pi_fintype]
  simp [DivisionOctonionReal.finrank_eq_eight]

/-- A linear isometry from sixteen octonion blocks to `ℝ¹²⁸`. -/
opaque be : Blocks ≃ₗᵢ[ℝ] W 128 :=
  ((stdOrthonormalBasis ℝ Blocks).reindex (finCongr blocks_finrank)).repr

/-- The unit octonion corresponding to a point of `S⁷`. -/
def oVec (z : ParameterSphere) : O := DivisionOctonionReal.linearIsometryEquivTuple.symm z.1

@[simp] theorem norm_oVec (z : ParameterSphere) : ‖oVec z‖=1 := by
  rw [oVec,LinearIsometryEquiv.norm_map,mem_sphere_zero_iff_norm.mp z.2]

theorem oVec_continuous : Continuous oVec :=
  DivisionOctonionReal.linearIsometryEquivTuple.symm.continuous.comp continuous_subtype_val

@[simp] theorem oVec_neg (z : ParameterSphere) : oVec (-z)=-oVec z := by
  rw [oVec,oVec]
  exact map_neg _ _

/-- Left multiplication of every block by the unit octonion of `z`. -/
def twistBlock (z : ParameterSphere) (v : Blocks) : Blocks :=
  WithLp.toLp 2 (fun i => oVec z * v.ofLp i)

/-- Left multiplication of every block by the conjugate of the unit octonion of `z`. -/
def untwistBlock (z : ParameterSphere) (v : Blocks) : Blocks :=
  WithLp.toLp 2 (fun i => star (oVec z) * v.ofLp i)

/-- Norm equality for rank-q octonion blocks by the defining L² sum. -/
theorem blockNorm {ι : Type} [Fintype ι]
    (x : O) (hx : ‖x‖=1) (v : PiLp 2 (fun _ : ι => O)) :
    ‖(WithLp.toLp 2 (fun i => x * v.ofLp i) : PiLp 2 (fun _ : ι => O))‖=‖v‖ := by
  let w : PiLp 2 (fun _ : ι => O) := WithLp.toLp 2 (fun i => x*v.ofLp i)
  have hsum : (∑ i : ι, ‖w.ofLp i‖^2) = ∑ i : ι, ‖v.ofLp i‖^2 := by
    apply Finset.sum_congr rfl
    intro i _
    change ‖x*v.ofLp i‖^2=_
    rw [norm_mul,hx,one_mul]
  exact (PiLp.norm_eq_of_L2 w).trans
    ((congrArg Real.sqrt hsum).trans (PiLp.norm_eq_of_L2 v).symm)

theorem norm_twistBlock (z : ParameterSphere) (v : Blocks) : ‖twistBlock z v‖=‖v‖ :=
  blockNorm (oVec z) (norm_oVec z) v

theorem norm_untwistBlock (z : ParameterSphere) (v : Blocks) : ‖untwistBlock z v‖=‖v‖ :=
  blockNorm (star (oVec z)) ((norm_star _).trans (norm_oVec z)) v

@[simp] theorem untwistBlock_twistBlock (z : ParameterSphere) (v : Blocks) :
    untwistBlock z (twistBlock z v)=v := by
  apply PiLp.ext
  intro i
  change star (oVec z) * (oVec z * v.ofLp i)=v.ofLp i
  rw [CayleyDickson.star_mul_mul_left,CayleyDickson.normSq_eq_norm_mul_self,norm_oVec,mul_one,
      one_smul]

@[simp] theorem twistBlock_untwistBlock (z : ParameterSphere) (v : Blocks) :
    twistBlock z (untwistBlock z v)=v := by
  apply PiLp.ext
  intro i
  change oVec z * (star (oVec z) * v.ofLp i)=v.ofLp i
  rw [CayleyDickson.mul_star_mul_left,CayleyDickson.normSq_eq_norm_mul_self,norm_oVec,mul_one,
      one_smul]

theorem twistBlock_continuous : Continuous
    (fun q : ParameterSphere × Blocks => twistBlock q.1 q.2) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (oVec_continuous.comp continuous_fst).mul ((PiLp.continuous_apply 2 _ i).comp continuous_snd))

theorem untwistBlock_continuous : Continuous
    (fun q : ParameterSphere × Blocks => untwistBlock q.1 q.2) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    ((oVec_continuous.comp continuous_fst).star).mul
        ((PiLp.continuous_apply 2 _ i).comp continuous_snd))

/-- Left multiplication by the unit octonion of `z` on `ℝ¹²⁸`, in block coordinates. -/
def twistVec (z : ParameterSphere) (v : W 128) : W 128 := be (twistBlock z (be.symm v))

/-- Left multiplication by the conjugate of the unit octonion of `z` on `ℝ¹²⁸`, in block
coordinates. -/
def untwistVec (z : ParameterSphere) (v : W 128) : W 128 := be (untwistBlock z (be.symm v))

@[simp] theorem norm_twistVec (z : ParameterSphere) (v : W 128) : ‖twistVec z v‖=‖v‖ := by
  rw [twistVec,LinearIsometryEquiv.norm_map,norm_twistBlock,LinearIsometryEquiv.norm_map]

@[simp] theorem norm_untwistVec (z : ParameterSphere) (v : W 128) : ‖untwistVec z v‖=‖v‖ := by
  rw [untwistVec,LinearIsometryEquiv.norm_map,norm_untwistBlock,LinearIsometryEquiv.norm_map]

@[simp] theorem twistVec_zero (z : ParameterSphere) : twistVec z 0=0 :=
  norm_eq_zero.mp (by rw [norm_twistVec,norm_zero])

@[simp] theorem untwistVec_zero (z : ParameterSphere) : untwistVec z 0=0 :=
  norm_eq_zero.mp (by rw [norm_untwistVec,norm_zero])

@[simp] theorem untwistVec_twistVec (z : ParameterSphere) (v : W 128) :
    untwistVec z (twistVec z v)=v := by
  rw [untwistVec,twistVec,LinearIsometryEquiv.symm_apply_apply,untwistBlock_twistBlock,
      LinearIsometryEquiv.apply_symm_apply]

@[simp] theorem twistVec_untwistVec (z : ParameterSphere) (v : W 128) :
    twistVec z (untwistVec z v)=v := by
  change be (twistBlock z (be.symm (be (untwistBlock z (be.symm v)))))=v
  rw [LinearIsometryEquiv.symm_apply_apply,twistBlock_untwistBlock,
      LinearIsometryEquiv.apply_symm_apply]

theorem twistVec_neg (z : ParameterSphere) (v : W 128) : twistVec (-z) v = -twistVec z v := by
  unfold twistVec
  rw [← map_neg be]
  congr 1
  apply PiLp.ext
  intro i
  change oVec (-z) * (be.symm v).ofLp i = -(oVec z * (be.symm v).ofLp i)
  rw [oVec_neg,neg_mul]

theorem untwistVec_neg_neg (z : ParameterSphere) (v : W 128) :
    untwistVec (-z) (-v)=untwistVec z v := by
  unfold untwistVec
  rw [map_neg]
  congr 1
  apply PiLp.ext
  intro i
  change star (oVec (-z)) * (-(be.symm v)).ofLp i = star (oVec z) * (be.symm v).ofLp i
  rw [oVec_neg,star_neg]
  change -star (oVec z) * -(be.symm v).ofLp i=_
  rw [neg_mul_neg]

theorem transport_twist_continuous {E F Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Z] (e : E ≃ₗᵢ[ℝ] F) (t : Z × E → E) (ht : Continuous t) :
    Continuous (fun q : Z × F => e (t (q.1,e.symm q.2))) :=
  e.continuous.comp (ht.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))

theorem twistVec_continuous : Continuous (fun q : ParameterSphere × W 128 => twistVec q.1 q.2) :=
  transport_twist_continuous be _ twistBlock_continuous

theorem untwistVec_continuous : Continuous
    (fun q : ParameterSphere × W 128 => untwistVec q.1 q.2) :=
  transport_twist_continuous be _ untwistBlock_continuous

/-- The actual norm-preserving octonionic block changes of coordinates on
the mixed sphere, identity on the fixed circle. -/
def twistSphere (z : ParameterSphere) (x : ModelSphere 128) : ModelSphere 128 :=
  ⟨(x.1.1,twistVec z x.1.2),by
    rw [mem_sphere_zero_iff_norm,Prod.norm_def,norm_twistVec]
    exact mem_sphere_zero_iff_norm.mp x.2⟩

/-- The map of the model sphere applying `untwistVec z` to the sign coordinates. -/
def untwistSphere (z : ParameterSphere) (x : ModelSphere 128) : ModelSphere 128 :=
  ⟨(x.1.1,untwistVec z x.1.2),by
    rw [mem_sphere_zero_iff_norm,Prod.norm_def,norm_untwistVec]
    exact mem_sphere_zero_iff_norm.mp x.2⟩

theorem twistSphere_continuous :
    Continuous (fun q : ParameterSphere × ModelSphere 128 => twistSphere q.1 q.2) :=
  (((continuous_subtype_val.comp continuous_snd).fst).prodMk
    (twistVec_continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd).snd))).subtype_mk _

theorem untwistSphere_continuous :
    Continuous (fun q : ParameterSphere × ModelSphere 128 => untwistSphere q.1 q.2) :=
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

@[simp] theorem untwistSphere_twistSphere (z : ParameterSphere) (x : ModelSphere 128) :
    untwistSphere z (twistSphere z x) = x := by
  apply Subtype.ext
  simp [untwistSphere,twistSphere]

@[simp] theorem twistSphere_untwistSphere (z : ParameterSphere) (x : ModelSphere 128) :
    twistSphere z (untwistSphere z x) = x := by
  apply Subtype.ext
  simp [untwistSphere,twistSphere]

theorem twistSphere_neg (z : ParameterSphere) (x : ModelSphere 128) :
    twistSphere (-z) x = reflect (twistSphere z x) := by
  apply Subtype.ext
  simp [twistSphere,reflect,twistVec_neg]

theorem untwistSphere_neg_reflect (z : ParameterSphere) (x : ModelSphere 128) :
    untwistSphere (-z) (reflect x) = untwistSphere z x := by
  apply Subtype.ext
  simp [untwistSphere,reflect,untwistVec_neg_neg]

variable {p : FixedCircle} {b : C(FixedCircle,FixedCircle)}

/-- The map of the nullhomotopy family composing with `twistSphere z`. -/
def twistNull (z : ParameterSphere) (H : NullSpace p b 128) : NullSpace p b 128 := by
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
def untwistNull (z : ParameterSphere) (H : NullSpace p b 128) : NullSpace p b 128 := by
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
    Continuous (fun q : ParameterSphere × NullSpace p b 128 => twistNull q.1 q.2) := by
  unfold twistNull
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact twistSphere_continuous.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_eval.comp ((continuous_subtype_val.comp
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))

theorem untwistNull_continuous :
    Continuous (fun q : ParameterSphere × NullSpace p b 128 => untwistNull q.1 q.2) := by
  unfold untwistNull
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact untwistSphere_continuous.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_eval.comp ((continuous_subtype_val.comp
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))

@[simp] theorem untwistNull_twistNull (z : ParameterSphere) (H : NullSpace p b 128) :
    untwistNull z (twistNull z H)=H := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro v
  exact untwistSphere_twistSphere z (H.1 v)

@[simp] theorem twistNull_untwistNull (z : ParameterSphere) (H : NullSpace p b 128) :
    twistNull z (untwistNull z H)=H := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro v
  exact twistSphere_untwistSphere z (H.1 v)

theorem twistNull_neg (z : ParameterSphere) (H : NullSpace p b 128) :
    twistNull (-z) H = flip (twistNull z H) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro v
  exact twistSphere_neg z (H.1 v)

theorem untwistNull_neg_flip (z : ParameterSphere) (H : NullSpace p b 128) :
    untwistNull (-z) (flip H) = untwistNull z H := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro v
  exact untwistSphere_neg_reflect z (H.1 v)

/-- Untwisting the associated mapping space: the homeomorphism conjugates
the diagonal antipodal/reflection action to the antipodal/trivial action.
The exact conjugation identity is `untwistNull_neg_flip`. -/
def familyTrivialization : ParameterSphere × NullSpace p b 128 ≃ₜ ParameterSphere × NullSpace p b
    128 where
  toFun q := (q.1,untwistNull q.1 q.2)
  invFun q := (q.1,twistNull q.1 q.2)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := continuous_fst.prodMk untwistNull_continuous
  continuous_invFun := continuous_fst.prodMk twistNull_continuous

theorem familyTrivialization_conjugates (z : ParameterSphere) (H : NullSpace p b 128) :
    familyTrivialization (-z,flip H) =
      (-z,(familyTrivialization (z,H)).2) := by
  change (-z,untwistNull (-z) (flip H))=(-z,untwistNull z H)
  rw [untwistNull_neg_flip]

/-- Trivialization commutes exactly with precomposition on the domain.
This is the naturality required to identify the restricted maps as a
product of the identity with the nonequivariant precomposition. -/
theorem untwist_precompose (u : C(FixedCircle,FixedCircle)) (hu : u p=p)
    (z : ParameterSphere) (H : NullSpace p b 128) :
    untwistNull z (precomposeNull p u b hu H) =
      precomposeNull p u b hu (untwistNull z H) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro v
  rfl

end TopComb.Hedetniemi.Height.Oct
