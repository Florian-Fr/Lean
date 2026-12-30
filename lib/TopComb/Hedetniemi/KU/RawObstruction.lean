module

public import TopComb.Hedetniemi.KU.DiskHomotopy

/-!
# Nonexistence of raw families

A `RawFamily` is a family of vectors over `I × B × (ℂ^{m+1})` that starts with the `2^r`-th power
on the first coordinate, ends at a vector with nonnegative real last coordinate, and vanishes only
over the zero vector. Its existence would make the powered test map nullhomotopic, which the
K-theory computation excludes (`no_raw_family`).
-/

@[expose] public section

noncomputable section
open scoped unitInterval

noncomputable section
namespace TopComb.Hedetniemi.KU
open KTheory Metric Set Topology Matrix WithLp
open scoped unitInterval

/-- The `r`-fold iterate of `cpDiscSquare`. -/
def cpDiscPower : ℕ→C(CDisk,CDisk)
  | 0 => ContinuousMap.id CDisk
  | r+1 => (⟨cpDiscSquare,continuous_cpDiscSquare⟩ : C(CDisk,CDisk)).comp (cpDiscPower r)

theorem cpDiscPower_boundary (r:ℕ) (z:CDisk) (hz:‖z.val‖=1) :
    ‖(cpDiscPower r z).val‖=1 := by
  induction r with
  | zero => exact hz
  | succ r ih => exact cpDiscSquare_boundary _ ih

theorem cpDisk_power (r : ℕ) (z : CDisk) :
    cpDisk (cpDiscPower r z) = cpPower r (cpDisk z) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change cpDisk (cpDiscSquare (cpDiscPower r z)) = cpSquare (cpPower r (cpDisk z))
    rw [cpDisk_square,ih]

/-- The point `1` of the closed unit disk. -/
def cdiskOne : CDisk := ⟨1,mem_closedBall_zero_iff.mpr (by simp)⟩

/-- The convex combination `(1 - t) u + t v` of two points of the disk. -/
def cdiskBlend (t : I) (u v : CDisk) : CDisk :=
  ⟨(1-t.val) • u.val + t.val • v.val,mem_closedBall_zero_iff.mpr (by
    have hu := mem_closedBall_zero_iff.mp u.property
    have hv := mem_closedBall_zero_iff.mp v.property
    have ht0 := t.property.1
    have ht1 := t.property.2
    calc
      _ ≤ ‖(1-t.val) • u.val‖ + ‖t.val • v.val‖ := norm_add_le _ _
      _ = (1-t.val)*‖u.val‖ + t.val*‖v.val‖ :=
          by rw [norm_smul,norm_smul,Real.norm_of_nonneg (by linarith),Real.norm_of_nonneg ht0]
      _ ≤ (1-t.val)*1 + t.val*1 :=
          add_le_add (mul_le_mul_of_nonneg_left hu (by linarith)) (mul_le_mul_of_nonneg_left hv ht0)
      _ = 1 := by ring)⟩

theorem cdiskBlend_cont : Continuous (fun p : I×CDisk×CDisk => cdiskBlend p.1 p.2.1 p.2.2) := by
  apply Continuous.subtype_mk
  exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).add
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))

@[simp] theorem cdiskBlend_zero (u v : CDisk) : cdiskBlend 0 u v=u := by
  apply Subtype.ext
  simp [cdiskBlend]
@[simp] theorem cdiskBlend_one (u v : CDisk) : cdiskBlend 1 u v=v := by
  apply Subtype.ext
  simp [cdiskBlend]
@[simp] theorem cdiskBlend_same (t : I) (u : CDisk) : cdiskBlend t u u=u := by
  apply Subtype.ext
  change (1-t.val) • u.val + t.val • u.val=u.val
  rw [← add_smul,sub_add_cancel,one_smul]

section Raw
variable {B : Type} [TopologicalSpace B] {L : ℕ}
variable (P : Proj B L) (hP : P.IsLine)
variable (m k r : ℕ)

/-- The input vectors `ℂ^{m+1}` of a raw family. -/
abbrev RawIn (m : ℕ) := Fin (m+1)→ℂ
/-- The output vectors `ℂ^{m+1} × (ℂᴸ)ᵏ` of a raw family. -/
abbrev RawOut (m k L : ℕ) := (Fin (m+1)→ℂ) × (Fin k→EuclideanSpace ℂ (Fin L))

/-- The disk coordinates of a point of `B × D^{m+1}` as a vector of `ℂ^{m+1}`. -/
def tupleOfDisk (x : DiskProduct B (m+1)) : RawIn m :=
  fun i => (diskCoord B (m+1) i x).val

theorem tupleOfDisk_cont : Continuous (tupleOfDisk (B:=B) m) :=
  continuous_pi fun i => continuous_subtype_val.comp (diskCoord B (m+1) i).continuous

theorem tupleOfDisk_norm_le (x : DiskProduct B (m+1)) : ‖tupleOfDisk m x‖≤1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    mem_closedBall_zero_iff.mp (diskCoord B (m+1) i x).property

theorem tupleOfDisk_bound (x : DiskProduct B (m+1)) (hx : x∈diskBound B (m+1)) :
    ‖tupleOfDisk m x‖=1 := by
  refine le_antisymm (tupleOfDisk_norm_le m x) ?_
  obtain ⟨i,hi⟩ := (diskBound_iff B (m+1) x).mp hx
  exact hi ▸ norm_le_pi_norm (tupleOfDisk m x) i

/-- Continuous families over `I × B` of maps from the input vectors to the output vectors. -/
abbrev RawFamily := C((I×B)×RawIn m,RawOut m k L)

variable (R : RawFamily (B:=B) (L:=L) m k)
variable (hR : ∀ a,R a=0↔a.2=0)
variable (hline : ∀ a i, P a.1.2 *ᵥ ofLp ((R a).2 i) = ofLp ((R a).2 i))

/-- The raw family on `I × B × D^{m+1}`, rescaled to the norm of the input. -/
def rawNormalized : C(I×DiskProduct B (m+1),RawOut m k L) :=
  ⟨fun p => TopComb.Hedetniemi.normMatch R ((p.1,diskBase B (m+1) p.2),tupleOfDisk m p.2),
    (TopComb.Hedetniemi.normMatch_cont R hR).comp
      ((continuous_fst.prodMk ((diskBase B (m+1)).continuous.comp continuous_snd)).prodMk
        ((tupleOfDisk_cont m).comp continuous_snd))⟩

theorem rawNormalized_norm (p : I×DiskProduct B (m+1)) :
    ‖rawNormalized m k R hR p‖=‖tupleOfDisk m p.2‖ :=
  TopComb.Hedetniemi.normMatch_norm R hR _

include hline in
theorem rawNormalized_line (p : I×DiskProduct B (m+1)) (i : Fin k) :
    P (diskBase B (m+1) p.2) *ᵥ ofLp ((rawNormalized m k R hR p).2 i) =
      ofLp ((rawNormalized m k R hR p).2 i) := by
  let a : (I×B)×RawIn m := ((p.1,diskBase B (m+1) p.2),tupleOfDisk m p.2)
  change P a.1.2 *ᵥ ofLp ((TopComb.Hedetniemi.normMatch R a).2 i) =
    ofLp ((TopComb.Hedetniemi.normMatch R a).2 i)
  unfold TopComb.Hedetniemi.normMatch NormedSpace.normalize
  rw [smul_smul]
  let s := ‖a.2‖ * ‖R a‖⁻¹
  change P a.1.2 *ᵥ ofLp (s • (R a).2 i) = ofLp (s • (R a).2 i)
  rw [WithLp.ofLp_smul,← smul_one_smul ℂ s (ofLp ((R a).2 i)),mulVec_smul,hline a i]

/-- The `i`-th disk coordinate of `rawNormalized`. -/
def rawCPDisk (i : Fin (m+1)) : C(I×DiskProduct B (m+1),CDisk) :=
  ⟨fun p => ⟨(rawNormalized m k R hR p).1 i,mem_closedBall_zero_iff.mpr
      ((norm_le_pi_norm _ i).trans ((_root_.norm_fst_le _).trans
        ((rawNormalized_norm m k R hR p).le.trans (tupleOfDisk_norm_le m p.2))))⟩,
    ((continuous_apply i).comp
        (continuous_fst.comp (rawNormalized m k R hR).continuous)).subtype_mk _⟩

/-- The `i`-th line coordinate of `rawNormalized` as a point of the disk bundle of `P`. -/
def rawLineDisk (i : Fin k) : C(I×DiskProduct B (m+1),P.discBundle) :=
  ⟨fun p => ⟨(diskBase B (m+1) p.2,(rawNormalized m k R hR p).2 i),
      rawNormalized_line P m k R hR hline p i,
      (norm_le_pi_norm _ i).trans ((_root_.norm_snd_le _).trans
        ((rawNormalized_norm m k R hR p).le.trans (tupleOfDisk_norm_le m p.2)))⟩,
    (((diskBase B (m+1)).continuous.comp continuous_snd).prodMk
      ((continuous_apply i).comp
          (continuous_snd.comp (rawNormalized m k R hR).continuous))).subtype_mk _⟩

/-- The map to `ProductComp P (m + 1) k` given by the coordinates of `rawNormalized`. -/
def rawComp : C(I×DiskProduct B (m+1),ProductComp P (m+1) k) :=
  (ContinuousMap.pi (fun i => cpDisk.comp (rawCPDisk m k R hR i))).prodMk
    (ContinuousMap.pi (fun i => (diskComp P).comp (rawLineDisk P m k R hR hline i)))

theorem rawComp_boundary (t : I) (x : DiskProduct B (m+1)) (hx : x∈diskBound B (m+1)) :
    rawComp P m k R hR hline (t,x) ∈ fat P hP (m+1) k := by
  let p : I×DiskProduct B (m+1) := (t,x)
  have hn : ‖rawNormalized m k R hR p‖=1 :=
      (rawNormalized_norm m k R hR p).trans (tupleOfDisk_bound m x hx)
  by_contra hf
  have hc : ∀ i:Fin (m+1), ‖(rawNormalized m k R hR p).1 i‖<1 := by
    intro i
    have hi := (norm_le_pi_norm ((rawNormalized m k R hR p).1) i).trans
        ((_root_.norm_fst_le _).trans hn.le)
    by_contra! h'
    have he := le_antisymm hi h'
    have he' : (rawComp P m k R hR hline p).1 i = cpInfinity :=
      cpDisk_boundary _ he
    exact hf (cpFat P hP (m+1) k _ i he')
  have hl : ∀ i:Fin k, ‖(rawNormalized m k R hR p).2 i‖<1 := by
    intro i
    have hi := (norm_le_pi_norm ((rawNormalized m k R hR p).2) i).trans
        ((_root_.norm_snd_le _).trans hn.le)
    by_contra! h'
    have he := le_antisymm hi h'
    have he' : (rawComp P m k R hR hline p).2 i = lineInfinity P hP (diskBase B (m+1) x) :=
      diskComp_infty P hP _ he
    exact hf (lineFat P hP (m+1) k _ i _ he')
  have hlt : ‖rawNormalized m k R hR p‖<1 := by
    rw [Prod.norm_def,max_lt_iff]
    exact ⟨(pi_norm_lt_iff zero_lt_one).mpr hc,(pi_norm_lt_iff zero_lt_one).mpr hl⟩
  linarith

end Raw

section EndpointPowers
open TopComb.Hedetniemi

/-- The `2^r`-th power map of the unit circle. -/
def spherePower (r : ℕ) : C(Unit×UnitSphere ℂ,UnitSphere ℂ) :=
  ⟨fun p => ⟨p.2.val^(2^r:ℕ),mem_sphere_zero_iff_norm.mpr
    (by rw [norm_pow,norm_eq_of_mem_sphere p.2,one_pow])⟩,
    ((continuous_subtype_val.comp continuous_snd).pow _).subtype_mk _⟩

/-- The radial extension of the `2^r`-th power map of the unit circle to `ℂ`. -/
def powRad (r : ℕ) : C(ℂ,ℂ) :=
  ⟨fun z => TopComb.Hedetniemi.radial (spherePower r) ((),z),
    (TopComb.Hedetniemi.radial_continuous (spherePower r)).comp
        (continuous_const.prodMk continuous_id)⟩

theorem powRad_norm (r : ℕ) (z : ℂ) : ‖powRad r z‖=‖z‖ :=
  TopComb.Hedetniemi.radial_norm (spherePower r) ((),z)

theorem powRad_boundary (r : ℕ) (z : ℂ) (hz:‖z‖=1) : powRad r z=z^(2^r:ℕ) :=
  TopComb.Hedetniemi.radial_sphere (spherePower r) () ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩

/-- The restriction of `powRad r` to the closed unit disk. -/
def powDisk (r : ℕ) : C(CDisk,CDisk) :=
  ⟨fun z => ⟨powRad r z.val,mem_closedBall_zero_iff.mpr
    ((powRad_norm r z.val).le.trans (mem_closedBall_zero_iff.mp z.property))⟩,
    ((powRad r).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem cpDiscSquare_boundary_value (z : CDisk) (hz:‖z.val‖=1) :
    (cpDiscSquare z).val=z.val^2 := by
  change (NormedSpace.normalize (squareVec (cpDiscSphere z))) 1=z.val^2
  have h0 : (squareVec (cpDiscSphere z)) 0=0 := by
    simp [squareVec,cpDiscSphere,cpDiscVec,hz]
  have h1 : (squareVec (cpDiscSphere z)) 1=z.val^2 := rfl
  have hn : ‖squareVec (cpDiscSphere z)‖=1 := by
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℂ) (squareVec (cpDiscSphere z))
    change ‖squareVec (cpDiscSphere z)‖^2 = _ at h
    rw [Fin.sum_univ_two,h0,h1,norm_zero,zero_pow
        (by decide : 2≠0),zero_add,norm_pow,hz,one_pow,one_pow] at h
    nlinarith [norm_nonneg (squareVec (cpDiscSphere z))]
  simp [NormedSpace.normalize,hn,h1]

theorem cpDiscPower_boundary_value (r : ℕ) (z : CDisk) (hz:‖z.val‖=1) :
    (cpDiscPower r z).val=z.val^(2^r:ℕ) := by
  induction r with
  | zero => simp [cpDiscPower]
  | succ r ih =>
    change (cpDiscSquare (cpDiscPower r z)).val=_
    rw [cpDiscSquare_boundary_value _ (cpDiscPower_boundary r z hz),ih,← pow_mul,pow_succ]

theorem powDisk_boundary_eq (r : ℕ) (z : CDisk) (hz:‖z.val‖=1) :
    powDisk r z=cpDiscPower r z := by
  apply Subtype.ext
  exact (powRad_boundary r z.val hz).trans (cpDiscPower_boundary_value r z hz).symm
end EndpointPowers

section RawEndpoints
variable {B : Type} [TopologicalSpace B] {L : ℕ}
variable (P : Proj B L) (hP : P.IsLine)
variable (m k r : ℕ)

/-- The map to `ProductComp P (m + 1) k` applying `v` to the last disk coordinate. -/
def initialComp (v : C(CDisk,CDisk)) : C(DiskProduct B (m+1),ProductComp P (m+1) k) :=
  (ContinuousMap.pi (fun i => cpDisk.comp (Fin.lastCases
    (v.comp (diskCoord B (m+1) (Fin.last m)))
    (fun j=>diskCoord B (m+1) j.castSucc) i))).prodMk
    (ContinuousMap.pi (fun _ : Fin k => (lineZero P).comp (diskBase B (m+1))))

theorem initialComp_last (v : C(CDisk,CDisk)) (x : DiskProduct B (m+1)) :
    (initialComp P m k v x).1 (Fin.last m) = cpDisk (v (diskCoord B (m+1) (Fin.last m) x)) := by
  simp [initialComp,ContinuousMap.pi,ContinuousMap.prodMk,Fin.lastCases_last]

theorem initialComp_cast (v : C(CDisk,CDisk)) (x : DiskProduct B (m+1)) (i : Fin m) :
    (initialComp P m k v x).1 i.castSucc = cpDisk (diskCoord B (m+1) i.castSucc x) := by
  simp [initialComp,ContinuousMap.pi,ContinuousMap.prodMk,Fin.lastCases_castSucc]

/-- The disk coordinates of the straight-line homotopy from `v` to `w` in the last coordinate. -/
def blendMaps (v w : C(CDisk,CDisk)) (i : Fin (m+1)) :
    C(I×DiskProduct B (m+1),CDisk) :=
  Fin.lastCases
    ⟨fun p => cdiskBlend p.1 (v (diskCoord B (m+1) (Fin.last m) p.2))
       (w (diskCoord B (m+1) (Fin.last m) p.2)),
      cdiskBlend_cont.comp (continuous_fst.prodMk
        ((v.continuous.comp ((diskCoord B (m+1) (Fin.last m)).continuous.comp
            continuous_snd)).prodMk
          (w.continuous.comp ((diskCoord B (m+1) (Fin.last m)).continuous.comp continuous_snd))))⟩
    (fun j=>(diskCoord B (m+1) j.castSucc).comp ContinuousMap.snd) i

/-- The straight-line homotopy from `initialComp v` to `initialComp w`. -/
def initialBlend (v w : C(CDisk,CDisk)) : C(I×DiskProduct B (m+1),ProductComp P (m+1) k) :=
  (ContinuousMap.pi (fun i => cpDisk.comp (blendMaps (B:=B) m v w i))).prodMk
    (ContinuousMap.pi (fun _ : Fin k => (lineZero P).comp
        ((diskBase B (m+1)).comp ContinuousMap.snd)))

theorem initialBlend_zero (v w : C(CDisk,CDisk)) (x : DiskProduct B (m+1)) :
    initialBlend P m k v w (0,x) = initialComp P m k v x := by
  apply Prod.ext
  · funext i
    induction i using Fin.lastCases with
    | last => rw [initialComp_last]; simp [initialBlend,blendMaps]
    | cast i => rw [initialComp_cast]; simp [initialBlend,blendMaps]
  · rfl

theorem initialBlend_one (v w : C(CDisk,CDisk)) (x : DiskProduct B (m+1)) :
    initialBlend P m k v w (1,x) = initialComp P m k w x := by
  apply Prod.ext
  · funext i
    induction i using Fin.lastCases with
    | last => rw [initialComp_last]; simp [initialBlend,blendMaps]
    | cast i => rw [initialComp_cast]; simp [initialBlend,blendMaps]
  · rfl

theorem initialBlend_boundary (v w : C(CDisk,CDisk))
    (hvw : ∀ z:CDisk, ‖z.val‖=1 → v z=w z ∧ ‖(v z).val‖=1)
    (t : I) (x : DiskProduct B (m+1)) (hx : x∈diskBound B (m+1)) :
    initialBlend P m k v w (t,x) ∈ fat P hP (m+1) k := by
  obtain ⟨i,hi⟩ := (diskBound_iff B (m+1) x).mp hx
  induction i using Fin.lastCases with
  | last =>
    apply cpFat P hP (m+1) k _ (Fin.last m)
    change cpDisk (blendMaps (B:=B) m v w (Fin.last m) (t,x))=cpInfinity
    simp only [blendMaps,Fin.lastCases_last,ContinuousMap.coe_mk]
    rw [← (hvw _ hi).1, cdiskBlend_same]
    exact cpDisk_boundary _ (hvw _ hi).2
  | cast i =>
    apply cpFat P hP (m+1) k _ i.castSucc
    change cpDisk (blendMaps (B:=B) m v w i.castSucc (t,x))=cpInfinity
    simp only [blendMaps,Fin.lastCases_castSucc,ContinuousMap.comp_apply,ContinuousMap.snd_apply]
    exact cpDisk_boundary _ hi

theorem initialPower_comp (x : DiskProduct B (m+1)) :
    collapse P hP (m+1) k (initialComp P m k (cpDiscPower r) x) =
      poweredTest P hP m r k (diskQuot B (m+1) x) := by
  apply congrArg (collapse P hP (m+1) k)
  change initialComp P m k (cpDiscPower r) x =
    testMap P (m+1) k (lastPower m r (diskQuot B (m+1) x))
  apply Prod.ext
  · funext i
    induction i using Fin.lastCases with
    | last =>
      rw [initialComp_last,cpDisk_power]
      change _ = cpCoord B (m+1) (Fin.last m) (lastPower m r (diskQuot B (m+1) x))
      simp [cpCoord,lastPower]
      have hh := cpCoord_diskQuot B (m+1) (Fin.last m) x
      simpa [cpCoord] using congrArg (cpPower r) hh.symm
    | cast i =>
      rw [initialComp_cast]
      change _ = cpCoord B (m+1) i.castSucc (lastPower m r (diskQuot B (m+1) x))
      have hh := cpCoord_diskQuot B (m+1) i.castSucc x
      simpa [cpCoord,lastPower] using hh.symm
  · funext i
    change lineZero P (diskBase B (m+1) x) =
      lineZero P (cpBase B (m+1) (lastPower m r (diskQuot B (m+1) x)))
    apply congrArg (lineZero P)
    have hh := cpBase_diskQuot B (m+1) x
    simpa [cpBase,lastPower] using hh.symm

end RawEndpoints

section RawObstruction
variable {B : Type} [TopologicalSpace B] {L : ℕ}
variable (P : Proj B L) (hP : P.IsLine)
variable (m k r : ℕ)

/-- The input vector with the `2^r`-th power applied to its last coordinate. -/
def poweredIn (v : RawIn m) : RawIn m :=
  fun i => Fin.lastCases (powRad r (v (Fin.last m))) (fun j=>v j.castSucc) i

theorem poweredIn_norm_apply (v : RawIn m) (i : Fin (m+1)) :
    ‖poweredIn m r v i‖=‖v i‖ := by
  induction i using Fin.lastCases with
  | last => simp [poweredIn,powRad_norm]
  | cast i => simp [poweredIn]

theorem poweredIn_norm (v : RawIn m) : ‖poweredIn m r v‖=‖v‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (poweredIn m r v))).mpr ?_)
  · intro i
    rw [poweredIn_norm_apply]
    exact norm_le_pi_norm v i
  · intro i
    rw [← poweredIn_norm_apply m r v i]
    exact norm_le_pi_norm (poweredIn m r v) i

variable (R : RawFamily (B:=B) (L:=L) m k)
variable (hR : ∀ a,R a=0↔a.2=0)
variable (hline : ∀ a i, P a.1.2 *ᵥ ofLp ((R a).2 i) = ofLp ((R a).2 i))
variable (h0 : ∀ b v,R ((0,b),v)=(poweredIn m r v,0))
variable (h1 : ∀ b v, ∃ s : ℝ,0≤s ∧ (R ((1,b),v)).1 (Fin.last m)=(s:ℂ))

include h0 in
theorem rawNormalized_zero (x : DiskProduct B (m+1)) :
    rawNormalized m k R hR (0,x)=(poweredIn m r (tupleOfDisk m x),0) := by
  have hn : ‖R ((0,diskBase B (m+1) x),tupleOfDisk m x)‖ = ‖tupleOfDisk m x‖ := by
    rw [h0,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),poweredIn_norm]
  change TopComb.Hedetniemi.normMatch R ((0,diskBase B (m+1) x),tupleOfDisk m x)=_
  rw [TopComb.Hedetniemi.normMatch_eq R _ hn,h0]

include h0 in
theorem rawComp_zero (x : DiskProduct B (m+1)) :
    rawComp P m k R hR hline (0,x)=initialComp P m k (powDisk r) x := by
  have hh := rawNormalized_zero m k r R hR h0 x
  apply Prod.ext
  · funext i
    induction i using Fin.lastCases with
    | last =>
      rw [initialComp_last]
      change cpDisk (rawCPDisk m k R hR (Fin.last m) (0,x)) = _
      apply congrArg cpDisk
      apply Subtype.ext
      change (rawNormalized m k R hR (0,x)).1 (Fin.last m) =
        powRad r (diskCoord B (m+1) (Fin.last m) x).val
      rw [hh]
      simp [poweredIn,tupleOfDisk]
    | cast i =>
      rw [initialComp_cast]
      change cpDisk (rawCPDisk m k R hR i.castSucc (0,x)) = _
      apply congrArg cpDisk
      apply Subtype.ext
      change (rawNormalized m k R hR (0,x)).1 i.castSucc =
        (diskCoord B (m+1) i.castSucc x).val
      rw [hh]
      simp [poweredIn,tupleOfDisk]
  · funext i
    change diskComp P (rawLineDisk P m k R hR hline i (0,x)) = lineZero P (diskBase B (m+1) x)
    rw [← diskComp_zero]
    apply congrArg (diskComp P)
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (rawNormalized m k R hR (0,x)).2 i = 0
      rw [hh]
      rfl

include h1 in
theorem rawNormalized_last_nonneg (x : DiskProduct B (m+1)) :
    ∃ s:ℝ,0≤s ∧ (rawNormalized m k R hR (1,x)).1 (Fin.last m)=(s:ℂ) := by
  let a : (I×B)×RawIn m := ((1,diskBase B (m+1) x),tupleOfDisk m x)
  obtain ⟨s,hs,h⟩ := h1 a.1.2 a.2
  refine ⟨‖a.2‖ * ‖R a‖⁻¹ * s,by positivity,?_⟩
  change (TopComb.Hedetniemi.normMatch R a).1 (Fin.last m) = _
  unfold TopComb.Hedetniemi.normMatch NormedSpace.normalize
  rw [smul_smul]
  change (‖a.2‖ * ‖R a‖⁻¹ : ℝ) • (R a).1 (Fin.last m) = _
  rw [h]
  simp [Complex.ofReal_mul,Complex.real_smul]

include h1 in
theorem rawNormalized_last_one (x : DiskProduct B (m+1))
    (h : ‖(rawNormalized m k R hR (1,x)).1 (Fin.last m)‖=1) :
    rawCPDisk m k R hR (Fin.last m) (1,x) = cdiskOne := by
  obtain ⟨s,hs,he⟩ := rawNormalized_last_nonneg m k R hR h1 x
  rw [he,Complex.norm_real,Real.norm_of_nonneg hs] at h
  apply Subtype.ext
  change (rawNormalized m k R hR (1,x)).1 (Fin.last m) = 1
  rw [he,h,Complex.ofReal_one]

/-- The map `(t, x) ↦ (1, x)`. -/
def pushInput : C(I×DiskProduct B (m+1),I×DiskProduct B (m+1)) :=
  (ContinuousMap.const _ (1:I)).prodMk ContinuousMap.snd

/-- The last disk coordinate of the homotopy pushing the end of the raw family to the boundary. -/
def pushLast : C(I×DiskProduct B (m+1),CDisk) :=
  let f : C(I×DiskProduct B (m+1),CDisk) :=
    (rawCPDisk m k R hR (Fin.last m)).comp (pushInput (B:=B) m)
  let g : C(I×DiskProduct B (m+1),I×CDisk×CDisk) :=
    (ContinuousMap.fst : C(I×DiskProduct B (m+1),I)).prodMk
      (f.prodMk (ContinuousMap.const _ cdiskOne))
  (⟨_,cdiskBlend_cont⟩ : C(I×CDisk×CDisk,CDisk)).comp g

/-- The disk coordinates of the homotopy pushing the end of the raw family to the boundary. -/
def pushMap (i : Fin (m+1)) : C(I×DiskProduct B (m+1), CDisk) :=
  Fin.lastCases (pushLast m k R hR)
    (fun j => (rawCPDisk m k R hR j.castSucc).comp (pushInput (B:=B) m)) i

/-- The homotopy pushing the end of the raw family to the boundary, in `ProductComp P (m + 1) k`. -/
def rawPush : C(I×DiskProduct B (m+1),ProductComp P (m+1) k) :=
  (ContinuousMap.pi (fun i=>cpDisk.comp (pushMap m k R hR i))).prodMk
    ((ContinuousMap.snd : C(ProductComp P (m+1) k, Fin k→LineComp P)).comp
      ((rawComp P m k R hR hline).comp ⟨fun p => (1,p.2),continuous_const.prodMk continuous_snd⟩))

theorem rawPush_zero (x : DiskProduct B (m+1)) :
    rawPush P m k R hR hline (0,x)=rawComp P m k R hR hline (1,x) := by
  apply Prod.ext
  · funext i
    induction i using Fin.lastCases with
    | last =>
      change cpDisk (pushMap m k R hR (Fin.last m) (0,x))
          = cpDisk (rawCPDisk m k R hR (Fin.last m) (1,x))
      simp [pushMap,pushLast,pushInput]
    | cast i => simp [rawPush,rawComp,pushMap,pushInput]
  · rfl

theorem rawPush_one (x : DiskProduct B (m+1)) :
    rawPush P m k R hR hline (1,x) ∈ fat P hP (m+1) k := by
  apply cpFat P hP (m+1) k _ (Fin.last m)
  change cpDisk (pushMap m k R hR (Fin.last m) (1,x))=cpInfinity
  simp only [pushMap,Fin.lastCases_last]
  change cpDisk (cdiskBlend 1 _ cdiskOne)=cpInfinity
  rw [cdiskBlend_one]
  exact cpDisk_boundary _ (by simp [cdiskOne])

include h1 in
theorem rawPush_bound (t : I) (x : DiskProduct B (m+1)) (hx : x∈diskBound B (m+1)) :
    rawPush P m k R hR hline (t,x) ∈ fat P hP (m+1) k := by
  have hn : ‖rawNormalized m k R hR (1,x)‖=1 :=
    (rawNormalized_norm m k R hR (1,x)).trans (tupleOfDisk_bound m x hx)
  by_contra hf
  have hc : ∀ i:Fin (m+1), ‖(rawNormalized m k R hR (1,x)).1 i‖<1 := by
    intro i
    have hi := (norm_le_pi_norm ((rawNormalized m k R hR (1,x)).1) i).trans
      ((_root_.norm_fst_le _).trans hn.le)
    by_contra! h'
    have he := le_antisymm hi h'
    apply hf
    apply cpFat P hP (m+1) k _ i
    change cpDisk (pushMap m k R hR i (t,x))=cpInfinity
    induction i using Fin.lastCases with
    | last =>
      have he' := rawNormalized_last_one m k R hR h1 x he
      simp only [pushMap,Fin.lastCases_last]
      change cpDisk (cdiskBlend t (rawCPDisk m k R hR (Fin.last m) (1,x)) cdiskOne)=cpInfinity
      rw [he',cdiskBlend_same]
      exact cpDisk_boundary _ (by simp [cdiskOne])
    | cast i =>
      simp only [pushMap,Fin.lastCases_castSucc]
      change cpDisk (rawCPDisk m k R hR i.castSucc (1,x))=cpInfinity
      exact cpDisk_boundary _ he
  have hl : ∀ i:Fin k, ‖(rawNormalized m k R hR (1,x)).2 i‖<1 := by
    intro i
    have hi := (norm_le_pi_norm ((rawNormalized m k R hR (1,x)).2) i).trans
      ((_root_.norm_snd_le _).trans hn.le)
    by_contra! h'
    have he := le_antisymm hi h'
    apply hf
    apply lineFat P hP (m+1) k _ i (diskBase B (m+1) x)
    change diskComp P (rawLineDisk P m k R hR hline i (1,x)) = _
    exact diskComp_infty P hP _ he
  have hlt : ‖rawNormalized m k R hR (1,x)‖<1 := by
    rw [Prod.norm_def,max_lt_iff]
    exact ⟨(pi_norm_lt_iff zero_lt_one).mpr hc,(pi_norm_lt_iff zero_lt_one).mpr hl⟩
  linarith

variable [CompactSpace B] [T2Space B] [Nonempty B]

include hP hR hline h0 h1 in
theorem no_raw_family (hne : (2:K B)^r*(1-P.toK)^k ≠ 0) : False := by
  let H := descendDiskHomotopy P hP (m+1) k (rawComp P m k R hR hline)
      (rawComp_boundary P hP m k R hR hline)
  let F : C(CPProduct B (m+1),SmashComp P hP (m+1) k) :=
    H.comp ⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩
  let G : C(CPProduct B (m+1),SmashComp P hP (m+1) k) :=
    H.comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩
  have hF (x:DiskProduct B (m+1)) : F (diskQuot B (m+1) x) =
      collapse P hP (m+1) k (rawComp P m k R hR hline (0,x)) :=
    descendDiskHomotopy_spec P hP (m+1) k (rawComp P m k R hR hline)
        (rawComp_boundary P hP m k R hR hline) _ _
  have hG (x:DiskProduct B (m+1)) : G (diskQuot B (m+1) x) =
      collapse P hP (m+1) k (rawComp P m k R hR hline (1,x)) :=
    descendDiskHomotopy_spec P hP (m+1) k (rawComp P m k R hR hline)
        (rawComp_boundary P hP m k R hR hline) _ _
  have hFG : F.Homotopic G := ⟨⟨H,fun _=>rfl,fun _=>rfl⟩⟩
  have hIP : F.Homotopic (poweredTest P hP m r k) := by
    apply homotopic_of_diskHomotopy P hP (m+1) k F _
        (initialBlend P m k (powDisk r) (cpDiscPower r))
      (initialBlend_boundary P hP m k _ _ (fun z hz => ⟨powDisk_boundary_eq r z hz,
        (powRad_norm r z.val).trans hz⟩))
    · intro x
      rw [initialBlend_zero,hF,rawComp_zero P m k r R hR hline h0]
    · intro x
      rw [initialBlend_one,initialPower_comp]
  let p0 : DiskProduct B (m+1) := Classical.arbitrary _
  let y := collapse P hP (m+1) k (rawPush P m k R hR hline (1,p0))
  have hGC : G.Homotopic (ContinuousMap.const _ y) := by
    apply homotopic_of_diskHomotopy P hP (m+1) k G _ (rawPush P m k R hR hline)
      (rawPush_bound P hP m k R hR hline h1)
    · intro x
      rw [rawPush_zero,hG]
    · intro x
      exact collapse_fat P hP (m+1) k _ _ (rawPush_one P hP m k R hR hline x)
        (rawPush_one P hP m k R hR hline p0)
  exact poweredTest_not_null P hP m r k hne y (hIP.symm.trans (hFG.trans hGC))

end RawObstruction
end TopComb.Hedetniemi.KU
