module

public import TopComb.Hedetniemi.Product.Raw

/-!
# An equivariant homotopy between the two attaching maps

`cylinderFamily q j` is an odd homotopy from the powered-line attaching map to the constant
attaching map on `P q j × S`, with values in the small sphere (`cylinderFamily_zero`,
`cylinderFamily_one`, `cylinderFamily_odd`). It gives the equivariant map from the product of the
nullhomotopy family and the cylinder to `S^395`.
-/

@[expose] public section

noncomputable section
open Set Metric Topology
open scoped unitInterval
open TopComb.Hedetniemi.Height
open TopComb.Hedetniemi.KU
namespace TopComb.Hedetniemi.ProductWitness
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 1200000
section Normalize

variable {T C : Type} [TopologicalSpace T] [NormedAddCommGroup C] [NormedSpace ℝ C]

theorem continuous_normalized (f : T→C) (hf : Continuous f) (hn : ∀ t, f t≠0) :
    Continuous (fun t => normalized (f t) (hn t)) := by
  apply Continuous.subtype_mk
  change Continuous (fun t => NormedSpace.normalize (f t))
  unfold NormedSpace.normalize
  exact (hf.norm.inv₀ (fun t=> norm_ne_zero_iff.mpr (hn t))).smul hf

theorem normalized_of_sphere (x : UnitSphere C) (hx : x.val≠0) :
    normalized x.val hx = x := by
  apply Subtype.ext
  change NormedSpace.normalize x.val = x.val
  simp [NormedSpace.normalize,norm_eq_of_mem_sphere]

theorem normalized_neg_val (x : C) (hx : x≠0) (hn : -x≠0) :
    normalized (-x) hn = sphereNeg (normalized x hx) := by
  apply Subtype.ext
  exact NormedSpace.normalize_neg _

end Normalize

/-- The domain of the homotopy, the product of the attaching domain with the nullhomotopy family. -/
abbrev Dom (q j : ℕ) := AttachDom q (2*j) × P q j
/-- The small sphere, the target of the homotopy. -/
abbrev Target (q j : ℕ) := SmallSphere q (2*j)

/-- The intermediate map, given by `mid` and normalization. -/
def midMap (q j : ℕ) : C(Dom q j,Target q j) :=
  ⟨fun x => normalized (mid (q+1+2*j) q x.1) (by
      rw [← contractRaw_zero]
      exact contractRaw_nonzero _ _ 0 _),
    continuous_normalized _ ((contractRaw_cont (q+1+2*j) q).comp
      (continuous_const.prodMk continuous_fst) |>.congr (fun x => contractRaw_zero _ _ x.1)) _⟩

/-- The attaching map `attachF` on the product with the nullhomotopy family. -/
def startMap (q j : ℕ) : C(Dom q j,Target q j) :=
  (attachF q (2*j)).comp ContinuousMap.fst

/-- The attaching map `attachC` on the product with the nullhomotopy family. -/
def finishMap (q j : ℕ) : C(Dom q j,Target q j) :=
  (attachC q (2*j)).comp ContinuousMap.fst

/-- The family `rawF` as a continuous map. -/
def FMap (h q j : ℕ) : C((P q j × I) × (Z h × E h),E h × U q) :=
  ⟨_,rawF_cont h q j⟩

/-- The rearrangement of coordinates feeding the domain of the homotopy to `FMap`. -/
def FPerm (h q j : ℕ) : C(I × (D h × P q j),(P q j × I) × (Z h × E h)) :=
  ⟨fun p => ((p.2.2,p.1),(p.2.1.1,p.2.1.2.val)),by fun_prop⟩

/-- The unnormalized first half of the homotopy. -/
def firstRawCM (q j : ℕ) : C(I × Dom q j,SmallSpace q (2*j)) :=
  (FMap (q+1+2*j) q j).comp (FPerm (q+1+2*j) q j)

theorem firstRawCM_nonzero (q j : ℕ) (p : I × Dom q j) :
    firstRawCM q j p ≠ 0 := rawF_nonzero _ _ _ _ _ _ _

/-- The normalized first half of the homotopy. -/
def firstCM (q j : ℕ) : C(I × Dom q j,Target q j) :=
    ⟨fun p => normalized (firstRawCM q j p) (firstRawCM_nonzero q j p),
      continuous_normalized (firstRawCM q j) (firstRawCM q j).continuous (firstRawCM_nonzero q j)⟩

/-- The homotopy from `startMap` to `midMap`. -/
def firstH (q j : ℕ) : (startMap q j).Homotopy (midMap q j) where
  toContinuousMap := firstCM q j
  map_zero_left := by
    intro d
    have he := rawF_zero (q+1+2*j) q j d.2 d.1
    apply Subtype.ext
    change NormedSpace.normalize (rawF (q+1+2*j) q j d.2 0 d.1.1 d.1.2.val) =
      (attachF q (2*j) d.1).val
    rw [he]
    change NormedSpace.normalize (attachF q (2*j) d.1).val = (attachF q (2*j) d.1).val
    simp only [NormedSpace.normalize,norm_eq_of_mem_sphere,inv_one,one_smul]
  map_one_left := by
    intro d
    apply Subtype.ext
    change NormedSpace.normalize (rawF (q+1+2*j) q j d.2 1 d.1.1 d.1.2.val)
      = NormedSpace.normalize (mid (q+1+2*j) q d.1)
    rw [rawF_one]

/-- The contraction `contractRaw` as a continuous map. -/
def LMap (h q : ℕ) : C(I × D h,E h × U q) :=
  ⟨_,contractRaw_cont h q⟩

/-- The projection feeding the domain of the homotopy to `LMap`. -/
def LPerm (h q j : ℕ) : C(I × (D h × P q j),I × D h) :=
  ⟨fun p => (p.1,p.2.1),by fun_prop⟩

/-- The unnormalized second half of the homotopy. -/
def lastRawCM (q j : ℕ) : C(I × Dom q j,SmallSpace q (2*j)) :=
  (LMap (q+1+2*j) q).comp (LPerm (q+1+2*j) q j)

theorem lastRawCM_nonzero (q j : ℕ) (p : I × Dom q j) :
    lastRawCM q j p ≠ 0 := contractRaw_nonzero _ _ _ _

/-- The normalized second half of the homotopy. -/
def lastCM (q j : ℕ) : C(I × Dom q j,Target q j) :=
    ⟨fun p => normalized (lastRawCM q j p) (lastRawCM_nonzero q j p),
      continuous_normalized (lastRawCM q j) (lastRawCM q j).continuous (lastRawCM_nonzero q j)⟩

/-- The homotopy from `midMap` to `finishMap`. -/
def lastH (q j : ℕ) : (midMap q j).Homotopy (finishMap q j) where
  toContinuousMap := lastCM q j
  map_zero_left := by
    intro d
    apply Subtype.ext
    change NormedSpace.normalize (contractRaw (q+1+2*j) q 0 d.1)
      = NormedSpace.normalize (mid (q+1+2*j) q d.1)
    rw [contractRaw_zero]
  map_one_left := by
    intro d
    apply Subtype.ext
    change NormedSpace.normalize (contractRaw (q+1+2*j) q 1 d.1) = (attachC q (2*j) d.1).val
    rw [contractRaw_one]
    change NormedSpace.normalize (attachC q (2*j) d.1).val = (attachC q (2*j) d.1).val
    simp only [NormedSpace.normalize,norm_eq_of_mem_sphere,inv_one,one_smul]

/-- The homotopy from `startMap` to `finishMap`, the concatenation of the two halves. -/
def fullH (q j : ℕ) : (startMap q j).Homotopy (finishMap q j) :=
  (firstH q j).trans (lastH q j)

theorem firstH_odd (q j : ℕ) (d : AttachDom q (2*j)) (x : P q j) (t : I) :
    firstH q j (t,(negD q (2*j) d,flip x)) = sphereNeg (firstH q j (t,(d,x))) := by
  apply Subtype.ext
  change NormedSpace.normalize (rawF (q+1+2*j) q j (flip x) t (-d.1) (-d.2.val)) =
    -NormedSpace.normalize (rawF (q+1+2*j) q j x t d.1 d.2.val)
  rw [rawF_odd,NormedSpace.normalize_neg]

theorem lastH_odd (q j : ℕ) (d : AttachDom q (2*j)) (x : P q j) (t : I) :
    lastH q j (t,(negD q (2*j) d,flip x)) = sphereNeg (lastH q j (t,(d,x))) := by
  apply Subtype.ext
  change NormedSpace.normalize (contractRaw (q+1+2*j) q t (-d.1,-d.2)) =
    -NormedSpace.normalize (contractRaw (q+1+2*j) q t d)
  rw [contractRaw_odd,NormedSpace.normalize_neg]

theorem fullH_odd (q j : ℕ) (d : AttachDom q (2*j)) (x : P q j) (t : I) :
    fullH q j (t,(negD q (2*j) d,flip x)) = sphereNeg (fullH q j (t,(d,x))) := by
  simp only [fullH,ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact firstH_odd q j d x _
  · exact lastH_odd q j d x _

/-- The odd homotopy from `attachF` to `attachC` on the product of the attaching domain with the
nullhomotopy family `P q j`, with values in the small sphere. -/
def cylinderFamily (q j : ℕ) :
    C((AttachDom q (2*j) × I) × P q j,Target q j) :=
  ⟨fun p => fullH q j (p.1.2,p.1.1,p.2),
    (fullH q j).continuous.comp
      (continuous_fst.snd.prodMk (continuous_fst.fst.prodMk continuous_snd))⟩

theorem cylinderFamily_zero (q j : ℕ) (d : AttachDom q (2*j)) (x : P q j) :
    cylinderFamily q j ((d,0),x)=attachF q (2*j) d :=
  (fullH q j).map_zero_left (d,x)

theorem cylinderFamily_one (q j : ℕ) (d : AttachDom q (2*j)) (x : P q j) :
    cylinderFamily q j ((d,1),x)=attachC q (2*j) d :=
  (fullH q j).map_one_left (d,x)

theorem cylinderFamily_odd (q j : ℕ) (d : AttachDom q (2*j)) (t : I) (x : P q j) :
    cylinderFamily q j ((negD q (2*j) d,t),flip x) =
      sphereNeg (cylinderFamily q j ((d,t),x)) := fullH_odd q j d x t

end TopComb.Hedetniemi.ProductWitness
