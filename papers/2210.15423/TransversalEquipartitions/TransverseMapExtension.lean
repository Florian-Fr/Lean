module

public import TransversalEquipartitions.TransverseMapWalsh
public import TransversalEquipartitions.TransverseJoinCutoff
public import TopComb.Index.Dihedral.OddOrbits
public import TopComb.MassPartition.MomentCurve.Measures

@[expose] public section

/-! # Extending the test map by the extra coordinates

The extension in (6.3) uses the decomposition `ℝ^(c+e+1) = ℝ^(c+1) × ℝ^e` in each sphere
factor. With a smooth ambient representative `f` of the original map, we can evaluate its Walsh
part on the first coordinates without normalizing them. The last coordinates still occur
unchanged in the second component, so the zeros on the sphere are precisely those in the
original pair of spheres. There the first coordinates already have norm one, so the
normalization and the scalar weights in (6.3) also leave the original value unchanged.
-/

noncomputable section

open Filter Function Set Topology TopComb.Dihedral TopComb.MassPartition TopComb.Products
open scoped ContDiff

namespace TransversalEquipartitions

variable {c e m : ℕ}

/-- The first `c + 1` coordinates of both factors. -/
def extensionU (c e : ℕ) : Amb (c + e) →L[ℝ] Amb c :=
  ContinuousLinearMap.pi fun i =>
    (EuclideanSpace.equiv (Fin (c + 1)) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j =>
        (EuclideanSpace.proj (uIdx c e j)).comp (ContinuousLinearMap.proj i))

/-- The last `e` coordinates of both factors, comprising the `V₂` component. -/
def extensionV (c e : ℕ) : Amb (c + e) →L[ℝ] (Fin 2 → Fin e → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun k =>
    (EuclideanSpace.proj (vIdx c e k)).comp (ContinuousLinearMap.proj i)

@[simp] theorem extensionU_apply (z : Amb (c + e)) (i : Fin 2) (j : Fin (c + 1)) :
    extensionU c e z i j = z i (uIdx c e j) := rfl

@[simp] theorem extensionV_apply (z : Amb (c + e)) (i : Fin 2) (k : Fin e) :
    extensionV c e z i k = z i (vIdx c e k) := rfl

/-- The extended Walsh map with a smooth ambient representative. -/
def extendedMap (f : Amb c → Crd m 0) (z : Amb (c + e)) : Crd m e :=
  ((f (extensionU c e z)).1, extensionV c e z)

theorem contDiff_extendedMap {f : Amb c → Crd m 0} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (extendedMap (e := e) f) :=
  (hf.comp (extensionU c e).contDiff).fst.prodMk (extensionV c e).contDiff

theorem extensionU_ambNeg (z : Amb (c + e)) (i : Fin 2) :
    extensionU c e (ambNeg (c + e) i z) = ambNeg c i (extensionU c e z) := by
  ext j k
  by_cases hj : j = i <;> simp [ambNeg_apply, hj]

theorem extensionU_ambSwap (z : Amb (c + e)) :
    extensionU c e (ambSwap (c + e) z) = ambSwap c (extensionU c e z) := rfl

theorem equivariant_extendedMap {f : Amb c → Crd m 0}
    (hf : (dihedralCrdAct c m 0).Equivariant (fun p : ℝ × Amb c => f p.2)) :
    (dihedralCrdAct (c + e) m e).Equivariant (fun p : ℝ × Amb (c + e) => extendedMap f p.2) := by
  have hneg (z : Amb (c + e)) (i : Fin 2)
      (h : f (ambNeg c i (extensionU c e z)) = crdNeg m 0 i (f (extensionU c e z))) :
      extendedMap f (ambNeg (c + e) i z) = crdNeg m e i (extendedMap f z) := by
    apply Prod.ext
    · exact (congrArg Prod.fst (congrArg f (extensionU_ambNeg z i))).trans (congrArg Prod.fst h)
    · funext j k
      by_cases hj : j = i <;> simp [extendedMap, crdNeg_apply, ambNeg_apply, hj]
  refine ⟨fun t z => hneg z 0 (hf.map_A₀ t _), fun t z => hneg z 1 (hf.map_A₁ t _), ?_⟩
  intro t z
  apply Prod.ext
  · change (f (ambSwap c (extensionU c e z))).1 = (crdSwap m 0 (f (extensionU c e z))).1
    exact congrArg Prod.fst (hf.map_Aτ t (extensionU c e z))
  · rfl

theorem norm_sq_extensionU (z : Amb (c + e)) (i : Fin 2) :
    ‖extensionU c e z i‖ ^ 2 + ∑ k : Fin e, (extensionV c e z i k) ^ 2 = ‖z i‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, sum_fin_split]
  rfl

theorem norm_extensionU_eq_of_extensionV_eq_zero {z : Amb (c + e)}
    (hV : extensionV c e z = 0) (i : Fin 2) : ‖extensionU c e z i‖ = ‖z i‖ := by
  have h := norm_sq_extensionU z i
  simp only [hV, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero,
    add_zero] at h
  nlinarith [norm_nonneg (extensionU c e z i), norm_nonneg (z i)]

theorem sphereConstraints_extensionU {z : Amb (c + e)} (hV : extensionV c e z = 0) :
    sphereConstraints c (extensionU c e z) = sphereConstraints (c + e) z := by
  simp only [sphereConstraints, norm_extensionU_eq_of_extensionV_eq_zero hV]

/-- On the unit product, the zeros of the extension lie on the original product and are precisely
the zeros of the original test map there. -/
theorem extendedMap_eq_zero_iff {f : Amb c → Crd m 0} {z : Amb (c + e)} :
    extendedMap f z = 0 ↔ f (extensionU c e z) = 0 ∧ extensionV c e z = 0 := by
  constructor
  · intro h
    have hu : (f (extensionU c e z)).1 = 0 := congrArg Prod.fst h
    exact ⟨Prod.ext hu (Subsingleton.elim _ _), congrArg Prod.snd h⟩
  · rintro ⟨h, hV⟩
    simp [extendedMap, h, hV]

/-- At the product points with zero `V₂` component, the ambient extension evaluates (6.3)
exactly, since each normalization factor is one. -/
theorem extendedMap_eq_normalized_of_extensionV_eq_zero {f : Amb c → Crd m 0}
    {z : Amb (c + e)} (hz : sphereConstraints (c + e) z = 0) (hV : extensionV c e z = 0) :
    extendedMap f z =
      ((‖extensionU c e z 0‖ * ‖extensionU c e z 1‖) •
        (f (radialProduct (extensionU c e z))).1, extensionV c e z) := by
  have hu := (sphereConstraints_eq_zero_iff _).1 ((sphereConstraints_extensionU hV).trans hz)
  have hn : ∀ i : Fin 2, ‖extensionU c e z i‖ = 1 := (Fin.forall_fin_two).mpr hu
  have hr : radialProduct (extensionU c e z) = extensionU c e z := by
    funext i
    simp [radialProduct, hn i]
  simp [extendedMap, hr, hn]

/-- The numbering of first and last coordinates in a concatenated vector. -/
def extensionIndex (c e : ℕ) : Fin (c + 1) ⊕ Fin e ≃ Fin (c + e + 1) :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem extensionIndex_inl (j : Fin (c + 1)) :
    extensionIndex c e (Sum.inl j) = uIdx c e j := rfl

theorem extensionIndex_inr (k : Fin e) :
    extensionIndex c e (Sum.inr k) = vIdx c e k := rfl

/-- The `V₂` coordinate space of the extended map. -/
abbrev ExtraCoordinates (e : ℕ) := Fin 2 → Fin e → ℝ

/-- The linear splitting into the first and last coordinates, with both sphere factors kept. -/
def extensionSplit (c e : ℕ) : Amb (c + e) ≃L[ℝ] Amb c × ExtraCoordinates e := by
  let L := (extensionU c e).prod (extensionV c e)
  refine (LinearEquiv.ofBijective L.toLinearMap ⟨?_, ?_⟩).toContinuousLinearEquiv
  · intro x y h
    ext i j
    obtain ⟨j, rfl⟩ := (extensionIndex c e).surjective j
    cases j with
    | inl j => exact congrArg (fun z : Amb c × ExtraCoordinates e => z.1 i j) h
    | inr j => exact congrArg (fun z : Amb c × ExtraCoordinates e => z.2 i j) h
  · intro y
    let x : Amb (c + e) :=
      fun i => (EuclideanSpace.equiv (Fin (c + e + 1)) ℝ).symm
        (fun j => Sum.elim (fun k => y.1 i k) (y.2 i) ((extensionIndex c e).symm j))
    refine ⟨x, Prod.ext ?_ ?_⟩
    · ext i j
      change Sum.elim (fun k => y.1 i k) (y.2 i) ((extensionIndex c e).symm (uIdx c e j)) = y.1 i j
      rw [← extensionIndex_inl, Equiv.symm_apply_apply]
      rfl
    · funext i k
      change Sum.elim (fun j => y.1 i j) (y.2 i) ((extensionIndex c e).symm (vIdx c e k)) = y.2 i k
      rw [← extensionIndex_inr, Equiv.symm_apply_apply]
      rfl

theorem extensionSplit_apply (z : Amb (c + e)) :
    extensionSplit c e z = (extensionU c e z, extensionV c e z) := rfl

@[simp] theorem extensionU_extensionSplit_symm (u : Amb c) (v : ExtraCoordinates e) :
    extensionU c e ((extensionSplit c e).symm (u, v)) = u :=
  congrArg Prod.fst ((extensionSplit c e).apply_symm_apply (u, v))

@[simp] theorem extensionV_extensionSplit_symm (u : Amb c) (v : ExtraCoordinates e) :
    extensionV c e ((extensionSplit c e).symm (u, v)) = v :=
  congrArg Prod.snd ((extensionSplit c e).apply_symm_apply (u, v))

theorem extensionU_radialProduct_of_extensionV_eq_zero {z : Amb (c + e)}
    (hV : extensionV c e z = 0) :
    extensionU c e (radialProduct z) = radialProduct (extensionU c e z) := by
  ext i j
  simp [radialProduct, norm_extensionU_eq_of_extensionV_eq_zero hV i]

private theorem jn_extensionU_of_extensionV_eq_zero {z : Amb (c + e)} (hV : extensionV c e z = 0) :
    jn (extensionU c e z) = jn z := by
  simp [jn, norm_extensionU_eq_of_extensionV_eq_zero hV]

private def joinToBase (m e : ℕ) : (ℝ × Tgt m e) →L[ℝ] (ℝ × Tgt m 0) where
  toFun y := (y.1, y.2.1, y.2.2.1, 0)
  map_add' := by intros; exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by simp)))
  map_smul' := by intros; exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by simp)))
  cont := by fun_prop

private def joinToV (m e : ℕ) : (ℝ × Tgt m e) →L[ℝ] ExtraCoordinates e where
  toFun y := y.2.2.2
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  cont := by fun_prop

private theorem joinToBase_smoothJoinMap {f : Amb c → Crd m 0} {z : Amb (c + e)}
    (hV : extensionV c e z = 0) :
    joinToBase m e (jn z, smoothJoinMap (extendedMap f) z) =
      (jn (extensionU c e z), smoothJoinMap f (extensionU c e z)) := by
  have hrad := extensionU_radialProduct_of_extensionV_eq_zero hV
  have hnorm := norm_extensionU_eq_of_extensionV_eq_zero hV
  apply Prod.ext (jn_extensionU_of_extensionV_eq_zero hV).symm
  apply Prod.ext
  · simp [joinToBase, smoothJoinMap, hnorm]
  · apply Prod.ext
    · simp [joinToBase, smoothJoinMap, extendedMap, hnorm, hrad]
    · exact Subsingleton.elim _ _

/-- At a zero of the joined extension, all extra coordinates vanish. -/
theorem extensionV_eq_zero_of_smoothJoinMap_eq_zero {f : Amb c → Crd m 0} {z : Amb (c + e)}
    (hJ : jn z = 1) (hzero : smoothJoinMap (extendedMap f) z = 0) :
    extensionV c e z = 0 := by
  have h₀ : ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 = 0 := congrArg Prod.fst hzero
  have hn₀ : ‖z 0‖ ≠ 0 := by
    intro hi
    unfold jn at hJ
    rw [hi] at hJ h₀
    linarith
  have hn₁ : ‖z 1‖ ≠ 0 := by
    intro hi
    unfold jn at hJ
    rw [hi] at hJ h₀
    linarith
  have hne : ∀ i : Fin 2, ‖z i‖ ≠ 0 := (Fin.forall_fin_two).mpr ⟨hn₀, hn₁⟩
  have hz : (‖z 0‖ * ‖z 1‖) • extensionV c e (radialProduct z) = 0 :=
    congrArg (fun y : Tgt m e => y.2.2) hzero
  have hV : extensionV c e (radialProduct z) = 0 :=
    (smul_eq_zero.mp hz).resolve_left (mul_ne_zero (hne 0) (hne 1))
  funext i k
  have hk := congrFun (congrFun hV i) k
  simpa [radialProduct, inv_ne_zero (hne i)] using hk

/-- The zero set of the joined extension projects to the zero set of the original joined map. -/
theorem smoothJoinMap_eq_zero_of_extended_eq_zero {f : Amb c → Crd m 0} {z : Amb (c + e)}
    (hJ : jn z = 1) (hz : smoothJoinMap (extendedMap f) z = 0) :
    jn (extensionU c e z) = 1 ∧ smoothJoinMap f (extensionU c e z) = 0 := by
  have hv := extensionV_eq_zero_of_smoothJoinMap_eq_zero hJ hz
  have h := congrArg Prod.snd (joinToBase_smoothJoinMap (f := f) hv)
  refine ⟨(jn_extensionU_of_extensionV_eq_zero hv).trans hJ, h.symm.trans ?_⟩
  simp [joinToBase, hz]

private abbrev jointMap (f : Amb c → Crd m e) (z : Amb c) : ℝ × Tgt m e :=
  (jn z, smoothJoinMap f z)

private theorem differentiableAt_jointMap {f : Amb c → Crd m e} (hf : ContDiff ℝ ∞ f)
    {z : Amb c} (hz₀ : z 0 ≠ 0) (hz₁ : z 1 ≠ 0) : DifferentiableAt ℝ (jointMap f) z :=
  differentiable_jn.differentiableAt.prodMk
    ((contDiffAt_smoothJoinMap hf hz₀ hz₁).differentiableAt (by simp))

private def weightedExtensionV (z : Amb (c + e)) : Amb (c + e) →L[ℝ] ExtraCoordinates e :=
  ContinuousLinearMap.pi fun i => ‖z (Equiv.swap 0 1 i)‖ •
    ((ContinuousLinearMap.proj i).comp (extensionV c e))

private theorem weightedExtensionV_apply (z w : Amb (c + e)) (i : Fin 2) :
    weightedExtensionV z w i = ‖z (Equiv.swap 0 1 i)‖ • extensionV c e w i := rfl

private theorem smoothJoinMap_extended_V {f : Amb c → Crd m 0} {z : Amb (c + e)}
    (hz₀ : z 0 ≠ 0) (hz₁ : z 1 ≠ 0) (i : Fin 2) :
    (smoothJoinMap (extendedMap f) z).2.2 i = weightedExtensionV z z i := by
  funext k
  have h₀ : ‖z 0‖ ≠ 0 := norm_ne_zero_iff.mpr hz₀
  have h₁ : ‖z 1‖ ≠ 0 := norm_ne_zero_iff.mpr hz₁
  fin_cases i <;>
    simp [smoothJoinMap, extendedMap, weightedExtensionV_apply, radialProduct] <;> field_simp

private theorem hasFDerivAt_extended_V {f : Amb c → Crd m 0} {z : Amb (c + e)}
    (hz₀ : z 0 ≠ 0) (hz₁ : z 1 ≠ 0) (hv : extensionV c e z = 0) :
    HasFDerivAt (joinToV m e ∘ jointMap (extendedMap f)) (weightedExtensionV z) z := by
  have hn₀ : ∀ᶠ x : Amb (c + e) in 𝓝 z, x 0 ≠ 0 :=
    ((isClosed_eq (continuous_apply 0) continuous_const).isOpen_compl).mem_nhds hz₀
  have hn₁ : ∀ᶠ x : Amb (c + e) in 𝓝 z, x 1 ≠ 0 :=
    ((isClosed_eq (continuous_apply 1) continuous_const).isOpen_compl).mem_nhds hz₁
  have hEq : (joinToV m e ∘ jointMap (extendedMap f)) =ᶠ[𝓝 z]
      fun w => weightedExtensionV w w := by
    filter_upwards [hn₀, hn₁] with w hw₀ hw₁
    exact funext (smoothJoinMap_extended_V hw₀ hw₁)
  apply hEq.hasFDerivAt_iff.mpr
  apply hasFDerivAt_pi''
  intro i
  let vi : Amb (c + e) →L[ℝ] (Fin e → ℝ) := (ContinuousLinearMap.proj i).comp (extensionV c e)
  have hni : z (Equiv.swap 0 1 i) ≠ 0 :=
    (Fin.forall_fin_two (p := fun j => z j ≠ 0)).mpr ⟨hz₀, hz₁⟩ _
  have hdiff : ContDiffAt ℝ 1 (fun w : Amb (c + e) => w (Equiv.swap 0 1 i)) z :=
    (contDiff_apply ℝ _ (Equiv.swap 0 1 i)).contDiffAt
  have hd : DifferentiableAt ℝ (fun w : Amb (c + e) => ‖w (Equiv.swap 0 1 i)‖) z :=
    (hdiff.norm ℝ hni).differentiableAt one_ne_zero
  have hvi : vi z = 0 := congrFun hv i
  have h := hd.hasFDerivAt.smul vi.hasFDerivAt
  rw [hvi, ContinuousLinearMap.smulRight_zero, add_zero] at h
  exact h

private theorem weightedExtensionV_surjective {z : Amb (c + e)} (hz₀ : z 0 ≠ 0) (hz₁ : z 1 ≠ 0) :
    Surjective (weightedExtensionV z) := by
  intro y
  let v : ExtraCoordinates e := fun i => ‖z (Equiv.swap 0 1 i)‖⁻¹ • y i
  refine ⟨(extensionSplit c e).symm (0, v), ?_⟩
  funext i
  have hn : ‖z (Equiv.swap 0 1 i)‖ ≠ 0 := norm_ne_zero_iff.mpr
    ((Fin.forall_fin_two (p := fun j => z j ≠ 0)).mpr ⟨hz₀, hz₁⟩ _)
  rw [weightedExtensionV_apply, extensionV_extensionSplit_symm]
  change ‖z (Equiv.swap 0 1 i)‖ • (‖z (Equiv.swap 0 1 i)‖⁻¹ • y i) = y i
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- The extended join retains transversality. On the subspace `V₂ = 0` the first components are
the original joined map and the `V₂` derivative vanishes. In the remaining directions the
`V₂` derivative is the coordinate projection multiplied by nonzero sphere-factor radii. -/
theorem surjective_fderiv_extended_join {f : Amb c → Crd m 0} (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ u, jn u = 1 → smoothJoinMap f u = 0 →
      Surjective (fderiv ℝ (fun w => (jn w, smoothJoinMap f w)) u))
    {z : Amb (c + e)} (hz : jn z = 1) (hzero : smoothJoinMap (extendedMap f) z = 0) :
    Surjective (fderiv ℝ (fun w => (jn w, smoothJoinMap (extendedMap f) w)) z) := by
  have hV := extensionV_eq_zero_of_smoothJoinMap_eq_zero hz hzero
  obtain ⟨hu, hu₀⟩ := smoothJoinMap_eq_zero_of_extended_eq_zero hz hzero
  have hW : ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 = 0 := congrArg Prod.fst hzero
  have hz₀ : z 0 ≠ 0 := by intro h; simp [jn, h] at hz hW; simp [hW] at hz
  have hz₁ : z 1 ≠ 0 := by intro h; simp [jn, h] at hz hW; simp [hW] at hz
  let I : Amb c →L[ℝ] Amb (c + e) :=
    (extensionSplit c e).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
  have hI (u : Amb c) : I u = (extensionSplit c e).symm (u, 0) := rfl
  have hIz : I (extensionU c e z) = z := by
    rw [hI, ← hV, ← extensionSplit_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hE := differentiableAt_jointMap (contDiff_extendedMap hf) hz₀ hz₁ |>.hasFDerivAt
  let L := fderiv ℝ (jointMap (extendedMap (e := e) f)) z
  have hU : (joinToBase m e).comp (L.comp I) = fderiv ℝ (jointMap f) (extensionU c e z) := by
    have ha : HasFDerivAt (jointMap (extendedMap f)) L (I (extensionU c e z)) := by
      rw [hIz]
      exact hE
    have h := (joinToBase m e).hasFDerivAt.comp _ (ha.comp _ I.hasFDerivAt)
    have hEq : (joinToBase m e) ∘ jointMap (extendedMap f) ∘ I = jointMap f := by
      funext u
      change joinToBase m e (jointMap (extendedMap f) (I u)) = jointMap f u
      rw [hI]
      rw [joinToBase_smoothJoinMap (extensionV_extensionSplit_symm u 0), extensionU_extensionSplit_symm]
    rw [hEq] at h
    exact h.fderiv.symm
  have hL : (joinToV m e).comp L = weightedExtensionV z :=
    ((joinToV m e).hasFDerivAt.comp _ hE).unique (hasFDerivAt_extended_V hz₀ hz₁ hV)
  have hLV (w : Amb (c + e)) : joinToV m e (L w) = weightedExtensionV z w :=
    DFunLike.congr_fun hL w
  have hLU (u : Amb c) : joinToBase m e (L (I u)) = fderiv ℝ (jointMap f) (extensionU c e z) u :=
    DFunLike.congr_fun hU u
  intro y
  obtain ⟨w, hw⟩ := weightedExtensionV_surjective hz₀ hz₁ (joinToV m e y)
  obtain ⟨u, hu'⟩ := hreg _ hu hu₀ (joinToBase m e (y - L w))
  refine ⟨w + I u, ?_⟩
  change L (w + I u) = y
  have hbase : joinToBase m e (L (w + I u)) = joinToBase m e y := by
    rw [map_add, map_add, hLU, hu', map_sub]
    abel
  have hextra : joinToV m e (L (w + I u)) = joinToV m e y := by
    rw [hLV, map_add, hw, hI]
    have h : weightedExtensionV z ((extensionSplit c e).symm (u, 0)) = 0 := by
      funext i
      rw [weightedExtensionV_apply, extensionV_extensionSplit_symm, Pi.zero_apply, smul_zero]
    rw [h, add_zero]
  have h₁ := congrArg (fun p : ℝ × Tgt m 0 => p.1) hbase
  have h₂ := congrArg (fun p : ℝ × Tgt m 0 => p.2.1) hbase
  have h₃ := congrArg (fun p : ℝ × Tgt m 0 => p.2.2.1) hbase
  exact Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ hextra))

/-- Extending the product map preserves avoidance of the join skeleton, since the ordering
coordinates at any possible zero are the first coordinates of the original product. -/
theorem extended_join_ne_zero_on_joinSkeleton {f : Amb c → Crd m 0}
    (h : ∀ z ∈ joinSkeleton c, smoothJoinMap f z ≠ 0) :
    ∀ z ∈ joinSkeleton (c + e), smoothJoinMap (extendedMap f) z ≠ 0 := by
  intro z hz hzero
  obtain ⟨hjn, hbase⟩ := smoothJoinMap_eq_zero_of_extended_eq_zero hz.1 hzero
  refine h (extensionU c e z) ⟨hjn, ?_⟩ hbase
  simpa only [extensionU_apply, uIdx_zero] using hz.2

private def cutoffSource (f : Amb c → Crd m 0) (z : Amb c) : Crd m 0 :=
  (cutoffJoinMap (smoothJoinMap f) z).2

/-- The smooth extension of (6.3). The cutoff removes the normalization singularities near
zero projections, and is identically one near points with both projected norms equal to one. -/
@[no_expose] def smoothExtendedMap (f : Amb c → Crd m 0) (z : Amb (c + e)) : Crd m e :=
  extendedMap (cutoffSource f) z

/-- Away from the cutoff region the smooth extension is exactly the radial formula (6.3). -/
theorem smoothExtendedMap_eq_radial_of_one_third_le (f : Amb c → Crd m 0) {z : Amb (c + e)}
    (h₀ : 1 / 3 ≤ ‖extensionU c e z 0‖ ^ 2) (h₁ : 1 / 3 ≤ ‖extensionU c e z 1‖ ^ 2) :
    smoothExtendedMap f z = ((‖extensionU c e z 0‖ * ‖extensionU c e z 1‖) •
      (f (radialProduct (extensionU c e z))).1, extensionV c e z) := by
  unfold smoothExtendedMap extendedMap cutoffSource
  rw [cutoffJoinMap_eq_of_one_third_le h₀ h₁]
  rfl

private theorem cutoffSource_eq_of_sphereConstraints (f : Amb c → Crd m 0) {z : Amb c}
    (hz : sphereConstraints c z = 0) : cutoffSource f z = f z := by
  obtain ⟨h₀, h₁⟩ := (sphereConstraints_eq_zero_iff z).mp hz
  have hr : radialProduct z = z := by
    funext i
    have hi := (Fin.forall_fin_two (p := fun j => ‖z j‖ = 1)).mpr ⟨h₀, h₁⟩ i
    simp [radialProduct, hi]
  unfold cutoffSource
  rw [cutoffJoinMap_eq_of_one_third_le (by rw [h₀]; norm_num) (by rw [h₁]; norm_num)]
  simp [smoothJoinMap, h₀, h₁, hr]

private theorem smoothJoinMap_cutoffSource (f : Amb c → Crd m 0) :
    smoothJoinMap (cutoffSource f) = smoothJoinMap f := by
  funext z
  by_cases h₀ : z 0 = 0
  · simp [smoothJoinMap, h₀]
  by_cases h₁ : z 1 = 0
  · simp [smoothJoinMap, h₁]
  have hc : sphereConstraints c (radialProduct z) = 0 := by
    rw [radialProduct_eq_pointsAmbient h₀ h₁, sphereConstraints_pointsAmbient]
  simp only [smoothJoinMap, cutoffSource_eq_of_sphereConstraints f hc]

private theorem contDiff_cutoffSource {f : Amb c → Crd m 0} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cutoffSource f) := by
  have hfst : ContDiff ℝ ∞ (fun z : Amb c => (smoothJoinMap f z).1) :=
    ((contDiff_norm_sq ℝ).comp (contDiff_apply ℝ _ 0)).sub
      ((contDiff_norm_sq ℝ).comp (contDiff_apply ℝ _ 1))
  exact (contDiff_cutoffJoinMap hfst fun _ h₀ h₁ => (contDiffAt_smoothJoinMap hf h₀ h₁).snd).snd

theorem contDiff_smoothExtendedMap {f : Amb c → Crd m 0} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (smoothExtendedMap (e := e) f) :=
  contDiff_extendedMap (contDiff_cutoffSource hf)

theorem equivariant_smoothExtendedMap {f : Amb c → Crd m 0} (hf : Continuous f)
    (he : (dihedralCrdAct c m 0).Equivariant (fun p : ℝ × Amb c => f p.2)) :
    (dihedralCrdAct (c + e) m e).Equivariant
      (fun p : ℝ × Amb (c + e) => smoothExtendedMap f p.2) := by
  have hj : (dihedralAct c m 0).Equivariant (fun p : ℝ × Amb c => smoothJoinMap f p.2) := by
    rw [← joinMap_productMaps]
    exact joinMap_equivariant fun _ => isD4Map_productMaps hf he
  have hcut := cutoffJoinMap_equivariant hj
  exact equivariant_extendedMap ⟨fun t z => congrArg Prod.snd (hcut.map_A₀ t z),
    fun t z => congrArg Prod.snd (hcut.map_A₁ t z), fun t z => congrArg Prod.snd (hcut.map_Aτ t z)⟩

/-- The diagonal sign constraint is preserved by the normalized extension and the nonnegative
cutoff. -/
theorem isShielded_smoothExtendedMap {f : Amb c → Crd m 0} (hf : IsShielded (productMapF f)) :
    IsShielded (productMapF (smoothExtendedMap (e := e) f)) := by
  intro x hx l
  let z : Amb c := extensionU c e (pointsAmbient x)
  have hd : z 1 = z 0 := by
    ext j
    simp [z, pointsAmbient, hx]
  change 0 ≤ walsh (invW ((cutoffSource f z).1 l)) (walshSet 2)
  rw [walsh_invW]
  obtain ⟨a, ha, haeq⟩ := cutoffJoinMap_snd_eq_nonneg_smul (smoothJoinMap f) z
  change cutoffSource f z = a • (smoothJoinMap f z).2 at haeq
  rw [haeq]
  by_cases hz : z 0 = 0
  · simp [smoothJoinMap, hz]
  have hz₁ : z 1 ≠ 0 := hd.symm ▸ hz
  have hp : ptOf z 1 = ptOf z 0 := by simp [ptOf, hd]
  have hh := hf (ptOf z) hp l
  change 0 ≤ walsh (invW ((f (pointsAmbient (ptOf z))).1 l)) (walshSet 2) at hh
  rw [walsh_invW] at hh
  simpa [smoothJoinMap, radialProduct_eq_pointsAmbient hz hz₁, smul_eq_mul] using
    mul_nonneg ha (mul_nonneg (mul_nonneg (norm_nonneg (z 0)) (norm_nonneg (z 1))) hh)

theorem smoothExtended_join_ne_zero_on_joinSkeleton {f : Amb c → Crd m 0}
    (h : ∀ z ∈ joinSkeleton c, smoothJoinMap f z ≠ 0) :
    ∀ z ∈ joinSkeleton (c + e), smoothJoinMap (smoothExtendedMap f) z ≠ 0 := by
  exact extended_join_ne_zero_on_joinSkeleton (f := cutoffSource f) (by simpa only [smoothJoinMap_cutoffSource])

theorem surjective_fderiv_smoothExtended_join {f : Amb c → Crd m 0} (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ u, jn u = 1 → smoothJoinMap f u = 0 →
      Surjective (fderiv ℝ (fun w => (jn w, smoothJoinMap f w)) u))
    {z : Amb (c + e)} (hz : jn z = 1) (hzero : smoothJoinMap (smoothExtendedMap f) z = 0) :
    Surjective (fderiv ℝ (fun w => (jn w, smoothJoinMap (smoothExtendedMap f) w)) z) := by
  exact surjective_fderiv_extended_join (contDiff_cutoffSource hf)
    (by simpa only [smoothJoinMap_cutoffSource]) hz hzero

/-- The same derivative in the level-zero convention, with the scalar sphere equation `jn - 1`. -/
theorem surjective_fderiv_smoothExtended_join_sub_one {f : Amb c → Crd m 0} (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ u, jn u = 1 → smoothJoinMap f u = 0 →
      Surjective (fderiv ℝ (fun w => (jn w, smoothJoinMap f w)) u))
    {z : Amb (c + e)} (hz : jn z = 1) (hzero : smoothJoinMap (smoothExtendedMap f) z = 0) :
    Surjective (fderiv ℝ (fun w => (jn w - 1, smoothJoinMap (smoothExtendedMap f) w)) z) := by
  have hW : ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 = 0 := congrArg Prod.fst hzero
  have hz₀ : z 0 ≠ 0 := by intro h; simp [jn, h] at hz hW; simp [hW] at hz
  have hz₁ : z 1 ≠ 0 := by intro h; simp [jn, h] at hz hW; simp [hW] at hz
  have hdiff := differentiableAt_jointMap (contDiff_smoothExtendedMap hf) hz₀ hz₁
  have heq : (fun w : Amb (c + e) => (jn w - 1, smoothJoinMap (smoothExtendedMap f) w)) =
      (fun w => jointMap (smoothExtendedMap f) w - (1, 0)) := by
    funext w
    exact Prod.ext rfl (by change _ = _ - 0; rw [sub_zero])
  rw [heq, (hdiff.hasFDerivAt.sub_const (1, 0)).fderiv]
  exact surjective_fderiv_smoothExtended_join hf hreg hz hzero

/-- The extended map has no zeros on the diagonal when the original joined map avoids the
join skeleton. -/
theorem smoothExtended_notMem_zeroSet_of_diag {f : Amb c → Crd m 0} (hf : ContDiff ℝ ∞ f)
    (he : (dihedralCrdAct c m 0).Equivariant (fun p : ℝ × Amb c => f p.2))
    (hs : ∀ z ∈ joinSkeleton c, smoothJoinMap f z ≠ 0) (x : Pt (c + e)) (hx : x 1 = x 0) :
    x ∉ zeroSet (productMapF (smoothExtendedMap f)) (productMapG (smoothExtendedMap f)) := by
  have hD := isD4Map_productMaps (contDiff_smoothExtendedMap (e := e) hf).continuous
    (equivariant_smoothExtendedMap hf.continuous he)
  exact notMem_zeroSet_of_joinSkeleton hD.sum_eq_zero
    (by simpa only [joinMap_productMaps] using smoothExtended_join_ne_zero_on_joinSkeleton (e := e) hs) x hx

end TransversalEquipartitions
