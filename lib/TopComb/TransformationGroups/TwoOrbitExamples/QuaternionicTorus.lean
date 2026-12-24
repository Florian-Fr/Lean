module

public import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicGluing
public import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicRealization
public import TopComb.TransformationGroups.UnitaryOverDiskChernTorus

/-!
# The fixed set of the diagonal torus of `Sp(n - 1)`

The quaternionic case of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), Example V.5.2 (p. 252). Let `W` be an `Sp(n)`-space over `D⁵`, `n = m + 2`, with
orbit types `Sp(n)/Sp(n - 1)` over `S⁴` and `Sp(n)/Sp(n - 2)` over the interior, and let `T` be the
torus of the diagonal matrices `diag(1, z₂, …, z_n)`, `z_i ∈ S¹ ⊆ ℂ ⊆ ℍ`, in `Sp(n - 1)`.

* `TopComb.mem_fixedPoints_quatTorus_iff`: `W^T` is the set of points with isotropy group
  `Sp(n - 1)`; these lie over `S⁴`.
* `TopComb.finite_range_comap_stabilizer_quat`: `T` has finitely many isotropy groups on `W`.
* `TopComb.fixedSolidQuatTori`: `W^T` is glued from two copies of `D⁴ × S³` by the clutching
  function of the singular bundle.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric Topology Quaternion TopComb.Cech

namespace TopComb

variable {m : ℕ}

/-! ### The torus `T` -/

/-- The inclusion of the circle group in the unit quaternions. -/
def circleToQuat : Circle →* QuatSphere where
  toFun z := ⟨((z : ℂ) : ℍ[ℝ]), mem_sphere_zero_iff_norm.2 (by
    have h : ‖(((z : ℂ) : ℍ[ℝ]))‖ * ‖(((z : ℂ) : ℍ[ℝ]))‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      have hz := Circle.normSq_coe z
      rw [Complex.normSq_apply] at hz
      simp
      linarith
    exact (mul_self_eq_one_iff.1 h).resolve_right fun h => by
      linarith [norm_nonneg (((z : ℂ) : ℍ[ℝ]))])⟩
  map_one' := Subtype.ext Quaternion.coeComplex_one
  map_mul' z w := Subtype.ext (Quaternion.coeComplex_mul z w)

theorem coe_circleToQuat (z : Circle) : (circleToQuat z : ℍ[ℝ]) = ((z : ℂ) : ℍ[ℝ]) :=
  rfl

theorem continuous_circleToQuat : Continuous circleToQuat :=
  ((Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional).comp
    continuous_subtype_val).subtype_mk _

theorem circleToQuat_injective : Function.Injective circleToQuat := fun z w h => by
  have h1 : ((z : ℂ) : ℍ[ℝ]) = ((w : ℂ) : ℍ[ℝ]) := congrArg Subtype.val h
  refine Subtype.ext (Complex.ext ?_ ?_)
  · exact congrArg (fun q : ℍ[ℝ] => q.re) h1
  · exact congrArg (fun q : ℍ[ℝ] => q.imI) h1

/-- The diagonal matrix with entries in the unit quaternions, as an element of `Sp(n)`. -/
def quatDiagonal : (Fin 2 ⊕ Fin m → QuatSphere) →* QuatUnitary (Fin 2 ⊕ Fin m) where
  toFun q := ⟨diagonal fun i => (q i : ℍ[ℝ]), by
    have hq (i) : Quaternion.normSq (q i : ℍ[ℝ]) = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.1 (q i).2, one_mul]
    rw [Unitary.mem_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    constructor <;>
    · convert diagonal_one with i
      simp [Quaternion.star_mul_self, Quaternion.self_mul_star, hq]⟩
  map_one' := Subtype.ext diagonal_one
  map_mul' p q := Subtype.ext (diagonal_mul_diagonal _ _).symm

theorem continuous_quatDiagonal : Continuous (quatDiagonal (m := m)) :=
  Continuous.subtype_mk (Continuous.matrix_diagonal (continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i))) _

theorem quatDiagonal_mem_quatVecStab_iff (q : Fin 2 ⊕ Fin m → QuatSphere)
    (v : Fin 2 ⊕ Fin m → ℍ[ℝ]) :
    quatDiagonal q ∈ quatVecStab v ↔ ∀ i, v i ≠ 0 → q i = 1 := by
  rw [mem_quatVecStab, funext_iff]
  refine forall_congr' fun i => ?_
  change (Matrix.diagonal (fun i => (q i : ℍ[ℝ])) *ᵥ v) i = v i ↔ _
  rw [mulVec_diagonal]
  constructor
  · intro h hv
    exact Subtype.ext (mul_right_cancel₀ hv (h.trans (one_mul _).symm))
  · intro h
    by_cases hv : v i = 0
    · rw [hv, mul_zero]
    · rw [h hv]
      exact one_mul _

variable (m) in
/-- **The torus `T ⊆ Sp(n - 1)`** of the matrices `diag(1, z₂, …, z_n)`, `z_i ∈ S¹`, as a
homomorphism `(S¹)ⁿ⁻¹ → Sp(n)`, `n = m + 2`. -/
def quatTorusHom : (Fin (m + 1) → Circle) →* QuatUnitary (Fin 2 ⊕ Fin m) where
  toFun t := quatDiagonal fun i => circleToQuat (torusEntry t i)
  map_one' := by
    rw [← map_one quatDiagonal]
    congr 1
    funext i
    rcases i with i | j
    · fin_cases i <;> simp [torusEntry]
    · simp [torusEntry]
  map_mul' s t := by
    rw [← map_mul]
    congr 1
    funext i
    rcases i with i | j
    · fin_cases i <;> simp [torusEntry]
    · simp [torusEntry]

theorem continuous_quatTorusHom : Continuous (quatTorusHom m) := by
  refine continuous_quatDiagonal.comp (continuous_pi fun i => continuous_circleToQuat.comp ?_)
  rcases i with i | j
  · fin_cases i
    · exact continuous_const
    · exact continuous_apply 0
  · exact continuous_apply j.succ

variable (m) in
/-- **The torus `T` of the matrices `diag(1, z₂, …, z_n)`**, `z_i ∈ S¹`, as a subgroup of
`Sp(n)`. -/
def quatTorus : Subgroup (QuatUnitary (Fin 2 ⊕ Fin m)) := (quatTorusHom m).range

theorem quatTorusHom_mem_iff (t : Fin (m + 1) → Circle) (v : Fin 2 ⊕ Fin m → ℍ[ℝ]) :
    quatTorusHom m t ∈ quatVecStab v ↔ ∀ i, v i ≠ 0 → torusEntry t i = 1 :=
  (quatDiagonal_mem_quatVecStab_iff _ v).trans <| forall_congr' fun i => imp_congr_right fun _ =>
    ⟨fun h => circleToQuat_injective (h.trans (map_one _).symm), fun h => by rw [h, map_one]⟩

theorem quatTorus_le_stabOne : quatTorus m ≤ quatStabOne m := by
  rintro _ ⟨t, rfl⟩
  refine (quatTorusHom_mem_iff t _).2 fun i hi => ?_
  obtain rfl : i = Sum.inl 0 := by
    by_contra h
    exact hi (by simp [h])
  rfl

/-- **Vectors fixed by `T` lie in `e₀ ℍ`.** -/
theorem eq_single_of_quatTorus_le {v : Fin 2 ⊕ Fin m → ℍ[ℝ]} (h : quatTorus m ≤ quatVecStab v) :
    v = Pi.single (Sum.inl 0) (v (Sum.inl 0)) := by
  have key : ∀ i, i ≠ Sum.inl 0 → v i = 0 := fun i hi => by
    by_contra hv
    have h1 := (quatTorusHom_mem_iff (fun _ => -1) v).1 (h ⟨_, rfl⟩) i hv
    have h2 : torusEntry (m := m) (fun _ => -1) i = -1 := by
      rcases i with i | j
      · fin_cases i
        · exact absurd rfl hi
        · rfl
      · rfl
    rw [h2] at h1
    have h3 : (-1 : ℂ) = 1 := by simpa using congrArg Subtype.val h1
    norm_num at h3
  funext i
  by_cases hi : i = Sum.inl 0
  · subst hi; simp
  · simp [hi, key i hi]

theorem quatUnitary_mulVec_ne_zero (c : QuatUnitary (Fin 2 ⊕ Fin m)) (k : Fin 2 ⊕ Fin m) :
    c.1 *ᵥ quatVec k ≠ 0 := fun h => by
  have h1 := c.inv_mulVec (quatVec k)
  rw [h, mulVec_zero] at h1
  simpa using (congrFun h1 k).symm

/-- **The isotropy groups containing `T`**: a conjugate of `Sp(n - 1)` that contains `T` is
`Sp(n - 1)`. -/
theorem eq_quatStabOne_of_torus_le {c : QuatUnitary (Fin 2 ⊕ Fin m)}
    (h : quatTorus m ≤ (quatStabOne m).map (MulAut.conj c).toMonoidHom) :
    (quatStabOne m).map (MulAut.conj c).toMonoidHom = quatStabOne m := by
  rw [quatStabOne, quatVecStab_map_conj] at h ⊢
  have h1 := eq_single_of_quatTorus_le h
  rw [h1]
  refine quatVecStab_single fun h0 => ?_
  rw [h0, Pi.single_zero] at h1
  exact quatUnitary_mulVec_ne_zero c _ h1

/-- **No conjugate of `Sp(n - 2)` contains `T`.** -/
theorem not_quatTorus_le_stabTwo (c : QuatUnitary (Fin 2 ⊕ Fin m)) :
    ¬ quatTorus m ≤ (quatStabTwo m).map (MulAut.conj c).toMonoidHom := by
  intro h
  have hle (j : Fin 2) : quatTorus m ≤ quatVecStab (c.1 *ᵥ quatVec (Sum.inl j)) := by
    rw [← quatVecStab_map_conj]
    refine h.trans (Subgroup.map_mono ?_)
    fin_cases j
    · exact inf_le_left
    · exact inf_le_right
  have h0 := eq_single_of_quatTorus_le (hle 0)
  have h1 := eq_single_of_quatTorus_le (hle 1)
  set a := (c.1 *ᵥ quatVec (Sum.inl 0)) (Sum.inl 0)
  set b := (c.1 *ᵥ quatVec (Sum.inl 1)) (Sum.inl 0)
  have ha : a ≠ 0 := fun ha => quatUnitary_mulVec_ne_zero c (Sum.inl 0) (by
    rw [h0, ha, Pi.single_zero])
  -- `c e₁ = (c e₀) a⁻¹ b`, so that `e₁ = e₀ a⁻¹ b`
  have h2 : c.1 *ᵥ Pi.single (Sum.inl 0) (a⁻¹ * b) = c.1 *ᵥ quatVec (Sum.inl 1) := by
    rw [h1]
    funext i
    rw [mulVec_single_quat]
    have h3 : c.1 i (Sum.inl 0) = (Pi.single (Sum.inl 0) a : Fin 2 ⊕ Fin m → ℍ[ℝ]) i := by
      rw [← h0]
      exact (mulVec_single_one c.1 (Sum.inl 0) ▸ rfl)
    rw [h3, single_quat_apply, single_quat_apply, mul_assoc, mul_inv_cancel_left₀ ha]
  have h3 := congrArg ((c⁻¹).1 *ᵥ ·) h2
  simp only [QuatUnitary.inv_mulVec] at h3
  simpa using (congrFun h3 (Sum.inl 1)).symm

/-! ### The fixed set -/

section Fixed

variable {W : Type*} [TopologicalSpace W] [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) W]

/-- **The fixed set of `T`** (Bredon, *Introduction to Compact Transformation Groups*, p. 252): the
points fixed by `T` are the points with isotropy group `Sp(n - 1)`, and these lie over `S⁴`. -/
theorem mem_fixedPoints_quatTorus_iff (s : SpaceOver (quatDiskOrbitType m) W) (w : W) :
    w ∈ fixedPoints (quatTorus m) W ↔
      stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) w = quatStabOne m ∧
        ‖(s.proj w : WithLp 2 (ℍ[ℝ] × ℝ))‖ = 1 := by
  rw [mem_fixedPoints_iff_le]
  constructor
  · intro h
    have ht := s.orbitTypeOf_eq w
    rw [quatDiskOrbitType] at ht
    split_ifs at ht with hx
    · obtain ⟨c, hc⟩ := orbitType_mk_eq_mk_iff.1 ht.symm
      rw [← hc] at h ⊢
      exact ⟨eq_quatStabOne_of_torus_le h, hx⟩
    · obtain ⟨c, hc⟩ := orbitType_mk_eq_mk_iff.1 ht.symm
      rw [← hc] at h
      exact absurd h (not_quatTorus_le_stabTwo c)
  · rintro ⟨h, -⟩
    rw [h]
    exact quatTorus_le_stabOne

/-- **`T` has only finitely many isotropy groups on `W`**: the isotropy group of a point is given by
the equations `z_i = 1` for `i` in a set of indices. -/
theorem finite_range_comap_stabilizer_quat (s : SpaceOver (quatDiskOrbitType m) W) :
    (range fun w : W =>
      (stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) w).comap (quatTorusHom m)).Finite := by
  have hfin : (range fun S : Set (Fin 2 ⊕ Fin m) =>
      {t : Fin (m + 1) → Circle | ∀ i ∈ S, torusEntry t i = 1}).Finite := finite_range _
  refine (hfin.preimage SetLike.coe_injective.injOn).subset ?_
  rintro _ ⟨w, rfl⟩
  have ht := s.orbitTypeOf_eq w
  rw [quatDiskOrbitType] at ht
  split_ifs at ht
  · obtain ⟨c, hc⟩ := orbitType_mk_eq_mk_iff.1 ht.symm
    refine ⟨{i | (c.1 *ᵥ quatVec (Sum.inl 0)) i ≠ 0}, ?_⟩
    ext t
    change _ ↔ quatTorusHom m t ∈ stabilizer _ w
    rw [← hc, quatStabOne, quatVecStab_map_conj, quatTorusHom_mem_iff]
    rfl
  · obtain ⟨c, hc⟩ := orbitType_mk_eq_mk_iff.1 ht.symm
    refine ⟨{i | (c.1 *ᵥ quatVec (Sum.inl 0)) i ≠ 0 ∨ (c.1 *ᵥ quatVec (Sum.inl 1)) i ≠ 0}, ?_⟩
    ext t
    change _ ↔ quatTorusHom m t ∈ stabilizer _ w
    rw [← hc, quatStabTwo, Subgroup.map_inf _ _ _ (MulAut.conj c).injective,
      quatVecStab_map_conj, quatVecStab_map_conj, Subgroup.mem_inf,
      quatTorusHom_mem_iff, quatTorusHom_mem_iff, ← forall_and]
    exact forall_congr' fun i => or_imp

end Fixed

/-! ### The fixed set as an `S³`-bundle over `S⁴` -/

section Bundle

variable {W : Type*} [TopologicalSpace W] [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) W]
  [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W] {s : SpaceOver (quatDiskOrbitType m) W}

omit [TopologicalSpace W] [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W] in
theorem quatU_smul_mem_fixedPoints {w : W}
    (hw : stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) w = quatStabOne m) (q : QuatSphere) :
    quatU (m := m) q • w ∈ fixedPoints (quatTorus m) W := by
  rw [mem_fixedPoints_iff_le, stabilizer_quatU_smul hw]
  exact quatTorus_le_stabOne

omit [TopologicalSpace W] [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W] in
theorem quatU_smul_injective {w : W}
    (hw : stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) w = quatStabOne m) {q q' : QuatSphere}
    (h : quatU (m := m) q • w = quatU (m := m) q' • w) : q = q' :=
  (existsUnique_quatU_smul hw (stabilizer_quatU_smul hw q') ⟨_, rfl⟩).unique h rfl

/-- The map `(z, q) ↦ diag(q, 1, …, 1) a(z)` of a section `a`. -/
def sectionQuatTorus (a : C(QuatBall, W))
    (ha : ∀ z, stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (a z) = quatStabOne m) :
    C(QuatBall × QuatSphere, fixedPoints (quatTorus m) W) :=
  ⟨fun p => ⟨quatU (m := m) p.2 • a p.1, quatU_smul_mem_fixedPoints (ha p.1) p.2⟩,
    ((continuous_quatU.comp continuous_snd).smul
      (a.continuous.comp continuous_fst)).subtype_mk _⟩

theorem injective_sectionQuatTorus {ε : ℝ} (hε : ε ^ 2 = 1) {a : C(QuatBall, W)}
    (ha : ∀ z, stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (a z) = quatStabOne m)
    (hp : ∀ z, (s.proj (a z) : WithLp 2 (ℍ[ℝ] × ℝ)) = quatHemiPoint ε z) :
    Function.Injective (sectionQuatTorus a ha) := by
  rintro ⟨z, q⟩ ⟨z', q'⟩ h
  have h1 : quatU (m := m) q • a z = quatU (m := m) q' • a z' := congrArg Subtype.val h
  have h2 := congrArg (fun w => (s.proj w : WithLp 2 (ℍ[ℝ] × ℝ))) h1
  simp only [s.proj_smul, hp] at h2
  obtain rfl := quatHemisphere_injective hε (Subtype.ext h2)
  rw [quatU_smul_injective (ha z) h1]

theorem mem_range_sectionQuatTorus {ε : ℝ} {a : C(QuatBall, W)}
    (ha : ∀ z, stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (a z) = quatStabOne m)
    (hp : ∀ z, (s.proj (a z) : WithLp 2 (ℍ[ℝ] × ℝ)) = quatHemiPoint ε z)
    (w : fixedPoints (quatTorus m) W) {z : QuatBall}
    (hz : (s.proj (w : W) : WithLp 2 (ℍ[ℝ] × ℝ)) = quatHemiPoint ε z) :
    w ∈ range (sectionQuatTorus a ha) := by
  have hw := ((mem_fixedPoints_quatTorus_iff s w).1 w.2).1
  obtain ⟨t, ht, -⟩ := existsUnique_quatU_smul (ha z) hw
    (s.mem_orbit_of_proj_eq (Subtype.ext ((hp z).trans hz.symm)))
  exact ⟨(z, t), Subtype.ext ht⟩

/-- **`W^T` is glued from two copies of `D⁴ × S³`** along the clutching function of the singular
bundle: it is the principal `S³`-bundle over `S⁴` associated with `σ` (Bredon, *Introduction to
Compact Transformation Groups*, p. 252). -/
def fixedSolidQuatTori {W : Type} [TopologicalSpace W]
    [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) W] [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W]
    [T2Space W] {s : SpaceOver (quatDiskOrbitType m) W}
    (c : QuatSections (s.singularPart diskFiveCollar)) :
    SolidQuatTori (fixedPoints (quatTorus m) W) c.clutching where
  up := sectionQuatTorus c.coeUp c.stabilizer_coeUp
  down := sectionQuatTorus c.coeDown c.stabilizer_coeDown
  injective_up := injective_sectionQuatTorus hemisphereSign_one _ c.proj_coeUp
  injective_down := injective_sectionQuatTorus hemisphereSign_neg_one _ c.proj_coeDown
  cover := by
    refine eq_univ_of_forall fun w => ?_
    have hw := ((mem_fixedPoints_quatTorus_iff s w).1 w.2).2
    have hs : (⟨(s.proj (w : W)).1, mem_sphere_zero_iff_norm.2 hw⟩ : SphereFour) ∈
        range (quatHemisphere hemisphereSign_one) ∪
          range (quatHemisphere hemisphereSign_neg_one) := by
      rw [range_quatHemisphere_union]
      exact mem_univ _
    rcases hs with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact .inl (mem_range_sectionQuatTorus _ c.proj_coeUp w (congrArg Subtype.val hz).symm)
    · exact .inr (mem_range_sectionQuatTorus _ c.proj_coeDown w (congrArg Subtype.val hz).symm)
  glue z q := by
    refine Subtype.ext ?_
    change quatU (m := m) q • c.coeDown (quatToBall z) =
      quatU (m := m) (q * c.clutching z) • c.coeUp (quatToBall z)
    rw [map_mul, mul_smul, c.clutching_smul_coeUp]
  inter p q h := by
    have h1 : quatU (m := m) p.2 • c.coeUp p.1 = quatU (m := m) q.2 • c.coeDown q.1 :=
      congrArg Subtype.val h
    have h2 := congrArg (fun w => (s.proj w : WithLp 2 (ℍ[ℝ] × ℝ))) h1
    simp only [s.proj_smul, c.proj_coeUp, c.proj_coeDown] at h2
    obtain ⟨u, hu, hpq⟩ := exists_quatSphere_of_hemisphere_eq
      (z := p.1) (w := q.1) (Subtype.ext h2)
    exact ⟨u, (hu.trans hpq).symm⟩

end Bundle

end TopComb
