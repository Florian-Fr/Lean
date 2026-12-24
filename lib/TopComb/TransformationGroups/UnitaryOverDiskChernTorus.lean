module

public import TopComb.TransformationGroups.UnitaryOverDiskChernGluing
public import TopComb.TransformationGroups.UnitaryOverDiskChernLinear
public import TopComb.Cech.FloydTorus

/-!
# The fixed set of the maximal torus of `U(n - 1)`

Example V.5.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 251–252. Let `W` be a `U(n)`-space over `D³` with orbit types `U(n)/U(n - 1)` over `S²`
and `U(n)/U(n - 2)` over the interior, and let `T` be the torus of the diagonal matrices
`diag(1, z₂, …, z_n)`, a maximal torus of `U(n - 1)`.

* `TopComb.mem_fixedPoints_unitaryTorus_iff`: `W^T` is the set of points with isotropy group
  `U(n - 1)`, the principal `S¹`-bundle over `S²` associated with the singular bundle `σ`.
* `TopComb.fixedSolidTori`: `W^T` is glued from two solid tori by the clutching function of `σ`.
* `TopComb.nonempty_cohomologyTwoEquiv_fixedPoints`: `Ȟ²(W^T; ℤ) ≅ ℤ/k`, `k = |c₁(σ)|`.
* `TopComb.natAbs_clutchingDegree_eq_one`: if `W` is an integral Čech cohomology sphere, then
  `c₁(σ) = ±1`. By Theorem III.10.2, `W^T` is an integral Čech cohomology sphere.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric Topology TopComb.Cech

namespace TopComb

variable {m : ℕ}

/-! ### The torus `T` -/

/-- The diagonal entries `(1, t₀, t₁, …, t_m)` of an element of `T`. -/
def torusEntry (t : Fin (m + 1) → Circle) : Fin 2 ⊕ Fin m → Circle :=
  Sum.elim ![1, t 0] fun j => t j.succ

variable (m) in
/-- **The torus `T ⊆ U(n - 1)`** of the matrices `diag(1, z₂, …, z_n)`, as a homomorphism
`(S¹)ⁿ⁻¹ → U(n)`, `n = m + 2`. -/
def torusU : (Fin (m + 1) → Circle) →* unitaryGroup (Fin 2 ⊕ Fin m) ℂ where
  toFun t := ⟨diagonal fun i => (torusEntry t i : ℂ), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    simp [Complex.mul_conj, Circle.normSq_coe]⟩
  map_one' := by
    refine Subtype.ext ?_
    change Matrix.diagonal (fun i => (torusEntry (m := m) 1 i : ℂ)) = 1
    rw [← diagonal_one]
    congr 1
    funext i
    rcases i with i | j
    · fin_cases i <;> simp [torusEntry]
    · simp [torusEntry]
  map_mul' s t := by
    refine Subtype.ext ?_
    change Matrix.diagonal (fun i => (torusEntry (s * t) i : ℂ)) =
      Matrix.diagonal (fun i => (torusEntry s i : ℂ)) *
        Matrix.diagonal (fun i => (torusEntry t i : ℂ))
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rcases i with i | j
    · fin_cases i <;> simp [torusEntry]
    · simp [torusEntry]

theorem torusU_val (t : Fin (m + 1) → Circle) :
    (torusU m t).val = diagonal fun i => (torusEntry t i : ℂ) :=
  rfl

theorem continuous_torusU : Continuous (torusU m) := by
  refine Continuous.subtype_mk (Continuous.matrix_diagonal (continuous_pi fun i => ?_)) _
  refine continuous_subtype_val.comp ?_
  rcases i with i | j
  · fin_cases i
    · exact continuous_const
    · exact continuous_apply 0
  · exact continuous_apply j.succ

variable (m) in
/-- **The torus `T` of the matrices `diag(1, z₂, …, z_n)`** as a subgroup of `U(n)`. -/
def unitaryTorus : Subgroup (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) := (torusU m).range

theorem torusU_mem_unitaryVecStab_iff (t : Fin (m + 1) → Circle) (v : Fin 2 ⊕ Fin m → ℂ) :
    torusU m t ∈ unitaryVecStab v ↔ ∀ i, v i ≠ 0 → torusEntry t i = 1 := by
  rw [mem_unitaryVecStab, torusU_val, funext_iff]
  refine forall_congr' fun i => ?_
  rw [mulVec_diagonal]
  constructor
  · intro h hv
    exact Subtype.ext (mul_right_cancel₀ hv (h.trans (one_mul _).symm))
  · intro h
    by_cases hv : v i = 0
    · rw [hv, mul_zero]
    · rw [h hv, Circle.coe_one, one_mul]

theorem unitaryTorus_le_stabOne : unitaryTorus m ≤ unitaryStabOne m := by
  rintro _ ⟨t, rfl⟩
  refine (torusU_mem_unitaryVecStab_iff t _).2 fun i hi => ?_
  obtain rfl : i = Sum.inl 0 := by
    by_contra h
    exact hi (by simp [h])
  rfl

/-- **Vectors fixed by `T` lie in `ℂ e₀`.** -/
theorem eq_smul_unitVec_of_torus_le {v : Fin 2 ⊕ Fin m → ℂ}
    (h : unitaryTorus m ≤ unitaryVecStab v) : v = v (Sum.inl 0) • unitVec (Sum.inl 0) := by
  have key : ∀ i, i ≠ Sum.inl 0 → v i = 0 := fun i hi => by
    by_contra hv
    have h1 := (torusU_mem_unitaryVecStab_iff (fun _ => -1) v).1 (h ⟨_, rfl⟩) i hv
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

theorem unitaryVecStab_smul_unitVec {a : ℂ} (ha : a ≠ 0) :
    unitaryVecStab (a • unitVec (Sum.inl 0)) = unitaryStabOne m := by
  ext A
  rw [unitaryStabOne, mem_unitaryVecStab, mem_unitaryVecStab, mulVec_smul]
  exact (smul_right_injective _ ha).eq_iff

/-- **The isotropy groups containing `T`**: a conjugate of `U(n - 1)` that contains `T` is
`U(n - 1)`. -/
theorem eq_stabOne_of_torus_le {c : unitaryGroup (Fin 2 ⊕ Fin m) ℂ}
    (h : unitaryTorus m ≤ (unitaryStabOne m).map (MulAut.conj c).toMonoidHom) :
    (unitaryStabOne m).map (MulAut.conj c).toMonoidHom = unitaryStabOne m := by
  rw [unitaryStabOne, unitaryVecStab_map_conj] at h ⊢
  have h1 := eq_smul_unitVec_of_torus_le h
  rw [h1]
  refine unitaryVecStab_smul_unitVec fun h0 => ?_
  rw [h0, zero_smul] at h1
  have h2 := (inv_mulVec_eq_iff c 0 (unitVec (Sum.inl 0))).2 h1.symm
  rw [mulVec_zero] at h2
  simpa using congrFun h2 (Sum.inl 0)

/-- **No conjugate of `U(n - 2)` contains `T`.** -/
theorem not_torus_le_stabTwo (c : unitaryGroup (Fin 2 ⊕ Fin m) ℂ) :
    ¬ unitaryTorus m ≤ (unitaryStabTwo m).map (MulAut.conj c).toMonoidHom := by
  intro h
  have hle (j : Fin 2) : unitaryTorus m ≤ unitaryVecStab (c.val *ᵥ unitVec (Sum.inl j)) := by
    rw [← unitaryVecStab_map_conj]
    refine h.trans (Subgroup.map_mono ?_)
    fin_cases j
    · exact inf_le_left
    · exact inf_le_right
  have h0 := eq_smul_unitVec_of_torus_le (hle 0)
  have h1 := eq_smul_unitVec_of_torus_le (hle 1)
  set a := (c.val *ᵥ unitVec (Sum.inl 0)) (Sum.inl 0)
  set b := (c.val *ᵥ unitVec (Sum.inl 1)) (Sum.inl 0)
  have h2 : (0 : Fin 2 ⊕ Fin m → ℂ) =
      c.val *ᵥ (b • unitVec (Sum.inl 0) - a • unitVec (Sum.inl 1)) := by
    rw [mulVec_sub, mulVec_smul, mulVec_smul, h0, h1, smul_smul, smul_smul, mul_comm, sub_self]
  have h3 := (inv_mulVec_eq_iff c _ _).2 h2
  rw [mulVec_zero] at h3
  have ha : a = 0 := by simpa using congrFun h3 (Sum.inl 1)
  rw [ha, zero_smul] at h0
  have h4 := (inv_mulVec_eq_iff c 0 (unitVec (Sum.inl 0))).2 h0.symm
  rw [mulVec_zero] at h4
  simpa using congrFun h4 (Sum.inl 0)

/-! ### The fixed set -/

section Fixed

variable {W : Type*} [TopologicalSpace W] [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]

theorem mem_fixedPoints_iff_le {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G} {x : X} :
    x ∈ fixedPoints H X ↔ H ≤ stabilizer G x :=
  ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.2⟩

/-- **The fixed set of `T`** (Bredon, *Introduction to Compact Transformation Groups*, p. 252): the
points fixed by `T` are the points with isotropy group `U(n - 1)`, and these lie over `S²`. -/
theorem mem_fixedPoints_unitaryTorus_iff (s : SpaceOver (diskOrbitType m) W) (w : W) :
    w ∈ fixedPoints (unitaryTorus m) W ↔
      stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) w = unitaryStabOne m ∧
        ‖(s.proj w : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [mem_fixedPoints_iff_le]
  constructor
  · intro h
    have ht := s.orbitTypeOf_eq w
    rw [diskOrbitType] at ht
    split_ifs at ht with hx
    · obtain ⟨c, hc⟩ := orbitType_mk_eq_mk_iff.1 ht.symm
      rw [← hc] at h ⊢
      exact ⟨eq_stabOne_of_torus_le h, hx⟩
    · obtain ⟨c, hc⟩ := orbitType_mk_eq_mk_iff.1 ht.symm
      rw [← hc] at h
      exact absurd h (not_torus_le_stabTwo c)
  · rintro ⟨h, -⟩
    rw [h]
    exact unitaryTorus_le_stabOne

/-- `T` has only finitely many isotropy groups on `W`: the isotropy group of a point is given by
the equations `z_i = 1` for `i` in a set of indices. -/
theorem finite_range_comap_stabilizer (s : SpaceOver (diskOrbitType m) W) :
    (range fun w : W =>
      (stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) w).comap (torusU m)).Finite := by
  have hfin : (range fun S : Set (Fin 2 ⊕ Fin m) =>
      {t : Fin (m + 1) → Circle | ∀ i ∈ S, torusEntry t i = 1}).Finite := finite_range _
  refine (hfin.preimage SetLike.coe_injective.injOn).subset ?_
  rintro _ ⟨w, rfl⟩
  have ht := s.orbitTypeOf_eq w
  rw [diskOrbitType] at ht
  split_ifs at ht
  · obtain ⟨c, hc⟩ := orbitType_mk_eq_mk_iff.1 ht.symm
    refine ⟨{i | (c.val *ᵥ unitVec (Sum.inl 0)) i ≠ 0}, ?_⟩
    ext t
    change _ ↔ torusU m t ∈ stabilizer _ w
    rw [← hc, unitaryStabOne, unitaryVecStab_map_conj, torusU_mem_unitaryVecStab_iff]
    rfl
  · obtain ⟨c, hc⟩ := orbitType_mk_eq_mk_iff.1 ht.symm
    refine ⟨{i | (c.val *ᵥ unitVec (Sum.inl 0)) i ≠ 0 ∨ (c.val *ᵥ unitVec (Sum.inl 1)) i ≠ 0}, ?_⟩
    ext t
    change _ ↔ torusU m t ∈ stabilizer _ w
    rw [← hc, unitaryStabTwo, Subgroup.map_inf _ _ _ (MulAut.conj c).injective,
      unitaryVecStab_map_conj, unitaryVecStab_map_conj, Subgroup.mem_inf,
      torusU_mem_unitaryVecStab_iff, torusU_mem_unitaryVecStab_iff, ← forall_and]
    exact forall_congr' fun i => or_imp

end Fixed

/-! ### The fixed set as a circle bundle over `S²` -/

section Bundle

variable {W : Type*} [TopologicalSpace W] [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]
  [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] {s : SpaceOver (diskOrbitType m) W}

/-- A section of the singular part as a map into the space. -/
theorem HemisphereSections.coe_proj_up
    (c : HemisphereSections (s.singularPart diskThreeCollar)) (z : DiskTwo) :
    (s.proj (c.up z : W) : EuclideanSpace ℝ (Fin 3)) = hemispherePoint 1 z := by
  have h := s.onI_singularPart_proj diskThreeCollar (c.up z)
  rw [c.proj_up] at h
  exact onI_zero_eq_iff.1 h

/-- A section of the singular part as a map into the space. -/
theorem HemisphereSections.coe_proj_down
    (c : HemisphereSections (s.singularPart diskThreeCollar)) (z : DiskTwo) :
    (s.proj (c.down z : W) : EuclideanSpace ℝ (Fin 3)) = hemispherePoint (-1) z := by
  have h := s.onI_singularPart_proj diskThreeCollar (c.down z)
  rw [c.proj_down] at h
  exact onI_zero_eq_iff.1 h

theorem HemisphereSections.stabilizer_coe_up
    (c : HemisphereSections (s.singularPart diskThreeCollar)) (z : DiskTwo) :
    stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (c.up z : W) = unitaryStabOne m :=
  (SubMulAction.stabilizer_of_subMul _).symm.trans (c.stabilizer_up z)

theorem HemisphereSections.stabilizer_coe_down
    (c : HemisphereSections (s.singularPart diskThreeCollar)) (z : DiskTwo) :
    stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (c.down z : W) = unitaryStabOne m :=
  (SubMulAction.stabilizer_of_subMul _).symm.trans (c.stabilizer_down z)

omit [TopologicalSpace W] [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] in
theorem smul_mem_fixedPoints {w : W}
    (hw : stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) w = unitaryStabOne m) (t : Circle) :
    circleU (m := m) t • w ∈ fixedPoints (unitaryTorus m) W := by
  rw [mem_fixedPoints_iff_le, stabilizer_circleU_smul hw]
  exact unitaryTorus_le_stabOne

omit [TopologicalSpace W] [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] in
theorem circleU_smul_injective {w : W}
    (hw : stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) w = unitaryStabOne m) {t t' : Circle}
    (h : circleU (m := m) t • w = circleU (m := m) t' • w) : t = t' :=
  (existsUnique_circleU_smul hw (stabilizer_circleU_smul hw t') ⟨_, rfl⟩).unique h rfl

theorem hemisphere_eq_of_point_eq {ε ε' : ℝ} (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) {z z' : DiskTwo}
    (h : hemispherePoint ε z = hemispherePoint ε' z') :
    diskHemisphere hε z = diskHemisphere hε' z' :=
  Subtype.ext h

/-- The solid torus `(z, t) ↦ diag(t, 1, …, 1) a(z)` of a section `a`. -/
def sectionTorus (a : C(DiskTwo, W))
    (ha : ∀ z, stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (a z) = unitaryStabOne m) :
    C(DiskTwo × Circle, fixedPoints (unitaryTorus m) W) :=
  ⟨fun p => ⟨circleU (m := m) p.2 • a p.1, smul_mem_fixedPoints (ha p.1) p.2⟩,
    ((continuous_circleU.comp continuous_snd).smul
      (a.continuous.comp continuous_fst)).subtype_mk _⟩

theorem injective_sectionTorus {ε : ℝ} (hε : ε ^ 2 = 1) {a : C(DiskTwo, W)}
    (ha : ∀ z, stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (a z) = unitaryStabOne m)
    (hp : ∀ z, (s.proj (a z) : EuclideanSpace ℝ (Fin 3)) = hemispherePoint ε z) :
    Function.Injective (sectionTorus a ha) := by
  rintro ⟨z, t⟩ ⟨z', t'⟩ h
  have h1 : circleU (m := m) t • a z = circleU (m := m) t' • a z' := congrArg Subtype.val h
  have h2 := congrArg (fun w => (s.proj w : EuclideanSpace ℝ (Fin 3))) h1
  simp only [s.proj_smul, hp] at h2
  obtain rfl := diskHemisphere_injective hε (hemisphere_eq_of_point_eq hε hε h2)
  rw [circleU_smul_injective (ha z) h1]

theorem mem_range_sectionTorus {ε : ℝ} {a : C(DiskTwo, W)}
    (ha : ∀ z, stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (a z) = unitaryStabOne m)
    (hp : ∀ z, (s.proj (a z) : EuclideanSpace ℝ (Fin 3)) = hemispherePoint ε z)
    (w : fixedPoints (unitaryTorus m) W) {z : DiskTwo}
    (hz : (s.proj (w : W) : EuclideanSpace ℝ (Fin 3)) = hemispherePoint ε z) :
    w ∈ range (sectionTorus a ha) := by
  have hw := ((mem_fixedPoints_unitaryTorus_iff s w).1 w.2).1
  obtain ⟨t, ht, -⟩ := existsUnique_circleU_smul (ha z) hw
    (s.mem_orbit_of_proj_eq (Subtype.ext ((hp z).trans hz.symm)))
  exact ⟨(z, t), Subtype.ext ht⟩

/-- **`W^T` is glued from two solid tori** along the clutching function of the singular bundle: it
is the principal `S¹`-bundle over `S²` associated with `σ` (Bredon, *Introduction to Compact
Transformation Groups*, p. 252). -/
def fixedSolidTori {W : Type} [TopologicalSpace W] [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]
    [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] [T2Space W]
    {s : SpaceOver (diskOrbitType m) W}
    (c : HemisphereSections (s.singularPart diskThreeCollar)) :
    SolidTori (fixedPoints (unitaryTorus m) W) c.clutching where
  up := sectionTorus ⟨fun z => (c.up z : W), continuous_subtype_val.comp c.up.continuous⟩
    c.stabilizer_coe_up
  down := sectionTorus ⟨fun z => (c.down z : W), continuous_subtype_val.comp c.down.continuous⟩
    c.stabilizer_coe_down
  injective_up := injective_sectionTorus hemisphereSign_one _ c.coe_proj_up
  injective_down := injective_sectionTorus hemisphereSign_neg_one _ c.coe_proj_down
  cover := by
    refine eq_univ_of_forall fun w => ?_
    have hw := ((mem_fixedPoints_unitaryTorus_iff s w).1 w.2).2
    have hs : (⟨(s.proj (w : W)).1, mem_sphere_zero_iff_norm.2 hw⟩ : SphereTwo) ∈
        range (diskHemisphere hemisphereSign_one) ∪
          range (diskHemisphere hemisphereSign_neg_one) := by
      rw [range_hemisphere_union]
      exact mem_univ _
    rcases hs with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact .inl (mem_range_sectionTorus _ c.coe_proj_up w
        (congrArg Subtype.val hz).symm)
    · exact .inr (mem_range_sectionTorus _ c.coe_proj_down w
        (congrArg Subtype.val hz).symm)
  glue z t := by
    refine Subtype.ext ?_
    change circleU (m := m) t • (c.down (circleToDisk z) : W) =
      circleU (m := m) (t * c.clutching z) • (c.up (circleToDisk z) : W)
    rw [map_mul, mul_smul, ← c.clutching_smul]
    rfl
  inter p q h := by
    have h1 : circleU (m := m) p.2 • (c.up p.1 : W) = circleU (m := m) q.2 • (c.down q.1 : W) :=
      congrArg Subtype.val h
    have h2 := congrArg (fun w => (s.proj w : EuclideanSpace ℝ (Fin 3))) h1
    simp only [s.proj_smul, c.coe_proj_up, c.coe_proj_down] at h2
    obtain ⟨u, hu, hpq⟩ := exists_circle_of_hemisphere_eq
      (hemisphere_eq_of_point_eq hemisphereSign_one hemisphereSign_neg_one h2)
    exact ⟨u, (hu.trans hpq).symm⟩

end Bundle

/-! ### Homology spheres -/

section Sphere

variable {W : Type} [TopologicalSpace W] [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]
  [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] [T2Space W]

omit [T2Space W] in
/-- **A `U(n)`-space over `D³` is compact.** -/
theorem compactSpace_of_spaceOver_diskThree (s : SpaceOver (diskOrbitType m) W) :
    CompactSpace W :=
  compactSpace_iff_orbitRel_quotient.2 s.homeo.symm.compactSpace

theorem isClosed_fixedPoints_unitaryTorus : IsClosed (fixedPoints (unitaryTorus m) W) := by
  have h : fixedPoints (unitaryTorus m) W =
      ⋂ g : unitaryTorus m, {w | (g : unitaryGroup (Fin 2 ⊕ Fin m) ℂ) • w = w} := by
    ext w
    rw [mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul _) continuous_id

/-- **`Ȟ²(W^T; ℤ) ≅ ℤ/k`, `k = |c₁(σ)|`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 252). -/
theorem nonempty_cohomologyTwoEquiv_fixedPoints (s : SpaceOver (diskOrbitType m) W) :
    Nonempty (IntCohomology (fixedPoints (unitaryTorus m) W) 2 ≃+
      ZMod (clutchingDegree (s.singularPart diskThreeCollar)
        (diskOrbitType_onI_zero m)).natAbs) := by
  have := compactSpace_of_spaceOver_diskThree s
  have : CompactSpace (fixedPoints (unitaryTorus m) W) :=
    isCompact_iff_compactSpace.1 isClosed_fixedPoints_unitaryTorus.isCompact
  obtain ⟨c⟩ := nonempty_hemisphereSections (s.singularPart diskThreeCollar)
    (diskOrbitType_onI_zero m)
  rw [clutchingDegree_eq _ c]
  exact (fixedSolidTori c).nonempty_cohomologyTwoEquiv

/-- **If `W` is an integral Čech cohomology sphere, then so is `W^T`** (Theorem III.10.2), and
`c₁(σ) = ±1` (Bredon, *Introduction to Compact Transformation Groups*, p. 252). -/
theorem natAbs_clutchingDegree_eq_one (s : SpaceOver (diskOrbitType m) W) {r : ℕ}
    (hW : IsIntCohomologySphere W r) :
    IsIntCohomologySphere (fixedPoints (unitaryTorus m) W) 3 ∧
      (clutchingDegree (s.singularPart diskThreeCollar) (diskOrbitType_onI_zero m)).natAbs =
        1 := by
  have := compactSpace_of_spaceOver_diskThree s
  have : CompactSpace (fixedPoints (unitaryTorus m) W) :=
    isCompact_iff_compactSpace.1 isClosed_fixedPoints_unitaryTorus.isCompact
  obtain ⟨c⟩ := nonempty_hemisphereSections (s.singularPart diskThreeCollar)
    (diskOrbitType_onI_zero m)
  let _ : MulAction (Fin (m + 1) → Circle) W := MulAction.compHom W (torusU m)
  have : ContinuousSMul (Fin (m + 1) → Circle) W :=
    ⟨(continuous_torusU.comp continuous_fst).smul continuous_snd⟩
  have hfix : fixedPoints (Fin (m + 1) → Circle) W = fixedPoints (unitaryTorus m) W := by
    ext w
    constructor
    · rintro h ⟨_, t, rfl⟩
      exact h t
    · exact fun h t => h ⟨torusU m t, t, rfl⟩
  have hfin : TorusFinitistic (m + 1) W := fun S _ _ => finitistic_of_compactSpace
  have hS : ∃ q, IsIntCohomologySphere (fixedPoints (unitaryTorus m) W) q := by
    rcases torus_fixed_isIntCohomologySphere_of_torusFinitistic hfin
        (finite_range_comap_stabilizer s) hW with ⟨h, -⟩ | ⟨q, -, h, -⟩
    · have hne : Nonempty (fixedPoints (unitaryTorus m) W) :=
        ⟨(fixedSolidTori c).up (⟨0, by simp⟩, 1)⟩
      rw [hfix] at h
      exact absurd hne (not_nonempty_iff.2 h)
    · rw [hfix] at h
      exact ⟨q, h⟩
  obtain ⟨q, hq⟩ := hS
  obtain ⟨rfl, h⟩ := (fixedSolidTori c).natAbs_eq_one hq
  rw [clutchingDegree_eq _ c]
  exact ⟨hq, h⟩

end Sphere

end TopComb
