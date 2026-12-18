module

public import TopComb.TransformationGroups.ConeModels
public import TopComb.TransformationGroups.StrataEstimates
public import TopComb.TransformationGroups.OneOrbitType
public import TopComb.TransformationGroups.LocallySmoothDifferentiable

/-!
# Orbit spaces of orthogonal representations in low codimension

The local analysis in the proof of Lemma IV.4.1 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 186: for a compact Lie group `K` acting
orthogonally on `ℝᵐ`, the orbit space `ℝᵐ/K` is the open cone on `S/K`, `S` the unit sphere, and
the slices of the action of `K` on `S` have smaller dimension. The codimension of the action, the
dimension of `ℝᵐ/K`, is read off from the orbit space itself: it is the dimension `k` of a dense
set of points of `ℝᵐ/K` with Euclidean neighbourhoods (`Dense {q | IsLocallyEuclideanAt q k}`).

## Main results

* `TopComb.IsSlice.exists_isOpenEmbedding_orbitSpace`: a linear slice `S ≅ ℝᵐ` at `x` gives an
  open embedding `ℝᵐ/G_x → X/G` (Proposition II.4.7);
* `TopComb.isLocallyEuclideanAt_mk_of_isPrincipalOrbit`: at a principal orbit with a linear slice
  of dimension `m`, the orbit space is locally `ℝᵐ`;
* `TopComb.dense_isLocallyEuclideanAt_of_isOpenEmbedding_prod`: the codimension of an orbit space
  `Y/K` from that of a space containing `A × Y/K` as an open subset, `A` locally `ℝʲ`;
* `TopComb.eq_zero_of_isLocallyEuclideanAt_zero_orthogonal`: if `ℝᵐ/K` has an isolated point then
  `m = 0`;
* `TopComb.isManifoldWithBoundaryOfDim_orthogonal_zero`: if a dense set of points of `ℝᵐ/K` is
  locally `ℝ`, then `ℝᵐ/K` is a `1`-manifold with boundary (a line or a half-line);
* `TopComb.coveringDim_connectedComponentIn_eq`: a component of a topological manifold of
  possibly varying dimension has the dimension of its local Euclidean models;
* `TopComb.orthogonalFixedHomeomorph`: `ℝᵐ/K ≅ W/K × V^K` for the fixed subspace `V^K` and its
  orthogonal complement `W` (the local model of the proof of Lemma IV.4.2).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function
open scoped NNReal

namespace TopComb

/-! ### Locally Euclidean points -/

section LocallyEuclidean

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The points with a neighbourhood homeomorphic to `ℝᵏ` form an open set. -/
theorem isOpen_setOf_isLocallyEuclideanAt (k : ℕ) : IsOpen {x : X | IsLocallyEuclideanAt x k} :=
  isOpen_iff_forall_mem_open.2 fun _ ⟨φ, hφ, hx⟩ =>
    ⟨range φ, fun _ hy => ⟨φ, hφ, hy⟩, hφ.isOpen_range, hx⟩

/-- Density of locally Euclidean points is inherited by open subspaces. -/
theorem dense_isLocallyEuclideanAt_of_isOpenEmbedding {k : ℕ}
    (h : Dense {x : X | IsLocallyEuclideanAt x k}) {f : Y → X} (hf : IsOpenEmbedding f) :
    Dense {y : Y | IsLocallyEuclideanAt y k} := by
  refine dense_iff_inter_open.2 fun U hU ⟨y, hy⟩ => ?_
  obtain ⟨_, ⟨⟨y', hy', rfl⟩, hy'k⟩⟩ :=
    dense_iff_inter_open.1 h (f '' U) (hf.isOpenMap U hU) ⟨f y, y, hy, rfl⟩
  exact ⟨y', hy', hy'k.of_map hf⟩

/-- A point with a neighbourhood homeomorphic to `ℝ⁰` is isolated. -/
theorem IsLocallyEuclideanAt.isOpen_singleton {x : X} (h : IsLocallyEuclideanAt x 0) :
    IsOpen ({x} : Set X) := by
  obtain ⟨φ, hφ, v, rfl⟩ := h
  convert hφ.isOpen_range using 1
  ext y
  refine ⟨fun hy => ⟨v, hy.symm⟩, ?_⟩
  rintro ⟨w, rfl⟩
  rw [Subsingleton.elim w v]
  rfl

/-- Euclidean neighbourhoods in a set `F` pass to the component of `F` through the point. -/
theorem IsLocallyEuclideanAt.toConnectedComponentIn {F : Set X} {x y : X}
    (hy : y ∈ connectedComponentIn F x) {e : ℕ}
    (h : IsLocallyEuclideanAt (⟨y, connectedComponentIn_subset F x hy⟩ : F) e) :
    IsLocallyEuclideanAt (⟨y, hy⟩ : connectedComponentIn F x) e := by
  obtain ⟨φ, hφ, hyφ⟩ := h
  have hsub : range (Subtype.val ∘ φ) ⊆ connectedComponentIn F x := by
    rw [connectedComponentIn_eq hy]
    refine (isPreconnected_range (continuous_subtype_val.comp hφ.continuous)
      ).subset_connectedComponentIn ?_ ?_
    · obtain ⟨v, hv⟩ := hyφ
      exact ⟨v, congrArg Subtype.val hv⟩
    · rintro _ ⟨v, rfl⟩
      exact (φ v).2
  let ψ : EuclideanSpace ℝ (Fin e) → connectedComponentIn F x := fun v => ⟨φ v, hsub ⟨v, rfl⟩⟩
  have hι : Continuous (inclusion (connectedComponentIn_subset F x)) :=
    continuous_inclusion _
  have hψ : inclusion (connectedComponentIn_subset F x) ∘ ψ = φ := rfl
  refine ⟨ψ, ⟨IsEmbedding.of_comp (by fun_prop) hι (hψ ▸ hφ.isEmbedding), ?_⟩, ?_⟩
  · have : range ψ = inclusion (connectedComponentIn_subset F x) ⁻¹' range φ := by
      ext w
      refine ⟨fun ⟨v, hv⟩ => ⟨v, by rw [← hv]⟩, fun ⟨v, hv⟩ => ⟨v, Subtype.ext ?_⟩⟩
      exact (congrArg Subtype.val hv :)
    rw [this]
    exact hφ.isOpen_range.preimage hι
  · obtain ⟨v, hv⟩ := hyφ
    exact ⟨v, Subtype.ext (congrArg Subtype.val hv :)⟩

/-- **Dimension of a component of a manifold.** Let every point of `F ⊆ X` have a neighbourhood in
`F` homeomorphic to a Euclidean space, of a dimension depending on the point, and let `F` be
locally `ℝᵇ` at `x`. Then the component of `F` through `x` has covering dimension `b`. -/
theorem coveringDim_connectedComponentIn_eq [TopologicalSpace.MetrizableSpace X] {F : Set X}
    (hF : ∀ y : F, ∃ e, IsLocallyEuclideanAt y e) {x : X} (hx : x ∈ F) {b : ℕ}
    (hb : IsLocallyEuclideanAt (⟨x, hx⟩ : F) b) :
    coveringDim (connectedComponentIn F x) = b := by
  set C := connectedComponentIn F x
  have hC : ∀ y : C, ∃ e, IsLocallyEuclideanAt y e := fun y => by
    obtain ⟨e, he⟩ := hF ⟨y, connectedComponentIn_subset F x y.2⟩
    exact ⟨e, he.toConnectedComponentIn y.2⟩
  have : PreconnectedSpace C :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have : Nonempty C := ⟨⟨x, hxC⟩⟩
  have hclopen : IsClopen {y : C | IsLocallyEuclideanAt y b} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun y hy => ?_),
      isOpen_setOf_isLocallyEuclideanAt b⟩
    obtain ⟨e, he⟩ := hC y
    refine ⟨{y | IsLocallyEuclideanAt y e}, fun w hw hwb => hy ?_,
      isOpen_setOf_isLocallyEuclideanAt e, he⟩
    rwa [(show IsLocallyEuclideanAt w e from hw).eq hwb] at he
  have hall := hclopen.eq_univ ⟨⟨x, hxC⟩, hb.toConnectedComponentIn hxC⟩
  exact coveringDim_eq_of_forall_isLocallyEuclideanAt fun y => by
    have : y ∈ {y : C | IsLocallyEuclideanAt y b} := hall ▸ mem_univ y
    exact this

end LocallyEuclidean

/-! ### Orbit spaces of trivial actions -/

section Trivial

variable {G Y : Type*} [Group G] [MulAction G Y] [TopologicalSpace Y]

/-- **The orbit space of a trivial action** is the space itself. -/
def homeomorphOrbitRelQuotientOfTrivial (h : ∀ (g : G) (y : Y), g • y = y) :
    orbitRel.Quotient G Y ≃ₜ Y where
  toFun := Quotient.lift id fun a b hab => by
    obtain ⟨g, hg⟩ := hab
    change g • b = a at hg
    rw [← hg, h]
  invFun := Quotient.mk _
  left_inv q := Quotient.inductionOn q fun _ => rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id.quotient_lift _
  continuous_invFun := continuous_quotient_mk'

end Trivial

/-! ### Linear slices and the orbit space -/

section Slice

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- **The orbit space of a linear slice** (from Proposition II.4.7 of Bredon, *Introduction to
Compact Transformation Groups*). For a slice `S` at `x` with a homeomorphism `ψ : S ≅ ℝᵐ` carrying
the action of `G_x` to the orthogonal representation `ρ`, the map `ℝᵐ/G_x → X/G`,
`G_x(ψ s) ↦ G(s)`, is an open embedding. -/
theorem IsSlice.exists_isOpenEmbedding_orbitSpace {x : X} {S : Set X} (hS : IsSlice G x S)
    {m : ℕ} {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ}
    (ψ : S ≃ₜ EuclideanSpace ℝ (Fin m))
    (hψ : ∀ (h : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((ψ.symm (orthogonalOp ρ h v) : S) : X) = (h : G) • (ψ.symm v : X)) :
    letI := orthogonalMulAction ρ
    ∃ f : orbitRel.Quotient (stabilizer G x) (EuclideanSpace ℝ (Fin m)) →
        orbitRel.Quotient G X,
      IsOpenEmbedding f ∧ ∀ s : S, f (Quotient.mk _ (ψ s)) = Quotient.mk _ (s : X) := by
  let _ := orthogonalMulAction ρ
  set T := subMulActionOfSMulSubset (stabilizer G x) S hS.2.1.subset
  have hT := (IsSlice.isOpenEmbedding_orbitQuotientMap T hS).1
  let ψ' : EuclideanSpace ℝ (Fin m) ≃ₜ T :=
    { toFun := fun v => ⟨ψ.symm v, (ψ.symm v).2⟩
      invFun := fun t => ψ ⟨t, t.2⟩
      left_inv := fun v => by
        change ψ ⟨(ψ.symm v : X), (ψ.symm v).2⟩ = v
        rw [Subtype.coe_eta, ψ.apply_symm_apply]
      right_inv := fun t => by simp
      continuous_toFun := (continuous_subtype_val.comp ψ.symm.continuous).subtype_mk _
      continuous_invFun := ψ.continuous.comp (continuous_subtype_val.subtype_mk _) }
  have hψ' : ∀ (h : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)), ψ' (h • v) = h • ψ' v :=
    fun h v => Subtype.ext (hψ h v)
  refine ⟨orbitQuotientMap (stabilizer G x) T ∘ orbitQuotientCongr ψ' hψ',
    hT.comp (orbitQuotientCongr ψ' hψ').isOpenEmbedding, fun s => ?_⟩
  change orbitQuotientMap (stabilizer G x) T (Quotient.mk _ (ψ' (ψ s))) = _
  rw [orbitQuotientMap_mk]
  simp [ψ']

/-- **Principal orbits have Euclidean neighbourhoods in the orbit space.** If `G(y)` is principal
and `S` is a linear slice of dimension `m` at `y`, then `G(y)` has a neighbourhood in `X/G`
homeomorphic to `ℝᵐ`: the isotropy group `G_y` acts trivially on `S` (Theorem IV.3.2 (iii) of
Bredon, *Introduction to Compact Transformation Groups*). -/
theorem isLocallyEuclideanAt_mk_of_isPrincipalOrbit [CompactSpace G] [T2Space X] {y : X}
    (hy : IsPrincipalOrbit G y) {S : Set X} {m : ℕ} (hS : IsLinearSliceOfDim G y S m) :
    IsLocallyEuclideanAt (Quotient.mk (orbitRel G X) y) m := by
  obtain ⟨hSl, ρ, ψ, -, hψ⟩ := hS
  let _ := orthogonalMulAction ρ
  obtain ⟨f, hf, hfs⟩ := hSl.exists_isOpenEmbedding_orbitSpace ψ hψ
  have hfix : ∀ (h : stabilizer G y) (v : EuclideanSpace ℝ (Fin m)), h • v = v := by
    intro h v
    set s := ψ.symm v
    have hle : stabilizer G (s : X) ≤ stabilizer G y := fun g hg =>
      hSl.mem_stabilizer s.2 (by rw [mem_stabilizer_iff.1 hg]; exact s.2)
    have hcl : IsClosed (stabilizer G (s : X) : Set G) :=
      isClosed_stabilizer_of_continuousSMul (s : X)
    have heq := orbitType_mk_eq_of_le_of_le hcl (orbitType_mk_mono hle)
      (orbitType_mk_le_mk_iff.2 (hy.2 s))
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 heq.symm
    have hys : stabilizer G y = stabilizer G (s : X) := eq_of_le_of_map_conj_eq hcl hle ha
    have hh : (h : G) ∈ stabilizer G (s : X) := hys ▸ h.2
    apply ψ.symm.injective
    apply Subtype.ext
    rw [orthogonalMulAction_smul, hψ]
    exact hh
  let e := homeomorphOrbitRelQuotientOfTrivial hfix
  exact ⟨f ∘ e.symm, hf.comp e.symm.isOpenEmbedding, ψ ⟨y, hSl.mem⟩, hfs ⟨y, hSl.mem⟩⟩

/-- **The codimension of an orbit space from an open product.** Let `K` act locally smoothly on
a Hausdorff space `Y` with dense principal orbits, let every point of a nonempty space `A` have a
neighbourhood homeomorphic to `ℝʲ`, and let `Φ : A × Y/K → Z` be an open embedding into a space
`Z` in which the points with a neighbourhood homeomorphic to `ℝᵏ` are dense. Then the points of
`Y/K` with a neighbourhood homeomorphic to `ℝᵉ` for `j + e = k` are dense. -/
theorem dense_isLocallyEuclideanAt_of_isOpenEmbedding_prod [CompactSpace G] [T2Space X]
    (hX : IsLocallySmooth G X) (hP : Dense {y : X | IsPrincipalOrbit G y})
    {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z] [Nonempty A] {j k : ℕ}
    (hA : ∀ a : A, IsLocallyEuclideanAt a j) {Φ : A × orbitRel.Quotient G X → Z}
    (hΦ : IsOpenEmbedding Φ) (hZ : Dense {z : Z | IsLocallyEuclideanAt z k}) :
    Dense {q : orbitRel.Quotient G X | ∃ e, IsLocallyEuclideanAt q e ∧ j + e = k} := by
  refine dense_iff_inter_open.2 fun U hU ⟨q₀, hq₀⟩ => ?_
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hAU : IsOpen (univ ×ˢ U : Set (A × orbitRel.Quotient G X)) := isOpen_univ.prod hU
  set W := Φ ⁻¹' {z | IsLocallyEuclideanAt z k} ∩ univ ×ˢ U
  have hW : IsOpen W :=
    ((isOpen_setOf_isLocallyEuclideanAt k).preimage hΦ.continuous).inter hAU
  obtain ⟨_, ⟨p, hp, rfl⟩, hpk⟩ := dense_iff_inter_open.1 hZ (Φ '' (univ ×ˢ U))
    (hΦ.isOpenMap _ hAU) ⟨Φ (a₀, q₀), (a₀, q₀), ⟨mem_univ _, hq₀⟩, rfl⟩
  obtain ⟨u, v, -, hv, hpu, hpv, huv⟩ := isOpen_prod_iff.1 hW p.1 p.2 ⟨hpk, hp⟩
  obtain ⟨y₀, hy₀⟩ := Quotient.exists_rep p.2
  obtain ⟨y, hyv, hyP⟩ := dense_iff_inter_open.1 hP (Quotient.mk _ ⁻¹' v)
    (hv.preimage continuous_quotient_mk') ⟨y₀, show Quotient.mk _ y₀ ∈ v from hy₀ ▸ hpv⟩
  obtain ⟨S, hS⟩ := hX y
  obtain ⟨m, hSm⟩ := isLinearSlice_iff_exists_isLinearSliceOfDim.1 hS
  have hy := isLocallyEuclideanAt_mk_of_isPrincipalOrbit hyP hSm
  have hmem : (p.1, Quotient.mk (orbitRel G X) y) ∈ W := huv ⟨hpu, hyv⟩
  exact ⟨Quotient.mk _ y, hmem.2.2, m, hy, ((hA p.1).prod hy).eq (hmem.1.of_map hΦ)⟩

end Slice

/-! ### Orthogonal representations -/

section Orthogonal

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] {m : ℕ}
  (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- **The rays of an orthogonal representation.** `(t, K(s)) ↦ K(eᵗ s)` is an open embedding of
`ℝ × S/K` into `ℝᵐ/K`, `S` the unit sphere. -/
theorem isOpenEmbedding_orthogonal_ray (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    haveI := continuousSMul_orthogonalMulAction ρ hρ
    ∀ [Nonempty (isLinearIsometricAction_orthogonalMulAction ρ).sphere],
    IsOpenEmbedding fun p : ℝ × orbitRel.Quotient K
        (isLinearIsometricAction_orthogonalMulAction ρ).sphere =>
      (isLinearIsometricAction_orthogonalMulAction ρ).coneHomeomorph.symm
        (OpenCone.mk p.2 (Real.exp p.1).toNNReal) := by
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  intro _
  have : Nonempty (orbitRel.Quotient K (isLinearIsometricAction_orthogonalMulAction ρ).sphere) :=
    ⟨Quotient.mk _ (Classical.arbitrary _)⟩
  exact (isLinearIsometricAction_orthogonalMulAction ρ).coneHomeomorph.symm.isOpenEmbedding.comp
    (OpenCone.isOpenEmbedding_mk_exp.comp (Homeomorph.prodComm _ _).isOpenEmbedding)

/-- **Isolated orbits of an orthogonal representation.** If the orbit space `ℝᵐ/K` of an
orthogonal representation of a compact group has an isolated point, then `m = 0`: the orbit is
open and compact in the connected space `ℝᵐ`. -/
theorem eq_zero_of_isLocallyEuclideanAt_zero_orthogonal (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    ∀ q : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)), IsLocallyEuclideanAt q 0 → m = 0 := by
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  intro q hq
  obtain ⟨v, rfl⟩ := Quotient.exists_rep q
  have hopen : IsOpen (orbit K v) := by
    convert hq.isOpen_singleton.preimage continuous_quotient_mk' using 1
    ext w
    rw [mem_preimage, mem_singleton_iff]
    exact ⟨fun h => Quotient.sound (orbitRel_apply.2 h),
      fun h => orbitRel_apply.1 (Quotient.exact h)⟩
  have hcpt : IsCompact (orbit K v) := isCompact_range (continuous_id.smul continuous_const)
  have huniv : orbit K v = univ :=
    IsClopen.eq_univ ⟨hcpt.isClosed, hopen⟩ ⟨v, mem_orbit_self v⟩
  by_contra hm
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (huniv ▸ hcpt).isBounded
  have := hC (EuclideanSpace.single ⟨0, by omega⟩ (|C| + 1)) (mem_univ _)
  rw [PiLp.norm_single, Real.norm_eq_abs] at this
  linarith [le_abs_self (|C| + 1), le_abs_self C]

end Orthogonal

section Codimension

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] {m : ℕ}
  (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- For an orthogonal action of a compact Lie group with a nontrivial element, the orbit space of
the unit sphere is preconnected and the principal orbits on the sphere are dense. -/
theorem dense_isPrincipalOrbit_orthogonalSphere (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    ∀ (k : K) (v : EuclideanSpace ℝ (Fin m)), k • v ≠ v →
      Dense {s : (isLinearIsometricAction_orthogonalMulAction ρ).sphere |
        IsPrincipalOrbit K s} := by
  let _ := orthogonalMulAction ρ
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  intro k v hkv
  have hv : v ≠ 0 := fun hv => hkv (by rw [hv, h.smul_zero])
  have : Nonempty h.sphere := ⟨⟨_, h.inv_norm_smul_mem_sphere hv⟩⟩
  have := preconnectedSpace_sphere_quotient ρ k v hkv
  obtain ⟨H, hH, -, hHd, -⟩ :=
    exists_isPrincipalIsotropy_of_isLocallySmooth hK (isLocallySmooth_orthogonalSphere ρ hK hρ)
  exact hHd.mono fun s hs => (isPrincipalOrbit_iff_mem_pointsOfType hH).2 hs

/-- **Orbit spaces of codimension one on the sphere.** Let a compact Lie group `K` act
orthogonally on `ℝᵐ` with a vector that is not fixed. If the points of `ℝᵐ/K` with a
neighbourhood homeomorphic to `ℝ` are dense, then the orbit space `S/K` of the unit sphere is a
single point. -/
theorem subsingleton_orthogonalSphere_quotient
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    Dense {q : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) | IsLocallyEuclideanAt q 1} →
      ∀ (k : K) (v : EuclideanSpace ℝ (Fin m)), k • v ≠ v →
        Subsingleton
          (orbitRel.Quotient K (isLinearIsometricAction_orthogonalMulAction ρ).sphere) := by
  let _ := orthogonalMulAction ρ
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  intro hD k₀ v₀ hk₀
  have hv₀ : v₀ ≠ 0 := fun hv => hk₀ (by rw [hv, h.smul_zero])
  have : Nonempty h.sphere := ⟨⟨_, h.inv_norm_smul_mem_sphere hv₀⟩⟩
  have := preconnectedSpace_sphere_quotient ρ k₀ v₀ hk₀
  have hDS := dense_isLocallyEuclideanAt_of_isOpenEmbedding_prod
    (isLocallySmooth_orthogonalSphere ρ hK hρ)
    (dense_isPrincipalOrbit_orthogonalSphere ρ hK hρ k₀ v₀ hk₀) (A := ℝ) (j := 1)
    (fun a => by simpa using isLocallyEuclideanAt_finiteDimensional a)
    (isOpenEmbedding_orthogonal_ray ρ hρ) hD
  have hDS0 : Dense {q : orbitRel.Quotient K h.sphere | IsLocallyEuclideanAt q 0} :=
    hDS.mono fun q hq => by
      obtain ⟨e, he, he1⟩ := hq
      obtain rfl : e = 0 := by omega
      exact he
  have hiso : ∀ s : h.sphere, IsOpen ({Quotient.mk _ s} : Set (orbitRel.Quotient K h.sphere)) := by
    intro s
    obtain ⟨S, m', -, hSl, ρ', ψ, hρ', hψ⟩ := exists_isLinearSliceOfDim_orthogonalSphere ρ hK hρ s
    let _ := orthogonalMulAction ρ'
    have := compactSpace_stabilizer (G := K) s
    obtain ⟨f, hf, hfs⟩ := hSl.exists_isOpenEmbedding_orbitSpace ψ hψ
    have : Nonempty (orbitRel.Quotient (stabilizer K s) (EuclideanSpace ℝ (Fin m'))) :=
      ⟨Quotient.mk _ 0⟩
    obtain ⟨q', hq'⟩ := (dense_isLocallyEuclideanAt_of_isOpenEmbedding hDS0 hf).nonempty
    obtain rfl := eq_zero_of_isLocallyEuclideanAt_zero_orthogonal ρ' hρ' q' hq'
    convert hf.isOpen_range using 1
    ext q
    refine ⟨fun hq => ⟨_, (hfs ⟨s, hSl.mem⟩).trans hq.symm⟩, ?_⟩
    rintro ⟨q'', rfl⟩
    obtain ⟨w, rfl⟩ := Quotient.exists_rep q''
    rw [Subsingleton.elim w (ψ ⟨s, hSl.mem⟩), hfs]
    rfl
  have : DiscreteTopology (orbitRel.Quotient K h.sphere) :=
    discreteTopology_iff_isOpen_singleton.2 fun q => Quotient.inductionOn q hiso
  exact ⟨fun a b => isPreconnected_univ.subsingleton (mem_univ a) (mem_univ b)⟩

/-- **Orbit spaces of codimension one.** Let a compact Lie group `K` act orthogonally on `ℝᵐ`.
If the points of `ℝᵐ/K` with a neighbourhood homeomorphic to `ℝ` are dense, then `ℝᵐ/K` is a
`1`-manifold with boundary: `ℝ` if `K` acts trivially, and otherwise the open cone on the point
`S/K`, a half-line (Bredon, *Introduction to Compact Transformation Groups*, proof of
Lemma IV.4.1, p. 187). -/
theorem isManifoldWithBoundaryOfDim_orthogonal_zero
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    Dense {q : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) | IsLocallyEuclideanAt q 1} →
      IsManifoldWithBoundaryOfDim (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) 0 := by
  let _ := orthogonalMulAction ρ
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  intro hD
  by_cases htriv : ∀ (k : K) (v : EuclideanSpace ℝ (Fin m)), k • v = v
  · let e := homeomorphOrbitRelQuotientOfTrivial htriv
    have : Nonempty (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) := ⟨Quotient.mk _ 0⟩
    obtain ⟨q, hq⟩ := hD.nonempty
    have hqm : IsLocallyEuclideanAt q m := by
      simpa using (isLocallyEuclideanAt_euclideanSpace (e q)).map e.symm.isOpenEmbedding
    obtain rfl : m = 1 := hqm.eq hq
    exact (isManifoldWithBoundaryOfDim_congr e).2 isManifoldWithBoundaryOfDim_euclideanSpace
  push Not at htriv
  obtain ⟨k₀, v₀, hk₀⟩ := htriv
  have hv₀ : v₀ ≠ 0 := fun hv => hk₀ (by rw [hv, h.smul_zero])
  have : Nonempty h.sphere := ⟨⟨_, h.inv_norm_smul_mem_sphere hv₀⟩⟩
  have : Nonempty (orbitRel.Quotient K h.sphere) := ⟨Quotient.mk _ (Classical.arbitrary _)⟩
  have : Subsingleton (orbitRel.Quotient K h.sphere) :=
    subsingleton_orthogonalSphere_quotient ρ hK hρ hD k₀ v₀ hk₀
  exact (isManifoldWithBoundaryOfDim_congr h.coneHomeomorph).2
    isManifoldWithBoundaryOfDim_openCone_of_subsingleton

end Codimension

/-! ### Splitting off the fixed vectors -/

section Fixed

open Module

variable {K : Type*} [Group K] {m : ℕ} (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- The orthogonal representation of `K` on the orthogonal complement of the fixed vectors of
`ρ`, in the coordinates of its standard orthonormal basis. -/
def orthogonalFixedComplRep :
    K →* Matrix.orthogonalGroup (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)) ℝ :=
  letI := orthogonalMulAction ρ
  subspaceRep (isLinearIsometricAction_orthogonalMulAction ρ) (orthogonalMulAction_smul_add ρ)
    (orthogonalFixed ρ)ᗮ fun g _ hw => by
      rw [orthogonalMulAction_smul]
      exact orthogonalOp_mem_orthogonal ρ g hw

theorem continuous_orthogonalFixedComplRep [TopologicalSpace K] (hρ : Continuous ρ) :
    Continuous (orthogonalFixedComplRep ρ) :=
  letI := orthogonalMulAction ρ
  haveI := continuousSMul_orthogonalMulAction ρ hρ
  continuous_subspaceRep _ _ _ _

/-- The splitting `ℝᵐ = (ℝᵐ)^ρ ⊥ ((ℝᵐ)^ρ)ᗮ` in the coordinates of standard orthonormal bases:
`(u, v) ↦ u + v` for `u` in the complement and `v` fixed. -/
def orthogonalFixedSplit :
    (EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)) ×
        EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin m) :=
  ((stdOrthonormalBasis ℝ (orthogonalFixed ρ)ᗮ).repr.symm.toContinuousLinearEquiv.prodCongr
      (stdOrthonormalBasis ℝ (orthogonalFixed ρ)).repr.symm.toContinuousLinearEquiv).trans
    (Submodule.prodEquivOfIsCompl _ _
      (orthogonalFixed ρ).isCompl_orthogonal.symm).toContinuousLinearEquiv

theorem orthogonalFixedSplit_apply (p : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)) ×
    EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)))) :
    orthogonalFixedSplit ρ p =
      ((stdOrthonormalBasis ℝ (orthogonalFixed ρ)ᗮ).repr.symm p.1 : EuclideanSpace ℝ (Fin m)) +
        ((stdOrthonormalBasis ℝ (orthogonalFixed ρ)).repr.symm p.2 : EuclideanSpace ℝ (Fin m)) :=
  rfl

theorem orthogonalOp_orthogonalFixedSplit (g : K)
    (p : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)) ×
      EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)))) :
    orthogonalOp ρ g (orthogonalFixedSplit ρ p) =
      orthogonalFixedSplit ρ (orthogonalOp (orthogonalFixedComplRep ρ) g p.1, p.2) := by
  let _ := orthogonalMulAction ρ
  rw [orthogonalFixedSplit_apply, orthogonalFixedSplit_apply, map_add,
    mem_orthogonalFixed.1 ((stdOrthonormalBasis ℝ (orthogonalFixed ρ)).repr.symm p.2).2 g,
    orthogonalFixedComplRep, orthogonalOp_subspaceRep, subspaceRepIsometry_apply,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

variable [TopologicalSpace K]

/-- **Splitting off the fixed vectors.** For an orthogonal representation `ρ` of `K` on `ℝᵐ` with
fixed subspace `V^K` of dimension `b` and orthogonal complement `W` of dimension `c`, the map
`(K(w), v) ↦ K(w + v)` is a homeomorphism `W/K × V^K ≅ ℝᵐ/K`, with `W` and `V^K` in coordinates
`ℝᶜ` and `ℝᵇ` (Bredon, *Introduction to Compact Transformation Groups*, proof of Lemma IV.4.2,
p. 187). -/
def orthogonalFixedHomeomorph (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    letI := orthogonalMulAction (orthogonalFixedComplRep ρ)
    orbitRel.Quotient K (EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))) ×
        EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ))) ≃ₜ
      orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) := by
  letI := orthogonalMulAction ρ
  letI := orthogonalMulAction (orthogonalFixedComplRep ρ)
  haveI := continuousSMul_orthogonalMulAction ρ hρ
  haveI := continuousSMul_orthogonalMulAction _ (continuous_orthogonalFixedComplRep ρ hρ)
  set T := orthogonalFixedSplit ρ
  have hT : ∀ (g : K) p, g • T p = T (g • p.1, p.2) := fun g p => by
    rw [orthogonalMulAction_smul, orthogonalOp_orthogonalFixedSplit, orthogonalMulAction_smul]
  have hT' : ∀ (g : K) v, T.symm (g • v) = (g • (T.symm v).1, (T.symm v).2) := fun g v => by
    rw [T.symm_apply_eq, ← hT, T.apply_symm_apply]
  have hq : IsOpenQuotientMap (Prod.map (Quotient.mk (orbitRel K
      (EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))))) id :
        _ × EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ))) → _) :=
    MulAction.isOpenQuotientMap_quotientMk.prodMap .id
  let F : orbitRel.Quotient K (EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))) ×
      EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ))) →
        orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) := fun p =>
    Quotient.liftOn' p.1 (fun u => Quotient.mk _ (T (u, p.2))) fun u u' h => by
      obtain ⟨g, rfl⟩ := h
      exact Quotient.sound ⟨g, (hT g (u', p.2)).trans rfl⟩
  have hF : Continuous F := hq.isQuotientMap.continuous_iff.2 <|
    continuous_quotient_mk'.comp T.continuous
  refine
    { toFun := F
      invFun := fun q => Quotient.liftOn' q
        (fun v => (Quotient.mk _ (T.symm v).1, (T.symm v).2)) fun v v' h => by
          obtain ⟨g, rfl⟩ := h
          rw [hT']
          exact Prod.ext (Quotient.sound ⟨g, rfl⟩) rfl
      left_inv := fun p => ?_
      right_inv := fun q => ?_
      continuous_toFun := hF
      continuous_invFun := ?_ }
  · obtain ⟨⟨u⟩, c⟩ := p
    change (Quotient.mk _ (T.symm (T (u, c))).1, (T.symm (T (u, c))).2) = _
    rw [T.symm_apply_apply]
    rfl
  · obtain ⟨v⟩ := q
    change Quotient.mk _ (T ((T.symm v).1, (T.symm v).2)) = _
    rw [Prod.mk.eta, T.apply_symm_apply]
    rfl
  · exact continuous_quot_lift _ <|
      (continuous_quotient_mk'.comp (continuous_fst.comp T.symm.continuous)).prodMk
        (continuous_snd.comp T.symm.continuous)

end Fixed

end TopComb
