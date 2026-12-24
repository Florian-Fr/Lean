module

public import TopComb.TransformationGroups.OrientableOrbitsTube

@[expose] public section

/-!
# The codimension of the set of exceptional orbits is even

Let a compact Lie group `G` act locally smoothly on `M`, locally Euclidean of dimension `n`, with
`M/G` connected and connected orbits, and suppose that `M` has only trivial double covers
(`Ȟ¹(M; ℤ₂) = 0`).

* `TopComb.isOrientable_orbit_of_coveringDim_eq`: every orbit of the dimension `d` of the principal
  orbits is orientable (Bredon, *Introduction to Compact Transformation Groups*, Corollary IV.4.5,
  p. 188).
* `TopComb.exists_coveringDim_isExceptionalOrbit_eq`: if there are exceptional orbits, then the set
  `E` of the points on exceptional orbits has dimension `e ≤ n` with `n - e` even (Exercise IV.10,
  p. 223).

Let `z` be a point of `E` whose stratum has the least codimension `w`, so that `dim E = n - w`, and
let `k ∈ G_z` act nontrivially on a linear slice `V` at `z`. The points of `V` fixed by `k` lie on
exceptional orbits, so that they lie in the stratum of `z`. So the fixed subspace of `k` has
codimension `w`. A linear isometry whose fixed subspace has codimension `w` has determinant
`(-1)ʷ` (`TopComb.det_linearIsometryEquiv_eq`), and `k` has determinant one
(`TopComb.det_orthogonalIsometry_eq_one`). So `w` is even.
-/

noncomputable section

open Set Filter Topology MulAction Function Module
open scoped ContDiff RealInnerProductSpace

namespace TopComb

universe u

/-! ### The determinant of a linear isometry -/

section Det

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The fixed subspace of a linear isometry. -/
def isometryFixed (φ : V ≃ₗᵢ[ℝ] V) : Submodule ℝ V where
  carrier := {v | φ v = v}
  add_mem' {a b} ha hb := by
    rw [mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb]
  zero_mem' := map_zero φ
  smul_mem' c v hv := by
    rw [mem_ofPred_eq] at hv ⊢
    rw [map_smul, hv]

@[simp]
theorem mem_isometryFixed {φ : V ≃ₗᵢ[ℝ] V} {v : V} : v ∈ isometryFixed φ ↔ φ v = v :=
  Iff.rfl

/-- **The determinant of a linear isometry** is `(-1)ʷ`, where `w` is the codimension of its fixed
subspace. -/
theorem det_linearIsometryEquiv_eq [FiniteDimensional ℝ V] (φ : V ≃ₗᵢ[ℝ] V) {w : ℕ}
    (hw : finrank ℝ (isometryFixed φ) + w = finrank ℝ V) :
    LinearMap.det (φ.toLinearEquiv : V →ₗ[ℝ] V) = (-1) ^ w := by
  induction w generalizing φ with
  | zero =>
    have h1 : isometryFixed φ = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    have h2 : (φ.toLinearEquiv : V →ₗ[ℝ] V) = LinearMap.id := LinearMap.ext fun v =>
      mem_isometryFixed.1 (h1 ▸ Submodule.mem_top : v ∈ isometryFixed φ)
    rw [h2, LinearMap.det_id, pow_zero]
  | succ w ih =>
    obtain ⟨v, hv⟩ : ∃ v, v ∉ isometryFixed φ := by
      by_contra h
      push Not at h
      rw [Submodule.eq_top_iff'.2 h, finrank_top] at hw
      omega
    have hx : φ v - v ≠ 0 := sub_ne_zero.2 hv
    set R := (ℝ ∙ (φ v - v))ᗮ.reflection with hR
    have hRv : R (φ v) = v := Submodule.reflection_sub (φ.norm_map v)
    -- `R ∘ φ` fixes the fixed subspace of `φ` and `v`
    have h1 : isometryFixed φ ⊔ (ℝ ∙ v) ≤ isometryFixed (R * φ) := by
      refine sup_le (fun u hu => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hRv)
      change R (φ u) = u
      rw [mem_isometryFixed.1 hu]
      refine Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_)
      have h2 := φ.inner_map_map v u
      rw [mem_isometryFixed.1 hu] at h2
      rw [inner_sub_left, h2, sub_self]
    have h2 : isometryFixed (R * φ) ⊓ (ℝ ∙ (φ v - v))ᗮ ≤ isometryFixed φ := by
      rintro u ⟨hu, hu'⟩
      have h3 : R (φ u) = u := hu
      have h4 : R u = u := Submodule.reflection_mem_subspace_eq_self hu'
      exact R.injective (h3.trans h4.symm)
    have h3 := Submodule.finrank_mono h1
    rw [Submodule.finrank_sup_span_singleton hv] at h3
    have h4 := Submodule.finrank_mono h2
    have h5 := Submodule.finrank_sup_add_finrank_inf_eq (isometryFixed (R * φ))
      (ℝ ∙ (φ v - v))ᗮ
    have h5' := Submodule.finrank_le (isometryFixed (R * φ) ⊔ (ℝ ∙ (φ v - v))ᗮ)
    have h6 := (ℝ ∙ (φ v - v)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hx] at h6
    have h7 := ih (R * φ) (by omega)
    have h8 : LinearMap.det ((R * φ).toLinearEquiv : V →ₗ[ℝ] V) =
        LinearMap.det (R.toLinearEquiv : V →ₗ[ℝ] V) *
          LinearMap.det (φ.toLinearEquiv : V →ₗ[ℝ] V) := by
      rw [← LinearMap.det_comp]
      rfl
    rw [h8, hR, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton hx, pow_one] at h7
    rw [pow_succ, ← h7]
    ring

end Det

/-- **Points of a slice off the stratum of its centre**: a point `ψ⁻¹(v)` of a linear slice at `z`
that does not have the type of `z` has a point of the same type in the slice, with the same isotropy
group, whose stratum has smaller codimension than that of `z`. -/
theorem exists_stratumCodim_lt {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M] {n : ℕ} {z : M}
    {S : Set M} (hS : IsSlice G z S) {m : ℕ}
    {ρ : stabilizer G z →* Matrix.orthogonalGroup (Fin m) ℝ} {ψ : S ≃ₜ EuclideanSpace ℝ (Fin m)}
    (hψ : ∀ (h : stabilizer G z) (v : EuclideanSpace ℝ (Fin m)),
      ((ψ.symm (orthogonalOp ρ h v) : S) : M) = (h : G) • (ψ.symm v : M))
    (hch : ∃ e F, IsStrataChart G n z e F) {v : EuclideanSpace ℝ (Fin m)}
    (hv : v ∉ orthogonalFixed ρ) :
    ∃ v', (∀ k, orthogonalOp ρ k v = v → orthogonalOp ρ k v' = v') ∧ v' ∉ orthogonalFixed ρ ∧
      stratumCodim G n (ψ.symm v' : M) < stratumCodim G n z := by
  obtain ⟨e, F, he⟩ := hch
  set v₀ := ψ ⟨z, hS.mem⟩
  have hv₀ : v₀ ∈ orthogonalFixed ρ :=
    (mem_pointsOfType_iff_mem_orthogonalFixed hS hψ ⟨z, hS.mem⟩).1 (mem_pointsOfType_stabilizer z)
  have hcont : Continuous fun t : ℝ => (ψ.symm (v₀ + t • v) : M) := by fun_prop
  have h0 : (ψ.symm (v₀ + (0 : ℝ) • v) : M) = z := by simp [v₀]
  have hr : ∀ᶠ t : ℝ in 𝓝[≠] 0, (ψ.symm (v₀ + t • v) : M) ∈ range e :=
    mem_nhdsWithin_of_mem_nhds (hcont.continuousAt.preimage_mem_nhds
      (by rw [h0]; exact he.isOpenEmbedding.isOpen_range.mem_nhds ⟨0, he.apply_zero⟩))
  obtain ⟨t, ⟨p, hp⟩, ht⟩ := (hr.and self_mem_nhdsWithin).exists
  have ht0 : t ≠ 0 := ht
  have hvt : v₀ + t • v ∉ orthogonalFixed ρ := fun h => hv
    (((orthogonalFixed ρ).smul_mem_iff ht0).1 (((orthogonalFixed ρ).add_mem_iff_right hv₀).1 h))
  refine ⟨v₀ + t • v, fun k hk => ?_, hvt, ?_⟩
  · rw [map_add, map_smul, hk, mem_orthogonalFixed.1 hv₀]
  · rw [← hp]
    refine he.codim_lt p fun hpF => hvt ?_
    have h1 : (ψ.symm (v₀ + t • v) : M) ∈ pointsOfType G (stabilizer G z) := by
      rw [← hp]
      exact he.orbitType_eq_of_mem hpF
    have h2 := (mem_pointsOfType_iff_mem_orthogonalFixed hS hψ _).1 h1
    rwa [ψ.apply_symm_apply] at h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {M : Type u} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]
  [PreconnectedSpace (orbitRel.Quotient G M)]

include I

omit [SecondCountableTopology M] in
/-- An orbit is exceptional exactly when it has the dimension of the principal orbits but another
type. -/
theorem isExceptionalOrbit_iff_coveringDim (hM : IsLocallySmooth G M) {K : Subgroup G}
    (hK : IsPrincipalIsotropy G M K) (x : M) :
    IsExceptionalOrbit G x ↔
      coveringDim (orbit G x) = coveringDim (G ⧸ K) ∧ x ∉ pointsOfType G K := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  obtain ⟨y, -⟩ := id hK.1
  have : Nonempty M := ⟨y⟩
  obtain ⟨-, hKd⟩ := hK.isOpen_dense_pointsOfType hG hM
  rw [← mem_exceptionalSet_iff hG hM hK, exceptionalSet, mem_ofPred_eq, hKd.closure_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ x, h⟩⟩

/-- **Orbits of maximal dimension are orientable** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary IV.4.5, p. 188): let a compact Lie group `G` act locally smoothly on `M`,
Hausdorff, second countable and locally Euclidean of dimension `n`, with `M/G` connected and all
orbits connected, and let `d` be the dimension of the principal orbits. If `M` has only trivial
double covers, then every orbit of dimension `d` is orientable. -/
theorem isOrientable_orbit_of_coveringDim_eq (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) (horb : ∀ y : M, IsPreconnected (orbit G y))
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) {K : Subgroup G}
    (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d) {x : M}
    (hx : coveringDim (orbit G x) = d) :
    Cech.IsLocallyEuclidean d (orbit G x) ∧ Cech.IsOrientable ℤ d (orbit G x) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have hcl : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  obtain ⟨c, hcd, hc⟩ := exists_coveringDim_quotient_eq hG hcl
  have hcd' : c = d := by
    rw [coveringDim_orbit, hcd] at hx
    exact_mod_cast hx
  subst hcd'
  have hb : Cech.IsLocallyEuclidean c (orbit G x) :=
    (Cech.isLocallyEuclidean_iff.2 hc).homeomorph (quotientStabilizerHomeomorphOrbit x)
  refine ⟨hb, isOrientable_orbit_of_not_isSingularOrbit I hM hMn horb hT ?_ hb⟩
  by_cases hp : IsPrincipalOrbit G x
  · obtain ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ := hK.trichotomy hG x
    exacts [h, (h hp).elim, (h hp).elim]
  · have hE := (isExceptionalOrbit_iff_coveringDim I hM hK x).2
      ⟨hx.trans hd.symm, fun h => hp ((isPrincipalOrbit_iff_mem_pointsOfType hK).2 h)⟩
    obtain ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩ := hK.trichotomy hG x
    exacts [(hp h).elim, h, (h hE).elim]

/-- **The codimension of the set of exceptional orbits is even** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise IV.10, p. 223): let a compact Lie group `G` act locally smoothly on
`M`, Hausdorff, second countable and locally Euclidean of dimension `n`, with `M/G` connected and
all orbits connected. If `M` has only trivial double covers and there are exceptional orbits, then
the set `E` of the points on exceptional orbits has a dimension `e ≤ n` such that `n - e` is
even. -/
theorem exists_coveringDim_isExceptionalOrbit_eq (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) (horb : ∀ y : M, IsPreconnected (orbit G y))
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M))
    (hE : {y : M | IsExceptionalOrbit G y}.Nonempty) :
    ∃ e : ℕ, coveringDim {y : M | IsExceptionalOrbit G y} = e ∧ e ≤ n ∧ Even (n - e) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have := hM.metrizableSpace hG
  have hch := exists_strataChart I hM hMn
  -- a point `z` of `E` with a stratum of least codimension
  obtain ⟨z, hz, hmin⟩ : ∃ z, IsExceptionalOrbit G z ∧
      ∀ y, IsExceptionalOrbit G y → stratumCodim G n z ≤ stratumCodim G n y := by
    obtain ⟨z, hz, hmin⟩ := WellFounded.has_min (measure (stratumCodim G n (M := M))).wf _ hE
    exact ⟨z, hz, fun y hy => not_lt.1 (hmin y hy)⟩
  have : Nonempty M := ⟨z⟩
  obtain ⟨K, hK, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth (X := M) hG hM
  have hloc : ∀ y : M, IsLocallyEuclideanAt (⟨y, mem_pointsOfType_stabilizer y⟩ :
      pointsOfTypeSubMulAction G (stabilizer G y)) (stratumDim G y) ∧ stratumDim G y ≤ n := by
    intro y
    obtain ⟨S, hS, m, ρ, ψ, hρ, hψ⟩ := hM y
    obtain ⟨c, -, hc⟩ := exists_coveringDim_quotient_eq hG
      (TauCeti.isClosed_stabilizer (x := y) (continuous_id.smul continuous_const))
    have h1 := (isLocallyEuclideanAt_pointsOfType_of_slice hM hS hψ hc).1
    obtain ⟨c', b', -, -, h2, h3⟩ := exists_stratumDim_eq_add I hM hMn y
    exact ⟨by rwa [stratumDim_eq h1], by omega⟩
  refine ⟨stratumDim G z, le_antisymm ?_ ?_, (hloc z).2, ?_⟩
  · have h1 := coveringDim_add_le_of_forall_pointsOfType hG hM (k := 0) (d := stratumDim G z)
      (Z := {y : M | IsExceptionalOrbit G y}) fun y hy => ⟨_, (hloc y).1, ?_⟩
    · simpa using h1
    · have h2 := hmin y hy
      have h3 := (hloc y).2
      have h4 := (hloc z).2
      rw [stratumCodim, stratumCodim] at h2
      exact_mod_cast (by omega : stratumDim G y + 0 ≤ stratumDim G z)
  · have hzE := (isExceptionalOrbit_iff_coveringDim I hM hK z).1 hz
    have hsub : ∀ y : pointsOfTypeSubMulAction G (stabilizer G z) (X := M),
        IsExceptionalOrbit G (y : M) := fun y => by
      have hy : orbitTypeOf G (y : M) = orbitTypeOf G z := y.2
      refine (isExceptionalOrbit_iff_coveringDim I hM hK _).2 ⟨?_, fun h => hzE.2 ?_⟩
      · rw [← hzE.1, coveringDim_orbit, coveringDim_orbit]
        exact coveringDim_quotient_eq_of_mk_eq hy
      · exact hy.symm.trans h
    let i : pointsOfTypeSubMulAction G (stabilizer G z) (X := M) →
        {y : M | IsExceptionalOrbit G y} := fun y => ⟨y, hsub y⟩
    have hi : IsEmbedding i := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
      (IsEmbedding.subtypeVal : IsEmbedding
        (Subtype.val : pointsOfTypeSubMulAction G (stabilizer G z) (X := M) → M))
    exact (hloc z).1.le_coveringDim_of_isEmbedding hi
  · change Even (stratumCodim G n z)
    have hns : ¬IsSingularOrbit G z := by
      obtain ⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩ := hK.trichotomy hG z
      exacts [(h hz).elim, h, (h hz).elim]
    obtain ⟨S, hS, m, ρ, ψ, hρ, hψ⟩ := hM z
    obtain ⟨N, -, hN, hNpr, -, hNs⟩ := exists_kernel_slice I hM hS hρ hψ hns
    have hfin := finrank_orthogonalFixed_add_stratumCodim I hM hMn hS hψ
    -- an element `k` that acts nontrivially
    obtain ⟨k, hk⟩ : ∃ k, k ∉ N := by
      by_contra h
      push Not at h
      exact hz.1 ((isPrincipalOrbit_iff_forall_smul_eq ρ ψ hG hM hS hρ hψ).2
        fun k v => hN k (h k) v)
    have hfix : isometryFixed (orthogonalIsometry ρ k) = orthogonalFixed ρ := by
      refine le_antisymm (fun v hv => ?_) fun v hv => mem_orthogonalFixed.1 hv k
      by_contra hvF
      obtain ⟨v', h1, -, h3⟩ := exists_stratumCodim_lt hS hψ (hch z) hvF
      have h4 : IsExceptionalOrbit G (ψ.symm v' : M) := by
        have hnp : ¬IsPrincipalOrbit G (ψ.symm v' : M) := fun h => hk (hNpr v' h k (h1 k hv))
        obtain ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩ := hK.trichotomy hG (ψ.symm v' : M)
        exacts [(hnp h).elim, h, (hNs v' h).elim]
      exact absurd (hmin _ h4) (not_le.2 h3)
    have hdet := det_linearIsometryEquiv_eq (orthogonalIsometry ρ k)
      (w := stratumCodim G n z) (by rw [hfix, finrank_euclideanSpace_fin, hfin])
    rw [det_orthogonalIsometry_eq_one I hM hMn horb hT hS hρ hψ hns k] at hdet
    by_contra hodd
    rw [(Nat.not_even_iff_odd.1 hodd).neg_one_pow] at hdet
    norm_num at hdet

end TopComb
