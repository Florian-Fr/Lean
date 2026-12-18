module

public import TopComb.TransformationGroups.StrataHomogeneous
public import TopComb.TransformationGroups.LocallySmoothRestrict
public import TopComb.TransformationGroups.LocallySmoothOrbitTypes
public import TopComb.TransformationGroups.OrbitTypeBundle
public import TopComb.TransformationGroups.OrthogonalOrbitTypes

/-!
# The orbit-type strata of a locally smooth action

Section IV.3 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), from Theorem IV.3.3 on: for a compact Lie group `G` acting locally smoothly on `X`, the set
`X_(K)` of points of type `G/K` (`TopComb.pointsOfType`) and its image `X*_(K)` in `X/G`.

* `quotientPointsOfType`, `singularSet`, `exceptionalSet`: the image `X*_(K)` of `X_(K)` in `X/G`
  and the sets `B_(K)`, `E_(K)` of points of the closure of `X_(K)` on orbits of smaller
  dimension, and of the same dimension but another type;
* `isLocallyClosed_pointsOfType`, `closure_pointsOfType_subset`: `X_(K)` is locally closed and its
  closure has only orbit types `≤ G/K` in the book's order (Theorem IV.3.3);
* `isLocallyEuclideanAt_pointsOfType_of_slice`: near a point `y` with a linear slice `S ≅ ℝᵐ` on
  which `G_y` acts by `ρ`, `X_(G_y)` is locally Euclidean of dimension `dim G/G_y + dim (ℝᵐ)^ρ` and
  `X*_(G_y)` of dimension `dim (ℝᵐ)^ρ`;
* `IsSlice.exists_cone_le_coveringDim`: if a point `s` of the slice has a coordinate not fixed by
  `ρ`, moving `s` along the fixed vectors and radially gives embedded copies of
  `ℝ^(dim (ℝᵐ)^ρ + 1)` in `X*_(G_s)` and of `G/G_s × ℝ^(dim (ℝᵐ)^ρ + 1)` in `X_(G_s)`;
* `exists_local_strata`: the resulting local dimension data at any point of a locally smooth
  action on a metrizable space.
-/

@[expose] public section

noncomputable section

open Set Topology Module TopologicalSpace MulAction Function

open scoped Pointwise

namespace TopComb

/-! ### The strata and their images in the orbit space -/

section Defs

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- **The image of a stratum in the orbit space**: the set `X*_(K)` of orbits of type `G/K`. -/
def quotientPointsOfType (K : Subgroup G) : Set (orbitRel.Quotient G X) :=
  Quotient.mk (orbitRel G X) '' pointsOfType G K

/-- **The set `B_(K)`** (Bredon, *Introduction to Compact Transformation Groups*, p. 183): points
of the closure of `X_(K)` whose orbit has dimension less than `dim G/K`. For a principal isotropy
group `K` these are the points on singular orbits. -/
def singularSet [TopologicalSpace G] [TopologicalSpace X] (K : Subgroup G) : Set X :=
  {x | x ∈ closure (pointsOfType G K) ∧ coveringDim (orbit G x) < coveringDim (G ⧸ K)}

/-- **The set `E_(K)`** (Bredon, *Introduction to Compact Transformation Groups*, p. 183): points
of the closure of `X_(K)` whose orbit has dimension `dim G/K` but type different from `G/K`. For a
principal isotropy group `K` these are the points on exceptional orbits. -/
def exceptionalSet [TopologicalSpace G] [TopologicalSpace X] (K : Subgroup G) : Set X :=
  {x | x ∈ closure (pointsOfType G K) ∧ coveringDim (orbit G x) = coveringDim (G ⧸ K) ∧
    x ∉ pointsOfType G K}

variable {G}

@[simp]
theorem mem_pointsOfTypeSubMulAction {K : Subgroup G} {x : X} :
    x ∈ pointsOfTypeSubMulAction G K ↔ x ∈ pointsOfType G K :=
  Iff.rfl

/-- A point of `X_(K)` has type `G/G_x`, so `X_(K) = X_(G_x)`. -/
theorem pointsOfType_eq_of_mem {K : Subgroup G} {x : X} (hx : x ∈ pointsOfType G K) :
    pointsOfType G K = (pointsOfType G (stabilizer G x) : Set X) := by
  ext y
  change orbitTypeOf G y = OrbitType.mk K ↔ orbitTypeOf G y = OrbitType.mk (stabilizer G x)
  rw [show OrbitType.mk (stabilizer G x) = OrbitType.mk K from hx]

theorem mem_pointsOfType_stabilizer (x : X) : x ∈ pointsOfType G (stabilizer G x) :=
  rfl

/-- The preimage of `X*_(K)` in `X` is `X_(K)`. -/
theorem preimage_quotientPointsOfType (K : Subgroup G) :
    Quotient.mk (orbitRel G X) ⁻¹' quotientPointsOfType G K = pointsOfType G K := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hxy.symm
    exact smul_mem_pointsOfType _ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The image of `X_(K)` in `X/G` is the range of the embedding `X_(K)/G → X/G`. -/
theorem range_orbitSpaceMap_pointsOfType (K : Subgroup G) :
    range (orbitSpaceMap ((↑) : pointsOfTypeSubMulAction G K (X := X) → X)
      fun g s => SubMulAction.val_smul g s) = quotientPointsOfType G K := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    induction z using Quotient.inductionOn with
    | h z => exact ⟨z, z.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩

end Defs

/-! ### Theorem IV.3.3: local closedness and the closure of a stratum -/

section Closure

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **The closure of a stratum** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.3.3). The closure of `X_(K)` consists of orbits of type at most `G/K`. -/
theorem closure_pointsOfType_subset [T2Space X] (K : Subgroup G) :
    closure (pointsOfType G K : Set X) ⊆ pointsOfTypeLE G K :=
  closure_minimal pointsOfType_subset_pointsOfTypeLE isClosed_pointsOfTypeLE

/-- **Strata are locally closed** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.3.3). For a compact Lie group acting on a completely regular Hausdorff space, `X_(K)`
is locally closed: it is the difference of the closed sets of points of type `≤ G/K` and of type
`< G/K`. -/
theorem isLocallyClosed_pointsOfType (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [CompletelyRegularSpace X] [T2Space X] (K : Subgroup G) :
    IsLocallyClosed (pointsOfType G K : Set X) := by
  rcases (pointsOfType G K : Set X).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]
    exact isClosed_empty.isLocallyClosed
  rw [pointsOfType_eq_of_mem hx, pointsOfType_eq_diff (TauCeti.isClosed_stabilizer (x := x)
    (continuous_id.smul continuous_const)), sdiff_eq]
  exact isClosed_pointsOfTypeLE.isLocallyClosed.inter
    (isClosed_pointsOfTypeLT hG).isOpen_compl.isLocallyClosed

/-- A point of a slice at `y` whose isotropy group is conjugate to `G_y` has isotropy group
`G_y`. -/
theorem IsSlice.stabilizer_eq_of_mem_pointsOfType [T2Space X] {y : X} {S : Set X}
    (hS : IsSlice G y S) {s : X} (hs : s ∈ S) (hsy : s ∈ pointsOfType G (stabilizer G y)) :
    stabilizer G s = stabilizer G y := by
  have hle : stabilizer G s ≤ stabilizer G y := fun g hg =>
    hS.mem_stabilizer hs (by rw [mem_stabilizer_iff.1 hg]; exact hs)
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 hsy.symm
  exact (eq_of_le_of_map_conj_eq (TauCeti.isClosed_stabilizer (x := s)
    (continuous_id.smul continuous_const)) hle ha).symm

end Closure

/-! ### Spaces with one orbit type -/

section OneType

variable {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **Local Euclidean structure for one orbit type.** Let all orbits of `Y` have type `G/G_y` and
let every point have a slice. If a slice `S` at `y` is locally Euclidean of dimension `b` at `y`
and `G/G_y` is locally Euclidean of dimension `c`, then `Y/G` is locally Euclidean of dimension `b`
at `G(y)` and `Y` is locally Euclidean of dimension `c + b` at `y` (the local products
`G/G_y × A ≅ π⁻¹(A)` of Theorem II.5.8). -/
theorem isLocallyEuclideanAt_of_forall_isOrbitOfType {y : Y}
    (hY : ∀ z : Y, IsOrbitOfType (orbit G z) (stabilizer G y))
    (hslice : ∀ z : Y, ∃ S : Set Y, IsSlice G z S) {S : Set Y} (hS : IsSlice G y S) {b c : ℕ}
    (hSb : IsLocallyEuclideanAt (⟨y, hS.mem⟩ : S) b)
    (hc : ∀ q : G ⧸ stabilizer G y, IsLocallyEuclideanAt q c) :
    IsLocallyEuclideanAt (Quotient.mk (orbitRel G Y) y) b ∧ IsLocallyEuclideanAt y (c + b) := by
  have hx₀ : y ∈ fixedSubMulAction (stabilizer G y) Y := fun _ hh => hh
  have h1 : IsLocallyEuclideanAt (Quotient.mk (orbitRel G Y) y) b :=
    hSb.map (hS.isOpenEmbedding_orbitRel_mk hY hx₀)
  refine ⟨h1, ?_⟩
  obtain ⟨A, φ, hA, hqA, hφπ, -⟩ :=
    exists_localTrivialization_of_isSlice hY hslice (Quotient.mk (orbitRel G Y) y)
  have hU : IsOpen (Quotient.mk (orbitRel G Y) ⁻¹' A) := hA.preimage continuous_quotient_mk'
  set p := φ.symm ⟨y, hqA⟩
  have hp2 : p.2 = ⟨Quotient.mk _ y, hqA⟩ := by
    apply Subtype.ext
    rw [← hφπ p, Homeomorph.apply_symm_apply]
  have h2 : IsLocallyEuclideanAt p.2 b := by
    rw [hp2]
    exact h1.of_map hA.isOpenEmbedding_subtypeVal
  have h3 := ((hc p.1).prod h2).map φ.isOpenEmbedding
  rw [Prod.mk.eta, Homeomorph.apply_symm_apply] at h3
  exact h3.map hU.isOpenEmbedding_subtypeVal

end OneType

/-! ### Linear slices -/

section Fixed

variable {L : Type*} [Group L] {m : ℕ}

/-- The subspace of vectors fixed by an orthogonal representation `ρ`. -/
def orthogonalFixed (ρ : L →* Matrix.orthogonalGroup (Fin m) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  ⨅ h : L, LinearMap.ker ((orthogonalOp ρ h : _ →L[ℝ] _).toLinearMap - LinearMap.id)

theorem mem_orthogonalFixed {ρ : L →* Matrix.orthogonalGroup (Fin m) ℝ}
    {v : EuclideanSpace ℝ (Fin m)} : v ∈ orthogonalFixed ρ ↔ ∀ h : L, orthogonalOp ρ h v = v := by
  simp [orthogonalFixed, sub_eq_zero]

/-- An orthogonal representation preserves inner products. -/
theorem inner_orthogonalOp_apply (ρ : L →* Matrix.orthogonalGroup (Fin m) ℝ) (h : L)
    (u v : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (orthogonalOp ρ h u) (orthogonalOp ρ h v) = inner ℝ u v := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
    norm_orthogonalOp_apply, norm_orthogonalOp_apply, norm_orthogonalOp_apply]

/-- An orthogonal representation preserves the orthogonal complement of its fixed vectors. -/
theorem orthogonalOp_mem_orthogonal (ρ : L →* Matrix.orthogonalGroup (Fin m) ℝ) (h : L)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ (orthogonalFixed ρ)ᗮ) :
    orthogonalOp ρ h w ∈ (orthogonalFixed ρ)ᗮ := by
  intro f hf
  rw [← mem_orthogonalFixed.1 hf h, inner_orthogonalOp_apply]
  exact hw f hf

/-- **The radial and fixed directions of a linear slice.** Let `w ⊥ (ℝᵐ)^ρ` be nonzero and put
`κ(a, t) = a + eᵗ w` for `a ∈ (ℝᵐ)^ρ`, `t ∈ ℝ`. If `ρ(h) κ(p) = κ(p')`, then `p = p'`. -/
theorem eq_of_orthogonalOp_apply_eq (ρ : L →* Matrix.orthogonalGroup (Fin m) ℝ)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ (orthogonalFixed ρ)ᗮ) (hw0 : w ≠ 0) (h : L)
    {p p' : orthogonalFixed ρ × ℝ}
    (hp : orthogonalOp ρ h ((p.1 : EuclideanSpace ℝ (Fin m)) + Real.exp p.2 • w) =
      (p'.1 : EuclideanSpace ℝ (Fin m)) + Real.exp p'.2 • w) : p = p' := by
  rw [map_add, map_smul, mem_orthogonalFixed.1 p.1.2 h] at hp
  have hmem : (p.1 : EuclideanSpace ℝ (Fin m)) - p'.1 ∈
      orthogonalFixed ρ ⊓ (orthogonalFixed ρ)ᗮ := by
    refine ⟨sub_mem p.1.2 p'.1.2, ?_⟩
    have : (p.1 : EuclideanSpace ℝ (Fin m)) - p'.1 =
        Real.exp p'.2 • w - Real.exp p.2 • orthogonalOp ρ h w := by
      rw [sub_eq_sub_iff_add_eq_add, hp, add_comm]
    rw [this]
    exact sub_mem (Submodule.smul_mem _ _ hw)
      (Submodule.smul_mem _ _ (orthogonalOp_mem_orthogonal ρ h hw))
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
  have h1 : p.1 = p'.1 := Subtype.ext hmem
  rw [hmem, add_right_inj] at hp
  have h2 := congrArg norm hp
  rw [norm_smul, norm_smul, norm_orthogonalOp_apply, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le] at h2
  have h3 : Real.exp p.2 = Real.exp p'.2 := mul_right_cancel₀ (norm_ne_zero_iff.2 hw0) h2
  exact Prod.ext h1 (Real.exp_injective h3)

/-- With `w` as above, `ρ(h)` fixes `a + eᵗ w` exactly when it fixes `w`. -/
theorem orthogonalOp_apply_add_eq_iff (ρ : L →* Matrix.orthogonalGroup (Fin m) ℝ)
    {w : EuclideanSpace ℝ (Fin m)} (h : L) (p : orthogonalFixed ρ × ℝ) :
    orthogonalOp ρ h ((p.1 : EuclideanSpace ℝ (Fin m)) + Real.exp p.2 • w) =
        (p.1 : EuclideanSpace ℝ (Fin m)) + Real.exp p.2 • w ↔ orthogonalOp ρ h w = w := by
  rw [map_add, map_smul, mem_orthogonalFixed.1 p.1.2 h, add_right_inj]
  exact ⟨fun h' => smul_right_injective _ (Real.exp_pos _).ne' h', fun h' => by rw [h']⟩

end Fixed

section LinearSlice

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {y : X} {S : Set X} {m : ℕ} {ρ : stabilizer G y →* Matrix.orthogonalGroup (Fin m) ℝ}
  {ψ : S ≃ₜ EuclideanSpace ℝ (Fin m)}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] in
/-- In a linear slice, `h ∈ G_y` fixes `s` exactly when `ρ(h)` fixes the coordinate of `s`. -/
theorem orthogonalOp_apply_eq_iff
    (hψ : ∀ (h : stabilizer G y) (v : EuclideanSpace ℝ (Fin m)),
      ((ψ.symm (orthogonalOp ρ h v) : S) : X) = (h : G) • (ψ.symm v : X))
    (h : stabilizer G y) (s : S) : orthogonalOp ρ h (ψ s) = ψ s ↔ (h : G) • (s : X) = s := by
  rw [← ψ.symm.injective.eq_iff, Subtype.ext_iff, hψ, ψ.symm_apply_apply]

/-- In a linear slice at `y`, the points of type `G/G_y` are those whose coordinates are fixed by
the representation. -/
theorem mem_pointsOfType_iff_mem_orthogonalFixed [T2Space X] (hS : IsSlice G y S)
    (hψ : ∀ (h : stabilizer G y) (v : EuclideanSpace ℝ (Fin m)),
      ((ψ.symm (orthogonalOp ρ h v) : S) : X) = (h : G) • (ψ.symm v : X)) (s : S) :
    (s : X) ∈ pointsOfType G (stabilizer G y) ↔ ψ s ∈ orthogonalFixed ρ := by
  rw [mem_orthogonalFixed]
  constructor
  · intro hs h
    rw [orthogonalOp_apply_eq_iff hψ]
    have := hS.stabilizer_eq_of_mem_pointsOfType s.2 hs
    have hh : (h : G) ∈ stabilizer G (s : X) := by rw [this]; exact h.2
    exact hh
  · intro hs
    have hle : stabilizer G (s : X) ≤ stabilizer G y := fun g hg =>
      hS.mem_stabilizer s.2 (by rw [mem_stabilizer_iff.1 hg]; exact s.2)
    have : stabilizer G (s : X) = stabilizer G y :=
      le_antisymm hle fun g hg => (orthogonalOp_apply_eq_iff hψ ⟨g, hg⟩ s).1 (hs ⟨g, hg⟩)
    change OrbitType.mk _ = _
    rw [this]

/-- **Local Euclidean structure of a stratum at a linear slice** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem IV.3.3). Let `S ≅ ℝᵐ` be a linear slice at `y` on which `G_y` acts
by `ρ`, and let `G/G_y` be locally Euclidean of dimension `c`. Then `X_(G_y)` is locally Euclidean
of dimension `c + dim (ℝᵐ)^ρ` at `y` and `X*_(G_y)` is locally Euclidean of dimension
`dim (ℝᵐ)^ρ` at `G(y)`: near `y`, `X_(G_y)` is the product of `G/G_y` with the fixed set of the
slice, `(ℝᵐ)^ρ`. -/
theorem isLocallyEuclideanAt_pointsOfType_of_slice (hX : IsLocallySmooth G X) [T2Space X]
    (hS : IsSlice G y S)
    (hψ : ∀ (h : stabilizer G y) (v : EuclideanSpace ℝ (Fin m)),
      ((ψ.symm (orthogonalOp ρ h v) : S) : X) = (h : G) • (ψ.symm v : X)) {c : ℕ}
    (hc : ∀ q : G ⧸ stabilizer G y, IsLocallyEuclideanAt q c) :
    IsLocallyEuclideanAt (⟨y, mem_pointsOfType_stabilizer y⟩ :
        pointsOfTypeSubMulAction G (stabilizer G y)) (c + finrank ℝ (orthogonalFixed ρ)) ∧
      IsLocallyEuclideanAt (⟨Quotient.mk _ y, y, mem_pointsOfType_stabilizer y, rfl⟩ :
        quotientPointsOfType G (stabilizer G y)) (finrank ℝ (orthogonalFixed ρ)) := by
  set Y := pointsOfTypeSubMulAction G (stabilizer G y) (X := X)
  set y' : Y := ⟨y, mem_pointsOfType_stabilizer y⟩
  have hst : stabilizer G y' = stabilizer G y := SubMulAction.stabilizer_of_subMul y'
  have hY : ∀ z : Y, IsOrbitOfType (orbit G z) (stabilizer G y') := fun z => by
    rw [hst]
    refine orbitTypeOf_eq_mk_iff_isOrbitOfType.1 ?_
    change OrbitType.mk (stabilizer G z) = _
    rw [SubMulAction.stabilizer_of_subMul]
    exact z.2
  have hslice : ∀ z : Y, ∃ T : Set Y, IsSlice G z T := fun z => by
    obtain ⟨T, hT⟩ := hX z
    exact ⟨_, hT.1.preimage_subMulAction Y⟩
  have hT := hS.preimage_subMulAction Y (x := y')
  let f : (Subtype.val ⁻¹' S : Set Y) → orthogonalFixed ρ := fun t =>
    ⟨ψ ⟨t.1.1, t.2⟩, (mem_pointsOfType_iff_mem_orthogonalFixed hS hψ ⟨t.1.1, t.2⟩).1 t.1.2⟩
  have hinc : IsEmbedding (fun t : (Subtype.val ⁻¹' S : Set Y) => (⟨t.1.1, t.2⟩ : S)) :=
    (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
        IsEmbedding fun t : (Subtype.val ⁻¹' S : Set Y) => t.1.1)
  have hf : IsEmbedding f := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
    (ψ.isEmbedding.comp hinc)
  have hfs : Surjective f := fun v => by
    have hv := (mem_pointsOfType_iff_mem_orthogonalFixed hS hψ (ψ.symm v)).2 (by simp)
    exact ⟨⟨⟨_, hv⟩, (ψ.symm v).2⟩, Subtype.ext (by simp [f])⟩
  let e := hf.toHomeomorphOfSurjective hfs
  have hTb : IsLocallyEuclideanAt (⟨y', hT.mem⟩ : (Subtype.val ⁻¹' S : Set Y))
      (finrank ℝ (orthogonalFixed ρ)) :=
    (isLocallyEuclideanAt_finiteDimensional _).of_map e.isOpenEmbedding
  have hc' : ∀ q : G ⧸ stabilizer G y', IsLocallyEuclideanAt q c := by
    rw [hst]
    exact hc
  obtain ⟨h1, h2⟩ := isLocallyEuclideanAt_of_forall_isOrbitOfType hY hslice hT hTb hc'
  refine ⟨h2, ?_⟩
  let e' := (isEmbedding_orbitSpaceMap_subtype Y (G := G)).toHomeomorph.trans
    (Homeomorph.setCongr (range_orbitSpaceMap_pointsOfType (stabilizer G y)))
  exact h1.map e'.isOpenEmbedding

end LinearSlice

/-! ### The cone directions of a linear slice -/

section Cone

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {y : X} {S : Set X} {m : ℕ} {ρ : stabilizer G y →* Matrix.orthogonalGroup (Fin m) ℝ}
  {ψ : S ≃ₜ EuclideanSpace ℝ (Fin m)}

omit [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] in
/-- **The cone directions of a linear slice.** Let `S ≅ ℝᵐ` be a linear slice at `y` and let
`s₀ ∈ S` have a coordinate not fixed by `ρ`. Writing `ψ(s₀) = a₀ + w` with `a₀ ∈ (ℝᵐ)^ρ` and
`w ⊥ (ℝᵐ)^ρ`, the map `ι(a, t) = ψ⁻¹(a + eᵗ w)` on `(ℝᵐ)^ρ × ℝ` is continuous, passes through
`s₀`, takes values in `S` with isotropy group `G_{s₀}`, and meets every orbit at most once. -/
theorem IsSlice.exists_coneMap (hS : IsSlice G y S)
    (hψ : ∀ (h : stabilizer G y) (v : EuclideanSpace ℝ (Fin m)),
      ((ψ.symm (orthogonalOp ρ h v) : S) : X) = (h : G) • (ψ.symm v : X))
    (s₀ : S) (hs₀ : ψ s₀ ∉ orthogonalFixed ρ) :
    ∃ ι : orthogonalFixed ρ × ℝ → X, Continuous ι ∧ (∃ p₀, ι p₀ = s₀) ∧ (∀ p, ι p ∈ S) ∧
      (∀ p, stabilizer G (ι p) = stabilizer G (s₀ : X)) ∧
      ∀ (g : G) p p', g • ι p = ι p' → p = p' := by
  set F := orthogonalFixed ρ
  set a₀ : F := F.orthogonalProjectionOnto (ψ s₀)
  set w := ψ s₀ - F.starProjection (ψ s₀)
  have hw : w ∈ Fᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hw0 : w ≠ 0 := fun h => hs₀ (by
    rw [sub_eq_zero] at h
    rw [h]
    exact Submodule.starProjection_apply_mem _ _)
  let κ : F × ℝ → EuclideanSpace ℝ (Fin m) := fun p => (p.1 : _) + Real.exp p.2 • w
  have hκ0 : κ (a₀, 0) = ψ s₀ := by
    change (a₀ : EuclideanSpace ℝ (Fin m)) + Real.exp 0 • w = ψ s₀
    rw [Real.exp_zero, one_smul]
    change (a₀ : EuclideanSpace ℝ (Fin m)) + (ψ s₀ - F.starProjection (ψ s₀)) = ψ s₀
    rw [Submodule.starProjection_apply]
    exact add_sub_cancel _ _
  let ι : F × ℝ → X := fun p => (ψ.symm (κ p) : X)
  have hι0 : ι (a₀, 0) = s₀ := by simp [ι, hκ0]
  have hfix : ∀ (h : stabilizer G y) p, (h : G) • ι p = ι p ↔ orthogonalOp ρ h w = w :=
    fun h p => by
      rw [← orthogonalOp_apply_add_eq_iff ρ h p]
      have := orthogonalOp_apply_eq_iff hψ h (ψ.symm (κ p))
      rw [ψ.apply_symm_apply] at this
      exact this.symm
  refine ⟨ι, continuous_subtype_val.comp (ψ.symm.continuous.comp (by fun_prop)),
    ⟨(a₀, 0), hι0⟩, fun p => (ψ.symm (κ p)).2, fun p => ?_, fun g p p' hg => ?_⟩
  · ext g
    have key : ∀ q, g ∈ stabilizer G (ι q) ↔ ∃ hg : g ∈ stabilizer G y,
        orthogonalOp ρ ⟨g, hg⟩ w = w := fun q => by
      constructor
      · intro hgq
        have hg : g ∈ stabilizer G y :=
          hS.mem_stabilizer (ψ.symm (κ q)).2
            (by rw [mem_stabilizer_iff.1 hgq]; exact (ψ.symm (κ q)).2)
        exact ⟨hg, (hfix ⟨g, hg⟩ q).1 hgq⟩
      · rintro ⟨hg, hgw⟩
        exact (hfix ⟨g, hg⟩ q).2 hgw
    rw [key p, ← hι0, key]
  · have hgy : g ∈ stabilizer G y :=
      hS.mem_stabilizer (ψ.symm (κ p)).2 (by rw [hg]; exact (ψ.symm (κ p')).2)
    refine eq_of_orthogonalOp_apply_eq ρ hw hw0 ⟨g, hgy⟩ ?_
    apply ψ.symm.injective
    apply Subtype.ext
    rw [hψ]
    exact hg

/-- **Lower bounds from the cone directions of a linear slice.** Let `S ≅ ℝᵐ` be a linear slice
at `y` on which `G_y` acts by `ρ`, and let `s₀ ∈ S` have a coordinate not fixed by `ρ`; put
`b = dim (ℝᵐ)^ρ`. There is a preconnected set `A ∋ G(s₀)` of orbits of type `G/G_{s₀}` such that
every subspace of `X/G` containing `A` has dimension `≥ b + 1` and every subspace of `X`
containing the union of the orbits in `A` has dimension `≥ dim G/G_{s₀} + b + 1`. -/
theorem IsSlice.exists_cone_le_coveringDim [MetrizableSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hS : IsSlice G y S)
    (hψ : ∀ (h : stabilizer G y) (v : EuclideanSpace ℝ (Fin m)),
      ((ψ.symm (orthogonalOp ρ h v) : S) : X) = (h : G) • (ψ.symm v : X))
    (s₀ : S) (hs₀ : ψ s₀ ∉ orthogonalFixed ρ) :
    ∃ A : Set (orbitRel.Quotient G X), IsPreconnected A ∧ Quotient.mk _ (s₀ : X) ∈ A ∧
      A ⊆ quotientPointsOfType G (stabilizer G (s₀ : X)) ∧
      (∀ T, A ⊆ T → ((finrank ℝ (orthogonalFixed ρ) + 1 : ℕ) : WithBot ℕ∞) ≤ coveringDim T) ∧
      ∀ T : Set X, Quotient.mk _ ⁻¹' A ⊆ T →
        coveringDim (G ⧸ stabilizer G (s₀ : X)) + (finrank ℝ (orthogonalFixed ρ) + 1 : ℕ) ≤
          coveringDim T := by
  have hXq := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  set F := orthogonalFixed ρ
  set K₀ := stabilizer G (s₀ : X)
  obtain ⟨j, hjc, ⟨p₀, hp₀⟩, -, hjst, hjinj⟩ := hS.exists_coneMap hψ s₀ hs₀
  let f : F × ℝ → orbitRel.Quotient G X := fun p => Quotient.mk _ (j p)
  have hfc : Continuous f := continuous_quotient_mk'.comp hjc
  have hfi : Injective f := fun p p' h => by
    obtain ⟨g, hg⟩ := Quotient.exact h.symm
    exact hjinj g p p' hg
  set B := Metric.ball p₀ (1 : ℝ)
  have hp₀B : p₀ ∈ B := Metric.mem_ball_self one_pos
  have hfin : finrank ℝ (F × ℝ) = finrank ℝ F + 1 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hloc : IsLocallyEuclideanAt p₀ (finrank ℝ F + 1) := by
    rw [← hfin]
    exact isLocallyEuclideanAt_finiteDimensional p₀
  refine ⟨f '' B, (Metric.isConnected_ball one_pos).isPreconnected.image f hfc.continuousOn,
    ⟨p₀, hp₀B, by simp [f, hp₀]⟩, ?_, fun T hT => ?_, fun T hT => ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    refine ⟨j p, ?_, rfl⟩
    change OrbitType.mk _ = OrbitType.mk _
    rw [hjst p]
  · exact le_coveringDim_of_injOn (isCompact_closedBall p₀ 1) Metric.isOpen_ball
      Metric.ball_subset_closedBall hfc hfi.injOn hp₀B hloc hT
  · obtain ⟨c, hcK, hc⟩ := exists_coveringDim_quotient_eq hG
      (TauCeti.isClosed_stabilizer (x := (s₀ : X)) (continuous_id.smul continuous_const))
    have hfix : ∀ p, j p ∈ fixedSubMulAction K₀ X := fun p h hh => by
      have : h ∈ stabilizer G (j p) := by rw [hjst p]; exact hh
      exact this
    let Φ : (G ⧸ K₀) × (F × ℝ) → X := fun z => cosetSMul z.1 ⟨j z.2, hfix z.2⟩
    have hΦc : Continuous Φ := continuous_cosetSMul.comp
      (continuous_fst.prodMk ((hjc.comp continuous_snd).subtype_mk _))
    have hΦi : Injective Φ := by
      rintro ⟨a, p⟩ ⟨a', p'⟩ h
      induction a using QuotientGroup.induction_on with | H g =>
      induction a' using QuotientGroup.induction_on with | H g' =>
      change g • j p = g' • j p' at h
      have h' : (g'⁻¹ * g) • j p = j p' := by rw [mul_smul, h, inv_smul_smul]
      obtain rfl := hjinj _ p p' h'
      refine Prod.ext (QuotientGroup.eq.2 ?_) rfl
      have : (g'⁻¹ * g) ∈ stabilizer G (j p) := h'
      rw [hjst p] at this
      rw [← inv_mem_iff, mul_inv_rev, inv_inv]
      exact this
    have hq1 : ((1 : G) : G ⧸ K₀) ∈ (univ : Set (G ⧸ K₀)) := mem_univ _
    rw [hcK, ← Nat.cast_add]
    refine le_coveringDim_of_injOn (isCompact_univ.prod (isCompact_closedBall p₀ 1))
      (isOpen_univ.prod Metric.isOpen_ball) (prod_mono subset_rfl Metric.ball_subset_closedBall)
      hΦc hΦi.injOn (z := (((1 : G) : G ⧸ K₀), p₀)) ⟨hq1, hp₀B⟩ ((hc _).prod hloc) ?_
    rintro _ ⟨⟨a, p⟩, ⟨-, hp⟩, rfl⟩
    apply hT
    induction a using QuotientGroup.induction_on with | H g =>
    refine ⟨p, hp, ?_⟩
    exact Quotient.sound ⟨g⁻¹, by change g⁻¹ • (g • j p) = j p; exact inv_smul_smul g _⟩

end Cone

/-! ### Local dimension data at a point -/

section Local

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

omit [CompactSpace G] in
/-- Subgroups of the same orbit type have homogeneous spaces of the same dimension. -/
theorem coveringDim_quotient_eq_of_mk_eq [IsTopologicalGroup G] {K L : Subgroup G}
    (h : OrbitType.mk K = OrbitType.mk L) : coveringDim (G ⧸ K) = coveringDim (G ⧸ L) := by
  obtain ⟨a, rfl⟩ := orbitType_mk_eq_mk_iff.1 h
  exact (coveringDim_quotient_map_conj K a).symm

/-- **Local dimension data at a point** (the local analysis behind Theorems IV.3.3 and IV.3.6 of
Bredon, *Introduction to Compact Transformation Groups*). Let a compact Lie group act locally
smoothly on a metrizable space `X` and let `z ∈ X`, with `dim G/G_z = c`. There are `b ∈ ℕ` and
an invariant open neighborhood `U` of `z` such that

* `X_(G_z)` is locally Euclidean of dimension `c + b` at `z` and `X*_(G_z)` of dimension `b`
  at `G(z)`;
* for every stratum `X_(K)` not containing `z` and every `x ∈ U ∩ X_(K)`, there is a
  preconnected set `A ∋ G(x)` of orbits of type `G/K` such that every subspace of `X/G` containing
  `A` has dimension `≥ b + 1` and every subspace of `X` containing the orbits in `A` has dimension
  `≥ dim G/K + b + 1`.

Here `b` is the dimension of the fixed subspace of a linear slice at `z`. -/
theorem exists_local_strata (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [MetrizableSpace X] (z : X) :
    ∃ (U : Set X) (b c : ℕ), IsOpen U ∧ z ∈ U ∧ (∀ g : G, ∀ x ∈ U, g • x ∈ U) ∧
      coveringDim (G ⧸ stabilizer G z) = c ∧
      IsLocallyEuclideanAt (⟨z, mem_pointsOfType_stabilizer z⟩ :
        pointsOfTypeSubMulAction G (stabilizer G z)) (c + b) ∧
      IsLocallyEuclideanAt (⟨Quotient.mk _ z, z, mem_pointsOfType_stabilizer z, rfl⟩ :
        quotientPointsOfType G (stabilizer G z)) b ∧
      ∀ (K : Subgroup G) (x : X), x ∈ U → x ∈ pointsOfType G K → z ∉ pointsOfType G K →
        ∃ A : Set (orbitRel.Quotient G X), IsPreconnected A ∧ Quotient.mk _ x ∈ A ∧
          A ⊆ quotientPointsOfType G K ∧
          (∀ T, A ⊆ T → ((b + 1 : ℕ) : WithBot ℕ∞) ≤ coveringDim T) ∧
          ∀ T : Set X, Quotient.mk _ ⁻¹' A ⊆ T →
            coveringDim (G ⧸ K) + (b + 1 : ℕ) ≤ coveringDim T := by
  have := hG.isTopologicalGroup
  obtain ⟨S, hS, m, ρ, ψ, -, hψ⟩ := hX z
  obtain ⟨c, hcK, hc⟩ := exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (x := z) (continuous_id.smul continuous_const))
  have hloc := isLocallyEuclideanAt_pointsOfType_of_slice hX hS hψ hc
  refine ⟨(univ : Set G) • S, finrank ℝ (orthogonalFixed ρ), c,
    ((isSlice_iff hS.mem).1 hS).2.1, subset_saturation _ hS.mem, fun g x hx => ?_, hcK,
    hloc.1, hloc.2, fun K x hxU hxK hzK => ?_⟩
  · obtain ⟨g', hg'⟩ := mem_univ_smul_iff.1 hx
    exact mem_univ_smul_iff.2 ⟨g * g', by rwa [mul_inv_rev, mul_smul, inv_smul_smul]⟩
  obtain ⟨g, hs⟩ := mem_univ_smul_iff.1 hxU
  obtain ⟨s, rfl⟩ : ∃ s, x = g • s := ⟨g⁻¹ • x, (smul_inv_smul g x).symm⟩
  rw [inv_smul_smul] at hs
  have hsK : s ∈ pointsOfType G K := by
    have := smul_mem_pointsOfType g⁻¹ hxK
    rwa [inv_smul_smul] at this
  have hs₀ : ψ ⟨s, hs⟩ ∉ orthogonalFixed ρ := fun h => hzK <| by
    have hsz := (mem_pointsOfType_iff_mem_orthogonalFixed hS hψ ⟨s, hs⟩).2 h
    exact hsz.symm.trans hsK
  obtain ⟨A, hA, hsA, hAK, h1, h2⟩ := hS.exists_cone_le_coveringDim hG hψ ⟨s, hs⟩ hs₀
  have hKs : OrbitType.mk (stabilizer G s) = OrbitType.mk K := hsK
  refine ⟨A, hA, ?_, ?_, h1, fun T hT => ?_⟩
  · have : Quotient.mk (orbitRel G X) (g • s) = Quotient.mk _ s :=
      Quotient.sound ⟨g, rfl⟩
    rw [this]
    exact hsA
  · rw [quotientPointsOfType, pointsOfType_eq_of_mem hsK]
    exact hAK
  · rw [← coveringDim_quotient_eq_of_mk_eq hKs]
    exact h2 T hT

end Local

end TopComb
