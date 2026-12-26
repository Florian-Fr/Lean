module

public import TopComb.FaceNumbers.SimplicialSphere
public import TopComb.PolyhedralProducts.Manifold
public import TopComb.QuasitoricManifolds.Space

/-!
# Quasitoric manifolds and small covers are manifolds

Let `K` be a simplicial complex on a finite set `ι`, `Λ` a characteristic function with values in
`S^d`, and `σ` a face of `K` with `d` vertices. The points `[z]` of `M(K, Λ)` with `z i ≠ 0` for all
`i ∉ σ` form an open set, and each of them has a unique representative `z` such that `z i` is a
positive multiple of the chosen unit vector for `i ∉ σ`. So this open set is homeomorphic to a
subspace of `(D(E), S(E))^K`, the slice of `σ`.

* `Slice G E K σ`, `isOpenEmbedding_sliceMap`: the slice, and the open embedding into `M(K, Λ)`.
* `isLocallyEuclideanAt_toricSpace`, `nonempty_chartedSpace_toricSpace`: **if the polyhedron of `K`
  is a sphere of dimension `d - 1`, then `M(K, Λ)` is a manifold of dimension `d * dim E`.** No
  condition on the links of `K` is needed. The cases are
  `nonempty_chartedSpace_quasitoricSpace`, of dimension `2d`, and
  `nonempty_chartedSpace_smallCover`, of dimension `d`.
* `standardChart`, `isOpenEmbedding_standardChart`, `smul_standardChart`: **the standard charts.**
  The product of the open unit balls of the `E i`, `i ∈ σ`, is embedded as an open subset of
  `M(K, Λ)`, and the action of `G^d` corresponds to the coordinatewise action of `G^σ` under the
  isomorphism `G^d ≅ G^σ` given by the inverse of the matrix of the columns of `Λ` in `σ`.

## References

* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, Duke
  Math. J. 62 (1991), 417–451.
-/

@[expose] public section

open Set Topology MulAction Metric Module TopComb.FaceRing TopComb.PolyhedralProducts
  PreAbstractSimplicialComplex
open scoped NNReal

namespace TopComb.QuasitoricManifolds

/-! ### The direction of a vector -/

section Direction

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MulAction G E] [SphereAction G E]

theorem base_ne_zero : (SphereAction.base G : E) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [SphereAction.norm_base]; exact one_ne_zero)

variable (E) in
/-- The point `g • e` of the unit sphere for the chosen unit vector `e`. -/
def toSphere (g : G) : sphere (0 : E) 1 :=
  ⟨g • SphereAction.base G, by
    rw [mem_sphere_zero_iff_norm, SphereAction.norm_smul, SphereAction.norm_base]⟩

theorem bijective_toSphere : Function.Bijective (toSphere E : G → sphere (0 : E) 1) := by
  constructor
  · intro g h hgh
    have h₁ : g • (SphereAction.base G : E) = h • SphereAction.base G := congrArg Subtype.val hgh
    rw [eq_comm, ← inv_smul_eq_iff, ← mul_smul] at h₁
    exact inv_mul_eq_one.mp (SphereAction.eq_one_of_smul_eq base_ne_zero h₁)
  · intro x
    obtain ⟨g, hg⟩ := SphereAction.exists_smul_eq (G := G) (x := (SphereAction.base G : E))
      (y := x.1) (by rw [SphereAction.norm_base, mem_sphere_zero_iff_norm.mp x.2])
    exact ⟨g, Subtype.ext hg⟩

variable (G E) in
/-- The group `G` is homeomorphic to the unit sphere of `E`, by the action on the chosen unit
vector. -/
noncomputable def groupSphereHomeomorph [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G E] :
    G ≃ₜ sphere (0 : E) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_toSphere)
    ((continuous_id.smul continuous_const).subtype_mk _)

variable [TopologicalSpace G]

theorem groupSphereHomeomorph_apply [CompactSpace G] [ContinuousSMul G E] (g : G) :
    (groupSphereHomeomorph G E g : E) = g • SphereAction.base G := rfl

open Classical in
variable (G) in
/-- The element of `G` that carries the chosen unit vector to the direction of `x`; it is `1` for
`x = 0`. -/
noncomputable def direction [CompactSpace G] [ContinuousSMul G E] (x : E) : G :=
  if h : x = 0 then 1 else (groupSphereHomeomorph G E).symm (unitVector ⟨x, h⟩)

variable [CompactSpace G] [ContinuousSMul G E]

theorem direction_smul_base (x : E) : direction G x • ‖x‖ • (SphereAction.base G : E) = x := by
  by_cases h : x = 0
  · subst h
    rw [norm_zero, zero_smul]
    exact norm_eq_zero.mp (by rw [SphereAction.norm_smul, norm_zero])
  · rw [direction, dite_eq_right h, SphereAction.smul_real, ← groupSphereHomeomorph_apply,
      Homeomorph.apply_symm_apply]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) x

theorem direction_smul {x : E} (hx : x ≠ 0) (g : G) : direction G (g • x) = g * direction G x := by
  have h₁ := direction_smul_base (G := G) (g • x)
  rw [SphereAction.norm_smul] at h₁
  have h₂ : g • x = (g * direction G x) • ‖x‖ • (SphereAction.base G : E) := by
    rw [mul_smul, direction_smul_base]
  have h₃ := h₁.trans h₂
  rw [eq_comm, ← inv_smul_eq_iff, ← mul_smul] at h₃
  refine inv_mul_eq_one.mp (SphereAction.eq_one_of_smul_eq ?_ h₃)
  exact smul_ne_zero (norm_ne_zero_iff.mpr hx) base_ne_zero

theorem direction_of_eq {x : E} (hx : x ≠ 0) (h : x = ‖x‖ • SphereAction.base G) :
    direction G x = 1 := by
  have h₁ := direction_smul_base (G := G) x
  rw [← h] at h₁
  exact SphereAction.eq_one_of_smul_eq hx h₁

theorem continuousOn_direction : ContinuousOn (direction G : E → G) {x | x ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((groupSphereHomeomorph G E).symm.continuous.comp continuous_unitVector).congr
    fun x => by
      change _ = direction G x.1
      rw [direction, dite_eq_right x.2]
      rfl

end Direction

/-! ### Slices -/

section Slice

variable {S G E ι : Type*} [CommRing S] [CommGroup G] [TopologicalSpace G] [PowerGroup S G]
  [IsTopologicalGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E] [MulAction G E]
  [SphereAction G E] [Fintype ι] {d : ℕ} {Λ : Matrix (Fin d) ι S}

variable (G E) in
/-- The slice of `σ`: the points `z` of `(D(E), S(E))^K` such that `z i` is a positive multiple of
the chosen unit vector for `i ∉ σ`. -/
abbrev Slice (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) : Type _ :=
  {z : momentSub G E K // ∀ i ∉ σ, z.1 i ≠ 0 ∧ z.1 i = ‖z.1 i‖ • SphereAction.base G}

variable {K : PreAbstractSimplicialComplex ι} {σ : Finset ι}

/-- The map from the slice to `M(K, Λ)`. -/
def sliceMap (Λ : Matrix (Fin d) ι S) (z : Slice G E K σ) : toricSpace G E K Λ := toToric Λ z.1

theorem continuous_sliceMap : Continuous (sliceMap Λ : Slice G E K σ → toricSpace G E K Λ) :=
  continuous_quotient_mk'.comp continuous_subtype_val

variable [CompactSpace G] [ContinuousSMul G E]

/-- A point is moved into the slice of `σ` by an element of the kernel that depends continuously on
the point. -/
theorem exists_retraction (h : SpansFace Λ σ) (hσ : σ.card = d) :
    ∃ g : {z : momentSub G E K | ∀ i ∉ σ, z.1 i ≠ 0} → ι → G, Continuous g ∧
      (∀ z, g z ∈ characterKernel G Λ) ∧ ∀ z, ∀ i ∉ σ, g z i = (direction G (z.1.1 i))⁻¹ := by
  classical
  obtain ⟨N, hN⟩ := spansFace_iff.mp h
  have hd : ∀ i ∉ σ, Continuous fun z : {z : momentSub G E K | ∀ i ∉ σ, z.1 i ≠ 0} =>
      (direction G (z.1.1 i))⁻¹ := fun i hi => by
    refine Continuous.inv ?_
    exact (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_direction (G := G) (E := E))).comp
      (((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
        fun z : {z : momentSub G E K | ∀ i ∉ σ, z.1 i ≠ 0} => z.2 i hi)
  let u : {z : momentSub G E K | ∀ i ∉ σ, z.1 i ≠ 0} → ι → G := fun z i =>
    if i ∈ σ then 1 else (direction G (z.1.1 i))⁻¹
  have hu : Continuous u := continuous_pi fun i => by
    by_cases hi : i ∈ σ
    · simp only [u, hi, ite_true]; exact continuous_const
    · simp only [u, hi, ite_false]; exact hd i hi
  refine ⟨fun z => kernelExtend G Λ σ N (u z), (continuous_kernelExtend N).comp hu,
    fun z => kernelExtend_mem hN hσ _, fun z i hi => ?_⟩
  exact (kernelExtend_of_notMem N _ hi).trans (ite_eq_right hi)

/-- **The slice of a face with `d` vertices is an open subset of `M(K, Λ)`.** -/
theorem isOpenEmbedding_sliceMap (h : SpansFace Λ σ) (hσ : σ.card = d) :
    IsOpenEmbedding (sliceMap Λ : Slice G E K σ → toricSpace G E K Λ) := by
  refine .of_continuous_injective_isOpenMap continuous_sliceMap ?_ ?_
  · intro z w hzw
    obtain ⟨g, hg, hgw⟩ := toToric_eq_iff.mp hzw
    have h₁ : g = 1 := by
      refine eq_one_of_mem_characterKernel h hg fun i hi => ?_
      have h₂ : g i • w.1.1 i = z.1.1 i := congrFun (congrArg Subtype.val hgw) i
      have h₃ := congrArg norm h₂
      rw [SphereAction.norm_smul] at h₃
      refine SphereAction.eq_one_of_smul_eq (w.2 i hi).1 (h₂.trans ?_)
      rw [(z.2 i hi).2, ← h₃]
      exact (w.2 i hi).2.symm
    rw [h₁, one_smul] at hgw
    exact Subtype.ext hgw.symm
  · intro U hU
    obtain ⟨g, hgc, hgk, hg⟩ := exists_retraction (G := G) (E := E) (K := K) h hσ
    let O : Set (momentSub G E K) := {z | ∀ i ∉ σ, z.1 i ≠ 0}
    have hO : IsOpen O := by
      have : O = ⋂ i, ⋂ _ : i ∉ σ, {z : momentSub G E K | z.1 i ≠ 0} := by ext; simp [O]
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
        isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)
    let r : O → Slice G E K σ := fun z => ⟨g z • z.1, fun i hi => by
      have h₁ : (g z • z.1).1 i = ‖z.1.1 i‖ • SphereAction.base G := by
        rw [smul_momentSub_apply, hg z i hi, inv_smul_eq_iff]
        exact (direction_smul_base _).symm
      have h₂ : ‖(g z • z.1).1 i‖ = ‖z.1.1 i‖ := norm_smul_momentSub _ _ _
      refine ⟨norm_ne_zero_iff.mp (by rw [h₂]; exact norm_ne_zero_iff.mpr (z.2 i hi)), ?_⟩
      rw [h₂, h₁]⟩
    have hr : Continuous r := (hgc.smul continuous_subtype_val).subtype_mk _
    have hrs (z : Slice G E K σ) : r ⟨z.1, fun i hi => (z.2 i hi).1⟩ = z := by
      have h₁ : g ⟨z.1, fun i hi => (z.2 i hi).1⟩ = 1 :=
        eq_one_of_mem_characterKernel h (hgk _) fun i hi => by
          rw [hg _ i hi, direction_of_eq (z.2 i hi).1 (z.2 i hi).2, inv_one]
      exact Subtype.ext ((congrArg (· • z.1) h₁).trans (one_smul _ z.1))
    have himage : sliceMap Λ '' U = toToric Λ '' (Subtype.val '' (r ⁻¹' U)) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.1, ⟨⟨z.1, fun i hi => (z.2 i hi).1⟩, by rwa [mem_preimage, hrs], rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨r z, hz, toToric_eq_iff.mpr ⟨g z, hgk z, rfl⟩⟩
    rw [himage]
    exact (isOpenQuotientMap_toToric (Λ := Λ)).isOpenMap _
      (hO.isOpenMap_subtype_val _ (hU.preimage hr))

/-- The image of the slice consists of the points `[z]` with `z i ≠ 0` for all `i ∉ σ`. -/
theorem toToric_mem_range_sliceMap (h : SpansFace Λ σ) (hσ : σ.card = d) {z : momentSub G E K}
    (hz : ∀ i ∉ σ, z.1 i ≠ 0) : ∃ w : Slice G E K σ, sliceMap Λ w = toToric Λ z ∧
      ∃ g ∈ characterKernel G Λ, w.1 = g • z := by
  obtain ⟨g, -, hgk, hg⟩ := exists_retraction (G := G) (E := E) (K := K) h hσ
  let z' : {z : momentSub G E K | ∀ i ∉ σ, z.1 i ≠ 0} := ⟨z, hz⟩
  refine ⟨⟨g z' • z, fun i hi => ?_⟩, toToric_eq_iff.mpr ⟨g z', hgk _, rfl⟩, g z', hgk _, rfl⟩
  have h₁ : (g z' • z).1 i = ‖z.1 i‖ • SphereAction.base G := by
    rw [smul_momentSub_apply, hg z' i hi, inv_smul_eq_iff]
    exact (direction_smul_base _).symm
  have h₂ : ‖(g z' • z).1 i‖ = ‖z.1 i‖ := norm_smul_momentSub _ _ _
  exact ⟨norm_ne_zero_iff.mp (by rw [h₂]; exact norm_ne_zero_iff.mpr (hz i hi)), by rw [h₂, h₁]⟩

/-! ### Manifolds -/

variable (G) in
/-- Extension of a family of unit vectors by the chosen unit vector. -/
def extendUnit [DecidableEq ι] (σ : Finset ι) (u : σ → sphere (0 : E) 1) (i : ι) :
    sphere (0 : E) 1 :=
  if h : i ∈ σ then u ⟨i, h⟩ else
    ⟨SphereAction.base G, mem_sphere_zero_iff_norm.mpr SphereAction.norm_base⟩

variable (G E K σ) in
/-- **Polar coordinates on the slice.** The points of the slice of `σ` without zero coordinates
correspond to the pairs of a point of the cone over `K` and a family of unit vectors `u i`,
`i ∈ σ`. -/
noncomputable def slicePolarHomeomorph [DecidableEq ι] :
    orthantCone K × (σ → sphere (0 : E) 1) ≃ₜ {z : Slice G E K σ | ∀ i, z.1.1 i ≠ 0} where
  toFun p :=
    let z := polarHomeomorph (K := K) (E := fun _ : ι => E) (p.1, extendUnit G σ p.2)
    ⟨⟨z.1, fun i hi => ⟨z.2 i, by
      have h : z.1.1 i = Real.exp (-(p.1.1 i : ℝ)) • (SphereAction.base G : E) :=
        congrArg (fun u : sphere (0 : E) 1 => Real.exp (-(p.1.1 i : ℝ)) • u.1) (dite_eq_right hi)
      rw [h, norm_smul, SphereAction.norm_base, mul_one,
        Real.norm_of_nonneg (Real.exp_nonneg _)]⟩⟩, z.2⟩
  invFun z :=
    let p := (polarHomeomorph (K := K) (E := fun _ : ι => E)).symm ⟨z.1.1, z.2⟩
    (p.1, fun i => p.2 i)
  left_inv p := by
    have h := (polarHomeomorph (K := K) (E := fun _ : ι => E)).symm_apply_apply
      (p.1, extendUnit G σ p.2)
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    refine Prod.ext h₁ (funext fun i => ?_)
    exact (congrFun h₂ (i : ι)).trans (dite_eq_left i.2)
  right_inv z := by
    let p := (polarHomeomorph (K := K) (E := fun _ : ι => E)).symm ⟨z.1.1, z.2⟩
    have h : extendUnit G σ (fun i : σ => p.2 i) = p.2 := by
      funext i
      by_cases hi : i ∈ σ
      · exact dite_eq_left hi
      · refine (dite_eq_right hi).trans (Subtype.ext ?_)
        change (SphereAction.base G : E) = ‖z.1.1.1 i‖⁻¹ • z.1.1.1 i
        rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.mpr (z.2 i))]
        exact (z.1.2 i hi).2.symm
    have h' : polarHomeomorph (K := K) (E := fun _ : ι => E) p = ⟨z.1.1, z.2⟩ :=
      Homeomorph.apply_symm_apply _ _
    refine Subtype.ext (Subtype.ext ?_)
    exact (congrArg (fun u => (polarHomeomorph (K := K) (E := fun _ : ι => E) (p.1, u)).1) h).trans
      (congrArg Subtype.val h')
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
      ((polarHomeomorph (K := K) (E := fun _ : ι => E)).continuous.comp
        (continuous_fst.prodMk (continuous_pi fun i => ?_)))) _) _
    by_cases hi : i ∈ σ
    · simp only [extendUnit, hi, dite_true]
      exact (continuous_apply _).comp continuous_snd
    · simp only [extendUnit, hi, dite_false]
      exact continuous_const
  continuous_invFun := by
    have h := (polarHomeomorph (K := K) (E := fun _ : ι => E)).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        fun z : {z : Slice G E K σ | ∀ i, z.1.1 i ≠ 0} => z.2)
    exact (continuous_fst.comp h).prodMk (continuous_pi fun i =>
      (continuous_apply (i : ι)).comp (continuous_snd.comp h))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G E] in
/-- Every point of the slice of a face `σ` with `n` vertices is locally Euclidean. -/
theorem isLocallyEuclideanAt_slice {m k : ℕ}
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (hE : finrank ℝ E = k + 1)
    (z : Slice G E K σ) : IsLocallyEuclideanAt z (m + σ.card * k) := by
  classical
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ hE
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by rw [hE]; simp)
  have hw : ∀ i, ∃ w : E, ‖w‖ ≤ 1 / 2 ∧ z.1.1 i + (1 - ‖z.1.1 i‖) • w ≠ 0 ∧ (i ∉ σ → w = 0) := by
    intro i
    by_cases h : z.1.1 i = 0
    · obtain ⟨w, hw⟩ := exists_norm_eq E (c := 1 / 2) (by norm_num)
      refine ⟨w, hw.le, ?_, fun hi => absurd h (z.2 i hi).1⟩
      rw [h, norm_zero, sub_zero, one_smul, zero_add, ← norm_ne_zero_iff, hw]
      norm_num
    · exact ⟨0, by simp, by simpa using h, fun _ => rfl⟩
  choose w hw hz hw0 using hw
  let φ : Slice G E K σ ≃ₜ Slice G E K σ :=
    (pushProductHomeomorph (K := K) (E := fun _ : ι => E) hw).subtype fun y => by
      refine forall₂_congr fun i hi => ?_
      have : (pushProductHomeomorph (K := K) (E := fun _ : ι => E) hw y).1 i = y.1 i := by
        change y.1 i + (1 - ‖y.1 i‖) • w i = y.1 i
        rw [hw0 i hi, smul_zero, add_zero]
      rw [this]
  refine IsLocallyEuclideanAt.of_map φ.isOpenEmbedding ?_
  have ho : IsOpen {z : Slice G E K σ | ∀ i, z.1.1 i ≠ 0} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne.preimage
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val))
  let y : {z : Slice G E K σ | ∀ i, z.1.1 i ≠ 0} := ⟨φ z, hz⟩
  refine IsLocallyEuclideanAt.map (x := y) ho.isOpenEmbedding_subtypeVal ?_
  refine IsLocallyEuclideanAt.of_map (slicePolarHomeomorph G E K σ).symm.isOpenEmbedding ?_
  have h₁ := isLocallyEuclideanAt_pi (k := fun _ : σ => k) fun i =>
    isLocallyEuclideanAt_unitSphere hE (((slicePolarHomeomorph G E K σ).symm y).2 i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at h₁
  refine IsLocallyEuclideanAt.prod (.of_map (orthantConeHomeomorph e).isOpenEmbedding ?_) h₁
  exact isLocallyEuclideanAt_euclideanSpace _

/-- Every point of `M(K, Λ)` lies in the image of the slice of a face with `d` vertices, if every
face of `K` is contained in such a face. -/
theorem exists_sliceMap_eq (hΛ : IsCharacteristic K Λ)
    (hK : ∀ σ ∈ augFaces K, ∃ τ ∈ augFaces K, σ ⊆ τ ∧ τ.card = d) (x : toricSpace G E K Λ) :
    ∃ τ ∈ augFaces K, τ.card = d ∧ ∃ z : Slice G E K τ, sliceMap Λ z = x := by
  induction x using Quotient.inductionOn with | _ z
  obtain ⟨-, σ, hσ, hz⟩ := mem_momentSub.mp z.2
  obtain ⟨τ, hτ, hστ, hd⟩ := hK σ hσ
  obtain ⟨w, hw, -⟩ := toToric_mem_range_sliceMap (hΛ.spansFace hτ) hd (z := z) fun i hi =>
    norm_ne_zero_iff.mp (by rw [hz i fun h => hi (hστ h)]; exact one_ne_zero)
  exact ⟨τ, hτ, hd, w, hw⟩

end Slice

section Manifold

variable {S G E ι : Type*} [CommRing S] [CommGroup G] [TopologicalSpace G] [PowerGroup S G]
  [IsTopologicalGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E] [MulAction G E]
  [SphereAction G E] [Fintype ι] {d : ℕ} {Λ : Matrix (Fin (d + 1)) ι S}
  {K : PreAbstractSimplicialComplex ι}

/-- In a triangulation of the sphere of dimension `d` every face is contained in a face with `d + 1`
vertices. -/
theorem exists_facet_of_homeomorph_sphere
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∀ σ ∈ augFaces K, ∃ τ ∈ augFaces K, σ ⊆ τ ∧ τ.card = d + 1 := by
  have hp := FaceNumbers.isPure_of_homeomorph_sphere (toFinite _) e
  have h {σ : Finset ι} (hσ : σ ∈ K) : ∃ τ ∈ augFaces K, σ ⊆ τ ∧ τ.card = d + 1 := by
    obtain ⟨τ, hτ, h⟩ := hp.exists_coface hσ
    exact ⟨τ, .inr hτ, h⟩
  rintro σ (rfl | hσ)
  · obtain ⟨σ, hσ⟩ : ∃ σ, σ ∈ K := by
      by_contra! h'
      exact FaceNumbers.ne_bot_of_homeomorph_sphere e
        (SetLike.ext fun σ => ⟨fun hσ => absurd hσ (h' σ), fun hσ => absurd hσ (notMem_bot)⟩)
    obtain ⟨τ, hτ, -, hd⟩ := h hσ
    exact ⟨τ, hτ, Finset.empty_subset τ, hd⟩
  · exact h hσ

variable [CompactSpace G] [ContinuousSMul G E]

/-- Every point of `M(K, Λ)` is locally Euclidean of dimension `(d + 1) * dim E`, if the polyhedron
of `K` is a sphere of dimension `d`. -/
theorem isLocallyEuclideanAt_toricSpace (hΛ : IsCharacteristic K Λ)
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {k : ℕ}
    (hE : finrank ℝ E = k + 1) (x : toricSpace G E K Λ) :
    IsLocallyEuclideanAt x ((d + 1) * (k + 1)) := by
  obtain ⟨τ, hτ, hd, z, rfl⟩ := exists_sliceMap_eq hΛ (exists_facet_of_homeomorph_sphere e) x
  have h := (isLocallyEuclideanAt_slice e hE z).map
    (isOpenEmbedding_sliceMap (hΛ.spansFace hτ) hd)
  rwa [show d + 1 + τ.card * k = (d + 1) * (k + 1) by rw [hd]; ring] at h

/-- **`M(K, Λ)` is a topological manifold** of dimension `(d + 1) * dim E`, if the polyhedron of `K`
is homeomorphic to the sphere of dimension `d` and `Λ` is a characteristic function. -/
theorem nonempty_chartedSpace_toricSpace (hΛ : IsCharacteristic K Λ)
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {k : ℕ}
    (hE : finrank ℝ E = k + 1) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin ((d + 1) * (k + 1)))) (toricSpace G E K Λ)) :=
  nonempty_chartedSpace_of_forall_isLocallyEuclideanAt (isLocallyEuclideanAt_toricSpace hΛ e hE)

end Manifold

section Cases

variable {ι : Type*} [Fintype ι] {d : ℕ} {K : PreAbstractSimplicialComplex ι}

/-- **Quasitoric manifolds** (M. W. Davis and T. Januszkiewicz, 1991). If the polyhedron of `K` is
homeomorphic to the sphere of dimension `d` and `Λ` is an integral characteristic function for `K`
with `d + 1` rows, then the compact Hausdorff space `quasitoricSpace K Λ` is a topological manifold
of dimension `2 * (d + 1)`. -/
theorem nonempty_chartedSpace_quasitoricSpace {Λ : Matrix (Fin (d + 1)) ι ℤ}
    (hΛ : IsCharacteristic K Λ)
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (2 * (d + 1)))) (quasitoricSpace K Λ)) := by
  rw [mul_comm]
  exact nonempty_chartedSpace_toricSpace hΛ e (k := 1) Complex.finrank_real_complex

/-- **Small covers** (M. W. Davis and T. Januszkiewicz, 1991). If the polyhedron of `K` is
homeomorphic to the sphere of dimension `d` and `Λ` is a characteristic function over `ℤ/2` for `K`
with `d + 1` rows, then the compact Hausdorff space `smallCover K Λ` is a topological manifold of
dimension `d + 1`. -/
theorem nonempty_chartedSpace_smallCover {Λ : Matrix (Fin (d + 1)) ι (ZMod 2)}
    (hΛ : IsCharacteristic K Λ)
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) (smallCover K Λ)) := by
  have h := nonempty_chartedSpace_toricSpace (G := ℤˣ) (E := ℝ) hΛ e (k := 0) (finrank_self ℝ)
  rwa [zero_add, mul_one] at h

end Cases

/-! ### Standard charts -/

section Standard

variable {S G E ι : Type*} [CommRing S] [CommGroup G] [TopologicalSpace G] [PowerGroup S G]
  [IsTopologicalGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E] [MulAction G E]
  [SphereAction G E] [Fintype ι] [DecidableEq ι] {d : ℕ} {Λ : Matrix (Fin d) ι S}
  {K : PreAbstractSimplicialComplex ι} {σ : Finset ι}

variable (G) in
/-- The family with the coordinates `x i`, `i ∈ σ`, and the chosen unit vector outside `σ`. -/
def extendBase (σ : Finset ι) (x : σ → E) (i : ι) : E :=
  if h : i ∈ σ then x ⟨i, h⟩ else SphereAction.base G

omit [TopologicalSpace G] [IsTopologicalGroup G] [Fintype ι] in
theorem extendBase_mem (hσ : σ ∈ augFaces K) (x : σ → ball (0 : E) 1) :
    extendBase G σ (fun i => (x i).1) ∈ momentSub G E K := by
  refine mem_momentSub.mpr ⟨fun i => ?_, σ, hσ, fun i hi => ?_⟩
  · by_cases hi : i ∈ σ
    · simp only [extendBase, hi, dite_true]
      exact (mem_ball_zero_iff.mp (x ⟨i, hi⟩).2).le
    · simp only [extendBase, hi, dite_false]
      exact SphereAction.norm_base.le
  · simp only [extendBase, hi, dite_false]
    exact SphereAction.norm_base

/-- **The standard chart** of `M(K, Λ)` at the face `σ`: the map from the product of the open unit
balls of `E` with the factors in `σ` that extends a family by the chosen unit vector. -/
def standardChart (Λ : Matrix (Fin d) ι S) (hσ : σ ∈ augFaces K) (x : σ → ball (0 : E) 1) :
    toricSpace G E K Λ :=
  toToric Λ ⟨extendBase G σ fun i => (x i).1, extendBase_mem hσ x⟩

/-- **The standard chart of a face with `d` vertices is an open embedding.** -/
theorem isOpenEmbedding_standardChart [Nontrivial S] [CompactSpace G] [ContinuousSMul G E]
    (hΛ : IsCharacteristic K Λ) (hσ : σ ∈ augFaces K) (hd : σ.card = d) :
    IsOpenEmbedding (standardChart Λ hσ : (σ → ball (0 : E) 1) → toricSpace G E K Λ) := by
  let j : (σ → ball (0 : E) 1) → Slice G E K σ := fun x =>
    ⟨⟨extendBase G σ fun i => (x i).1, extendBase_mem hσ x⟩, fun i hi => by
      have h₁ : extendBase G σ (fun i => (x i).1) i = SphereAction.base G := dite_eq_right hi
      change extendBase G σ (fun i => (x i).1) i ≠ 0 ∧ extendBase G σ (fun i => (x i).1) i =
        ‖extendBase G σ (fun i => (x i).1) i‖ • SphereAction.base G
      rw [h₁, SphereAction.norm_base, one_smul]
      exact ⟨base_ne_zero, rfl⟩⟩
  have hO : IsOpen {z : Slice G E K σ | ∀ i ∈ σ, ‖z.1.1 i‖ < 1} := by
    have : {z : Slice G E K σ | ∀ i ∈ σ, ‖z.1.1 i‖ < 1} =
        ⋂ i, ⋂ _ : i ∈ σ, {z : Slice G E K σ | ‖z.1.1 i‖ < 1} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => isOpen_lt
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)).norm
      continuous_const
  let j' : (σ → ball (0 : E) 1) ≃ₜ {z : Slice G E K σ | ∀ i ∈ σ, ‖z.1.1 i‖ < 1} :=
    { toFun := fun x => ⟨j x, fun i hi => by
        have h₁ : (j x).1.1 i = x ⟨i, hi⟩ := dite_eq_left hi
        rw [h₁]
        exact mem_ball_zero_iff.mp (x ⟨i, hi⟩).2⟩
      invFun := fun z i => ⟨z.1.1.1 i, mem_ball_zero_iff.mpr (z.2 i i.2)⟩
      left_inv := fun x => funext fun i => Subtype.ext (dite_eq_left i.2)
      right_inv := fun z => by
        refine Subtype.ext (Subtype.ext (Subtype.ext (funext fun i => ?_)))
        by_cases hi : i ∈ σ
        · exact dite_eq_left hi
        · refine (dite_eq_right hi).trans ?_
          have h₁ : ‖z.1.1.1 i‖ = 1 := by
            obtain ⟨h₂, τ, hτ, h₃⟩ := mem_momentSub.mp z.1.1.2
            by_contra h'
            let ρ : Finset ι := insert i σ
            have hρ : ρ ∈ augFaces K := augFaces_down τ hτ ρ fun j hj => by
              rcases Finset.mem_insert.mp hj with rfl | hj
              · exact by_contra fun hj => h' (h₃ j hj)
              · exact by_contra fun hj' => (z.2 j hj).ne (h₃ j hj')
            have := (hΛ.spansFace hρ).card_le
            rw [Finset.card_insert_of_notMem hi, hd] at this
            omega
          rw [(z.1.2 i hi).2, h₁, one_smul]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
          (continuous_pi fun i => ?_) _) _) _
        by_cases hi : i ∈ σ
        · simp only [extendBase, hi, dite_true]
          exact continuous_subtype_val.comp (continuous_apply _)
        · simp only [extendBase, hi, dite_false]
          exact continuous_const
      continuous_invFun := continuous_pi fun i => Continuous.subtype_mk ((continuous_apply _).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))) _ }
  exact (isOpenEmbedding_sliceMap (hΛ.spansFace hσ) hd).comp
    (hO.isOpenEmbedding_subtypeVal.comp j'.isOpenEmbedding)

/-- **The standard charts are equivariant** up to an isomorphism of the groups: if `N` is the
inverse of the matrix of the columns of `Λ` in `σ`, the element `w` of `G^d` acts on the image of
the chart as the element `matrixHom G N w` of `G^σ`, coordinate by coordinate. -/
theorem smul_standardChart (hσ : σ ∈ augFaces K) (hd : σ.card = d) {N : Matrix σ (Fin d) S}
    (hN : N * Λ.submatrix id ((↑) : σ → ι) = 1) (h : Function.Surjective (matrixHom G Λ))
    (w : Fin d → G) (x : σ → ball (0 : E) 1) :
    (residualAction h).toSMul.smul w (standardChart Λ hσ x : toricSpace G E K Λ) =
      standardChart Λ hσ fun i => ⟨matrixHom G N w i • (x i).1, by
        rw [mem_ball_zero_iff, SphereAction.norm_smul]
        exact mem_ball_zero_iff.mp (x i).2⟩ := by
  have hN' : Λ.submatrix id ((↑) : σ → ι) * N = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (σ.equivFinOfCardEq hd)).mp hN
  let t : ι → G := fun i => if hi : i ∈ σ then matrixHom G N w ⟨i, hi⟩ else 1
  have ht : ∀ i ∉ σ, t i = 1 := fun i hi => dite_eq_right hi
  have hw : matrixHom G Λ t = w := by
    rw [matrixHom_eq_submatrix Λ σ ht]
    have : (fun i : σ => t i) = matrixHom G N w := funext fun i => dite_eq_left i.2
    rw [this, ← matrixHom_mul, hN', matrixHom_one]
  have h₁ := residualAction_smul (E := E) (K := K) h t (standardChart Λ hσ x)
  rw [hw] at h₁
  refine h₁.trans (congrArg (toToric Λ) (Subtype.ext (funext fun i => ?_)))
  rw [smul_momentSub_apply]
  by_cases hi : i ∈ σ
  · have h₂ : t i = matrixHom G N w ⟨i, hi⟩ := dite_eq_left hi
    simp only [extendBase, hi, dite_true, h₂]
  · simp only [extendBase, hi, dite_false, ht i hi, one_smul]

end Standard

end TopComb.QuasitoricManifolds
