module

public import TopComb.FramedSurgery.OpenUnion
public import TopComb.CircleBoundaryIndex.PuncturedCollar
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.Instances.Sphere

@[expose] public section

/-!
# The replacement of a tube of a sphere

Let `X` be a smooth manifold of dimension `m = i + l + 1` and let `φ : Sⁱ × ℝˡ⁺¹ → X` be a smooth
open embedding. The manifold

`X_φ = (X ∖ φ(Sⁱ × 0)) ∪ (ℝⁱ⁺¹ × Sˡ)`, `φ(x, t y) ~ (t x, y)`, `t > 0`,

is Hausdorff, and second countable if `X` is.

* `TopComb.FramedSurgery.IsSphereTube`: the tubes `φ`;
* `TopComb.FramedSurgery.IsSphereTube.compl`: the open submanifold `X ∖ φ(Sⁱ × 0)`;
* `TopComb.FramedSurgery.IsReplacement`: the characterization of `X_φ` by the two open embeddings;
* `TopComb.FramedSurgery.IsSphereTube.exists_replacement`: the existence of `X_φ`.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Metric TopologicalSpace

open scoped ContDiff Manifold EuclideanSpace

namespace TopComb.FramedSurgery

/-- The unit sphere `Sⁿ` in `ℝⁿ⁺¹`. -/
abbrev UnitSphere (n : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- A point of the unit sphere. -/
def basePoint (n : ℕ) : UnitSphere n := ⟨EuclideanSpace.single 0 1, by simp⟩

section Polar

variable {i l : ℕ}

/-- The map `(x, t y) ↦ (t x, y)`, `t > 0`, from `Sⁱ × (ℝˡ⁺¹ ∖ 0)` to `(ℝⁱ⁺¹ ∖ 0) × Sˡ`. -/
def polarMap (i l : ℕ) (p : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1))) :
    EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l :=
  (‖p.2‖ • (p.1 : EuclideanSpace ℝ (Fin (i + 1))), radialDirection (basePoint l) p.2)

/-- The inverse of `polarMap`. -/
def polarInv (i l : ℕ) (q : EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l) :
    UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)) := (polarMap l i q.swap).swap

theorem polarMap_smul (x : UnitSphere i) (y : UnitSphere l) {t : ℝ} (ht : 0 < t) :
    polarMap i l (x, t • (y : EuclideanSpace ℝ (Fin (l + 1)))) =
      (t • (x : EuclideanSpace ℝ (Fin (i + 1))), y) := by
  have h : ‖(y : EuclideanSpace ℝ (Fin (l + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
  refine Prod.ext ?_ (unitVector_smul _ y ht)
  change ‖t • (y : EuclideanSpace ℝ (Fin (l + 1)))‖ • _ = _
  rw [norm_smul, h, mul_one, Real.norm_of_nonneg ht.le]

theorem polarInv_smul (x : UnitSphere i) (y : UnitSphere l) {t : ℝ} (ht : 0 < t) :
    polarInv i l (t • (x : EuclideanSpace ℝ (Fin (i + 1))), y) =
      (x, t • (y : EuclideanSpace ℝ (Fin (l + 1)))) :=
  congrArg Prod.swap (polarMap_smul y x ht)

/-- Polar coordinates in the second factor. -/
theorem exists_polar_snd {p : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1))} (h : p.2 ≠ 0) :
    ∃ (t : ℝ) (y : UnitSphere l), 0 < t ∧ p = (p.1, t • (y : EuclideanSpace ℝ (Fin (l + 1)))) :=
  ⟨‖p.2‖, radialDirection (basePoint l) p.2, norm_pos_iff.2 h,
    Prod.ext rfl (norm_smul_unitVector _ h).symm⟩

theorem polarInv_polarMap {p : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1))} (h : p.2 ≠ 0) :
    polarInv i l (polarMap i l p) = p := by
  obtain ⟨t, y, ht, hp⟩ := exists_polar_snd h
  rw [hp, polarMap_smul _ _ ht, polarInv_smul _ _ ht]

theorem polarMap_fst_ne_zero {p : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1))} (h : p.2 ≠ 0) :
    (polarMap i l p).1 ≠ 0 :=
  smul_ne_zero (norm_ne_zero_iff.2 h) (ne_zero_of_mem_unit_sphere p.1)

theorem contMDiffAt_radialDirection {v : EuclideanSpace ℝ (Fin (l + 1))} (h : v ≠ 0) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (𝓡 l) ∞
      (radialDirection (basePoint l)) v := by
  let U : Opens (EuclideanSpace ℝ (Fin (l + 1))) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have h1 := (contMDiff_normalize_sphere (E := EuclideanSpace ℝ (Fin (l + 1))) (n := l)
    (m := ∞)) ⟨v, h⟩
  refine (contMDiffAt_subtype_iff (U := U) (x := ⟨v, h⟩)).1 (h1.congr_of_eventuallyEq
    (.of_forall fun x ↦ Subtype.ext ?_))
  exact coe_radialDirection _ x.2

/-- The map `(x, t y) ↦ (t x, y)` is smooth. -/
theorem contMDiffAt_polarMap {p : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1))} (h : p.2 ≠ 0) :
    ContMDiffAt ((𝓡 i).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (i + 1))).prod (𝓡 l)) ∞ (polarMap i l) p := by
  refine ContMDiffAt.prodMk ?_ ((contMDiffAt_radialDirection h).comp p contMDiffAt_snd)
  exact ((contDiffAt_norm ℝ h).contMDiffAt.comp p contMDiffAt_snd).smul
    ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (i + 1))) (n := i)).contMDiffAt.comp p
      contMDiffAt_fst)

theorem contMDiffAt_polarInv {q : EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l} (h : q.1 ≠ 0) :
    ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (i + 1))).prod (𝓡 l))
      ((𝓡 i).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1)))) ∞ (polarInv i l) q := by
  have h1 : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (i + 1))).prod (𝓡 l))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))).prod (𝓡 i)) ∞ (fun q ↦ polarMap l i q.swap) q :=
    (contMDiffAt_polarMap (p := q.swap) h).comp q (contMDiffAt_snd.prodMk contMDiffAt_fst)
  exact h1.snd.prodMk h1.fst

/-- The homeomorphism `(x, t y) ↦ (t x, y)` of `Sⁱ × (ℝˡ⁺¹ ∖ 0)` onto `(ℝⁱ⁺¹ ∖ 0) × Sˡ`. -/
def polarHomeomorph (i l : ℕ) : OpenPartialHomeomorph
    (UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)))
    (EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l) where
  toFun := polarMap i l
  invFun := polarInv i l
  source := {p | p.2 ≠ 0}
  target := {q | q.1 ≠ 0}
  map_source' _ h := polarMap_fst_ne_zero h
  map_target' q h := polarMap_fst_ne_zero (p := q.swap) h
  left_inv' _ h := polarInv_polarMap h
  right_inv' q h := congrArg Prod.swap (polarInv_polarMap (p := q.swap) h)
  open_source := isOpen_ne.preimage continuous_snd
  open_target := isOpen_ne.preimage continuous_fst
  continuousOn_toFun _ h := (contMDiffAt_polarMap h).continuousAt.continuousWithinAt
  continuousOn_invFun _ h := (contMDiffAt_polarInv h).continuousAt.continuousWithinAt

end Polar

section Tube

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {i l : ℕ}

/-- **A tube of an embedded sphere**: a smooth open embedding `φ : Sⁱ × ℝˡ⁺¹ → X`. -/
structure IsSphereTube (φ : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)) → X) : Prop where
  isOpenEmbedding : IsOpenEmbedding φ
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 i).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))))
    𝓘(ℝ, E) ∞ φ

variable {φ : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)) → X}

theorem IsSphereTube.continuous (h : IsSphereTube (E := E) φ) : Continuous φ :=
  h.isOpenEmbedding.continuous

/-- The image of a set of radii in a tube is closed if the set is closed and bounded. -/
theorem IsSphereTube.isClosed_image (h : IsSphereTube (E := E) φ) [T2Space X]
    {K : Set (UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)))} (hK : IsCompact K) :
    IsClosed (φ '' K) := (hK.image h.continuous).isClosed

/-- **The complement of the core** `φ(Sⁱ × 0)` of a tube, an open submanifold. -/
def IsSphereTube.compl [T2Space X] (h : IsSphereTube (E := E) φ) : Opens X :=
  ⟨(range fun x : UnitSphere i ↦ φ (x, 0))ᶜ,
    (isCompact_range (h.continuous.comp (by fun_prop))).isClosed.isOpen_compl⟩

variable [T2Space X] (h : IsSphereTube (E := E) φ)

include h in
theorem IsSphereTube.apply_mem_compl {p : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1))} :
    φ p ∈ h.compl ↔ p.2 ≠ 0 := by
  constructor
  · rintro hp h0
    exact hp ⟨p.1, congrArg φ (Prod.ext rfl h0.symm)⟩
  · rintro hp ⟨x, hx⟩
    exact hp (congrArg Prod.snd (h.isOpenEmbedding.injective hx)).symm

theorem IsSphereTube.mem_compl_of_notMem_range {x : X} (hx : x ∉ range φ) : x ∈ h.compl :=
  fun ⟨_, hy⟩ ↦ hx ⟨_, hy⟩

/-- **The replacement of a tube.** The manifold `Y` with the open embeddings
`s₁ : X ∖ φ(Sⁱ × 0) → Y` and `s₂ : ℝⁱ⁺¹ × Sˡ → Y` is the union of the images, and
`s₁(φ(x, t y)) = s₂(t x, y)` for `t > 0` are the only identifications. -/
structure IsReplacement {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] (s₁ : h.compl → Y)
    (s₂ : EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l → Y) : Prop where
  isOpenEmbedding_left : IsOpenEmbedding s₁
  isOpenEmbedding_right : IsOpenEmbedding s₂
  isLocalDiffeomorph_left : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₁
  isLocalDiffeomorph_right : IsLocalDiffeomorph (𝓘(ℝ, EuclideanSpace ℝ (Fin (i + 1))).prod (𝓡 l))
    𝓘(ℝ, E) ∞ s₂
  mem_range_or : ∀ z, z ∈ range s₁ ∨ z ∈ range s₂
  eq_iff : ∀ x q, s₁ x = s₂ q ↔ ∃ p : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)),
    p.2 ≠ 0 ∧ φ p = x ∧ polarMap i l p = q

/-- The inverse of an open embedding that is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_invFun_of_isOpenEmbedding {E₁ E₂ H₁ H₂ M₁ M₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₁] [TopologicalSpace H₂] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₁] [TopologicalSpace M₂]
    [ChartedSpace H₁ M₁] [ChartedSpace H₂ M₂] [Nonempty M₁] {s : M₁ → M₂} (o : IsOpenEmbedding s)
    (d : IsLocalDiffeomorph I₁ I₂ ∞ s) (x : M₁) :
    IsLocalDiffeomorphAt I₂ I₁ ∞ (invFun s) (s x) := by
  refine IsLocalDiffeomorphAt.of_comp_right ?_ (d x)
  rw [invFun_comp o.injective]
  exact (Diffeomorph.refl I₁ M₁ ∞).isLocalDiffeomorph x

instance : Nonempty (UnitSphere i) := ⟨basePoint i⟩

theorem IsSphereTube.nonempty_compl : Nonempty h.compl :=
  ⟨⟨φ (basePoint i, basePoint l), h.apply_mem_compl.2 (ne_zero_of_mem_unit_sphere _)⟩⟩

/-- The point `φ(p)` of the complement of the core, for `p = (x, v)` with `v ≠ 0`. -/
def IsSphereTube.toCompl (p : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1))) : h.compl :=
  open Classical in if hp : p.2 ≠ 0 then ⟨φ p, h.apply_mem_compl.2 hp⟩ else h.nonempty_compl.some

theorem IsSphereTube.coe_toCompl {p : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1))}
    (hp : p.2 ≠ 0) : (h.toCompl p : X) = φ p := by
  classical exact congrArg Subtype.val (dite_eq_left hp)

theorem IsSphereTube.invFun_toCompl {p : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1))}
    (hp : p.2 ≠ 0) : invFun φ (h.toCompl p : X) = p := by
  rw [h.coe_toCompl hp, leftInverse_invFun h.isOpenEmbedding.injective]

omit [T2Space X] in
include h in
theorem IsSphereTube.contMDiffAt_invFun {x : X} (hx : x ∈ range φ) :
    ContMDiffAt 𝓘(ℝ, E) ((𝓡 i).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1)))) ∞ (invFun φ) x := by
  obtain ⟨p, rfl⟩ := hx
  exact (isLocalDiffeomorphAt_invFun_of_isOpenEmbedding h.isOpenEmbedding h.isLocalDiffeomorph
    p).contMDiffAt

theorem IsSphereTube.contMDiffAt_gluing {x : h.compl} (hx : (x : X) ∈ range φ) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, EuclideanSpace ℝ (Fin (i + 1))).prod (𝓡 l)) ∞
      (fun x : h.compl ↦ polarMap i l (invFun φ x)) x := by
  obtain ⟨p, hp⟩ := hx
  have h0 : p.2 ≠ 0 := h.apply_mem_compl.1 (hp ▸ x.2)
  have h1 : invFun φ (x : X) = p := hp ▸ leftInverse_invFun h.isOpenEmbedding.injective p
  have h2 : ContMDiffAt ((𝓡 i).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (i + 1))).prod (𝓡 l)) ∞ (polarMap i l) (invFun φ (x : X)) :=
    h1.symm ▸ contMDiffAt_polarMap h0
  exact h2.comp x ((h.contMDiffAt_invFun ⟨p, hp⟩).comp x contMDiff_subtype_val.contMDiffAt)

theorem IsSphereTube.contMDiffAt_gluing_symm
    {q : EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l} (hq : q.1 ≠ 0) :
    ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (i + 1))).prod (𝓡 l)) 𝓘(ℝ, E) ∞
      (fun q ↦ h.toCompl (polarInv i l q)) q := by
  refine (TauCeti.ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
  refine ((h.isLocalDiffeomorph (polarInv i l q)).contMDiffAt.comp q
    (contMDiffAt_polarInv hq)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hq] with r hr
  exact h.coe_toCompl (polarMap_fst_ne_zero (p := r.swap) hr)

/-- The identification of the two pieces, `φ(x, t y) ↦ (t x, y)`. -/
def IsSphereTube.gluing : OpenPartialHomeomorph h.compl
    (EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l) where
  toFun x := polarMap i l (invFun φ x)
  invFun q := h.toCompl (polarInv i l q)
  source := {x | (x : X) ∈ range φ}
  target := {q | q.1 ≠ 0}
  map_source' := by
    rintro x ⟨p, hp⟩
    have h0 : p.2 ≠ 0 := h.apply_mem_compl.1 (hp ▸ x.2)
    rw [← hp, leftInverse_invFun h.isOpenEmbedding.injective]
    exact polarMap_fst_ne_zero h0
  map_target' q hq := by
    change ((h.toCompl _ : h.compl) : X) ∈ range φ
    rw [h.coe_toCompl (polarMap_fst_ne_zero (p := q.swap) hq)]
    exact mem_range_self _
  left_inv' := by
    rintro x ⟨p, hp⟩
    have h0 : p.2 ≠ 0 := h.apply_mem_compl.1 (hp ▸ x.2)
    refine Subtype.ext ?_
    rw [← hp, leftInverse_invFun h.isOpenEmbedding.injective, polarInv_polarMap h0,
      h.coe_toCompl h0]
  right_inv' q hq := by
    rw [h.invFun_toCompl (polarMap_fst_ne_zero (p := q.swap) hq)]
    exact congrArg Prod.swap (polarInv_polarMap (p := q.swap) hq)
  open_source := h.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val
  open_target := isOpen_ne.preimage continuous_fst
  continuousOn_toFun _ hx := (h.contMDiffAt_gluing hx).continuousAt.continuousWithinAt
  continuousOn_invFun _ hq := (h.contMDiffAt_gluing_symm hq).continuousAt.continuousWithinAt

theorem IsSphereTube.gluing_eq_iff (x : h.compl)
    (q : EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l) :
    x ∈ h.gluing.source ∧ h.gluing x = q ↔
      ∃ p : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)), p.2 ≠ 0 ∧ φ p = x ∧
        polarMap i l p = q := by
  have h1 : ∀ p, φ p = x → invFun φ (x : X) = p := fun p hp ↦
    hp ▸ leftInverse_invFun h.isOpenEmbedding.injective p
  constructor
  · rintro ⟨⟨p, hp⟩, hq⟩
    refine ⟨p, h.apply_mem_compl.1 (hp ▸ x.2), hp, ?_⟩
    rw [← hq, ← h1 p hp]
    rfl
  · rintro ⟨p, -, hp, hq⟩
    refine ⟨⟨p, hp⟩, ?_⟩
    rw [← hq, ← h1 p hp]
    rfl

/-- Preimages of compact subsets of `ℝⁱ⁺¹ × Sˡ` are closed in `X ∖ φ(Sⁱ × 0)`. -/
theorem IsSphereTube.isClosed_gluing_preimage
    {K : Set (EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l)} (hK : IsCompact K) :
    IsClosed (h.gluing.source ∩ h.gluing ⁻¹' K) := by
  let C : Set (UnitSphere i × EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l) :=
    (univ ×ˢ K) ∩ {p | p.2.1 = ‖p.2.1‖ • (p.1 : EuclideanSpace ℝ (Fin (i + 1)))}
  have hC : IsCompact C := (isCompact_univ.prod hK).inter_right
    (isClosed_eq (by fun_prop) (by fun_prop))
  let f : UnitSphere i × EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l → X := fun p ↦
    φ (p.1, ‖p.2.1‖ • (p.2.2 : EuclideanSpace ℝ (Fin (l + 1))))
  have hf : Continuous f := h.continuous.comp (by fun_prop)
  have h1 := (hC.image hf).isClosed.preimage (continuous_subtype_val (p := (· ∈ h.compl)))
  refine (congrArg IsClosed (Set.ext fun x ↦ ⟨?_, ?_⟩)).mpr h1
  · rintro ⟨hx, hK⟩
    obtain ⟨p, h0, hp, hq⟩ := (h.gluing_eq_iff x _).1 ⟨hx, rfl⟩
    obtain ⟨t, y, ht, hy⟩ := exists_polar_snd h0
    have h2 : polarMap i l p = (t • (p.1 : EuclideanSpace ℝ (Fin (i + 1))), y) := by
      rw [hy, polarMap_smul _ _ ht]
    have h3 : ‖t • (p.1 : EuclideanSpace ℝ (Fin (i + 1)))‖ = t := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_of_nonneg ht.le]
    refine ⟨(p.1, t • (p.1 : EuclideanSpace ℝ (Fin (i + 1))), y), ⟨⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
    · change (_, _) ∈ K
      rw [← h2, hq]
      exact hK
    · exact congrArg (· • (p.1 : EuclideanSpace ℝ (Fin (i + 1)))) h3.symm
    · change φ (p.1, ‖t • (p.1 : EuclideanSpace ℝ (Fin (i + 1)))‖ •
        (y : EuclideanSpace ℝ (Fin (l + 1)))) = x
      rw [h3, ← hy, hp]
  · rintro ⟨⟨x', a, y⟩, ⟨⟨-, hK⟩, ha⟩, hx⟩
    change a = ‖a‖ • (x' : EuclideanSpace ℝ (Fin (i + 1))) at ha
    change φ (x', ‖a‖ • (y : EuclideanSpace ℝ (Fin (l + 1)))) = x at hx
    have h0 : ‖a‖ • (y : EuclideanSpace ℝ (Fin (l + 1))) ≠ 0 :=
      h.apply_mem_compl (p := (x', _)).1 (hx ▸ x.2)
    have h2 : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) fun h' ↦ h0 (by rw [← h', zero_smul])
    obtain ⟨h3, h4⟩ := (h.gluing_eq_iff x (a, y)).2 ⟨_, h0, hx, by
      rw [polarMap_smul _ _ h2, ← ha]⟩
    exact ⟨h3, (congrArg (· ∈ K) h4).mpr hK⟩

/-- Preimages of compact subsets of `X ∖ φ(Sⁱ × 0)` are closed in `ℝⁱ⁺¹ × Sˡ`. -/
theorem IsSphereTube.isClosed_gluing_symm_preimage {K : Set h.compl} (hK : IsCompact K) :
    IsClosed (h.gluing.target ∩ h.gluing.symm ⁻¹' K) := by
  let f : UnitSphere i × EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l → X := fun p ↦
    φ (p.1, ‖p.2.1‖ • (p.2.2 : EuclideanSpace ℝ (Fin (l + 1))))
  have hf : Continuous f := h.continuous.comp (by fun_prop)
  let C : Set (UnitSphere i × EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l) :=
    f ⁻¹' (Subtype.val '' K) ∩ {p | p.2.1 = ‖p.2.1‖ • (p.1 : EuclideanSpace ℝ (Fin (i + 1)))}
  have hC : IsClosed C := ((hK.image continuous_subtype_val).isClosed.preimage hf).inter
    (isClosed_eq (by fun_prop) (by fun_prop))
  refine (congrArg IsClosed (Set.ext fun q ↦ ⟨?_, ?_⟩)).mpr
    (isClosedMap_snd_of_compactSpace (X := UnitSphere i) C hC)
  · rintro ⟨h0, hK⟩
    obtain ⟨p, h1, hp, hq⟩ := (h.gluing_eq_iff _ q).1
      ⟨h.gluing.map_target h0, h.gluing.right_inv h0⟩
    obtain ⟨t, y, ht, hy⟩ := exists_polar_snd h1
    rw [hy, polarMap_smul _ _ ht] at hq
    have h3 : ‖t • (p.1 : EuclideanSpace ℝ (Fin (i + 1)))‖ = t := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_of_nonneg ht.le]
    refine ⟨(p.1, q), ⟨⟨_, hK, ?_⟩, ?_⟩, rfl⟩
    · rw [← hp, ← hq]
      change φ p = φ (p.1, ‖t • (p.1 : EuclideanSpace ℝ (Fin (i + 1)))‖ •
        (y : EuclideanSpace ℝ (Fin (l + 1))))
      rw [h3, ← hy]
    · rw [← hq]
      exact congrArg (· • (p.1 : EuclideanSpace ℝ (Fin (i + 1)))) h3.symm
  · rintro ⟨⟨x', a, y⟩, ⟨⟨x, hx, hx'⟩, ha⟩, rfl⟩
    change a = ‖a‖ • (x' : EuclideanSpace ℝ (Fin (i + 1))) at ha
    change x = φ (x', ‖a‖ • (y : EuclideanSpace ℝ (Fin (l + 1)))) at hx'
    have h0 : ‖a‖ • (y : EuclideanSpace ℝ (Fin (l + 1))) ≠ 0 :=
      h.apply_mem_compl (p := (x', _)).1 (hx' ▸ x.2)
    have h2 : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) fun h' ↦ h0 (by rw [← h', zero_smul])
    obtain ⟨h3, h4⟩ := (h.gluing_eq_iff x (a, y)).2 ⟨_, h0, hx'.symm, by
      rw [polarMap_smul _ _ h2, ← ha]⟩
    refine ⟨norm_pos_iff.1 h2, ?_⟩
    change h.gluing.symm (a, y) ∈ K
    rw [← h4, h.gluing.left_inv h3]
    exact hx

/-- **Existence of the replacement.** For a tube `φ : Sⁱ × ℝˡ⁺¹ → X` in a smooth manifold of
dimension `i + l + 1` there is a smooth Hausdorff manifold `X_φ` that is the union of the open
submanifolds `X ∖ φ(Sⁱ × 0)` and `ℝⁱ⁺¹ × Sˡ`, with `φ(x, t y) ~ (t x, y)` for `t > 0`; it is second
countable if `X` is. -/
theorem IsSphereTube.exists_replacement [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
    (hd : Module.finrank ℝ E = i + l + 1) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y) (s₁ : h.compl → Y)
      (s₂ : EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l → Y), T2Space Y ∧
      IsManifold 𝓘(ℝ, E) ∞ Y ∧ (SecondCountableTopology X → SecondCountableTopology Y) ∧
      IsReplacement h s₁ s₂ := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  have : LocallyCompactSpace h.compl := h.compl.isOpen.locallyCompactSpace
  obtain ⟨Y, tY, s₁, s₂, hT, o₁, o₂, hc, hs⟩ := exists_openUnion h.gluing
    (fun _ ↦ h.isClosed_gluing_preimage) fun _ ↦ h.isClosed_gluing_symm_preimage
  have hd' : Module.finrank ℝ (EuclideanSpace ℝ (Fin (i + 1)) × EuclideanSpace ℝ (Fin l)) =
      Module.finrank ℝ E := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hd]
    omega
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (i + 1))).prod (𝓡 l)
  obtain ⟨cQ, mQ, d, d₁, d₂⟩ := exists_vectorModel (E := E)
    (M := EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l) I hd'
  have hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h.gluing h.gluing.source := fun x hx ↦ by
    have h1 := (d.contMDiff.contMDiffAt (x := h.gluing x)).comp x (h.contMDiffAt_gluing hx)
    rw [d₁] at h1
    exact h1.contMDiffWithinAt
  have hφ' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h.gluing.symm h.gluing.target := fun q hq ↦ by
    have h2 : d.symm q = q := congrFun d₂ q
    have h1 := (h2.symm ▸ h.contMDiffAt_gluing_symm hq : ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun q ↦ h.toCompl (polarInv i l q)) (d.symm q)).comp q (d.symm.contMDiff.contMDiffAt)
    rw [d₂] at h1
    exact h1.contMDiffWithinAt
  obtain ⟨cY, mY, l₁, l₂⟩ := exists_chartedSpace_of_openCover h.gluing hφ hφ' o₁ o₂ hc hs
  refine ⟨Y, tY, cY, s₁, s₂, hT, mY,
    fun _ ↦ secondCountableTopology_of_cover o₁ o₂ hc, o₁, o₂, l₁, fun q ↦ ?_, hc,
    fun x q ↦ (hs x q).trans (h.gluing_eq_iff x q)⟩
  have h1 : IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ (s₂ ∘ d) q :=
    IsLocalDiffeomorphAt.comp (hf := d.isLocalDiffeomorph q) (hg := l₂ (d q))
  rwa [d₁] at h1

end Tube

end TopComb.FramedSurgery
