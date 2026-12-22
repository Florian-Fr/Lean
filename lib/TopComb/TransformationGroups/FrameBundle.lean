module

public import TopComb.TransformationGroups.AssociatedBundle
public import TopComb.TransformationGroups.StructureReductionEquivalence
public import TopComb.TransformationGroups.EquivariantHomeomorphGroup

/-!
# The principal bundle of a bundle with structure group

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section II.2
and the proof of the Tube Theorem V.4.2 (p. 243): a bundle `p : W → B` with fiber `F` and
structure group `T` (Section II.1) is the bundle `F ×_T Y` associated with a principal `T`-bundle
`Y → B`, its principal bundle.

Here `T` is a topological group acting continuously on a locally compact space `F` such that
`t ↦ (f ↦ t f)` is an embedding of `T` into `C(F, F)` with the compact-open topology
(`TopComb.actionMap`), for example a subgroup of the homeomorphism group of a compact Hausdorff
space (`TopComb.isEmbedding_actionMap_homeomorphSubgroup`). The right action of the book is read
through inverses: `IsStructureBundle (fun f t => t⁻¹ • f) p Φ`, as for associated bundles
(`TopComb.HasEquivariantCharts.isStructureBundle_balanced`).

* `TopComb.FrameBundle T Φ`: the frames, the pairs `(b, ψ)` of a point `b ∈ B` and a map
  `ψ : F → W` of the form `f ↦ φ(t⁻¹ f, b)` for a chart `φ ∈ Φ` and `t ∈ T`, as a subspace of
  `B × C(F, W)`, with the action `(t ψ)(f) = ψ(t⁻¹ f)`.
* `TopComb.hasEquivariantCharts_frameBundle`: the projection `(b, ψ) ↦ b` is a principal
  `T`-bundle, with the charts `(t, u) ↦ (u, f ↦ φ(t⁻¹ f, u))`.
* `TopComb.frameEquiv`: the homeomorphism `F ×_T Y ≅ W`, `[f, (b, ψ)] ↦ ψ(f)`, over `B`
  (`TopComb.proj_frameEquiv`).
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti

open scoped TopComb.CompactOpenHomeomorph

namespace TopComb

section Frames

variable {F W B : Type*} [TopologicalSpace F] [TopologicalSpace W] [TopologicalSpace B]
  {T : Type*} [Group T] [MulAction T F] {p : W → B}

variable (T) in
/-- The frames of a family `Φ` of charts of `p : W → B` with fiber `F`: the pairs `(b, ψ)` with
`ψ(f) = φ(t⁻¹ f, b)` for a chart `φ ∈ Φ` over `b` and an element `t ∈ T`. -/
def frameSet (Φ : Set (BundleChart F p)) : Set (B × C(F, W)) :=
  {y | ∃ φ ∈ Φ, ∃ hb : y.1 ∈ φ.base, ∃ t : T, ∀ f, y.2 f = φ (t⁻¹ • f, ⟨y.1, hb⟩)}

variable (T) in
/-- **The frame bundle** (the principal bundle of a bundle with structure group, Bredon,
*Introduction to Compact Transformation Groups*, p. 243): the frames of `Φ`, a subspace of
`B × C(F, W)` with the compact-open topology on `C(F, W)`. -/
abbrev FrameBundle (Φ : Set (BundleChart F p)) : Type _ :=
  ↥(frameSet T Φ)

variable {Φ : Set (BundleChart F p)}

namespace FrameBundle

/-- The base point of a frame. -/
def proj (y : FrameBundle T Φ) : B :=
  y.1.1

/-- The map `F → W` of a frame. -/
def frame (y : FrameBundle T Φ) : C(F, W) :=
  y.1.2

theorem continuous_proj : Continuous (proj (T := T) (Φ := Φ)) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_frame : Continuous (frame (T := T) (Φ := Φ)) :=
  continuous_snd.comp continuous_subtype_val

theorem exists_frame_eq (y : FrameBundle T Φ) :
    ∃ φ ∈ Φ, ∃ hb : proj y ∈ φ.base, ∃ t : T, ∀ f, frame y f = φ (t⁻¹ • f, ⟨proj y, hb⟩) :=
  y.2

/-- A frame takes its values in the fiber over its base point. -/
theorem proj_frame (y : FrameBundle T Φ) (f : F) : p (frame y f) = proj y := by
  obtain ⟨φ, -, hb, t, ht⟩ := exists_frame_eq y
  rw [ht, φ.proj_apply]

theorem ext {y y' : FrameBundle T Φ} (h1 : proj y = proj y') (h2 : ∀ f, frame y f = frame y' f) :
    y = y' :=
  Subtype.ext (Prod.ext h1 (ContinuousMap.ext h2))

variable [ContinuousConstSMul T F]

theorem smul_mem (g : T) (y : FrameBundle T Φ) :
    (proj y, (frame y).comp ⟨(g⁻¹ • ·), continuous_const_smul _⟩) ∈ frameSet T Φ := by
  obtain ⟨φ, hφ, hb, t, ht⟩ := exists_frame_eq y
  refine ⟨φ, hφ, hb, g * t, fun f => ?_⟩
  change frame y (g⁻¹ • f) = _
  rw [ht, mul_inv_rev, mul_smul]

/-- `T` acts on frames by `(t ψ)(f) = ψ(t⁻¹ f)`. -/
instance mulAction : MulAction T (FrameBundle T Φ) where
  smul g y := ⟨_, smul_mem g y⟩
  one_smul y := ext rfl fun f => by
    change frame y ((1 : T)⁻¹ • f) = frame y f
    rw [inv_one, one_smul]
  mul_smul g h y := ext rfl fun f => by
    change frame y ((g * h)⁻¹ • f) = frame y (h⁻¹ • g⁻¹ • f)
    rw [mul_inv_rev, mul_smul]

theorem proj_smul (g : T) (y : FrameBundle T Φ) : proj (g • y) = proj y :=
  rfl

theorem frame_smul (g : T) (y : FrameBundle T Φ) (f : F) : frame (g • y) f = frame y (g⁻¹ • f) :=
  rfl

omit [ContinuousConstSMul T F] in
/-- **Frames of equivariant charts are equivariant.** If `G` acts on `F` and `W`, the charts of
`Φ` are `G`-equivariant and the actions of `G` and `T` on `F` commute, then every frame is
`G`-equivariant. -/
theorem frame_smul_left {G : Type*} [SMul G F] [SMul G W]
    (hΦG : ∀ φ ∈ Φ, ∀ (g : G) (f : F) (u : φ.base), φ (g • f, u) = g • φ (f, u))
    (hcomm : ∀ (g : G) (t : T) (f : F), t • g • f = g • t • f) (y : FrameBundle T Φ) (g : G)
    (f : F) : frame y (g • f) = g • frame y f := by
  obtain ⟨φ, hφ, hb, t, ht⟩ := exists_frame_eq y
  rw [ht, ht, hcomm, hΦG φ hφ]

omit [ContinuousConstSMul T F] in
/-- **Invariant functions of the charts.** If `d ∘ φ = c ∘ pr₁` for every chart `φ ∈ Φ` and
`c : F → Z` is `T`-invariant, then `d ∘ ψ = c` for every frame `ψ`. -/
theorem comp_frame {Z : Type*} {c : F → Z} {d : W → Z}
    (hΦc : ∀ φ ∈ Φ, ∀ (f : F) (u : φ.base), d (φ (f, u)) = c f)
    (hc : ∀ (t : T) (f : F), c (t • f) = c f) (y : FrameBundle T Φ) (f : F) :
    d (frame y f) = c f := by
  obtain ⟨φ, hφ, hb, t, ht⟩ := exists_frame_eq y
  rw [ht, hΦc φ hφ, hc]

end FrameBundle

open FrameBundle

variable (T Φ) in
/-- The projection `(b, ψ) ↦ b` of the frame bundle. -/
abbrev frameProj : FrameBundle T Φ → B :=
  FrameBundle.proj

section Transition

variable [TopologicalSpace T] (hΦ : IsStructureBundle (fun (f : F) (t : T) => t⁻¹ • f) p Φ)
include hΦ

/-- Over the domain of a chart `φ ∈ Φ`, every frame is `f ↦ φ(t⁻¹ f, b)` for some `t ∈ T`. -/
theorem exists_frame_eq_chart {φ : BundleChart F p} (hφ : φ ∈ Φ) (y : FrameBundle T Φ)
    (hb : proj y ∈ φ.base) : ∃ t : T, ∀ f, frame y f = φ (t⁻¹ • f, ⟨proj y, hb⟩) := by
  obtain ⟨ψ, hψ, hb', t, ht⟩ := exists_frame_eq y
  obtain ⟨k, hk⟩ := hΦ.exists_eq_chart hφ hψ ⟨proj y, hb'⟩ hb
  refine ⟨t * k, fun f => ?_⟩
  rw [ht, hk, mul_inv_rev, mul_smul]

end Transition

/-! ### The charts of the frame bundle -/

section Charts

variable [TopologicalSpace T] [IsTopologicalGroup T] [ContinuousSMul T F]

/-- `T` acts on frames by homeomorphisms. -/
instance continuousConstSMul_frameBundle : ContinuousConstSMul T (FrameBundle T Φ) :=
  ⟨fun _ => (continuous_proj.prodMk
    ((ContinuousMap.continuous_precomp _).comp continuous_frame)).subtype_mk _⟩

/-- The frame `f ↦ φ(t⁻¹ f, u)` of a chart `φ` at `(t, u)`. -/
def chartFrame (φ : BundleChart F p) : C(T × φ.base, C(F, W)) :=
  ContinuousMap.curry ⟨fun q : (T × φ.base) × F => φ (q.1.1⁻¹ • q.2, q.1.2),
    φ.continuous_apply.comp (((continuous_fst.comp continuous_fst).inv.smul continuous_snd).prodMk
      (continuous_snd.comp continuous_fst))⟩

theorem chartFrame_apply (φ : BundleChart F p) (q : T × φ.base) (f : F) :
    chartFrame φ q f = φ (q.1⁻¹ • f, q.2) :=
  rfl

/-- The frame `f ↦ φ(t⁻¹ f, u)` of a chart `φ ∈ Φ` at `(t, u)`, as a point of the frame bundle. -/
def chartPoint {φ : BundleChart F p} (hφ : φ ∈ Φ) (q : T × φ.base) : FrameBundle T Φ :=
  ⟨((q.2 : B), chartFrame φ q), φ, hφ, q.2.2, q.1, fun _ => rfl⟩

theorem proj_chartPoint {φ : BundleChart F p} (hφ : φ ∈ Φ) (q : T × φ.base) :
    proj (chartPoint hφ q) = q.2 :=
  rfl

theorem frame_chartPoint {φ : BundleChart F p} (hφ : φ ∈ Φ) (q : T × φ.base) (f : F) :
    frame (chartPoint hφ q) f = φ (q.1⁻¹ • f, q.2) :=
  rfl

theorem continuous_chartPoint {φ : BundleChart F p} (hφ : φ ∈ Φ) :
    Continuous (chartPoint (T := T) hφ) :=
  ((continuous_subtype_val.comp continuous_snd).prodMk (chartFrame φ).continuous).subtype_mk _

theorem chartPoint_mul {φ : BundleChart F p} (hφ : φ ∈ Φ) (g k : T) (u : φ.base) :
    chartPoint hφ (g * k, u) = g • chartPoint hφ (k, u) :=
  ext rfl fun f => by
    change φ ((g * k)⁻¹ • f, u) = φ (k⁻¹ • g⁻¹ • f, u)
    rw [mul_inv_rev, mul_smul]

/-- The element `t` with `ψ(f) = φ(t⁻¹ f, b)` of a frame `ψ` over the domain of a chart `φ`. -/
def chartCoord (hΦ : IsStructureBundle (fun (f : F) (t : T) => t⁻¹ • f) p Φ)
    {φ : BundleChart F p} (hφ : φ ∈ Φ) (y : frameProj T Φ ⁻¹' φ.base) : T :=
  (exists_frame_eq_chart hΦ hφ y.1 y.2).choose

omit [IsTopologicalGroup T] [ContinuousSMul T F] in
theorem frame_eq_chartCoord (hΦ : IsStructureBundle (fun (f : F) (t : T) => t⁻¹ • f) p Φ)
    {φ : BundleChart F p} (hφ : φ ∈ Φ) (y : frameProj T Φ ⁻¹' φ.base) (f : F) :
    frame y.1 f = φ ((chartCoord hΦ hφ y)⁻¹ • f, ⟨proj y.1, y.2⟩) :=
  (exists_frame_eq_chart hΦ hφ y.1 y.2).choose_spec f

omit [IsTopologicalGroup T] in
theorem chartCoord_eq (hΦ : IsStructureBundle (fun (f : F) (t : T) => t⁻¹ • f) p Φ)
    (hT : IsEmbedding (actionMap (T := T) F)) {φ : BundleChart F p} (hφ : φ ∈ Φ)
    (y : frameProj T Φ ⁻¹' φ.base) {t : T}
    (ht : ∀ f, frame y.1 f = φ (t⁻¹ • f, ⟨proj y.1, y.2⟩)) : chartCoord hΦ hφ y = t := by
  refine inv_injective (hT.injective (ContinuousMap.ext fun f => ?_))
  have h := (frame_eq_chartCoord hΦ hφ y f).symm.trans (ht f)
  exact congrArg Prod.fst (φ.apply_injective h)

theorem continuous_chartCoord [LocallyCompactSpace F]
    (hΦ : IsStructureBundle (fun (f : F) (t : T) => t⁻¹ • f) p Φ)
    (hT : IsEmbedding (actionMap (T := T) F)) {φ : BundleChart F p} (hφ : φ ∈ Φ) :
    Continuous (chartCoord hΦ hφ) := by
  have hm : ∀ q : (frameProj T Φ ⁻¹' φ.base) × F, p (frame q.1.1 q.2) ∈ φ.base := fun q => by
    rw [proj_frame (p := p) q.1.1 q.2]
    exact q.1.2
  let c : C(frameProj T Φ ⁻¹' φ.base, C(F, F)) := ContinuousMap.curry
    ⟨fun q : (frameProj T Φ ⁻¹' φ.base) × F => (φ.inv (frame q.1.1 q.2) (hm q)).1,
      continuous_fst.comp (φ.continuous_inv.comp
        (f := fun q : (frameProj T Φ ⁻¹' φ.base) × F =>
          (⟨frame q.1.1 q.2, hm q⟩ : ↥(p ⁻¹' φ.base)))
        ((ContinuousEval.continuous_eval.comp ((continuous_frame.comp
          (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)).subtype_mk _))⟩
  have hc : ∀ y, c y = actionMap F (chartCoord hΦ hφ y)⁻¹ := fun y =>
    ContinuousMap.ext fun f =>
      congrArg Prod.fst ((φ.inv_eq_iff _).2 (frame_eq_chartCoord hΦ hφ y f).symm)
  have : Continuous fun y => (chartCoord hΦ hφ y)⁻¹ :=
    hT.continuous_iff.2 (c.continuous.congr hc)
  simpa using this.inv

variable [LocallyCompactSpace F] (hΦ : IsStructureBundle (fun (f : F) (t : T) => t⁻¹ • f) p Φ)
  (hT : IsEmbedding (actionMap (T := T) F))
include hΦ hT

/-- The chart `T × U ≅ π⁻¹(U)`, `(t, u) ↦ (u, f ↦ φ(t⁻¹ f, u))`, of the frame bundle defined by a
chart `φ ∈ Φ` over `U`. -/
def frameChart {φ : BundleChart F p} (hφ : φ ∈ Φ) : BundleChart T (frameProj T Φ) where
  base := φ.base
  isOpen_base := φ.isOpen_base
  toHomeomorph :=
    { toFun := fun q => ⟨chartPoint hφ q, q.2.2⟩
      invFun := fun y => (chartCoord hΦ hφ y, ⟨proj y.1, y.2⟩)
      left_inv := fun _ => Prod.ext (chartCoord_eq hΦ hT hφ _ fun _ => rfl) rfl
      right_inv := fun y => Subtype.ext (ext rfl fun f => (frame_eq_chartCoord hΦ hφ y f).symm)
      continuous_toFun := (continuous_chartPoint hφ).subtype_mk _
      continuous_invFun := (continuous_chartCoord hΦ hT hφ).prodMk
        ((continuous_proj.comp continuous_subtype_val).subtype_mk _) }
  proj_toHomeomorph _ := rfl

theorem frameChart_apply {φ : BundleChart F p} (hφ : φ ∈ Φ) (q : T × φ.base) :
    frameChart hΦ hT hφ q = chartPoint hφ q :=
  rfl

theorem frameChart_isEquivariant {φ : BundleChart F p} (hφ : φ ∈ Φ) :
    (frameChart hΦ hT hφ).IsEquivariant :=
  fun g k u => chartPoint_mul hφ g k u

/-- **The frame bundle is a principal bundle** (Bredon, *Introduction to Compact Transformation
Groups*, p. 243). Let `T` act continuously on a locally compact space `F` with
`t ↦ (f ↦ t f)` an embedding into `C(F, F)`, and let `p : W → B` be a bundle with fiber `F` and
structure group `T`. Then the projection of the frame bundle is a principal `T`-bundle, with the
charts `(t, u) ↦ (u, f ↦ φ(t⁻¹ f, u))`, `φ ∈ Φ`. -/
theorem hasEquivariantCharts_frameBundle : HasEquivariantCharts T (frameProj T Φ) where
  continuous_proj := continuous_proj
  exists_chart b := by
    obtain ⟨φ, hφ, hb⟩ := hΦ.exists_mem b
    exact ⟨frameChart hΦ hT hφ, frameChart_isEquivariant hΦ hT hφ, hb⟩

end Charts

/-! ### `F ×_T Y ≅ W` -/

section Equiv

variable [TopologicalSpace T] [IsTopologicalGroup T] [ContinuousSMul T F]

omit [IsTopologicalGroup T] in
theorem frame_smul_apply_smul (g : T) (y : FrameBundle T Φ) (f : F) :
    frame (g • y) (g • f) = frame y f := by
  rw [frame_smul, inv_smul_smul]

/-- The map `F ×_T Y → W`, `[f, ψ] ↦ ψ(f)`. -/
def frameEval : BalancedProduct T F (FrameBundle T Φ) → W :=
  Quotient.lift (fun q : F × FrameBundle T Φ => frame q.2 q.1) fun _ _ ⟨g, hg⟩ => by
    rw [← hg]
    exact frame_smul_apply_smul _ _ _

omit [IsTopologicalGroup T] in
theorem frameEval_mk (f : F) (y : FrameBundle T Φ) :
    frameEval (BalancedProduct.mk T f y) = frame y f :=
  rfl

omit [IsTopologicalGroup T] in
theorem continuous_frameEval [LocallyCompactSpace F] :
    Continuous (frameEval (T := T) (Φ := Φ)) := by
  rw [isOpenQuotientMap_balancedProduct_mk.isQuotientMap.continuous_iff]
  exact ContinuousEval.continuous_eval.comp ((continuous_frame.comp continuous_snd).prodMk
    continuous_fst)

variable (hΦ : IsStructureBundle (fun (f : F) (t : T) => t⁻¹ • f) p Φ)
include hΦ

theorem eq_mk_chartPoint {φ : BundleChart F p} (hφ : φ ∈ Φ) (f : F) (y : FrameBundle T Φ)
    (hb : proj y ∈ φ.base) :
    ∃ f' : F, BalancedProduct.mk T f y = BalancedProduct.mk T f' (chartPoint hφ (1, ⟨proj y, hb⟩))
      ∧ frame y f = φ (f', ⟨proj y, hb⟩) := by
  obtain ⟨t, ht⟩ := exists_frame_eq_chart hΦ hφ y hb
  have hy : y = t • chartPoint hφ (1, ⟨proj y, hb⟩) := ext rfl fun f => by
    rw [frame_smul, frame_chartPoint, ht, inv_one, one_smul]
  refine ⟨t⁻¹ • f, ?_, ht f⟩
  rw [BalancedProduct.mk_smul_left, inv_inv, ← hy]

theorem injective_frameEval : Injective (frameEval (T := T) (Φ := Φ)) := by
  rintro z z'
  induction z using Quotient.inductionOn with
  | h q =>
  induction z' using Quotient.inductionOn with
  | h q' =>
  obtain ⟨f, y⟩ := q
  obtain ⟨f', y'⟩ := q'
  intro h
  change frame y f = frame y' f' at h
  have hb : proj y' = proj y :=
    (proj_frame (p := p) y' f').symm.trans ((congrArg p h).symm.trans (proj_frame y f))
  obtain ⟨φ, hφ, hyb⟩ := hΦ.exists_mem (proj y)
  obtain ⟨e, he, hfe⟩ := eq_mk_chartPoint hΦ hφ f y hyb
  obtain ⟨e', he', hfe'⟩ := eq_mk_chartPoint hΦ hφ f' y' (hb ▸ hyb)
  change BalancedProduct.mk T f y = BalancedProduct.mk T f' y'
  rw [he, he']
  have hu : (⟨proj y', hb ▸ hyb⟩ : φ.base) = ⟨proj y, hyb⟩ := Subtype.ext hb
  rw [hfe, hfe', hu] at h
  have hee : e = e' := congrArg Prod.fst (φ.apply_injective h)
  rw [hee, hu]

omit hΦ in
theorem frameEval_mk_chartPoint {φ : BundleChart F p} (hφ : φ ∈ Φ) (w : W)
    (hw : p w ∈ φ.base) :
    frameEval (BalancedProduct.mk T (φ.inv w hw).1 (chartPoint hφ (1, (φ.inv w hw).2))) = w := by
  rw [frameEval_mk, frame_chartPoint, inv_one, one_smul, Prod.mk.eta, φ.apply_inv]

variable [LocallyCompactSpace F]

/-- **The bundle `F ×_T Y` associated with the frame bundle is the given bundle** (Bredon,
*Introduction to Compact Transformation Groups*, p. 243): the homeomorphism `F ×_T Y ≅ W`,
`[f, (b, ψ)] ↦ ψ(f)`. -/
def frameEquiv : BalancedProduct T F (FrameBundle T Φ) ≃ₜ W where
  toFun := frameEval
  invFun w := BalancedProduct.mk T ((hΦ.chartAt w).inv w (hΦ.mem_chartAt_base w)).1
    (chartPoint (T := T) (hΦ.chartAt_mem w) (1, ((hΦ.chartAt w).inv w (hΦ.mem_chartAt_base w)).2))
  left_inv _ := injective_frameEval hΦ (frameEval_mk_chartPoint _ _ _)
  right_inv _ := frameEval_mk_chartPoint _ _ _
  continuous_toFun := continuous_frameEval
  continuous_invFun := by
    refine continuous_of_forall_isOpen fun w₀ => ?_
    set φ := hΦ.chartAt w₀
    have hφ := hΦ.chartAt_mem w₀
    refine ⟨p ⁻¹' φ.base, φ.isOpen_base.preimage hΦ.continuous_proj,
      hΦ.mem_chartAt_base w₀, ?_⟩
    have heq : ∀ w : p ⁻¹' φ.base, BalancedProduct.mk T
        ((hΦ.chartAt (w : W)).inv w (hΦ.mem_chartAt_base w)).1
        (chartPoint (T := T) (hΦ.chartAt_mem (w : W))
          (1, ((hΦ.chartAt (w : W)).inv w (hΦ.mem_chartAt_base w)).2)) =
        BalancedProduct.mk T (φ.inv w w.2).1 (chartPoint (T := T) hφ (1, (φ.inv w w.2).2)) :=
      fun w => injective_frameEval hΦ ((frameEval_mk_chartPoint _ _ _).trans
        (frameEval_mk_chartPoint _ _ _).symm)
    refine (continuous_quotient_mk'.comp ((continuous_fst.comp φ.continuous_inv).prodMk
      ((continuous_chartPoint hφ).comp (continuous_const.prodMk
        (continuous_snd.comp φ.continuous_inv))))).congr fun w => (heq w).symm

theorem frameEquiv_mk (f : F) (y : FrameBundle T Φ) :
    frameEquiv hΦ (BalancedProduct.mk T f y) = frame y f :=
  rfl

/-- The homeomorphism `F ×_T Y ≅ W` commutes with the projections to `B`. -/
theorem proj_frameEquiv (z : BalancedProduct T F (FrameBundle T Φ)) :
    p (frameEquiv hΦ z) = balancedProj T F (frameProj T Φ) z := by
  induction z using Quotient.inductionOn with
  | h q => exact (proj_frame q.2 q.1).trans (balancedProj_mk (fun _ _ => rfl) q.1 q.2).symm

end Equiv

end Frames

/-! ### Groups of homeomorphisms -/

section Homeomorph

variable {F : Type*} [TopologicalSpace F]

/-- **The homeomorphism group acts continuously.** The homeomorphisms of a locally compact space,
with the compact-open topology, act continuously. A scoped instance of
`TopComb.CompactOpenHomeomorph`. -/
theorem continuousSMul_homeomorph [LocallyCompactSpace F] : ContinuousSMul (F ≃ₜ F) F :=
  ⟨(ContinuousEval.continuous_eval (F := C(F, F))).comp
    ((continuous_homeomorph_toContinuousMap.comp continuous_fst).prodMk continuous_snd)⟩

namespace CompactOpenHomeomorph

attribute [scoped instance] continuousSMul_homeomorph

end CompactOpenHomeomorph

open scoped CompactOpenHomeomorph

/-- **Groups of homeomorphisms embed into the space of maps.** For a subgroup `T` of the
homeomorphisms of a locally compact space `F` with the compact-open topology,
`t ↦ (f ↦ t f)` is an embedding `T → C(F, F)`. -/
theorem isEmbedding_actionMap_homeomorphSubgroup [LocallyCompactSpace F]
    (T : Subgroup (F ≃ₜ F)) : IsEmbedding (actionMap (T := T) F) :=
  isEmbedding_homeomorph_toContinuousMap.comp IsEmbedding.subtypeVal

/-- **The frame bundle of a bundle with a group of homeomorphisms of the fiber as structure group**
is a principal bundle (Bredon, *Introduction to Compact Transformation Groups*, p. 243): `F`
compact Hausdorff and `T` a group of homeomorphisms of `F` with the compact-open topology. -/
theorem hasEquivariantCharts_frameBundle_homeomorphSubgroup [CompactSpace F] [T2Space F]
    {W B : Type*} [TopologicalSpace W] [TopologicalSpace B] {p : W → B}
    {T : Subgroup (F ≃ₜ F)} {Φ : Set (BundleChart F p)}
    (hΦ : IsStructureBundle (fun (f : F) (t : T) => t⁻¹ • f) p Φ) :
    HasEquivariantCharts T (frameProj T Φ) :=
  hasEquivariantCharts_frameBundle hΦ (isEmbedding_actionMap_homeomorphSubgroup T)

end Homeomorph

end TopComb
