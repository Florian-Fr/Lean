module

public import TopComb.TransformationGroups.SmoothBundleCharts.SubgroupExtension
public import TopComb.TransformationGroups.SmoothBundles.TangentBundle

/-!
# The smooth vector bundle `G ×_H V → G/H`

Let `H` be a closed subgroup of the compact Lie group `G` and let `V` be a finite-dimensional
representation of `H`. The projection `G → G/H` has smooth local sections `s_i : U_i → G`. Over
`U_i` the space `G ×_H V` is identified with `U_i × V` by `[g, v] ↦ (gH, s_i(gH)⁻¹ g v)`, and the
changes of coordinates are `(x, v) ↦ (x, s_j(x)⁻¹ s_i(x) v)`. They are smooth, so `G ×_H V → G/H` is
a smooth vector bundle, and `G` acts on it by a differentiable `G`-vector bundle structure (T. tom
Dieck, *Transformation Groups*, de Gruyter, 1987, p. 70).

* `CosetSections I hH`: a family of smooth local sections of `G → G/H` whose domains cover `G/H`;
* `CosetSections.core c V`: the vector bundle over `G/H` with the transition functions above;
* `CosetSections.isContMDiff_core`: the transition functions are smooth;
* `CosetSections.isSmoothEquivariantVectorBundle`: it is a differentiable `G`-vector bundle;
* `CosetSections.twistedProductDiffeomorph`: the total space is equivariantly diffeomorphic to
  `G ×_H V`, over `G/H` and linearly on the fibres.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology Function Manifold Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

open TwistedProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {H : Subgroup G} (hH : IsClosed (H : Set G))

/-- Smooth local sections of the projection `G → G/H`, one near every point of `G/H`. -/
structure CosetSections where
  /-- The domains of the sections. -/
  dom : G ⧸ H → Set (G ⧸ H)
  /-- The sections, with arbitrary values outside of the domains. -/
  sec : G ⧸ H → G ⧸ H → G
  isOpen_dom (i : G ⧸ H) : IsOpen (dom i)
  mem_dom (i : G ⧸ H) : i ∈ dom i
  contMDiffOn_sec (i : G ⧸ H) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    ContMDiffOn 𝓘(ℝ, Subgroup.QuotientModelSpace I H) I ∞ (sec i) (dom i)
  mk_sec (i x : G ⧸ H) (hx : x ∈ dom i) : (sec i x : G ⧸ H) = x

omit [T2Space G] in
/-- The projection `G → G/H` has smooth local sections. -/
theorem nonempty_cosetSections : Nonempty (CosetSections I hH) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  choose U hU hi s hs hsec using fun i : G ⧸ H ↦
    (Subgroup.isSubmersion_quotientMk (I := I) hH).exists_contMDiffOn_section_of_surjective
      QuotientGroup.mk_surjective i
  exact ⟨⟨U, s, hU, hi, hs, hsec⟩⟩

namespace CosetSections

variable {I hH} (c : CosetSections I hH)

omit [TopologicalSpace G] [T2Space G] in
theorem mem_of_mk_eq {g g' : G} (h : (g : G ⧸ H) = g') : g⁻¹ * g' ∈ H :=
  QuotientGroup.eq.1 h

omit [T2Space G] in
theorem sec_mem {i x : G ⧸ H} (hx : x ∈ c.dom i) {g : G} (hg : (g : G ⧸ H) = x) :
    (c.sec i x)⁻¹ * g ∈ H :=
  mem_of_mk_eq ((c.mk_sec i x hx).trans hg.symm)

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction H V] [SMulCommClass H ℝ V] [ContinuousSMul H V]

/-- The transition functions are smooth. -/
theorem contMDiffOn_transition (i j : G ⧸ H) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    ContMDiffOn 𝓘(ℝ, Subgroup.QuotientModelSpace I H) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun x ↦ extendedRep H V ((c.sec j x)⁻¹ * c.sec i x)) (c.dom i ∩ c.dom j) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  intro x hx
  refine contMDiffWithinAt_extendedRep I hH hx ?_ fun y hy ↦ c.sec_mem hy.2 (c.mk_sec i y hy.1)
  exact ((c.contMDiffOn_sec j x hx.2).mono inter_subset_right).inv.mul
    ((c.contMDiffOn_sec i x hx.1).mono inter_subset_left)

/-- **The vector bundle `G ×_H V → G/H`**, given by the transition functions
`(x, v) ↦ s_j(x)⁻¹ s_i(x) v` for smooth local sections `s_i` of `G → G/H`. -/
def core : VectorBundleCore ℝ (G ⧸ H) V (G ⧸ H) where
  baseSet := c.dom
  isOpen_baseSet := c.isOpen_dom
  indexAt := id
  mem_baseSet_at := c.mem_dom
  coordChange i j x := extendedRep H V ((c.sec j x)⁻¹ * c.sec i x)
  coordChange_self i x _ v := by rw [inv_mul_cancel, extendedRep_one]
  continuousOn_coordChange i j :=
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    (c.contMDiffOn_transition V i j).continuousOn
  coordChange_comp i j k x hx v := by
    rw [← extendedRep_mul (c.sec_mem hx.2 (c.mk_sec j x hx.1.2))
      (c.sec_mem hx.1.2 (c.mk_sec i x hx.1.1)), mul_assoc, mul_inv_cancel_left]

/-- The transition functions of `G ×_H V → G/H` are smooth. -/
theorem isContMDiff_core :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    (c.core V).IsContMDiff 𝓘(ℝ, Subgroup.QuotientModelSpace I H) ∞ :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  ⟨c.contMDiffOn_transition V⟩

variable {V}

/-- The point `[g, v]` of the bundle: over `gH`, with the coordinate `s(gH)⁻¹ g v`. -/
def point (g : G) (v : V) : TotalSpace V (c.core V).Fiber :=
  ⟨(g : G ⧸ H), extendedRep H V ((c.sec g g)⁻¹ * g) v⟩

omit [I.Boundaryless] in
theorem mk_congr {F B : Type*} {x x' : B} {v v' : F} (hx : x = x') (hv : v = v') :
    (⟨x, v⟩ : TotalSpace F fun _ : B ↦ F) = ⟨x', v'⟩ := by
  rw [hx, hv]

theorem point_mul (g : G) (k : H) (v : V) : c.point (g * k) v = c.point g (k • v) := by
  have h1 : ((g * k : G) : G ⧸ H) = g := QuotientGroup.eq.2 (by simp)
  refine mk_congr h1 ?_
  rw [h1, ← mul_assoc, extendedRep_mul (c.sec_mem (c.mem_dom _) rfl) k.2, extendedRep_coe]

theorem point_eq (e : TotalSpace V (c.core V).Fiber) :
    c.point (V := V) (c.sec e.proj e.proj) e.2 = e := by
  refine mk_congr (c.mk_sec _ _ (c.mem_dom _)) ?_
  rw [c.mk_sec _ _ (c.mem_dom _), inv_mul_cancel]
  exact extendedRep_one (V := V) e.2

theorem point_mul_sec (g g' : G) (v : V) :
    c.point (V := V) (g * c.sec (c.point g' v).proj (c.point g' v).proj) (c.point g' v).2 =
      c.point (g * g') v := by
  have h := c.sec_mem (c.mem_dom (g' : G ⧸ H)) rfl
  change c.point (g * c.sec (g' : G ⧸ H) g')
    (extendedRep H V ((c.sec (g' : G ⧸ H) g')⁻¹ * g') v) = _
  rw [extendedRep_apply h, ← c.point_mul, mul_assoc]
  exact congrArg (fun a ↦ c.point (g * a) v) (mul_inv_cancel_left _ _)

/-- The action of `G` on the bundle, `g [g', v] = [g g', v]`. -/
@[instance_reducible]
def action : MulAction G (TotalSpace V (c.core V).Fiber) where
  smul g e := c.point (V := V) (g * c.sec e.proj e.proj) e.2
  one_smul e := (congrArg (c.point (V := V) · e.2) (one_mul _)).trans (c.point_eq e)
  mul_smul g _ e :=
    (congrArg (c.point (V := V) · e.2) (mul_assoc _ _ _)).trans (c.point_mul_sec g _ _).symm

theorem smul_point (g g' : G) (v : V) :
    letI := c.action (V := V)
    g • c.point g' v = c.point (g * g') v :=
  c.point_mul_sec g g' v

/-- The coordinate of `[g, v]` in the chart `i` is `s_i(gH)⁻¹ g v`. -/
theorem localTriv_point (i : G ⧸ H) {g : G} (hg : (g : G ⧸ H) ∈ c.dom i) (v : V) :
    ((c.core V).localTriv i (c.point g v)).2 = extendedRep H V ((c.sec i g)⁻¹ * g) v := by
  refine (extendedRep_mul (c.sec_mem hg (c.mk_sec _ _ (c.mem_dom _)))
    (c.sec_mem (c.mem_dom _) rfl) v).symm.trans ?_
  rw [mul_assoc, mul_inv_cancel_left]

/-- The coordinate in the chart `i` as a function on the bundle. -/
theorem localTriv_eq (i : G ⧸ H) {e : TotalSpace V (c.core V).Fiber} (he : e.proj ∈ c.dom i) :
    c.point (c.sec i e.proj) ((c.core V).localTriv i e).2 = e := by
  obtain ⟨g, v, rfl⟩ : ∃ g v, c.point (V := V) g v = e := ⟨_, _, c.point_eq e⟩
  have he' : (g : G ⧸ H) ∈ c.dom i := he
  rw [c.localTriv_point i he', extendedRep_apply (c.sec_mem he' rfl), ← c.point_mul]
  exact congrArg (c.point · v) (mul_inv_cancel_left _ _)

/-! ### The differentiable `G`-vector bundle -/

/-- The action of `G` on the bundle is smooth. -/
theorem contMDiffSMul_action :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    letI := c.action (V := V)
    ContMDiffSMul I (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, V)) ∞ G
      (TotalSpace V (c.core V).Fiber) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  have := Subgroup.contMDiffSMul_quotientOfIsClosed (I := I) hH
  have := c.isContMDiff_core V
  let _ := c.action (V := V)
  have hmem (i : G ⧸ H) : MemTrivializationAtlas ((c.core V).localTriv i) := ⟨mem_range_self i⟩
  refine ⟨fun q ↦ ?_⟩
  obtain ⟨g₀, e₀⟩ := q
  let i := e₀.proj
  let j := g₀ • e₀.proj
  let P : G × TotalSpace V (c.core V).Fiber → G ⧸ H := fun q ↦ q.2.proj
  have hP : ContMDiff (I.prod (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, V)))
      𝓘(ℝ, Subgroup.QuotientModelSpace I H) ∞ P := (contMDiff_proj _).comp contMDiff_snd
  have hQ : ContMDiff (I.prod (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, V)))
      𝓘(ℝ, Subgroup.QuotientModelSpace I H) ∞ (fun q ↦ q.1 • P q) := contMDiff_fst.smul hP
  have hproj (g : G) (e : TotalSpace V (c.core V).Fiber) : (g • e).proj = g • e.proj :=
    congrArg (g • ·) (c.mk_sec _ _ (c.mem_dom _))
  let W := P ⁻¹' c.dom i ∩ (fun q ↦ q.1 • P q) ⁻¹' c.dom j
  have hW : IsOpen W := ((c.isOpen_dom i).preimage hP.continuous).inter
    ((c.isOpen_dom j).preimage hQ.continuous)
  have h0 : (g₀, e₀) ∈ W := ⟨c.mem_dom i, c.mem_dom j⟩
  have hsrc : g₀ • e₀ ∈ ((c.core V).localTriv j).source := by
    rw [Trivialization.mem_source, hproj]
    exact c.mem_dom j
  refine (((c.core V).localTriv j).contMDiffAt_iff (n := ∞)
    (IB := 𝓘(ℝ, Subgroup.QuotientModelSpace I H))
    (IM := I.prod (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, V)))
    (f := fun q : G × TotalSpace V (c.core V).Fiber ↦ q.1 • q.2) (x₀ := (g₀, e₀)) hsrc).2 ⟨?_, ?_⟩
  · exact (hQ _).congr_of_eventuallyEq (.of_forall fun q ↦ hproj q.1 q.2)
  · have ha : ContMDiffWithinAt (I.prod (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, V))) I ∞
        (c.sec j ∘ fun q ↦ q.1 • P q) W (g₀, e₀) :=
      ContMDiffWithinAt.comp (g₀, e₀) (c.contMDiffOn_sec j _ h0.2) (hQ _).contMDiffWithinAt
        inter_subset_right
    have hb : ContMDiffWithinAt (I.prod (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, V))) I ∞
        (c.sec i ∘ P) W (g₀, e₀) :=
      ContMDiffWithinAt.comp (g₀, e₀) (c.contMDiffOn_sec i _ h0.1) (hP _).contMDiffWithinAt
        inter_subset_left
    have h1 : ContMDiffWithinAt (I.prod (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, V))) I ∞
        (fun q ↦ (c.sec j (q.1 • P q))⁻¹ * (q.1 * c.sec i (P q))) W (g₀, e₀) :=
      ha.inv.mul (contMDiffWithinAt_fst.mul hb)
    have hmk {q : G × TotalSpace V (c.core V).Fiber} (hq : q ∈ W) :
        ((q.1 * c.sec i (P q) : G) : G ⧸ H) = q.1 • P q :=
      congrArg (q.1 • ·) (c.mk_sec i _ hq.1)
    have h2 := contMDiffWithinAt_extendedRep (V := V) I hH h0 h1 fun q hq ↦
      c.sec_mem hq.2 (hmk hq)
    have h3 : ContMDiffAt (I.prod (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, V))) 𝓘(ℝ, V) ∞
        (fun q : G × TotalSpace V (c.core V).Fiber ↦ ((c.core V).localTriv i q.2).2) (g₀, e₀) :=
      ((((c.core V).localTriv i).contMDiffAt_iff (n := ∞)
        (IB := 𝓘(ℝ, Subgroup.QuotientModelSpace I H))
        (IM := I.prod (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, V)))
        (f := fun q : G × TotalSpace V (c.core V).Fiber ↦ q.2) (x₀ := (g₀, e₀))
        (((c.core V).localTriv i).mem_source.2 (c.mem_dom i))).1 contMDiffAt_snd).2
    refine ((h2.contMDiffAt (hW.mem_nhds h0)).clm_apply h3).congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds h0] with q hq
    have h4 : q.1 • q.2 = c.point (q.1 * c.sec i (P q)) ((c.core V).localTriv i q.2).2 := by
      rw [← c.smul_point, c.localTriv_eq i hq.1]
    have h5 := c.localTriv_point j (g := q.1 * c.sec i (P q)) (by rw [hmk hq]; exact hq.2)
      ((c.core V).localTriv i q.2).2
    rw [hmk hq] at h5
    exact (congrArg (fun e ↦ ((c.core V).localTriv j e).2) h4).trans h5

/-- **`G ×_H V → G/H` is a differentiable `G`-vector bundle** (T. tom Dieck, *Transformation
Groups*, p. 70): the action of `G` on the total space is smooth, and it is linear between the
fibres. -/
theorem isSmoothEquivariantVectorBundle :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    letI := c.action (V := V)
    IsSmoothEquivariantVectorBundle I 𝓘(ℝ, Subgroup.QuotientModelSpace I H) V (c.core V).Fiber G :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  letI := c.action (V := V)
  { contMDiffSMul := c.contMDiffSMul_action
    exists_linearMap g x := by
      refine ⟨(extendedRep H V ((c.sec (g • x) (g • x))⁻¹ * (g * c.sec x x))).toLinearMap,
        fun v ↦ ?_⟩
      have h : ((g * c.sec x x : G) : G ⧸ H) = g • x :=
        congrArg (g • ·) (c.mk_sec x x (c.mem_dom x))
      exact mk_congr h (by rw [h]; rfl) }

/-- The linear isomorphism of the representation `V` with the fibre over `gH`, `v ↦ [g, v]`. -/
def fibreAt (g : G) : V ≃ₗ[ℝ] (c.core V).Fiber (g : G ⧸ H) :=
  have h := c.sec_mem (c.mem_dom (g : G ⧸ H)) rfl
  LinearEquiv.ofBijective
    (extendedRep H V ((c.sec (g : G ⧸ H) (g : G ⧸ H))⁻¹ * g)).toLinearMap
    ⟨fun v w hvw ↦ smul_left_cancel (⟨_, h⟩ : H)
      ((extendedRep_apply h v).symm.trans (hvw.trans (extendedRep_apply h w))),
      fun w ↦ ⟨(⟨_, h⟩ : H)⁻¹ • w, (extendedRep_apply h _).trans (smul_inv_smul _ _)⟩⟩

theorem mk_fibreAt (g : G) (v : V) :
    (⟨(g : G ⧸ H), c.fibreAt g v⟩ : TotalSpace V (c.core V).Fiber) = c.point g v :=
  rfl

/-- Under the isomorphism of `V` with the fibre over `eH` the action of `H` on `V` is the
restriction of the action of `G`. -/
theorem mk_fibreAt_one_smul (k : H) (v : V) :
    letI := c.action (V := V)
    (⟨((1 : G) : G ⧸ H), (c.fibreAt 1) (k • v)⟩ : TotalSpace V (c.core V).Fiber) =
      (k : G) • ⟨((1 : G) : G ⧸ H), (c.fibreAt 1) v⟩ := by
  let _ := c.action (V := V)
  rw [mk_fibreAt, mk_fibreAt, smul_point, ← c.point_mul, mul_one, one_mul]

variable [CompactSpace G]

/-- **The total space is `G ×_H V`**: the map `[g, v] ↦ [g, v]` is a diffeomorphism of the manifold
`G ×_H V` with the total space of the smooth vector bundle. -/
def twistedProductDiffeomorph :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    letI := smoothChartedSpace I (isSmoothSubgroupAction_linear I hH V)
    TwistedProduct H V ≃ₘ^∞⟮𝓘(ℝ, SmoothModelSpace I H V),
      𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, V)⟯ TotalSpace V (c.core V).Fiber :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  letI := smoothChartedSpace I (isSmoothSubgroupAction_linear I hH V)
  letI := c.action (V := V)
  haveI := c.isContMDiff_core V
  fibreExtensionDiffeomorph (c.fibreAt 1) c.mk_fibreAt_one_smul
    (isSmoothSubgroupAction_linear I hH V) c.isSmoothEquivariantVectorBundle
    (fun _ ↦ mem_of_smul_coset_one_eq) exists_smul_coset_one_eq (isSubmersion_smul_coset_one I hH)

/-- The diffeomorphism sends `[g, v]` to the point `[g, v]` of the bundle. -/
theorem twistedProductDiffeomorph_mk (g : G) (v : V) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    letI := smoothChartedSpace I (isSmoothSubgroupAction_linear I hH V)
    c.twistedProductDiffeomorph (TwistedProduct.mk g v) = c.point g v := by
  let _ := c.action (V := V)
  refine (fibreExtension_mk (c.fibreAt 1) c.mk_fibreAt_one_smul g v).trans ?_
  rw [mk_fibreAt, smul_point, mul_one]

end CosetSections

end TopComb
