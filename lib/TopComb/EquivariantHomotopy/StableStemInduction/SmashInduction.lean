module

public import TopComb.BurnsideRingLie.MultiplicativeInduction
public import TopComb.Cech.FixedSetCells
public import TopComb.EquivariantHomotopy.StableTheory.SpherePinch

/-!
# Smash products over the cosets of a subgroup

Let `H` be a subgroup of a group `G` and let `X` be a pointed `H`-space. The multiplicative
induction `m X = Hom_H(G, X)` is the product of the spaces `gH ×_H X` over the cosets `gH`. The
smash product of these pointed spaces is the quotient of `m X` in which the functions `G → X` which
take the base point as a value are identified to one point; it is a pointed `G`-space (T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, I.(4.14), Exercise 8, p. 37).

* `TopComb.SmashInduced H x₀`: the pointed `G`-space `⋀_{gH} (gH ×_H X)`.
* `TopComb.SmashInduced.map`, `TopComb.SmashInduced.map_homotopic`,
  `TopComb.SmashInduced.classesMap`: the pointed `G`-map induced by a pointed `H`-map, and the map
  `[X, Y]⁰_H → [⋀ (gH ×_H X), ⋀ (gH ×_H Y)]⁰_G`.
* `TopComb.SmashInduced.isCollapse_mk_coords`: the description as a quotient of a product of copies
  of `X`.
* `TopComb.isCollapse_of_isOpenEmbedding`: collapsing the complement of an open subspace.
* `TopComb.onePointCoinducedHomeomorph`: the pointed `G`-homeomorphism
  `(m V)^c ≅ ⋀_{gH} (gH ×_H V^c)` for a subgroup `H` of finite index.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint unitInterval TauCeti

namespace TopComb

/-! ### The smash product over the cosets -/

section Smash

variable {G : Type*} [Group G] (H : Subgroup G) {X Y Z : Type*} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] [MulAction H X] [MulAction H Y] [MulAction H Z]

/-- The functions in `Hom_H(G, X)` which take the base point `x₀` as a value. -/
def smashInducedWedge (x₀ : X) : SubMulAction G (Coinduced H X) where
  carrier := {y | ∃ a, y a = x₀}
  smul_mem' g y := by
    rintro ⟨a, ha⟩
    exact ⟨a * g⁻¹, by rw [Coinduced.smul_apply, inv_mul_cancel_right, ha]⟩

/-- **The smash product `⋀_{gH} (gH ×_H X)`** over the cosets of `H` in `G`, for a pointed `H`-space
`X` (T. tom Dieck, *Transformation Groups*, I.(4.14), Exercise 8): the quotient of `Hom_H(G, X)` in
which the functions with the value `x₀` are identified to one point. -/
def SmashInduced (x₀ : X) : Type _ := Collapse (smashInducedWedge H x₀)

namespace SmashInduced

variable {H} {x₀ : X} {y₀ : Y} {z₀ : Z}

instance : MulAction G (SmashInduced H x₀) :=
  inferInstanceAs (MulAction G (Collapse (smashInducedWedge H x₀)))

instance : TopologicalSpace (SmashInduced H x₀) :=
  inferInstanceAs (TopologicalSpace (Collapse (smashInducedWedge H x₀)))

/-- The class of a function `y ∈ Hom_H(G, X)`, the point `⋀ (g, y(g⁻¹))` of the smash product. -/
def mk (x₀ : X) (y : Coinduced H X) : SmashInduced H x₀ := Collapse.mk (smashInducedWedge H x₀) y

variable (H x₀) in
/-- The base point of `⋀_{gH} (gH ×_H X)`. -/
def base : SmashInduced H x₀ := Collapse.pt (smashInducedWedge H x₀)

omit [TopologicalSpace X] in
theorem smul_mk (g : G) (y : Coinduced H X) : g • mk x₀ y = mk x₀ (g • y) := rfl

omit [TopologicalSpace X] in
theorem smul_base (g : G) : g • base H x₀ = base H x₀ := rfl

omit [TopologicalSpace X] in
theorem mk_eq_base_iff {y : Coinduced H X} : mk x₀ y = base H x₀ ↔ ∃ a, y a = x₀ :=
  Collapse.mk_eq_pt_iff

/-- The projection of `Hom_H(G, X)` onto the smash product collapses the functions which take the
base point as a value. -/
theorem isCollapse_mk (hx₀ : ∀ h : H, h • x₀ = x₀) :
    IsCollapse (mk x₀ : Coinduced H X → SmashInduced H x₀) {y | ∃ a, y a = x₀} (base H x₀) where
  isQuotientMap := by
    refine isQuotientMap_iff_isClosed.2 ⟨fun z ↦ ?_, fun C ↦ Collapse.isClosed_iff⟩
    rcases Collapse.mk_or_pt z with ⟨p, rfl⟩ | rfl
    · exact ⟨p, rfl⟩
    · exact ⟨⟨fun _ ↦ x₀, fun h _ ↦ (hx₀ h).symm⟩, mk_eq_base_iff.2 ⟨1, rfl⟩⟩
  map_eq _ hp := mk_eq_base_iff.2 hp
  eq_of_map_eq p p' h := by
    by_cases hp : p ∈ smashInducedWedge H x₀
    · exact .inr ⟨hp, mk_eq_base_iff.1 (h.symm.trans (mk_eq_base_iff.2 hp))⟩
    · exact .inl ((Collapse.mk_eq_mk_iff hp).1 h)

theorem continuous_mk : Continuous (mk x₀ : Coinduced H X → SmashInduced H x₀) :=
  Collapse.continuous_mk

theorem induction {p : SmashInduced H x₀ → Prop} (hx₀ : ∀ h : H, h • x₀ = x₀)
    (h : ∀ y, p (mk x₀ y)) (z) : p z := by
  obtain ⟨y, rfl⟩ := (isCollapse_mk hx₀).isQuotientMap.surjective z
  exact h y

/-- Composition of functions in `Hom_H(G, X)` with an `H`-map `X → Y`. -/
def post (f : X → Y) (hf : ∀ (h : H) x, f (h • x) = h • f x) (y : Coinduced H X) :
    Coinduced H Y :=
  ⟨fun a ↦ f (y a), fun h a ↦ by rw [y.map_mul, hf]⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem post_apply (f : X → Y) (hf : ∀ (h : H) x, f (h • x) = h • f x) (y : Coinduced H X)
    (a : G) : post f hf y a = f (y a) := rfl

theorem post_mem_wedge (f : PointedEquivariantMap H X Y x₀ y₀) :
    ∀ y ∈ {y : Coinduced H X | ∃ a, y a = x₀}, mk y₀ (post f.1 f.1.map_smul y) = base H y₀ := by
  rintro y ⟨a, ha⟩
  exact mk_eq_base_iff.2 ⟨a, (congrArg f.1 ha).trans f.2⟩

/-- **The induced map** `⋀ f : ⋀ (gH ×_H X) → ⋀ (gH ×_H Y)` of a pointed `H`-map `f : X → Y`. -/
def map (hx₀ : ∀ h : H, h • x₀ = x₀) (f : PointedEquivariantMap H X Y x₀ y₀) :
    PointedEquivariantMap G (SmashInduced H x₀) (SmashInduced H y₀) (base H x₀) (base H y₀) :=
  ⟨⟨⟨(isCollapse_mk hx₀).desc fun y ↦ mk y₀ (post f.1 f.1.map_smul y),
      ((isCollapse_mk hx₀).continuous_desc (T := Unit)
        (f := fun _ y ↦ mk y₀ (post f.1 f.1.map_smul y)) (fun _ ↦ post_mem_wedge f)
        (continuous_mk.comp (Coinduced.continuous_iff.2 fun a ↦ f.1.continuous.comp
          ((Coinduced.continuous_apply a).comp continuous_snd)))).comp
        (continuous_const.prodMk continuous_id : Continuous fun z ↦ ((), z))⟩,
      fun g z ↦ by
        induction z using induction hx₀ with
        | h y =>
          let F (y : Coinduced H X) : SmashInduced H y₀ := mk y₀ (post f.1 f.1.map_smul y)
          have hF : ∀ y ∈ {y : Coinduced H X | ∃ a, y a = x₀}, F y = base H y₀ := post_mem_wedge f
          change (isCollapse_mk hx₀).desc F (mk x₀ (g • y)) =
            g • (isCollapse_mk hx₀).desc F (mk x₀ y)
          rw [IsCollapse.desc_apply _ hF, IsCollapse.desc_apply _ hF]
          rfl⟩,
    (isCollapse_mk hx₀).desc_base (post_mem_wedge f) ⟨⟨fun _ ↦ x₀, fun h _ ↦ (hx₀ h).symm⟩, 1, rfl⟩⟩

theorem map_mk (hx₀ : ∀ h : H, h • x₀ = x₀) (f : PointedEquivariantMap H X Y x₀ y₀)
    (y : Coinduced H X) : (map hx₀ f).1 (mk x₀ y) = mk y₀ (post f.1 f.1.map_smul y) :=
  (isCollapse_mk hx₀).desc_apply (post_mem_wedge f) y

theorem map_id (hx₀ : ∀ h : H, h • x₀ = x₀) : map hx₀ (.id H x₀) = .id G (base H x₀) :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    induction z using induction hx₀ with
    | h y => exact map_mk hx₀ _ y)

theorem map_comp (hx₀ : ∀ h : H, h • x₀ = x₀) (hy₀ : ∀ h : H, h • y₀ = y₀)
    (f' : PointedEquivariantMap H Y Z y₀ z₀) (f : PointedEquivariantMap H X Y x₀ y₀) :
    map hx₀ (f'.comp f) = (map hy₀ f').comp (map hx₀ f) :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    induction z using induction hx₀ with
    | h y =>
      refine (map_mk hx₀ _ y).trans ?_
      exact ((congrArg (map hy₀ f').1 (map_mk hx₀ f y)).trans (map_mk hy₀ f' _)).symm)

/-- Pointed `H`-homotopic maps induce pointed `G`-homotopic maps. -/
theorem map_homotopic (hx₀ : ∀ h : H, h • x₀ = x₀) {f f' : PointedEquivariantMap H X Y x₀ y₀}
    (h : PointedEquivariantHomotopic f f') :
    PointedEquivariantHomotopic (map hx₀ f) (map hx₀ f') := by
  obtain ⟨K, hK⟩ := h
  let F (t : I) (y : Coinduced H X) : SmashInduced H y₀ :=
    mk y₀ (post (fun x ↦ K (t, x)) (K.map_smul t) y)
  have hF : ∀ t, ∀ y ∈ {y : Coinduced H X | ∃ a, y a = x₀}, F t y = base H y₀ := by
    rintro t y ⟨a, ha⟩
    exact mk_eq_base_iff.2 ⟨a, (congrArg (fun x ↦ K (t, x)) ha).trans (hK t)⟩
  refine ⟨{
    toFun := fun q ↦ (isCollapse_mk hx₀).desc (F q.1) q.2
    continuous_toFun := (isCollapse_mk hx₀).continuous_desc hF
      (continuous_mk.comp (Coinduced.continuous_iff.2 fun a ↦ K.continuous.comp
        (continuous_fst.prodMk ((Coinduced.continuous_apply a).comp continuous_snd))))
    map_zero_left := fun z ↦ ?_
    map_one_left := fun z ↦ ?_
    prop' := fun t g z ↦ ?_ }, fun t ↦ (isCollapse_mk hx₀).desc_base (hF t)
      ⟨⟨fun _ ↦ x₀, fun h _ ↦ (hx₀ h).symm⟩, 1, rfl⟩⟩
  · induction z using induction hx₀ with
    | h y =>
      refine ((isCollapse_mk hx₀).desc_apply (hF 0) y).trans (Eq.trans ?_ (map_mk hx₀ f y).symm)
      exact congrArg (mk y₀) (Coinduced.ext fun a ↦ K.apply_zero (y a))
  · induction z using induction hx₀ with
    | h y =>
      refine ((isCollapse_mk hx₀).desc_apply (hF 1) y).trans (Eq.trans ?_ (map_mk hx₀ f' y).symm)
      exact congrArg (mk y₀) (Coinduced.ext fun a ↦ K.apply_one (y a))
  · induction z using induction hx₀ with
    | h y =>
      change (isCollapse_mk hx₀).desc (F t) (mk x₀ (g • y)) =
        g • (isCollapse_mk hx₀).desc (F t) (mk x₀ y)
      rw [IsCollapse.desc_apply _ (hF t), IsCollapse.desc_apply _ (hF t)]
      rfl

/-- **The map** `[X, Y]⁰_H → [⋀ (gH ×_H X), ⋀ (gH ×_H Y)]⁰_G` (T. tom Dieck, *Transformation
Groups*, I.(4.14), Exercise 8). -/
def classesMap (hx₀ : ∀ h : H, h • x₀ = x₀) : PointedEquivariantHomotopyClasses H X Y x₀ y₀ →
    PointedEquivariantHomotopyClasses G (SmashInduced H x₀) (SmashInduced H y₀) (base H x₀)
      (base H y₀) :=
  Quotient.map (map hx₀) fun _ _ h ↦ map_homotopic hx₀ h

theorem classesMap_mk (hx₀ : ∀ h : H, h • x₀ = x₀) (f : PointedEquivariantMap H X Y x₀ y₀) :
    classesMap hx₀ (.mk f) = .mk (map hx₀ f) := rfl

end SmashInduced

end Smash

/-- In terms of the values of a function `G → X` at representatives of the cosets, the smash product
is the quotient of a product of copies of `X` by the set of the points with at least one coordinate
`x₀`. -/
theorem SmashInduced.isCollapse_mk_coords {G : Type*} [Group G] {H : Subgroup G} {X : Type*}
    [TopologicalSpace X] [MulAction H X] [ContinuousConstSMul H X] {x₀ : X}
    (hx₀ : ∀ h : H, h • x₀ = x₀) :
    IsCollapse (fun z : Coinduced.RightCosets H → X ↦
        SmashInduced.mk x₀ (Coinduced.homeomorphCoords.symm z)) {z | ∃ q, z q = x₀}
      (SmashInduced.base H x₀) := by
  have h (z : Coinduced.RightCosets H → X) :
      (∃ a, Coinduced.homeomorphCoords.symm z a = x₀) ↔ ∃ q, z q = x₀ := by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨_, MulAction.injective (Coinduced.cosetFactor H a) (ha.trans (hx₀ _).symm)⟩
    · rintro ⟨q, hq⟩
      exact ⟨q.out, (congrFun (Coinduced.homeomorphCoords.apply_symm_apply z) q).trans hq⟩
  have hc := SmashInduced.isCollapse_mk (G := G) hx₀
  refine ⟨hc.isQuotientMap.comp Coinduced.homeomorphCoords.symm.isQuotientMap,
    fun z hz ↦ hc.map_eq _ ((h z).2 hz), fun z z' hz ↦ ?_⟩
  rcases hc.eq_of_map_eq _ _ hz with h1 | ⟨h1, h2⟩
  · exact .inl (Coinduced.homeomorphCoords.symm.injective h1)
  · exact .inr ⟨(h z).1 h1, (h z').1 h2⟩

/-! ### One-point compactifications -/

/-- Let `j : V → K` be an open embedding into a compact Hausdorff space with `j(V) ≠ K`. The map
`K → V^c` which is inverse to `j` on `j(V)` and has the value `∞` elsewhere collapses the complement
of `j(V)`. -/
theorem isCollapse_of_isOpenEmbedding {K V : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [TopologicalSpace V] {j : V → K} (hj : IsOpenEmbedding j)
    (hne : (range j)ᶜ.Nonempty) {q : K → OnePoint V} (hq : ∀ v, q (j v) = v)
    (hq' : ∀ x ∉ range j, q x = ∞) : IsCollapse q (range j)ᶜ ∞ := by
  have : LocallyCompactSpace V := hj.locallyCompactSpace
  have : T2Space V := hj.isEmbedding.t2Space
  refine isCollapse_onePoint hj.isOpen_range hne hj.isEmbedding.toHomeomorph.symm ?_ hq'
  rintro ⟨_, v, rfl⟩
  refine (hq v).trans (congrArg OnePoint.some ?_)
  exact (hj.isEmbedding.toHomeomorph.symm_apply_apply v).symm

section OnePoint

variable {G : Type*} [Group G] {H : Subgroup G} {V : Type*} [TopologicalSpace V] [MulAction H V]

/-- A function `v ∈ Hom_H(G, V)` as a function with values in `V^c`. -/
def coindToOnePoint (v : Coinduced H V) : Coinduced H (OnePoint V) :=
  SmashInduced.post OnePoint.some (fun _ _ ↦ rfl) v

omit [TopologicalSpace V] in
theorem coindToOnePoint_apply (v : Coinduced H V) (a : G) :
    coindToOnePoint v a = (v a : OnePoint V) := rfl

omit [TopologicalSpace V] in
/-- The functions in `Hom_H(G, V^c)` with values in `V`. -/
theorem range_coindToOnePoint :
    range (coindToOnePoint : Coinduced H V → Coinduced H (OnePoint V)) = {y | ∃ a, y a = ∞}ᶜ := by
  ext y
  constructor
  · rintro ⟨v, rfl⟩ ⟨a, ha⟩
    exact OnePoint.coe_ne_infty _ ha
  · intro hy
    have h (a : G) : ∃ v : V, (v : OnePoint V) = y a :=
      OnePoint.ne_infty_iff_exists.1 fun ha ↦ hy ⟨a, ha⟩
    choose v hv using h
    refine ⟨⟨v, fun h a ↦ OnePoint.coe_injective ?_⟩, Coinduced.ext hv⟩
    rw [hv, y.map_mul, ← hv]
    rfl

theorem isOpenEmbedding_coindToOnePoint [H.FiniteIndex] :
    IsOpenEmbedding (coindToOnePoint : Coinduced H V → Coinduced H (OnePoint V)) := by
  have hi : IsEmbedding (Coinduced.toFun : Coinduced H (OnePoint V) → G → OnePoint V) :=
    ⟨⟨rfl⟩, fun _ _ h ↦ Coinduced.ext (congrFun h)⟩
  have hi' : IsEmbedding (Coinduced.toFun : Coinduced H V → G → V) :=
    ⟨⟨rfl⟩, fun _ _ h ↦ Coinduced.ext (congrFun h)⟩
  refine ⟨hi.of_comp_iff.1 ((IsEmbedding.piMap fun _ : G ↦
    OnePoint.isOpenEmbedding_coe.isEmbedding).comp hi'), ?_⟩
  have h : range (coindToOnePoint : Coinduced H V → Coinduced H (OnePoint V)) =
      ⋂ q : Coinduced.RightCosets H, {y | y q.out ≠ ∞} := by
    rw [range_coindToOnePoint]
    ext y
    simp only [mem_compl_iff, mem_ofPred_eq, not_exists, mem_iInter]
    refine ⟨fun h q ↦ h _, fun h a ha ↦ h (Quotient.mk _ a) ?_⟩
    have h1 := (y.apply_eq a).symm.trans ha
    rw [← onePoint_smul_infty (Coinduced.cosetFactor H a)] at h1
    exact MulAction.injective _ h1
  rw [h]
  exact isOpen_iInter_of_finite fun q ↦
    (OnePoint.isClosed_infty.preimage (Coinduced.continuous_apply q.out)).isOpen_compl

variable [H.FiniteIndex] [ContinuousConstSMul H V]

omit [H.FiniteIndex] in
theorem compactSpace_coinduced (X : Type*) [TopologicalSpace X] [MulAction H X]
    [ContinuousConstSMul H X] [CompactSpace X] : CompactSpace (Coinduced H X) :=
  Coinduced.homeomorphCoords.symm.compactSpace

omit [H.FiniteIndex] in
theorem t2Space_coinduced (X : Type*) [TopologicalSpace X] [MulAction H X]
    [ContinuousConstSMul H X] [T2Space X] : T2Space (Coinduced H X) :=
  Coinduced.homeomorphCoords.symm.t2Space

variable [LocallyCompactSpace V] [T2Space V]

open scoped Classical in
/-- The map `Hom_H(G, V^c) → Hom_H(G, V)^c` with the value `∞` at the functions which take the value
`∞`. -/
def coindOnePointProj (y : Coinduced H (OnePoint V)) : OnePoint (Coinduced H V) :=
  if h : ∃ v, coindToOnePoint v = y then (h.choose : OnePoint (Coinduced H V)) else ∞

omit [TopologicalSpace V] [H.FiniteIndex] [ContinuousConstSMul H V] [LocallyCompactSpace V]
  [T2Space V] in
theorem coindOnePointProj_coe (v : Coinduced H V) :
    coindOnePointProj (coindToOnePoint v) = (v : OnePoint (Coinduced H V)) := by
  have h : ∃ v', coindToOnePoint v' = coindToOnePoint v := ⟨v, rfl⟩
  rw [coindOnePointProj, dite_eq_left h]
  exact congrArg OnePoint.some (Coinduced.ext fun a ↦ OnePoint.coe_injective
    (congrArg (fun y : Coinduced H (OnePoint V) ↦ y a) h.choose_spec))

omit [TopologicalSpace V] [H.FiniteIndex] [ContinuousConstSMul H V] [LocallyCompactSpace V]
  [T2Space V] in
theorem coindOnePointProj_infty {y : Coinduced H (OnePoint V)} (hy : ∃ a, y a = ∞) :
    coindOnePointProj y = ∞ :=
  dite_eq_right fun ⟨v, hv⟩ ↦ by
    obtain ⟨a, ha⟩ := hy
    rw [← hv] at ha
    exact OnePoint.coe_ne_infty _ ha

/-- The map `Hom_H(G, V^c) → Hom_H(G, V)^c` collapses the functions which take the value `∞`. -/
theorem isCollapse_coindOnePointProj :
    IsCollapse (coindOnePointProj : Coinduced H (OnePoint V) → OnePoint (Coinduced H V))
      {y | ∃ a, y a = ∞} ∞ := by
  have := compactSpace_coinduced (H := H) (OnePoint V)
  have := t2Space_coinduced (H := H) (OnePoint V)
  have hr := range_coindToOnePoint (H := H) (V := V)
  have h := isCollapse_of_isOpenEmbedding (isOpenEmbedding_coindToOnePoint (H := H) (V := V))
    (q := coindOnePointProj) (by
      rw [hr, compl_compl]
      exact ⟨⟨fun _ ↦ ∞, fun _ _ ↦ rfl⟩, 1, rfl⟩) coindOnePointProj_coe fun y hy ↦
      coindOnePointProj_infty (not_not.1 fun hy' ↦ hy (hr ▸ hy'))
  rwa [hr, compl_compl] at h

variable (H V) in
/-- **The homeomorphism** `(m V)^c ≅ ⋀_{gH} (gH ×_H V^c)` for an `H`-space `V`, `H` a subgroup of
finite index in `G` (T. tom Dieck, *Transformation Groups*, I.(4.14), Exercise 8). -/
def onePointCoinducedHomeomorph :
    OnePoint (Coinduced H V) ≃ₜ SmashInduced H (∞ : OnePoint V) :=
  (isCollapse_coindOnePointProj (H := H) (V := V)).isQuotientMap.homeomorphOfFibers
    (SmashInduced.isCollapse_mk onePoint_smul_infty).isQuotientMap fun p p' ↦ by
      rw [isCollapse_coindOnePointProj.map_eq_map_iff,
        (SmashInduced.isCollapse_mk onePoint_smul_infty).map_eq_map_iff]

theorem onePointCoinducedHomeomorph_proj (y : Coinduced H (OnePoint V)) :
    onePointCoinducedHomeomorph H V (coindOnePointProj y) = SmashInduced.mk ∞ y :=
  isCollapse_coindOnePointProj.isQuotientMap.homeomorphOfFibers_apply
    (SmashInduced.isCollapse_mk onePoint_smul_infty).isQuotientMap _ y

/-- The homeomorphism sends a function `v : G → V` to the class of the function `v : G → V^c`. -/
theorem onePointCoinducedHomeomorph_coe (v : Coinduced H V) :
    onePointCoinducedHomeomorph H V v = SmashInduced.mk ∞ (coindToOnePoint v) :=
  (congrArg _ (coindOnePointProj_coe v).symm).trans (onePointCoinducedHomeomorph_proj _)

theorem onePointCoinducedHomeomorph_infty :
    onePointCoinducedHomeomorph H V ∞ = SmashInduced.base H ∞ := by
  have h : ∃ a : G, (⟨fun _ ↦ ∞, fun _ _ ↦ rfl⟩ : Coinduced H (OnePoint V)) a = ∞ := ⟨1, rfl⟩
  rw [← coindOnePointProj_infty h, onePointCoinducedHomeomorph_proj]
  exact SmashInduced.mk_eq_base_iff.2 h

theorem onePointCoinducedHomeomorph_smul (g : G) (z : OnePoint (Coinduced H V)) :
    onePointCoinducedHomeomorph H V (g • z) = g • onePointCoinducedHomeomorph H V z := by
  cases z with
  | infty =>
    refine onePointCoinducedHomeomorph_infty.trans ?_
    rw [onePointCoinducedHomeomorph_infty, SmashInduced.smul_base]
  | coe v =>
    refine (onePointCoinducedHomeomorph_coe (g • v)).trans ?_
    rw [onePointCoinducedHomeomorph_coe, SmashInduced.smul_mk]
    rfl

end OnePoint

end TopComb
