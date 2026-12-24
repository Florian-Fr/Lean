module

public import TopComb.EquivariantHomotopy.StableComplexes.ComponentDegree
public import TopComb.EquivariantHomotopy.StableComplexes.Generation

/-!
# The basis of `ω₀ᴳ(X⁺)` given by the component category

Let `G` be a finite group and `X` a `G`-space. The element `x(f) = f_* tr_H(1)` of `ω₀ᴳ(X⁺)` of a
`G`-map `f : G/H → X` depends only on the isomorphism class of `f` in the component category
`π₀(G, X)` (`TopComb.ComponentClass.transferElement`). If `X` is a Hausdorff space and the path
components of the fixed point sets `X^H` are open (`TopComb.HasOpenFixedComponents`), then these
elements, for all isomorphism classes of objects of `π₀(G, X)`, form a basis of the abelian group
`ω₀ᴳ(X⁺)` (`TopComb.componentBasis`).

The elements `x(f)` generate `ω₀ᴳ(X⁺)` by `TopComb.StableClasses.span_pointClass`. They are linearly
independent since the matrix of the degrees `d_{H,C}` (`TopComb.componentDegree`) is triangular
with respect to the order of `H`, with positive diagonal entries.

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(8.13), Exercise 7, p. 160.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

namespace TopComb

section Element

variable {G : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The element `x(f)` does not change along a path in `X^K`. -/
theorem pointClass_eq_of_joinedIn {K : Subgroup G} {x x' : X} (h : JoinedIn (fixedSet K X) x x') :
    pointClass.{0} K x h.source_mem = pointClass K x' h.target_mem := by
  refine (pointClass_eq_plusHom h.source_mem).trans
    (Eq.trans ?_ (pointClass_eq_plusHom h.target_mem).symm)
  refine StableClasses.map_congr (.refl _) (AddBasepoint.map_homotopic ?_) _
  refine (EquivariantHomotopyClasses.mk_eq_mk_iff).1
    ((OrbitComponent.mk_eq_mk_iff_joinedIn _ _).2 ?_)
  rwa [OrbitComponent.pointMap_one, OrbitComponent.pointMap_one]

/-- The element `x(f)` depends only on the isomorphism class of `f`. -/
theorem pointClass_eq_of_ofPoint_eq {H K : Subgroup G} {hH : IsClosed (H : Set G)}
    {hK : IsClosed (K : Set G)} {x y : X} {hx : x ∈ fixedSet H X} {hy : y ∈ fixedSet K X}
    (h : ComponentClass.ofPoint H hH hx = ComponentClass.ofPoint K hK hy) :
    pointClass.{0} H x hx = pointClass K y hy := by
  obtain ⟨g, hg, hj⟩ := ComponentClass.ofPoint_eq_ofPoint_iff.1 h
  refine (pointClass_eq_of_joinedIn hj).trans
    (pointClass_conj hy hj.target_mem g ?_ rfl).symm
  ext k
  rw [hg, Subgroup.mem_map]
  refine ⟨fun h ↦ ⟨_, h, ?_⟩, ?_⟩
  · change g * (g⁻¹ * k * g) * g⁻¹ = k
    group
  · rintro ⟨a, ha, rfl⟩
    change g⁻¹ * (g * a * g⁻¹) * g ∈ K
    convert ha using 1
    group

namespace ComponentClass

/-- **The element** `x(f) = f_* tr_H(1) ∈ ω₀ᴳ(X⁺)` of the isomorphism class of an object
`f : G/H → X` of `π₀(G, X)`; see `TopComb.ComponentClass.transferElement_mk`. -/
def transferElement (c : ComponentClass G X) : PlusClasses G X :=
  pointClass.{0} c.exists_eq_ofPoint.choose c.exists_eq_ofPoint.choose_spec.choose_spec.choose
    c.exists_eq_ofPoint.choose_spec.choose_spec.choose_spec.choose

/-- The element of the class of a point `x ∈ X^H`. -/
theorem transferElement_ofPoint {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) : (ofPoint H hH hx).transferElement = pointClass.{0} H x hx :=
  pointClass_eq_of_ofPoint_eq
    (ofPoint H hH hx).exists_eq_ofPoint.choose_spec.choose_spec.choose_spec.choose_spec.symm

/-- The element of the class of a `G`-map `f : G/H → X` is `f_* tr_H(1)`, where
`tr_H(1) ∈ ω₀ᴳ((G/H)⁺)` is the class of the orbit `G/H`. -/
theorem transferElement_mk {H : Subgroup G} (hH : IsClosed (H : Set G))
    (f : EquivariantMap G (G ⧸ H) X) :
    (mk (⟨H, hH, .mk f⟩ : OrbitComponent G X)).transferElement =
      plusHom f (StableClasses.orbitUnit.{0} (isOrbitPoint_quotient H)) := by
  have hx := OrbitComponent.map_one_mem_fixedSet f
  have hf : OrbitComponent.pointMap H hx = f :=
    (fixedPointEquiv H).injective (Subtype.ext (OrbitComponent.pointMap_one H hx))
  have h1 : (mk (⟨H, hH, .mk f⟩ : OrbitComponent G X)) = ofPoint H hH hx := by
    rw [ofPoint, OrbitComponent.ofPoint, hf]
  rw [h1, transferElement_ofPoint]
  exact (pointClass_eq_plusHom hx).trans (by rw [hf])

end ComponentClass

end Element

/-! ### Independence -/

/-- The path components of all fixed point sets `X^H` are open in `X^H`. This holds for
`G`-complexes, see `TopComb.RelGCWComplex.hasOpenFixedComponents`. -/
def HasOpenFixedComponents (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [MulAction G X] :
    Prop :=
  ∀ (H : Subgroup G) (y : MulAction.fixedPoints H X), IsOpen (pathComponent y)

/-- An open path component is also closed, if all path components are open. -/
theorem isClopen_pathComponent {Y : Type*} [TopologicalSpace Y]
    (h : ∀ y : Y, IsOpen (pathComponent y)) (y : Y) : IsClopen (pathComponent y) := by
  refine ⟨⟨isOpen_iff_forall_mem_open.2 fun z hz ↦ ⟨_, fun w hw hw' ↦ hz ?_, h z,
    mem_pathComponent_self z⟩⟩, h y⟩
  exact Joined.trans hw' hw.symm

section Independence

variable {G : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

/-- If the degree of `x(f')` at the component of `f` does not vanish, for `f : G/H → X` and
`f' : G/K → X` with `|K| ≤ |H|`, then `f` and `f'` are isomorphic. -/
theorem ofPoint_eq_of_componentDegree_ne_zero {H K : Subgroup G} (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) {x y : X} (hx : x ∈ fixedSet H X) (hy : y ∈ fixedSet K X)
    (hcard : Nat.card K ≤ Nat.card H) {C : Set (FixedCopy H X)} (hC : IsClopen C)
    (hCx : ∀ z ∈ C, JoinedIn (fixedSet H X) x z.1)
    (h : componentDegree hC (pointClass.{0} K y hy) ≠ 0) :
    ComponentClass.ofPoint H hH hx = ComponentClass.ofPoint K hK hy := by
  by_contra hne
  refine h (componentDegree_pointClass_eq_zero hy hC fun g hg z hz hzg ↦ hne ?_)
  refine ComponentClass.ofPoint_eq_ofPoint_iff.2 ⟨g, ?_, hzg ▸ hCx z hz⟩
  have h1 : H = K.map (MulAut.conj g).toMonoidHom := by
    refine Subgroup.eq_of_le_of_card_ge (fun k hk ↦ ⟨_, hg k hk, ?_⟩) ?_
    · change g * (g⁻¹ * k * g) * g⁻¹ = k
      group
    · rw [Subgroup.card_map_of_injective (MulEquiv.injective _)]
      exact hcard
  refine fun k ↦ ⟨hg k, fun hk ↦ ?_⟩
  rw [h1]
  refine ⟨_, hk, ?_⟩
  change g * (g⁻¹ * k * g) * g⁻¹ = k
  group

/-- **Linear independence**: the elements `x(f)`, for the isomorphism classes of objects
`f : G/H → X` of `π₀(G, X)`, are linearly independent if the path components of the fixed point sets
are open. -/
theorem linearIndependent_transferElement (hX : HasOpenFixedComponents G X) :
    LinearIndependent ℤ (ComponentClass.transferElement (G := G) (X := X)) := by
  classical
  choose H hH x hx hc using ComponentClass.exists_eq_ofPoint (G := G) (X := X)
  have he (c : ComponentClass G X) : c.transferElement = pointClass.{0} (H c) (x c) (hx c) :=
    (congrArg _ (hc c)).trans (ComponentClass.transferElement_ofPoint (hH c) (hx c))
  rw [linearIndependent_iff']
  intro s a ha
  by_contra! hne
  obtain ⟨c, hcs, hac⟩ := hne
  -- a class with non-zero coefficient and a subgroup of maximal order
  obtain ⟨m, hm, hmax⟩ := (s.filter (a · ≠ 0)).exists_max_image (fun c ↦ Nat.card (H c))
    ⟨c, Finset.mem_filter.2 ⟨hcs, hac⟩⟩
  obtain ⟨hms, ham⟩ := Finset.mem_filter.1 hm
  let y : FixedCopy (H m) X := ⟨x m, fun k ↦ hx m k.1 k.2⟩
  have hC : IsClopen (pathComponent y) := isClopen_pathComponent (hX (H m)) y
  have h1 := congrArg (componentDegree hC) ha
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem m hms] at h1
  · rw [map_zsmul, smul_eq_mul, he m] at h1
    exact (mul_ne_zero ham (componentDegree_pointClass_pos (hx m) hC y
      (mem_pathComponent_self y) rfl).ne') h1
  · intro b hbs hbm
    by_cases hb : a b = 0
    · rw [hb, zero_smul, map_zero]
    rw [map_zsmul, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    by_contra h2
    rw [he b] at h2
    refine hbm ((hc b).trans (Eq.trans ?_ (hc m).symm))
    refine (ofPoint_eq_of_componentDegree_ne_zero (hH m) (hH b) (hx m) (hx b)
      (hmax b (Finset.mem_filter.2 ⟨hbs, hb⟩)) hC (fun z hz ↦ ?_) h2).symm
    obtain ⟨γ⟩ : Joined y z := hz
    exact ⟨γ.map (f := fun w : FixedCopy (H m) X ↦ w.1) continuous_subtype_val,
      fun t ↦ fun k hk ↦ (γ t).2 ⟨k, hk⟩⟩

end Independence

/-! ### The basis -/

section Basis

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

/-- **The basis of** `ω₀ᴳ(X⁺)`, for a finite group `G` and a Hausdorff `G`-space `X` such that the
path components of the fixed point sets are open: the elements `x(f) = f_* tr_H(1)`, where
`f : G/H → X` runs through the isomorphism classes of objects of `π₀(G, X)` (T. tom Dieck,
*Transformation Groups*, II.(8.13), Exercise 7, p. 160). -/
def componentBasis (hX : HasOpenFixedComponents G X) :
    Module.Basis (ComponentClass G X) ℤ (PlusClasses G X) :=
  .mk (linearIndependent_transferElement hX) (by
    rw [← StableClasses.span_pointClass (G := G) X]
    refine Submodule.span_mono ?_
    rintro _ ⟨⟨⟨K, x⟩, hx⟩, rfl⟩
    exact ⟨.ofPoint K (isClosed_discrete _) hx,
      ComponentClass.transferElement_ofPoint (isClosed_discrete _) hx⟩)

/-- The members of the basis are the elements `x(f)`. -/
theorem componentBasis_apply (hX : HasOpenFixedComponents G X) (c : ComponentClass G X) :
    componentBasis hX c = c.transferElement := by
  rw [componentBasis, Module.Basis.mk_apply]

end Basis

end TopComb
