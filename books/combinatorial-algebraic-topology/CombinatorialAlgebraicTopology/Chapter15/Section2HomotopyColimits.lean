module

public import TopComb.Hocolim.BaseProjection
public import TopComb.Hocolim.Borel
public import TopComb.Hocolim.SpanExamples

/-!
# Chapter 15, Section 2: homotopy colimits

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 15.2, pp. 262–265: the homotopy colimit of
a diagram of spaces over a trisp, diagram maps, the base projection and the fiber projection, and
the examples of the section.

For a diagram `D` over the trisp with gluing data `S`, the homotopy colimit is `hocolim D`. The
point `hocolimPoint D σ t x` is the class of the point `(t, x)` of the product `σ × D(v₀)`, for a
simplex `σ = v₀ → ⋯ → vₙ`, a point `t` of the standard `n`-simplex and `x ∈ D(v₀)`. The projections
are `baseProjection D : hocolim D ⟶ S.Space` and `fiberProjection D : hocolim D ⟶ D.colim`. The unit
interval is `I`, and the circle is `AddCircle (1 : ℝ)`, the quotient of `ℝ` by the integers. -/

@[expose] public section

open CategoryTheory TopComb TopComb.GluingData TopComb.ArrowPicture TopComb.TrispDiagram Topology
open TauCeti Convexity

namespace CombinatorialAlgebraicTopology

universe w v u

/-! ### The homotopy colimit -/

section Hocolim

variable {S : GluingData.{u}}

/-- **Definition 15.8** (p. 262). The homotopy colimit is the quotient space of the disjoint union
of the products `σ × D(v₀)`, for the simplices `σ = v₀ → ⋯ → vₙ`, by an equivalence relation. The
generators `HocolimRel` of the relation are described in `definition_15_8_face` and
`definition_15_8_face_zero`. -/
theorem definition_15_8 (D : TrispDiagram S TopCat.{u}) :
    (IsQuotientMap fun p : (Σ σ : (Σ n : ℕ, S.Simplex n),
      StdSimplex ℝ (Fin (σ.1 + 1)) × D.obj (vertex σ.2 0)) => hocolimPoint D p.1.2 p.2.1 p.2.2) ∧
      ∀ p q : (Σ σ : (Σ n : ℕ, S.Simplex n), StdSimplex ℝ (Fin (σ.1 + 1)) × D.obj (vertex σ.2 0)),
        hocolimPoint D p.1.2 p.2.1 p.2.2 = hocolimPoint D q.1.2 q.2.1 q.2.2 ↔
          Relation.EqvGen (HocolimRel D) p q :=
  ⟨isQuotientMap_hocolimPoint D, fun _ _ => hocolimPoint_eq_iff D⟩

/-- **Definition 15.8** (p. 262), the first identification. For the face `τᵢ` with `i > 0`, which
has the same first vertex `v₀`, the product `τᵢ × D(v₀)` is identified with a subset of `σ × D(v₀)`
by the inclusion of the face. -/
theorem definition_15_8_face (D : TrispDiagram S TopCat.{u}) {n : ℕ} (i : Fin (n + 1))
    (σ : S.Simplex (n + 1)) (t : StdSimplex ℝ (Fin (n + 1))) (x : D.obj (vertex σ 0)) :
    hocolimPoint D (S.map (coface i.succ).op σ : S.Simplex n) t
      (eqToHom (congrArg D.obj (vertex_coface_succ σ i).symm) x) =
      hocolimPoint D σ (t.map i.succ.succAbove) x :=
  hocolimPoint_coface_succ D i σ t x

/-- **Definition 15.8** (p. 263), the second identification. For the face `τ₀ = v₁ → ⋯ → vₙ`, the
point `(f₀(α), x)` of `σ × D(v₀)` is identified with the point `(α, D(v₀ → v₁)(x))` of `τ₀ × D(v₁)`.
-/
theorem definition_15_8_face_zero (D : TrispDiagram S TopCat.{u}) {n : ℕ}
    (σ : S.Simplex (n + 1)) (α : StdSimplex ℝ (Fin (n + 1))) (x : D.obj (vertex σ 0)) :
    hocolimPoint D σ (α.map (Fin.succAbove 0)) x =
      hocolimPoint D (S.map (coface 0).op σ : S.Simplex n) α
        (D.map (edge σ Fin.zero_lt_one rfl (vertex_coface_zero σ).symm) x) :=
  (hocolimPoint_coface_zero D σ α x).symm

/-- **Definition 15.8** (p. 262), the universal property: continuous maps on the products
`σ × D(v₀)` that are compatible with the two identifications define a unique continuous map on the
homotopy colimit. -/
theorem definition_15_8_desc (D : TrispDiagram S TopCat.{u}) {Z : TopCat.{u}}
    (g : ∀ {n : ℕ} (σ : S.Simplex n), C(StdSimplex ℝ (Fin (n + 1)) × D.obj (vertex σ 0), Z))
    (hs : ∀ {n : ℕ} (i : Fin (n + 1)) (σ : S.Simplex (n + 1)) (t : StdSimplex ℝ (Fin (n + 1)))
      (x : D.obj (vertex σ 0)), g (S.map (coface i.succ).op σ : S.Simplex n)
        (t, eqToHom (congrArg D.obj (vertex_coface_succ σ i).symm) x) =
        g σ (t.map i.succ.succAbove, x))
    (h0 : ∀ {n : ℕ} (σ : S.Simplex (n + 1)) (t : StdSimplex ℝ (Fin (n + 1)))
      (x : D.obj (vertex σ 0)), g (S.map (coface 0).op σ : S.Simplex n)
        (t, D.map (edge σ Fin.zero_lt_one rfl (vertex_coface_zero σ).symm) x) =
        g σ (t.map (Fin.succAbove 0), x)) :
    ∃! f : hocolim D ⟶ Z, ∀ {n : ℕ} (σ : S.Simplex n) (t : StdSimplex ℝ (Fin (n + 1)))
      (x : D.obj (vertex σ 0)), f (hocolimPoint D σ t x) = g σ (t, x) :=
  ⟨TopCat.ofHom (hocolimDesc g hs h0), hocolimDesc_hocolimPoint g hs h0, fun _ hf =>
    hocolim_hom_ext fun _ σ t x =>
      (hf σ t x).trans (hocolimDesc_hocolimPoint g hs h0 σ t x).symm⟩

/-- **Definition 15.10** (p. 263) and the display **(15.1)** (p. 264). A diagram map consists of
maps `F(v) : D₁(v) → D₂(v)` that commute with the maps of all edges. -/
theorem definition_15_10 {D₁ D₂ : TrispDiagram S TopCat.{u}} (F : D₁ ⟶ D₂) {v w : S.Simplex 0}
    (e : S.Edge v w) (x : D₁.obj v) : F.app w (D₁.map e x) = D₂.map e (F.app v x) :=
  ConcreteCategory.congr_hom (F.naturality e) x

/-- **Definition 15.10** (p. 263): all families of morphisms that satisfy the display **(15.1)** are
diagram maps, for diagrams in any category; two diagram maps with the same morphisms agree. -/
theorem display_15_1 {C : Type v} [Category.{w} C] {D₁ D₂ : TrispDiagram S C}
    (m : ∀ v, D₁.obj v ⟶ D₂.obj v) :
    (∀ {v w : S.Simplex 0} (e : S.Edge v w), D₁.map e ≫ m w = m v ≫ D₂.map e) ↔
      ∃! F : D₁ ⟶ D₂, ∀ v, F.app v = m v :=
  ⟨fun h => ⟨⟨m, h⟩, fun _ => rfl, fun _ hF => hom_ext fun v => hF v⟩, by
    rintro ⟨F, hF, -⟩ v w e
    rw [← hF v, ← hF w, F.naturality]⟩

/-- The remark after **Definition 15.10** (p. 264): the diagrams over a fixed trisp and the diagram
maps form a category, with the composition of the maps at every vertex. -/
theorem definition_15_10_category {C : Type v} [Category.{w} C] {D₁ D₂ D₃ : TrispDiagram S C}
    (F : D₁ ⟶ D₂) (G : D₂ ⟶ D₃) (v : S.Simplex 0) :
    (F ≫ G).app v = F.app v ≫ G.app v ∧ TrispDiagram.Hom.app (𝟙 D₁) v = 𝟙 (D₁.obj v) := ⟨rfl, rfl⟩

/-- The map `hocolim F : hocolim D₁ → hocolim D₂` of a diagram map (p. 264) is induced by the maps
`id × F(v₀) : σ × D₁(v₀) → σ × D₂(v₀)`, and it is functorial. -/
theorem definition_15_10_hocolim :
    (∀ {D₁ D₂ : TrispDiagram S TopCat.{u}} (F : D₁ ⟶ D₂) {n : ℕ} (σ : S.Simplex n)
      (t : StdSimplex ℝ (Fin (n + 1))) (x : D₁.obj (vertex σ 0)),
        hocolimMap F (hocolimPoint D₁ σ t x) = hocolimPoint D₂ σ t (F.app _ x)) ∧
      (∀ D : TrispDiagram S TopCat.{u}, hocolimMap (𝟙 D) = 𝟙 (hocolim D)) ∧
        ∀ {D₁ D₂ D₃ : TrispDiagram S TopCat.{u}} (F : D₁ ⟶ D₂) (G : D₂ ⟶ D₃),
          hocolimMap (F ≫ G) = hocolimMap F ≫ hocolimMap G :=
  ⟨hocolimMap_hocolimPoint, (hocolimFunctor S).map_id, (hocolimFunctor S).map_comp⟩

/-- The base projection `p_b : hocolim D → Δ` (p. 264) forgets the second coordinate. It is the map
induced by the diagram map from `D` to the point diagram, whose homotopy colimit is `Δ`. -/
theorem definition_15_10_baseProjection (D : TrispDiagram S TopCat.{u}) :
    (∀ {n : ℕ} (σ : S.Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) (x : D.obj (vertex σ 0)),
      baseProjection D (hocolimPoint D σ t x) = point σ t) ∧
      baseProjection D = hocolimMap (toPointDiagram D) ≫ baseProjection (pointDiagram S) :=
  ⟨baseProjection_hocolimPoint D, baseProjection_eq⟩

/-- The fiber projection `p_f : hocolim D → colim D` (p. 264) forgets the first coordinate. -/
theorem definition_15_10_fiberProjection (D : TrispDiagram S TopCat.{u}) {n : ℕ} (σ : S.Simplex n)
    (t : StdSimplex ℝ (Fin (n + 1))) (x : D.obj (vertex σ 0)) :
    fiberProjection D (hocolimPoint D σ t x) = D.colimι (vertex σ 0) x :=
  fiberProjection_hocolimPoint D σ t x

/-- **Example 15.9(0)** (p. 263). If all spaces `D(v)` are points, then the homotopy colimit is the
trisp. -/
theorem example_15_9_0 (D : TrispDiagram S TopCat.{u}) [∀ v, Unique (D.obj v)] :
    Nonempty (hocolim D ≃ₜ S.Space) := ⟨pointHocolimHomeomorph D⟩

/-- **Example 15.11(0)** (p. 264). For a point diagram the base projection is the identity map of
the trisp, up to the homeomorphism of `example_15_9_0`. If the trisp is connected, then the colimit
is a point. -/
theorem example_15_11_0 (S : GluingData.{u}) :
    (∃ h : hocolim (pointDiagram S) ≃ₜ S.Space, ⇑h = baseProjection (pointDiagram S)) ∧
      (ConnectedSpace S.Space → Nonempty (Unique (pointDiagram S).colim)) :=
  ⟨⟨pointHocolimHomeomorph _, rfl⟩, fun _ => nonempty_unique_colim_pointDiagram⟩

end Hocolim

/-! ### The diagrams of a map -/

open scoped unitInterval

section Map

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Example 15.9(1)** (p. 263). The homotopy colimit of the diagram of `f : X → X` is obtained
from `X` by attaching a cylinder `[0, 1] × X` by its two ends, with the identity map on one end and
with `f` on the other end. -/
theorem example_15_9_1 (f : C(X, X)) :
    Nonempty (hocolim (loopDiagram f).toTrisp ≃ₜ LoopCylinder f) ∧
      ∀ x : X, (Quot.mk _ (.inr (0, x)) : LoopCylinder f) = Quot.mk _ (.inl x) ∧
        (Quot.mk _ (.inr (1, x)) : LoopCylinder f) = Quot.mk _ (.inl (f x)) :=
  ⟨⟨loopHomeomorph f⟩, fun x => ⟨Quot.sound (.zero x), Quot.sound (.one x)⟩⟩

/-- **Example 15.11(1)** (p. 264). The trisp with one vertex and one edge is a circle. The base
projection takes the point `(t, x)` of the cylinder to the class of `t`, and the fiber projection
takes it to the class of `x`. -/
theorem example_15_11_1 (f : C(X, X)) :
    ∃ h : loopPicture.{u}.nerve.Space ≃ₜ AddCircle (1 : ℝ), ∀ (t : I) (x : X),
      h (baseProjection _ ((loopHomeomorph f).symm (Quot.mk _ (.inr (t, x))))) = ((t : ℝ) : _) ∧
      loopColimHomeomorph f (fiberProjection _
        ((loopHomeomorph f).symm (Quot.mk _ (.inr (t, x))))) = Quot.mk _ x :=
  ⟨loopSpaceHomeomorph, fun _ _ => ⟨(loopSpaceHomeomorph_baseProjection f _).trans
    (congrArg (loopAngle f) ((loopHomeomorph f).apply_symm_apply _)),
    loopColimHomeomorph_fiberProjection f _⟩⟩

/-- **Example 15.9(2)** (p. 263). The homotopy colimit of the diagram of `f : X → Y` over the trisp
`v → w` is the mapping cylinder of `f`. -/
theorem example_15_9_2 (f : C(X, Y)) :
    Nonempty (hocolim (arrowDiagram f).toTrisp ≃ₜ MappingCylinder f) := ⟨arrowHomeomorph f⟩

/-- **Example 15.11(2)** (p. 264). The base projection is the projection of the mapping cylinder to
the interval, and the fiber projection is the projection of the mapping cylinder to its base. -/
theorem example_15_11_2 (f : C(X, Y)) :
    (∃ h : arrowPicture.{u}.nerve.Space ≃ₜ I,
      (∀ (t : I) (x : X), h (baseProjection _
        ((arrowHomeomorph f).symm (MappingCylinder.mkCyl f (t, x)))) = t) ∧
      ∀ y : Y, h (baseProjection _ ((arrowHomeomorph f).symm (MappingCylinder.mkBase f y))) = 1) ∧
    ∀ z : MappingCylinder f, arrowColimHomeomorph f (fiberProjection _
      ((arrowHomeomorph f).symm z)) = MappingCylinder.proj f z :=
  ⟨⟨arrowSpaceHomeomorph, fun t x => (arrowSpaceHomeomorph_baseProjection f _).trans
    (cylinderHeight_mkCyl f (t, x)), fun y => (arrowSpaceHomeomorph_baseProjection f _).trans
      (cylinderHeight_mkBase f y)⟩, arrowColimHomeomorph_fiberProjection f⟩

/-- **Example 15.9(3)** (p. 263). The homotopy colimit of the diagram `∗ ← X → Y` of `f : X → Y` is
the mapping cone of `f`. -/
theorem example_15_9_3 (f : C(X, Y)) :
    Nonempty (hocolim (spanDiagram (.const X (PUnit.unit : PUnit.{u + 1})) f).toTrisp ≃ₜ
      MappingCone f) := ⟨coneHomeomorph f⟩

end Map

/-! ### Diagrams over the trisp `a ← c → b` -/

section Span

variable {A X Y : Type u} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]

/-- The base projection for diagrams over the trisp `a ← c → b`, in **Examples 15.11(3)–(5)** (p.
265). The trisp is an interval, and the homotopy colimit of `X ← A → Y` consists of `X`, `Y` and a
cylinder `[0, 1] × A` that connects them; the base projection is the projection to the interval. -/
theorem example_15_11_span (f : C(A, X)) (g : C(A, Y)) :
    ∃ h : spanPicture.{u}.nerve.Space ≃ₜ I,
      (∀ (t : I) (a : A), h (baseProjection _
        ((spanHomeomorph f g).symm (HomotopyPushout.mkCyl f g (t, a)))) = t) ∧
      (∀ x : X, h (baseProjection _
        ((spanHomeomorph f g).symm (HomotopyPushout.inl f g x))) = 0) ∧
      ∀ y : Y, h (baseProjection _
        ((spanHomeomorph f g).symm (HomotopyPushout.inr f g y))) = 1 := by
  have key (z : HomotopyPushout f g) : spanSpaceHomeomorph (baseProjection _
      ((spanHomeomorph f g).symm z)) = pushoutHeight f g z :=
    (spanSpaceHomeomorph_baseProjection f g _).trans
      (congrArg _ ((spanHomeomorph f g).apply_symm_apply z))
  exact ⟨spanSpaceHomeomorph, fun t a => key _, fun x => key _, fun y => key _⟩

/-- **Example 15.11(3)** (p. 265). The base projection is the projection of the mapping cone to an
interval, and the fiber projection takes the cone inside the mapping cone to the point of `Y/f(X)`
that is the class of the image of `f`. -/
theorem example_15_11_3 [Nonempty A] (f : C(A, Y)) :
    (∃ h : spanPicture.{u}.nerve.Space ≃ₜ I,
      (∀ (t : I) (x : A), h (baseProjection _
        ((coneHomeomorph f).symm (MappingCone.mkCyl f (t, x)))) = t) ∧
      ∀ y : Y, h (baseProjection _ ((coneHomeomorph f).symm (MappingCone.mkBase f y))) = 1) ∧
    (∀ y : Y, coneColimHomeomorph f (fiberProjection _
      ((coneHomeomorph f).symm (MappingCone.mkBase f y))) = Quot.mk _ y) ∧
    ∀ (t : I) (x : A), coneColimHomeomorph f (fiberProjection _
      ((coneHomeomorph f).symm (MappingCone.mkCyl f (t, x)))) = Quot.mk _ (f x) := by
  obtain ⟨h, h₁, -, h₂⟩ := example_15_11_span (.const A (PUnit.unit : PUnit.{u + 1})) f
  refine ⟨⟨h, fun t x => ?_, fun y => ?_⟩, fun y => ?_, fun t x => ?_⟩
  · rw [coneHomeomorph_symm_mkCyl]
    exact h₁ t x
  · rw [coneHomeomorph_symm_mkBase]
    exact h₂ y
  · rw [coneHomeomorph_symm_mkBase, fiberProjection_spanHomeomorph_symm_inr]
    rfl
  · rw [coneHomeomorph_symm_mkCyl, fiberProjection_spanHomeomorph_symm_mkCyl]
    refine (congrArg (coneColimHomeomorph f) (spanColim_condition (g := f) x)).trans ?_
    rfl

/-- **Example 15.9(4)** (p. 263). The homotopy colimit of the diagram `X ← X ∩ Y → Y` of two subsets
of a space consists of `X`, `Y` and a cylinder that connects the two copies of `X ∩ Y`. -/
theorem example_15_9_4 {Z : Type u} [TopologicalSpace Z] (X Y : Set Z) :
    Nonempty (hocolim (unionDiagram X Y).toTrisp ≃ₜ
      HomotopyPushout (interLeft X Y) (interRight X Y)) := ⟨spanHomeomorph _ _⟩

/-- **Example 15.11(4)** (p. 265), the fiber projection: it is the identity on `X` and on `Y`, and
it collapses the cylinder on `X ∩ Y`. The base projection is described in `example_15_11_span`. -/
theorem example_15_11_4 {Z : Type u} [TopologicalSpace Z] {X Y : Set Z} (hZ : X ∪ Y = Set.univ)
    (h : IsClosed X ∧ IsClosed Y ∨ IsOpen X ∧ IsOpen Y) :
    ∃ e : (unionDiagram X Y).toTrisp.colim ≃ₜ Z,
      (∀ x : X, e (fiberProjection _ ((spanHomeomorph _ _).symm
        (HomotopyPushout.inl (interLeft X Y) (interRight X Y) x))) = x) ∧
      (∀ y : Y, e (fiberProjection _ ((spanHomeomorph _ _).symm
        (HomotopyPushout.inr (interLeft X Y) (interRight X Y) y))) = y) ∧
      ∀ (t : I) (z : ↥(X ∩ Y)), e (fiberProjection _ ((spanHomeomorph _ _).symm
        (HomotopyPushout.mkCyl (interLeft X Y) (interRight X Y) (t, z)))) = z := by
  refine ⟨unionColimHomeomorph hZ (h.elim (fun h => isCoherentWith_pair_of_isClosed hZ h.1 h.2)
    fun h => isCoherentWith_pair_of_isOpen hZ h.1 h.2), fun x => ?_, fun y => ?_, fun t z => ?_⟩
  · rw [fiberProjection_spanHomeomorph_symm_inl]
    rfl
  · rw [fiberProjection_spanHomeomorph_symm_inr]
    rfl
  · rw [fiberProjection_spanHomeomorph_symm_mkCyl]
    rfl

/-- **Example 15.9(5)** (p. 263). For nonempty spaces `X` and `Y`, the homotopy colimit of the
diagram of the projections `X ← X × Y → Y` is the join of `X` and `Y`. -/
theorem example_15_9_5 (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X]
    [Nonempty Y] : Nonempty (hocolim (joinDiagram X Y).toTrisp ≃ₜ QuotientJoin X Y) :=
  ⟨joinHomeomorph X Y⟩

/-- **Example 15.11(5)** (p. 265). For nonempty spaces `X` and `Y`, the base projection is the
projection of the join to the interval, and the colimit is a point. The point `(x, y, t)` of the
join lies in `X` for `t = 1`. -/
theorem example_15_11_5 (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X]
    [Nonempty Y] :
    (∃ h : spanPicture.{u}.nerve.Space ≃ₜ I, ∀ (x : X) (y : Y) (t : I),
      h (baseProjection _ ((joinHomeomorph X Y).symm (QuotientJoin.mk (x, y, t)))) = t) ∧
      Nonempty (Unique (joinDiagram X Y).toTrisp.colim) := by
  obtain ⟨h, h₁, -⟩ := example_15_11_span (.fst : C(X × Y, X)) .snd
  refine ⟨⟨h.trans unitInterval.symmHomeomorph, fun x y t => ?_⟩, ⟨uniqueJoinColim X Y⟩⟩
  rw [joinHomeomorph_symm_mk]
  exact (congrArg σ (h₁ (σ t) (x, y))).trans (unitInterval.symm_symm t)

end Span

/-! ### The Borel construction -/

section Borel

variable (G : Type u) [Group G]

/-- The space `EG` in **Example 15.9(6)** (p. 263): its simplices are the sequences `(e₀, …, eₙ)` of
elements of `G`. It is contractible, the group acts on it by continuous maps, and the orbit space is
the space of the nerve `BG`. -/
theorem example_15_9_6_universal : ContractibleSpace (UniversalSpace G) ∧
    ContinuousConstSMul G (UniversalSpace G) ∧
      Nonempty (MulAction.orbitRel.Quotient G (UniversalSpace G) ≃ₜ (ofGroup G).nerve.Space) :=
  ⟨inferInstance, inferInstance, ⟨orbitUniversalHomeomorph G⟩⟩

/-- **Example 15.9(6)** (p. 263). For a locally compact space `X` with an action of `G` by
continuous maps, the homotopy colimit of the diagram of the action is the Borel construction, the
orbit space of `X × EG` under the diagonal action. -/
theorem example_15_9_6 (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [LocallyCompactSpace X] : Nonempty (hocolim (actionTrispDiagram G X) ≃ₜ
      MulAction.orbitRel.Quotient G (X × UniversalSpace G)) := ⟨(borelHomeomorph G X).symm⟩

/-- **Example 15.9(6)** (p. 263), for an arbitrary space `X`: the points of the homotopy colimit are
the orbits of `X × EG`, and the map from the homotopy colimit to the orbit space is continuous. -/
theorem example_15_9_6_bijective (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] : ∃ b : hocolim (actionTrispDiagram G X) ≃
      MulAction.orbitRel.Quotient G (X × UniversalSpace G), Continuous b :=
  ⟨(borelEquiv G X).symm, continuous_borelEquiv_symm G X⟩

/-- **Example 15.9(6)** (p. 263), the case of a point: the homotopy colimit is `BG`. -/
theorem example_15_9_6_point :
    Nonempty (hocolim (actionTrispDiagram G PUnit.{u + 1}) ≃ₜ (ofGroup G).nerve.Space) :=
  ⟨pointHocolimHomeomorph _⟩

/-- **Example 15.11(6)** (p. 265). Both projections are quotients of the projections of the product
`X × EG`: under the identification of the homotopy colimit with the orbit space, the base projection
is induced by `X × EG → EG → BG`, and the fiber projection by `X × EG → X → X/G`. -/
theorem example_15_11_6 (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (x : X) (z : UniversalSpace G) :
    baseProjection (actionTrispDiagram G X) (borelEquiv G X (Quotient.mk _ (x, z))) =
        orbitUniversalHomeomorph G (Quotient.mk _ z) ∧
      colimActionHomeomorph G X (fiberProjection (actionTrispDiagram G X)
        (borelEquiv G X (Quotient.mk _ (x, z)))) = Quotient.mk _ x :=
  ⟨baseProjection_borelMap (x, z), fiberProjection_borelMap (x, z)⟩

end Borel

end CombinatorialAlgebraicTopology
