module

public import TopComb.LatticeComplements.BasedQuotient
public import TopComb.Nerve.Polyhedron
public import TopComb.Simplicial.WedgeComplex
import TopComb.Hocolim.HomotopyLemma
import TopComb.Homotopy.AttachEquiv
import TopComb.Nerve.Generalized
import TopComb.TriangulatedSurfaces.Realization

/-!
# Wedges of families of spaces

`TopComb.LatticeComplements.Wedge X x` is the wedge of a family of spaces `X i` with the base points
`x i`.

* `TopComb.LatticeComplements.Wedge.nonempty_homotopyEquiv`: **the homotopy type of a wedge**. Let
  `X i` and `Y i` be homotopy equivalent spaces for every `i` in a finite set, by equivalences that
  map the base points `x i` into the path components of the base points `y i`. If the base points
  have the homotopy extension property, then the wedges are homotopy equivalent.
* `TopComb.LatticeComplements.Wedge.sigmaHomeomorph`: a wedge of wedges is a wedge.
* `TopComb.LatticeComplements.Wedge.homeomorphOfUnique`: a wedge with one summand.
* `TopComb.LatticeComplements.Wedge.hasHomotopyExtensionProperty_pt`: the base point of a wedge has
  the homotopy extension property if the base points of the summands have it.
* `TopComb.LatticeComplements.Wedge.pathConnectedSpace`: a wedge of path-connected spaces is
  path-connected.
* `TopComb.LatticeComplements.nonempty_homeomorph_wedge_poly`: a finite simplicial complex that is a
  union of subcomplexes, any two of which meet in one common vertex, is the wedge of these
  subcomplexes.

For the first statement, both wedges are compared with the space that arises from the disjoint union
of the `X i` by joining the base points to the vertices of a simplex.
-/

@[expose] public section

noncomputable section

open Set Topology AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
open CategoryTheory CategoryTheory.Limits TopComb.Nerve
open scoped ContinuousMap

universe u

namespace TopComb.LatticeComplements

namespace Wedge

/-! ### Base points -/

section Basic

variable {I : Type*} {X : I → Type u} [∀ i, TopologicalSpace (X i)] {x : ∀ i, X i}

/-- The map on a wedge that is given by maps on the summands with the same value `y` at the base
points. -/
def desc {Y : Type*} (y : Y) (f : ∀ i, X i → Y) (hf : ∀ i, f i (x i) = y) : Wedge X x → Y :=
  BasedQuotient.lift y (fun p => f p.1 p.2) (by
    rintro ⟨i, z⟩ (rfl : z = x i)
    exact hf i)

omit [∀ i, TopologicalSpace (X i)] in
theorem desc_incl {Y : Type*} (y : Y) (f : ∀ i, X i → Y) (hf : ∀ i, f i (x i) = y) (i : I)
    (z : X i) : desc y f hf (Wedge.incl x i z) = f i z := rfl

omit [∀ i, TopologicalSpace (X i)] in
theorem desc_pt {Y : Type*} (y : Y) (f : ∀ i, X i → Y) (hf : ∀ i, f i (x i) = y) :
    desc y f hf (Wedge.pt x) = y := rfl

theorem continuous_desc {Y : Type*} [TopologicalSpace Y] (y : Y) (f : ∀ i, X i → Y)
    (hf : ∀ i, f i (x i) = y) (hc : ∀ i, Continuous (f i)) : Continuous (desc y f hf) :=
  Wedge.continuous_iff.2 hc

/-- A wedge of path-connected spaces is path-connected. -/
theorem pathConnectedSpace (h : ∀ i, PathConnectedSpace (X i)) :
    PathConnectedSpace (Wedge X x) := by
  have key : ∀ w : Wedge X x, Joined (Wedge.pt x) w := fun w => by
    induction w using Wedge.ind with
    | hpt => exact Joined.refl _
    | hincl i z =>
      have := (PathConnectedSpace.joined (x i) z).map (Wedge.continuous_incl (z := x) i)
      rwa [Wedge.incl_eq_pt.2 rfl] at this
  exact ⟨⟨Wedge.pt x⟩, fun v w => (key v).symm.trans (key w)⟩

/-- The set of the base points has the homotopy extension property in the disjoint union. -/
theorem hasHomotopyExtensionProperty_range_sigmaMk {I : Type u} {X : I → Type u}
    [∀ i, TopologicalSpace (X i)] {x : ∀ i, X i}
    (hx : ∀ i, HasHomotopyExtensionProperty ({x i} : Set (X i))) :
    HasHomotopyExtensionProperty (range fun i => (⟨i, x i⟩ : Σ i, X i)) := by
  rw [hasHomotopyExtensionProperty_iff]
  intro Y _ f H hH
  have h (i : I) := (hasHomotopyExtensionProperty_iff.1 (hx i))
    (f.comp ⟨Sigma.mk i, continuous_sigmaMk⟩)
    (H.comp ((ContinuousMap.id unitInterval).prodMap (ContinuousMap.const _ ⟨⟨i, x i⟩, i, rfl⟩)))
    fun a => (hH _).trans (congrArg (fun z => f ⟨i, z⟩) a.2.symm)
  choose G hG₀ hG using h
  let K : C(Σ i, X i, C(unitInterval, Y)) :=
    ⟨fun p => ⟨fun t => G p.1 (t, p.2), by fun_prop⟩, continuous_sigma fun i =>
      ContinuousMap.continuous_of_continuous_uncurry _ ((G i).continuous.comp continuous_swap)⟩
  refine ⟨⟨fun p => K p.2 p.1, by fun_prop⟩, fun z => hG₀ z.1 z.2, ?_⟩
  rintro t ⟨-, i, rfl⟩
  exact hG i t ⟨x i, rfl⟩

/-- The base point of a wedge has the homotopy extension property if the base points of the summands
have it. -/
theorem hasHomotopyExtensionProperty_pt {I : Type u} {X : I → Type u}
    [∀ i, TopologicalSpace (X i)] {x : ∀ i, X i}
    (hx : ∀ i, HasHomotopyExtensionProperty ({x i} : Set (X i))) :
    HasHomotopyExtensionProperty ({Wedge.pt x} : Set (Wedge X x)) := by
  rw [hasHomotopyExtensionProperty_iff]
  intro Y _ f H hH
  have h (i : I) := (hasHomotopyExtensionProperty_iff.1 (hx i))
    (f.comp ⟨Wedge.incl x i, Wedge.continuous_incl i⟩)
    (H.comp ((ContinuousMap.id unitInterval).prodMap (ContinuousMap.const _ ⟨Wedge.pt x, rfl⟩)))
    fun a => (hH _).trans (congrArg f (Wedge.incl_eq_pt.2 a.2).symm)
  choose G hG₀ hG using h
  -- the homotopy as a map to the space of paths
  let F (i : I) (z : X i) : C(unitInterval, Y) := ⟨fun t => G i (t, z), by fun_prop⟩
  let K : C(Wedge X x, C(unitInterval, Y)) :=
    ⟨desc ⟨fun t => H (t, ⟨Wedge.pt x, rfl⟩), by fun_prop⟩ F
      (fun i => ContinuousMap.ext fun t => hG i t ⟨x i, rfl⟩),
      continuous_desc _ _ _ fun i => ContinuousMap.continuous_of_continuous_uncurry _
        ((G i).continuous.comp continuous_swap)⟩
  refine ⟨⟨fun p => K p.2 p.1, by fun_prop⟩, fun w => ?_, ?_⟩
  · induction w using Wedge.ind with
    | hpt => exact hH ⟨_, rfl⟩
    | hincl i z => exact hG₀ i z
  · rintro t ⟨-, rfl⟩
    rfl

end Basic

/-! ### Wedges of wedges -/

section Sigma

variable {I : Type*} {F : I → Type*} {Z : ∀ i, F i → Type*} [∀ i j, TopologicalSpace (Z i j)]

/-- **A wedge of wedges is a wedge.** -/
def sigmaHomeomorph (z : ∀ i j, Z i j) :
    Wedge (fun i => Wedge (Z i) (z i)) (fun i => Wedge.pt (z i)) ≃ₜ
      Wedge (fun p : Σ i, F i => Z p.1 p.2) fun p => z p.1 p.2 where
  toFun := desc (Wedge.pt _) (fun i => desc (Wedge.pt _)
    (fun j y => Wedge.incl (fun p : Σ i, F i => z p.1 p.2) ⟨i, j⟩ y)
      fun _ => Wedge.incl_eq_pt.2 rfl) fun _ => rfl
  invFun := desc (Wedge.pt _)
    (fun p y => Wedge.incl (fun i => Wedge.pt (z i)) p.1 (Wedge.incl (z p.1) p.2 y))
    fun _ => Wedge.incl_eq_pt.2 (Wedge.incl_eq_pt.2 rfl)
  left_inv w := by
    induction w using Wedge.ind with
    | hpt => rfl
    | hincl i w =>
      induction w using Wedge.ind with
      | hpt =>
        exact (Wedge.incl_eq_pt (z := fun i => Wedge.pt (z i)) (i := i)
          (x := Wedge.pt (z i))).2 rfl |>.symm
      | hincl j y => rfl
  right_inv w := by
    induction w using Wedge.ind with
    | hpt => rfl
    | hincl p y => rfl
  continuous_toFun := continuous_desc _ _ _ fun i => continuous_desc _ _ _ fun j =>
    Wedge.continuous_incl (z := fun p : Σ i, F i => z p.1 p.2) ⟨i, j⟩
  continuous_invFun := continuous_desc _ _ _ fun p =>
    (Wedge.continuous_incl (z := fun i => Wedge.pt (z i)) p.1).comp
      (Wedge.continuous_incl (z := z p.1) p.2)

end Sigma

/-- A wedge with one summand is this summand. -/
def homeomorphOfUnique {I Z : Type*} [Unique I] [TopologicalSpace Z] (z : I → Z) :
    Wedge (fun _ : I => Z) z ≃ₜ Z where
  toFun := desc (z default) (fun _ y => y) fun i => congrArg z (Unique.eq_default i)
  invFun := Wedge.incl (Z := fun _ : I => Z) z default
  left_inv w := by
    induction w using Wedge.ind with
    | hpt => exact Wedge.incl_eq_pt.2 rfl
    | hincl i y =>
      obtain rfl := Unique.eq_default i
      rfl
  right_inv _ := rfl
  continuous_toFun := continuous_desc _ _ _ fun _ => continuous_id
  continuous_invFun := Wedge.continuous_incl (Z := fun _ : I => Z) default

/-! ### Homotopy invariance -/

section Homotopy

variable {I : Type u} {X Y : I → Type u} [∀ i, TopologicalSpace (X i)]
  [∀ i, TopologicalSpace (Y i)] {x : ∀ i, X i} {y : ∀ i, Y i}

variable (x) in
/-- The map from the index set to the disjoint union that is given by the base points. -/
def baseMap [TopologicalSpace I] [DiscreteTopology I] : TopCat.of I ⟶ TopCat.of (Σ i, X i) :=
  TopCat.ofHom ⟨fun i => ⟨i, x i⟩, continuous_of_discreteTopology⟩

variable (x) in
/-- The wedge arises from the disjoint union by attaching a point along the map of the set of the
base points to a point. -/
theorem isPushout [TopologicalSpace I] [DiscreteTopology I] :
    IsPushout (baseMap x)
      (TopCat.ofHom (ContinuousMap.const I PUnit.unit.{u + 1}))
      (TopCat.ofHom ⟨BasedQuotient.mk {p : Σ i, X i | p.2 = x p.1}, BasedQuotient.continuous_mk⟩)
      (TopCat.ofHom (ContinuousMap.const PUnit (Wedge.pt x))) := by
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => TopCat.ofHom
    ⟨desc (s.inr PUnit.unit) (fun i z => s.inl ⟨i, z⟩)
      fun i => ConcreteCategory.congr_hom s.condition i,
      continuous_desc _ _ _ fun i => s.inl.hom.continuous.comp continuous_sigmaMk⟩) ?_ ?_ ?_⟩⟩
  · ext i
    exact Wedge.incl_eq_pt.2 rfl
  · intro s
    ext p
    rfl
  · intro s
    ext p
    rfl
  · intro s m h₁ h₂
    ext w
    induction w using Wedge.ind with
    | hpt => exact ConcreteCategory.congr_hom h₂ PUnit.unit
    | hincl i z => exact ConcreteCategory.congr_hom h₁ ⟨i, z⟩

/-- The embedding of a finite set as the set of the vertices of a simplex. -/
theorem exists_isEmbedding_contractible (I : Type u) [Finite I] [Nonempty I] [TopologicalSpace I]
    [DiscreteTopology I] : ∃ (C : TopCat.{u}) (c : TopCat.of I ⟶ C), ContractibleSpace C ∧
      IsEmbedding c ∧ HasHomotopyExtensionProperty (range c) := by
  classical
  have hmem (i : I) : ({i} : Finset I) ∈ simplexOn (univ : Set I) :=
    mem_simplexOn.2 ⟨Finset.singleton_nonempty i, subset_univ _⟩
  have := contractibleSpace_poly_simplexOn (univ_nonempty (α := I))
  refine ⟨TopCat.of (Poly (simplexOn (univ : Set I))),
    TopCat.ofHom ⟨fun i => polyVertex (hmem i), continuous_of_discreteTopology⟩, this, ?_, ?_⟩
  · refine (continuous_of_discreteTopology.isClosedEmbedding fun i j h => ?_).isEmbedding
    have h' : ({i} : Finset I) = {j} := by
      rw [← support_vertex ⊤ i, ← support_vertex ⊤ j]
      exact congrArg (fun z : Poly (simplexOn (univ : Set I)) => z.1.1.support) h
    exact Finset.singleton_injective h'
  · have h := hasHomotopyExtensionProperty_support_mem
      (⊥ : AbstractSimplicialComplex I).toPreAbstractSimplicialComplex (simplexOn (univ : Set I))
    convert h using 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (AbstractSimplicialComplex.mem_bot (σ := (polyVertex (hmem i)).1.1.support)).2
        ⟨i, support_vertex ⊤ i⟩
    · intro hx
      obtain ⟨i, hi⟩ : ∃ i, x.1.1.support = {i} :=
        AbstractSimplicialComplex.mem_bot.1 hx
      exact ⟨i, (Subtype.ext (eq_vertex_of_support_eq_singleton hi)).symm⟩

/-- **The homotopy type of a wedge.** For every `i` in a finite set let `e i : X i ⟶ Y i` be a
homotopy equivalence such that the image of the base point `x i` can be joined with the base point
`y i` by a path. If the base points have the homotopy extension property, then the wedges of the
`X i` and of the `Y i` are homotopy equivalent. -/
theorem nonempty_homotopyEquiv [Finite I]
    (hx : ∀ i, HasHomotopyExtensionProperty ({x i} : Set (X i)))
    (hy : ∀ i, HasHomotopyExtensionProperty ({y i} : Set (Y i)))
    (e : ∀ i, X i ≃ₕ Y i) (he : ∀ i, Joined (e i (x i)) (y i)) :
    Nonempty (Wedge X x ≃ₕ Wedge Y y) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · have hs {Z : I → Type u} (z : ∀ i, Z i) (w : Wedge Z z) : w = Wedge.pt z := by
      induction w using Wedge.ind with
      | hpt => rfl
      | hincl i => exact (hI.false i).elim
    exact ⟨(Homeomorph.mk ⟨fun _ => Wedge.pt y, fun _ => Wedge.pt x, fun w => (hs x w).symm,
      fun w => (hs y w).symm⟩ continuous_const continuous_const).toHomotopyEquiv⟩
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  obtain ⟨C, c, hC, hc, hcA⟩ := exists_isEmbedding_contractible I
  -- the disjoint union with a simplex attached at the base points
  have key {Z : I → Type u} [∀ i, TopologicalSpace (Z i)] (z : ∀ i, Z i)
      (hz : ∀ i, HasHomotopyExtensionProperty ({z i} : Set (Z i))) :
      Nonempty ((pushout (baseMap z) c : TopCat.{u}) ≃ₕ Wedge Z z) := by
    have hemb : IsEmbedding (baseMap z) :=
      Function.LeftInverse.isEmbedding (f := Sigma.fst) (fun _ => rfl)
        (continuous_sigma fun _ => continuous_const) continuous_of_discreteTopology
    obtain ⟨p⟩ := ContractibleSpace.hequiv C PUnit.{u + 1}
    obtain ⟨E, -⟩ := exists_homotopyEquiv_attach_of_homotopic (IsPushout.of_hasPushout _ c)
      (isPushout z) hemb (hasHomotopyExtensionProperty_range_sigmaMk hz)
      p (ContinuousMap.homotopic_of_contractibleSpace _ _)
    exact ⟨E⟩
  obtain ⟨E₁⟩ := key x hx
  obtain ⟨E₂⟩ := key y hy
  obtain ⟨E, -⟩ := exists_homotopyEquiv_attach_of_homotopic
    (IsPushout.of_hasPushout (baseMap x) c).flip (IsPushout.of_hasPushout (baseMap y) c).flip hc hcA
      (sigmaHomotopyEquiv e) (by
      let γ i := (he i).some
      exact ⟨⟨⟨fun p => ⟨p.2, γ p.2 p.1⟩, continuous_prod_of_discrete_right.2 fun i =>
        continuous_sigmaMk.comp (γ i).continuous⟩, fun i => congrArg (Sigma.mk i) (γ i).source,
          fun i => congrArg (Sigma.mk i) (γ i).target⟩⟩)
  exact ⟨E₁.symm.trans (E.trans E₂)⟩

end Homotopy

end Wedge

/-! ### Simplicial complexes as wedges of subcomplexes -/

section Complexes

variable {β I : Type*}

/-- **Simplicial complexes as wedges of subcomplexes.** Let a finite simplicial complex `N` be the
union of subcomplexes `B i`, `i ∈ I`, where `I` is finite, such that `b` is a vertex of all `B i`
and a common face of two different ones is `{b}`. Then `|N|` is homeomorphic to the wedge of the
polyhedra `|B i|` with the base point `b`. -/
theorem nonempty_homeomorph_wedge_poly [Finite I] {N : PreAbstractSimplicialComplex β}
    (hN : N.faces.Finite) {B : I → PreAbstractSimplicialComplex β} {b : β} (hbN : {b} ∈ N)
    (hBN : ∀ i, B i ≤ N) (hb : ∀ i, {b} ∈ B i) (hcover : ∀ s ∈ N, s = {b} ∨ ∃ i, s ∈ B i)
    (hinter : ∀ i j, i ≠ j → ∀ s, s ∈ B i → s ∈ B j → s = {b}) :
    Nonempty (Wedge (fun i => Poly (B i)) (fun i => polyVertex (hb i)) ≃ₜ Poly N) := by
  have (i : I) : CompactSpace (Poly (B i)) :=
    TriangulatedSurfaces.compactSpace_poly (hN.subset (hBN i))
  have hv : ∀ x : Poly N, x.1.1.support = {b} → x = polyVertex hbN := fun x hx =>
    Subtype.ext (eq_vertex_of_support_eq_singleton hx)
  let f : Wedge (fun i => Poly (B i)) (fun i => polyVertex (hb i)) → Poly N :=
    Wedge.desc (polyVertex hbN) (fun i => polyInclusion (hBN i)) fun _ => rfl
  have hf : Continuous f := Wedge.continuous_desc _ _ _ fun i =>
    (polyInclusion (hBN i)).continuous
  have hfi (i : I) (x : Poly (B i)) : f (Wedge.incl _ i x) = polyInclusion (hBN i) x := rfl
  have hpt (i : I) (x : Poly (B i)) (hx : x.1.1.support = {b}) :
      Wedge.incl (fun i => polyVertex (hb i)) i x = Wedge.pt _ :=
    Wedge.incl_eq_pt.2 (Subtype.ext (eq_vertex_of_support_eq_singleton hx))
  have hsupp : (polyVertex hbN).1.1.support = {b} := support_vertex _ _
  have : CompactSpace (Wedge (fun i => Poly (B i)) (fun i => polyVertex (hb i))) := by
    refine ⟨?_⟩
    have : (univ : Set (Wedge (fun i => Poly (B i)) fun i => polyVertex (hb i))) =
        range (BasedQuotient.mk {p : Σ i, Poly (B i) | p.2 = polyVertex (hb p.1)}) ∪
          {BasedQuotient.pt _} := by
      refine (eq_univ_of_forall fun w => ?_).symm
      induction w using BasedQuotient.ind with
      | hpt => exact Or.inr rfl
      | hmk z => exact Or.inl ⟨z, rfl⟩
    rw [this]
    exact (isCompact_range BasedQuotient.continuous_mk).union isCompact_singleton
  have hbij : Function.Bijective f := by
    constructor
    · intro v w hvw
      induction v using Wedge.ind with
      | hpt =>
        induction w using Wedge.ind with
        | hpt => rfl
        | hincl j y =>
          exact (hpt j y (by rw [← hsupp]; exact congrArg (fun z => z.1.1.support) hvw.symm)).symm
      | hincl i x =>
        induction w using Wedge.ind with
        | hpt => exact hpt i x (by rw [← hsupp]; exact congrArg (fun z => z.1.1.support) hvw)
        | hincl j y =>
          have h : x.1 = y.1 := congrArg Subtype.val hvw
          by_cases hij : i = j
          · subst hij
            rw [Subtype.ext h]
          · have h₁ := hinter i j hij _ x.2 (by rw [h]; exact y.2)
            rw [hpt i x h₁, hpt j y (by rw [← h]; exact h₁)]
    · intro x
      rcases hcover _ x.2 with hx | ⟨i, hx⟩
      · exact ⟨Wedge.pt _, (hv x hx).symm⟩
      · exact ⟨Wedge.incl _ i ⟨x.1, hx⟩, rfl⟩
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)⟩

/-- A vertex of a polyhedron has the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_polyVertex {β : Type u} {N : PreAbstractSimplicialComplex β}
    {b : β} (hb : {b} ∈ N) : HasHomotopyExtensionProperty ({polyVertex hb} : Set (Poly N)) := by
  have h := hasHomotopyExtensionProperty_support_mem (point b) N
  have hs : {p : Poly N | p.1.1.support ∈ point b} = {polyVertex hb} := by
    ext x
    refine ⟨fun hx => Subtype.ext (eq_vertex_of_support_eq_singleton (mem_point.1 hx)), ?_⟩
    rintro rfl
    exact mem_point.2 (support_vertex _ _)
  rwa [hs] at h

end Complexes

end TopComb.LatticeComplements
