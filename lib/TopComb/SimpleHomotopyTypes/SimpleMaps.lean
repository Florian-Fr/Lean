module

public import TopComb.Simplicial.SimpleHomotopy
public import TopComb.Simplicial.StraightLine
public import Mathlib.Topology.Homotopy.Equiv
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence

/-!
# Simple maps between polyhedra

Let `K` and `L` be finite simplicial complexes. A homotopy class of maps `|K| → |L|` is *simple*
(`TopComb.SimpleHomotopy.IsSimple`) if it is a composition of classes of inclusions `|K'| → |K''|`
for collapses of `K''` to `K'`, of isomorphisms, and of homotopy inverses of such maps. Simple
classes are homotopy equivalences, and two complexes that are joined by a simple class have the same
simple homotopy type.

* `TopComb.SimpleHomotopy.Cls`: homotopy classes of continuous maps, with their composition;
* `TopComb.SimpleHomotopy.polyMap`: the map of polyhedra of a simplicial map;
* `TopComb.SimpleHomotopy.homotopic_of_common_face`: two maps into a polyhedron are homotopic if the
  two images of every point lie in a common simplex;
* `TopComb.SimpleHomotopy.IsSimple.sameSimpleHomotopyType`.

## References

* M. M. Cohen, *A Course in Simple-Homotopy Theory*, 1973.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Nerve
open scoped ContinuousMap

namespace TopComb.SimpleHomotopy

/-! ### Homotopy classes -/

section Classes

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]

/-- Homotopy of continuous maps, as a setoid. -/
def homotopySetoid (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Setoid C(X, Y) :=
  ⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩

/-- Homotopy classes of continuous maps `X → Y`. -/
abbrev Cls (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Type _ :=
  Quotient (homotopySetoid X Y)

/-- The homotopy class of a map. -/
def cls (f : C(X, Y)) : Cls X Y := Quotient.mk (homotopySetoid X Y) f

theorem cls_eq {f g : C(X, Y)} : cls f = cls g ↔ f.Homotopic g := Quotient.eq

theorem exists_cls (φ : Cls X Y) : ∃ f, cls f = φ := Quotient.exists_rep φ

/-- The composition of homotopy classes. -/
def comp (ψ : Cls Y Z) (φ : Cls X Y) : Cls X Z :=
  Quotient.map₂ (sa := homotopySetoid Y Z) (sb := homotopySetoid X Y)
    (sc := homotopySetoid X Z) (fun g f => g.comp f) (fun _ _ h _ _ h' => h.comp h') ψ φ

@[inherit_doc] scoped infixr:80 " ⊚ " => comp

@[simp]
theorem cls_comp (g : C(Y, Z)) (f : C(X, Y)) : cls g ⊚ cls f = cls (g.comp f) := rfl

theorem comp_assoc (χ : Cls Z W) (ψ : Cls Y Z) (φ : Cls X Y) : (χ ⊚ ψ) ⊚ φ = χ ⊚ ψ ⊚ φ := by
  obtain ⟨f, rfl⟩ := exists_cls φ
  obtain ⟨g, rfl⟩ := exists_cls ψ
  obtain ⟨h, rfl⟩ := exists_cls χ
  rfl

/-- The class of the identity. -/
def one (X : Type*) [TopologicalSpace X] : Cls X X := cls (.id X)

@[simp]
theorem comp_one (φ : Cls X Y) : φ ⊚ one X = φ := by
  obtain ⟨f, rfl⟩ := exists_cls φ
  rfl

@[simp]
theorem one_comp (φ : Cls X Y) : one Y ⊚ φ = φ := by
  obtain ⟨f, rfl⟩ := exists_cls φ
  rfl

/-- Associativity for rewriting inside a composition. -/
theorem comp_comp_eq {χ : Cls Z W} {ψ : Cls Y Z} {θ : Cls Y W} (h : χ ⊚ ψ = θ) (φ : Cls X Y) :
    χ ⊚ ψ ⊚ φ = θ ⊚ φ := by rw [← comp_assoc, h]

/-- The class of a homeomorphism has the class of the inverse as an inverse. -/
theorem symm_comp_homeomorph (e : X ≃ₜ Y) : cls (e.symm : C(Y, X)) ⊚ cls (e : C(X, Y)) = one X := by
  rw [cls_comp]
  exact congrArg cls (ContinuousMap.ext fun x => e.symm_apply_apply x)

theorem comp_symm_homeomorph (e : X ≃ₜ Y) : cls (e : C(X, Y)) ⊚ cls (e.symm : C(Y, X)) = one Y := by
  rw [cls_comp]
  exact congrArg cls (ContinuousMap.ext fun x => e.apply_symm_apply x)

/-- A class is null if it contains a constant map. -/
def IsNull (φ : Cls X Y) : Prop := ∃ y, φ = cls (.const X y)

theorem isNull_cls {f : C(X, Y)} : IsNull (cls f) ↔ f.Nullhomotopic :=
  exists_congr fun _ => cls_eq

theorem IsNull.comp_left {φ : Cls X Y} (h : IsNull φ) (ψ : Cls Y Z) : IsNull (ψ ⊚ φ) := by
  obtain ⟨y, rfl⟩ := h
  obtain ⟨g, rfl⟩ := exists_cls ψ
  exact ⟨g y, rfl⟩

theorem IsNull.comp_right {ψ : Cls Y Z} (h : IsNull ψ) (φ : Cls X Y) : IsNull (ψ ⊚ φ) := by
  obtain ⟨y, rfl⟩ := h
  obtain ⟨g, rfl⟩ := exists_cls φ
  exact ⟨y, rfl⟩

/-- Two null classes with values in a path connected space are equal. -/
theorem IsNull.eq [PathConnectedSpace Y] {φ ψ : Cls X Y} (h : IsNull φ) (h' : IsNull ψ) :
    φ = ψ := by
  obtain ⟨y, rfl⟩ := h
  obtain ⟨z, rfl⟩ := h'
  obtain ⟨γ⟩ := PathConnectedSpace.joined y z
  exact cls_eq.2 ⟨⟨⟨fun p => γ p.1, by fun_prop⟩, fun _ => γ.source, fun _ => γ.target⟩⟩

/-- Classes with values in a contractible space are equal. -/
theorem eq_of_contractibleSpace [ContractibleSpace Y] (φ ψ : Cls X Y) : φ = ψ := by
  have h : IsNull (one Y) := isNull_cls.2 (id_nullhomotopic Y)
  rw [← one_comp φ, ← one_comp ψ]
  exact (h.comp_right φ).eq (h.comp_right ψ)

/-- A class is an equivalence if it has an inverse. -/
def IsEquiv (φ : Cls X Y) : Prop := ∃ ψ : Cls Y X, ψ ⊚ φ = one X ∧ φ ⊚ ψ = one Y

theorem IsEquiv.comp {ψ : Cls Y Z} {φ : Cls X Y} (hψ : IsEquiv ψ) (hφ : IsEquiv φ) :
    IsEquiv (ψ ⊚ φ) := by
  obtain ⟨a, ha, ha'⟩ := hψ
  obtain ⟨b, hb, hb'⟩ := hφ
  exact ⟨b ⊚ a, by rw [comp_assoc, comp_comp_eq ha, one_comp, hb],
    by rw [comp_assoc, comp_comp_eq hb', one_comp, ha']⟩

theorem IsEquiv.nonempty {φ : Cls X Y} (h : IsEquiv φ) :
    ∃ e : X ≃ₕ Y, cls e.toFun = φ := by
  obtain ⟨ψ, h₁, h₂⟩ := h
  obtain ⟨f, rfl⟩ := exists_cls φ
  obtain ⟨g, rfl⟩ := exists_cls ψ
  exact ⟨⟨f, g, cls_eq.1 h₁, cls_eq.1 h₂⟩, rfl⟩

theorem isEquiv_cls (e : X ≃ₕ Y) : IsEquiv (cls e.toFun) :=
  ⟨cls e.invFun, cls_eq.2 e.left_inv, cls_eq.2 e.right_inv⟩

end Classes

/-! ### Maps of polyhedra -/

section PolyMap

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]

/-- The vertex map `f` maps the faces of `K` to faces of `L`. -/
abbrev MapsFaces (f : α → β) (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) : Prop := ∀ σ ∈ K, σ.image f ∈ L

theorem mapsFaces_map (f : α → β) (K : PreAbstractSimplicialComplex α) : MapsFaces f K (K.map f) :=
  fun _ hσ => mem_map_iff.2 ⟨_, hσ, rfl⟩

/-- The map of full simplices that belongs to a map of the vertices. -/
def topMap (f : α → β) : C(Realization (⊤ : AbstractSimplicialComplex α),
    Realization (⊤ : AbstractSimplicialComplex β)) :=
  SimplicialMap.realizationMap (K := ⊤) (L := ⊤) ⟨f, fun _ hσ => hσ.image f⟩

theorem topMap_val (f : α → β) (x : Realization (⊤ : AbstractSimplicialComplex α)) :
    (topMap f x).1 = Finsupp.mapDomain f x.1 :=
  SimplicialMap.realizationMap_val _ _

theorem support_topMap (f : α → β) (x : Realization (⊤ : AbstractSimplicialComplex α)) :
    (topMap f x).1.support = x.1.support.image f :=
  TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap _ _

variable {K : PreAbstractSimplicialComplex α} {L L' : PreAbstractSimplicialComplex β}
  {M : PreAbstractSimplicialComplex γ}

theorem topMap_mem {f : α → β} (h : MapsFaces f K L) (x : Poly K) :
    topMap f x.1 ∈ poly ⊤ L := by
  rw [mem_poly, support_topMap]
  exact h _ x.2

/-- The map of polyhedra that belongs to a simplicial map. -/
def polyMap (f : α → β) (h : MapsFaces f K L) : C(Poly K, Poly L) where
  toFun x := ⟨topMap f x.1, topMap_mem h x⟩
  continuous_toFun := ((topMap f).continuous.comp continuous_subtype_val).subtype_mk _

theorem polyMap_val (f : α → β) (h : MapsFaces f K L) (x : Poly K) :
    (polyMap f h x).1.1 = Finsupp.mapDomain f x.1.1 := topMap_val f x.1

theorem support_polyMap (f : α → β) (h : MapsFaces f K L) (x : Poly K) :
    (polyMap f h x).1.1.support = x.1.1.support.image f := support_topMap f x.1

theorem poly_ext {x y : Poly K} (h : x.1.1 = y.1.1) : x = y := Subtype.ext (Subtype.ext h)

theorem MapsFaces.comp {f : α → β} {g : β → γ} (hg : MapsFaces g L M) (hf : MapsFaces f K L) :
    MapsFaces (g ∘ f) K M := fun σ hσ => by
  rw [← Finset.image_image]
  exact hg _ (hf σ hσ)

theorem polyMap_comp {f : α → β} {g : β → γ} (hg : MapsFaces g L M) (hf : MapsFaces f K L) :
    (polyMap g hg).comp (polyMap f hf) = polyMap (g ∘ f) (hg.comp hf) :=
  ContinuousMap.ext fun x => poly_ext <| by
    rw [ContinuousMap.comp_apply, polyMap_val, polyMap_val, polyMap_val, Finsupp.mapDomain_comp]

theorem cls_polyMap_comp {f : α → β} {g : β → γ} (hg : MapsFaces g L M) (hf : MapsFaces f K L) :
    cls (polyMap g hg) ⊚ cls (polyMap f hf) = cls (polyMap (g ∘ f) (hg.comp hf)) :=
  congrArg cls (polyMap_comp hg hf)

/-- The inclusion of the polyhedron of a subcomplex. -/
def polyIncl {A B : PreAbstractSimplicialComplex α} (h : A ≤ B) : C(Poly A, Poly B) where
  toFun x := ⟨x.1, h x.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

@[simp]
theorem polyIncl_val {A B : PreAbstractSimplicialComplex α} (h : A ≤ B) (x : Poly A) :
    (polyIncl h x).1 = x.1 := rfl

theorem polyIncl_comp {A B C : PreAbstractSimplicialComplex α} (h : A ≤ B) (h' : B ≤ C) :
    (polyIncl h').comp (polyIncl h) = polyIncl (h.trans h') := rfl

@[simp]
theorem cls_polyIncl_refl (A : PreAbstractSimplicialComplex α) :
    cls (polyIncl (le_refl A)) = one (Poly A) := rfl

theorem polyIncl_comp_polyMap {f : α → β} (hf : MapsFaces f K L) (h : L ≤ L') :
    (polyIncl h).comp (polyMap f hf) = polyMap f fun σ hσ => h (hf σ hσ) := rfl

theorem polyMap_comp_polyIncl {f : α → β} {K' : PreAbstractSimplicialComplex α}
    (hf : MapsFaces f K L) (h : K' ≤ K) :
    (polyMap f hf).comp (polyIncl h) = polyMap f fun σ hσ => hf σ (h hσ) := rfl

/-- A vertex map that fixes the vertices of `A` induces the inclusion. -/
theorem polyMap_eq_polyIncl {f : β → β} (h : L ≤ L') (hf : MapsFaces f L L')
    (hid : ∀ x, ({x} : Finset β) ∈ L → f x = x) : polyMap f hf = polyIncl h :=
  ContinuousMap.ext fun x => poly_ext <| by
    rw [polyMap_val, polyIncl_val]
    conv_rhs => rw [← Finsupp.mapDomain_id (v := x.1.1)]
    exact Finsupp.mapDomain_congr fun v hv => hid v
      ((L.isRelLowerSet_faces x.2).2 (Finset.singleton_subset_iff.2 hv)
        (Finset.singleton_nonempty v))

theorem polyMap_congr {f g : α → β} (hf : MapsFaces f K L) (hg : MapsFaces g K L)
    (h : ∀ x, ({x} : Finset α) ∈ K → f x = g x) : polyMap f hf = polyMap g hg :=
  ContinuousMap.ext fun x => poly_ext <| by
    rw [polyMap_val, polyMap_val]
    exact Finsupp.mapDomain_congr fun v hv => h v
      ((K.isRelLowerSet_faces x.2).2 (Finset.singleton_subset_iff.2 hv)
        (Finset.singleton_nonempty v))

/-- The polyhedron of a finite complex is compact. -/
theorem compactSpace_poly {A : PreAbstractSimplicialComplex α} (hA : A.faces.Finite) :
    CompactSpace (Poly A) := by
  classical
  let e := PreCx.polyHomeomorph (⊤ : AbstractSimplicialComplex α) (le_top A)
  have hfin : (PreCx.toCx A).faces.Finite :=
    hA.preimage (Finset.map_injective (Function.Embedding.subtype _)).injOn
  have := (PreCx.toCx A).compactSpace_realization_of_finite_faces hfin
  exact e.compactSpace

end PolyMap

/-- **Maps with values in common simplices are homotopic.** Let `f` and `g` be maps from a locally
compact space to a polyhedron such that `f z` and `g z` lie in a common simplex for all `z`. Then
`f` and `g` are homotopic relative to the points where they agree. -/
theorem homotopicRel_of_common_face {Z : Type*} [TopologicalSpace Z] [WeaklyLocallyCompactSpace Z]
    {β : Type*} {L : PreAbstractSimplicialComplex β} (f g : C(Z, Poly L))
    (h : ∀ z, ∃ s ∈ L, (f z).1.1.support ⊆ s ∧ (g z).1.1.support ⊆ s) (S : Set Z)
    (hS : ∀ z ∈ S, f z = g z) : f.HomotopicRel g S := by
  let i : C(Poly L, Realization (⊤ : AbstractSimplicialComplex β)) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have h' : ∀ z, ∃ s ∈ (⊤ : AbstractSimplicialComplex β), ((i.comp f) z).1.support ⊆ s ∧
      ((i.comp g) z).1.support ⊆ s := fun z => by
    obtain ⟨s, hs, h₁, h₂⟩ := h z
    exact ⟨s, (L.isRelLowerSet_faces hs).1, h₁, h₂⟩
  classical
  have hloc : ∀ z, ∃ τ : Finset β, ∀ᶠ y in nhds z, ((i.comp f) y).1.support ⊆ τ ∧
      ((i.comp g) y).1.support ⊆ τ := fun z => by
    obtain ⟨τ₀, h₀⟩ := Simplicial.eventually_support_subset_of_continuous (i.comp f) z
    obtain ⟨τ₁, h₁⟩ := Simplicial.eventually_support_subset_of_continuous (i.comp g) z
    exact ⟨τ₀ ∪ τ₁, (h₀.and h₁).mono fun y hy =>
      ⟨hy.1.trans Finset.subset_union_left, hy.2.trans Finset.subset_union_right⟩⟩
  let H := Simplicial.straightLineHomotopy (i.comp f) (i.comp g) h' hloc S
    fun z hz => congrArg Subtype.val (hS z hz)
  have hH : ∀ p, (H p).1.support ∈ L := fun p => by
    obtain ⟨s, hs, h₁, h₂⟩ := h p.2
    refine (L.isRelLowerSet_faces hs).2 ?_ ?_
    · exact Simplicial.support_realizationSegment_subset p.1 _ _ (h' p.2) h₁ h₂
    · exact ((⊤ : AbstractSimplicialComplex β).isRelLowerSet_faces (support_mem _ (H p))).1
  exact ⟨⟨⟨⟨fun p => ⟨H p, hH p⟩, H.continuous.subtype_mk _⟩,
    fun z => Subtype.ext (H.apply_zero z), fun z => Subtype.ext (H.apply_one z)⟩,
    fun t z hz => Subtype.ext (H.eq_fst t hz)⟩⟩

theorem homotopic_of_common_face {Z : Type*} [TopologicalSpace Z] [WeaklyLocallyCompactSpace Z]
    {β : Type*} {L : PreAbstractSimplicialComplex β} (f g : C(Z, Poly L))
    (h : ∀ z, ∃ s ∈ L, (f z).1.1.support ⊆ s ∧ (g z).1.1.support ⊆ s) : f.Homotopic g :=
  (homotopicRel_of_common_face f g h ∅ fun _ hz => hz.elim).homotopic

/-- Contiguous simplicial maps have the same class. -/
theorem cls_polyMap_eq {α β : Type*} [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (hK : K.faces.Finite) {f g : α → β}
    (hf : MapsFaces f K L) (hg : MapsFaces g K L)
    (h : ∀ σ ∈ K, σ.image f ∪ σ.image g ∈ L) : cls (polyMap f hf) = cls (polyMap g hg) := by
  have := compactSpace_poly hK
  refine cls_eq.2 (homotopic_of_common_face _ _ fun x => ⟨_, h _ x.2, ?_, ?_⟩)
  · rw [support_polyMap]
    exact Finset.subset_union_left
  · rw [support_polyMap]
    exact Finset.subset_union_right

/-! ### Simple classes -/

/-- **Simple classes.** The smallest family of homotopy classes of maps between polyhedra of finite
complexes that contains the inclusions `|L| → |K|` for collapses of `K` to `L` and the isomorphisms
and is closed under composition and inversion. -/
inductive IsSimple : {α β : Type} → (K : PreAbstractSimplicialComplex α) →
    (L : PreAbstractSimplicialComplex β) → Cls (Poly K) (Poly L) → Prop
  | incl {α : Type} {K L : PreAbstractSimplicialComplex α} (hK : K.faces.Finite)
      (h : CollapsesTo K L) : IsSimple L K (cls (polyIncl h.le))
  | relabel {α β : Type} [DecidableEq β] {K : PreAbstractSimplicialComplex α}
      (hK : K.faces.Finite) (f : α → β) (hf : Set.InjOn f {x | ({x} : Finset α) ∈ K}) :
      IsSimple K (K.map f) (cls (polyMap f (mapsFaces_map f K)))
  | comp {α β γ : Type} {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
      {M : PreAbstractSimplicialComplex γ} {φ : Cls (Poly K) (Poly L)} {ψ : Cls (Poly L) (Poly M)}
      (hψ : IsSimple L M ψ) (hφ : IsSimple K L φ) : IsSimple K M (ψ ⊚ φ)
  | inv {α β : Type} {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
      {φ : Cls (Poly K) (Poly L)} {ψ : Cls (Poly L) (Poly K)} (hφ : IsSimple K L φ)
      (h₁ : ψ ⊚ φ = one _) (h₂ : φ ⊚ ψ = one _) : IsSimple L K ψ

namespace IsSimple

variable {α β γ : Type} {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
  {M : PreAbstractSimplicialComplex γ} {φ : Cls (Poly K) (Poly L)}

theorem finite (h : IsSimple K L φ) : K.faces.Finite ∧ L.faces.Finite := by
  induction h with
  | incl hK h => exact ⟨hK.subset h.le, hK⟩
  | relabel hK f _ => exact ⟨hK, finite_faces_map hK f⟩
  | comp _ _ h₁ h₂ => exact ⟨h₂.1, h₁.2⟩
  | inv _ _ _ h => exact h.symm

theorem isEquiv (h : IsSimple K L φ) : IsEquiv φ := by
  induction h with
  | incl hK h =>
    obtain ⟨r, hr, ⟨H⟩⟩ := h.exists_strong_deformation_retraction (le_top _)
    exact ⟨cls r, congrArg cls (ContinuousMap.ext fun x => hr x), cls_eq.2 ⟨H.toHomotopy.symm⟩⟩
  | @relabel α β _ K hK f hf =>
    classical
    by_cases hne : Nonempty α
    · have hinv := hf.leftInvOn_invFunOn
      have hg : MapsFaces (Function.invFunOn f {x | ({x} : Finset α) ∈ K}) (K.map f) K := by
        intro σ hσ
        obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.1 hσ
        rw [Finset.image_image, Finset.image_congr (g := id), Finset.image_id]
        · exact hτ
        · exact fun x hx => hinv ((K.isRelLowerSet_faces hτ).2
            (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x))
      refine ⟨cls (polyMap _ hg), ?_, ?_⟩
      · rw [cls_comp, polyMap_comp]
        exact congrArg cls (polyMap_eq_polyIncl le_rfl _ fun x hx => hinv hx)
      · rw [cls_comp, polyMap_comp]
        refine congrArg cls (polyMap_eq_polyIncl le_rfl _ fun x hx => ?_)
        obtain ⟨y, hy, rfl⟩ := singleton_mem_map_iff.1 hx
        exact congrArg f (hinv hy)
    · have h₁ : IsEmpty (Poly K) := ⟨fun x => by
        obtain ⟨y, -⟩ := (K.isRelLowerSet_faces x.2).1
        exact hne ⟨y⟩⟩
      have h₂ : IsEmpty (Poly (K.map f)) := ⟨fun x => by
        obtain ⟨τ, hτ, -⟩ := mem_map_iff.1 x.2
        obtain ⟨y, -⟩ := (K.isRelLowerSet_faces hτ).1
        exact hne ⟨y⟩⟩
      refine ⟨cls ⟨fun x => (h₂.false x).elim, continuous_of_discreteTopology⟩, ?_, ?_⟩
      · exact congrArg cls (ContinuousMap.ext fun x => (h₁.false x).elim)
      · exact congrArg cls (ContinuousMap.ext fun x => (h₂.false x).elim)
  | comp _ _ h₁ h₂ =>
    obtain ⟨a, ha, ha'⟩ := h₁
    obtain ⟨b, hb, hb'⟩ := h₂
    refine ⟨b ⊚ a, ?_, ?_⟩
    · rw [comp_assoc, comp_comp_eq ha, one_comp, hb]
    · rw [comp_assoc, comp_comp_eq hb', one_comp, ha']
  | inv _ h₁ h₂ _ => exact ⟨_, h₂, h₁⟩

theorem refl (hK : K.faces.Finite) : IsSimple K K (one _) := by
  simpa using incl hK (.refl K)

/-- A simple class has a simple inverse. -/
theorem exists_inv (h : IsSimple K L φ) :
    ∃ ψ, IsSimple L K ψ ∧ ψ ⊚ φ = one _ ∧ φ ⊚ ψ = one _ := by
  obtain ⟨ψ, h₁, h₂⟩ := h.isEquiv
  exact ⟨ψ, h.inv h₁ h₂, h₁, h₂⟩

/-- If `ψ ∘ φ` and `φ` are simple, then `ψ` is simple. -/
theorem of_comp_right {ψ : Cls (Poly L) (Poly M)} (h : IsSimple K M (ψ ⊚ φ))
    (hφ : IsSimple K L φ) : IsSimple L M ψ := by
  obtain ⟨φ', h', h₁, h₂⟩ := hφ.exists_inv
  have := h.comp h'
  rwa [comp_assoc, h₂, comp_one] at this

/-- If `ψ ∘ φ` and `ψ` are simple, then `φ` is simple. -/
theorem of_comp_left {ψ : Cls (Poly L) (Poly M)} (h : IsSimple K M (ψ ⊚ φ))
    (hψ : IsSimple L M ψ) : IsSimple K L φ := by
  obtain ⟨ψ', h', h₁, h₂⟩ := hψ.exists_inv
  have := h'.comp h
  rwa [comp_comp_eq h₁, one_comp] at this

/-- Complexes that are joined by a simple class have the same simple homotopy type. -/
theorem sameSimpleHomotopyType (h : IsSimple K L φ) : SameSimpleHomotopyType K L := by
  induction h with
  | incl hK h => exact (SameSimpleHomotopyType.of_collapsesTo hK h).symm
  | relabel hK f hf => exact .map_of_injOn hK hf
  | comp _ _ h₁ h₂ => exact h₂.trans h₁
  | inv _ _ _ h => exact h.symm

/-- An isomorphism of complexes is simple. -/
theorem of_iso [DecidableEq β] (hK : K.faces.Finite) (f : α → β)
    (hf : Set.InjOn f {x | ({x} : Finset α) ∈ K}) (hL : K.map f = L) (h : MapsFaces f K L) :
    IsSimple K L (cls (polyMap f h)) := by
  subst hL
  exact relabel hK f hf

end IsSimple

end TopComb.SimpleHomotopy
