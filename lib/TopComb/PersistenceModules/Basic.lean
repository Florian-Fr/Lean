module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.RingTheory.LocalRing.Defs

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Persistence modules and interval decompositions

A *persistence module* over a field `k`, indexed by a preorder `P`, is a functor
`V : P ⥤ ModuleCat k`: a vector space `V_t` for every `t : P` and compatible linear maps
`V_s → V_t` for `s ≤ t` (`structureMap`).

A family `I : A → Set P` of sets is a *barcode* of `V` if `V` is a direct sum of interval modules of
the sets `I a`. This is expressed by bases, in the structure `IntervalDecomposition V I`: every
`V_t` has a basis indexed by the bars `a` with `t ∈ I a`, and a structure map sends the basis vector
of `a` to the basis vector of `a` as long as the bar is alive, and to zero afterwards. This notion
makes sense for vector spaces and index types in arbitrary universes.

* `barcodeModule k I`: the direct sum of the interval modules of a family `I` of order-connected
  sets, with its decomposition `barcodeDecomposition`; `intervalModule k S` is the case of one bar.
* `nonempty_intervalDecomposition_iff`: `V` has the barcode `I` if and only if it is isomorphic to
  `barcodeModule k I`.
* `IntervalDecomposition.ordConnected`: the bars of a decomposition are order-connected.
* `intervalModuleEndEquiv`: the endomorphism ring of an interval module over a linear order is the
  field `k`; in particular it is a local ring (`isLocalRing_end_intervalModule`).
* `IntervalDecomposition.finrank_range_structureMap`: the rank of `V_s → V_t` is the number of bars
  that contain `s` and `t`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module
open scoped Classical

universe u v w

namespace TopComb.PersistenceModules

section StructureMap

variable {k : Type u} [Field k] {P : Type*} [Preorder P] (V W : P ⥤ ModuleCat.{v} k)

/-- The linear map `V_s → V_t` of a persistence module, for `s ≤ t`. -/
def structureMap {s t : P} (h : s ≤ t) : V.obj s →ₗ[k] V.obj t := (V.map (homOfLE h)).hom

theorem structureMap_refl (t : P) (x : V.obj t) : structureMap V le_rfl x = x := by
  simp [structureMap]

theorem structureMap_structureMap {r s t : P} (h : r ≤ s) (h' : s ≤ t) (x : V.obj r) :
    structureMap V h' (structureMap V h x) = structureMap V (h.trans h') x := by
  have : V.map (homOfLE (h.trans h')) = V.map (homOfLE h) ≫ V.map (homOfLE h') := by
    rw [← V.map_comp]; rfl
  simp [structureMap, this]

variable {V W} in
theorem app_structureMap (f : V ⟶ W) {s t : P} (h : s ≤ t) (x : V.obj s) :
    (f.app t).hom (structureMap V h x) = structureMap W h ((f.app s).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.naturality (homOfLE h))) x

/-- A persistence module is pointwise finite-dimensional if all its vector spaces are. -/
abbrev IsPointwiseFinite : Prop := ∀ t, Module.Finite k (V.obj t)

/-- A natural transformation from linear maps that commute with the structure maps. -/
def homMk (f : ∀ t, V.obj t →ₗ[k] W.obj t)
    (hf : ∀ {s t} (h : s ≤ t) x, f t (structureMap V h x) = structureMap W h (f s x)) : V ⟶ W where
  app t := ModuleCat.ofHom (f t)
  naturality {s t} h := by
    ext x
    exact hf (leOfHom h) x

@[simp]
theorem homMk_app (f : ∀ t, V.obj t →ₗ[k] W.obj t) (hf) (t : P) :
    ((homMk V W f hf).app t).hom = f t := rfl

end StructureMap

section Decomposition

variable {k : Type u} [Field k] {P : Type*} [Preorder P] {A : Type*}

/-- An interval decomposition of a persistence module `V` with the barcode `I : A → Set P`: a basis
of `V_t` indexed by the bars that contain `t`, for every `t`, such that `V_s → V_t` sends the basis
vector of a bar to the basis vector of the same bar if the bar contains `t`, and to zero
otherwise. -/
structure IntervalDecomposition (V : P ⥤ ModuleCat.{v} k) (I : A → Set P) where
  /-- The basis of `V_t` indexed by the bars that contain `t`. -/
  basis (t : P) : Basis {a // t ∈ I a} k (V.obj t)
  map_basis_of_mem {s t : P} (h : s ≤ t) (a : A) (hs : s ∈ I a) (ht : t ∈ I a) :
    structureMap V h (basis s ⟨a, hs⟩) = basis t ⟨a, ht⟩
  map_basis_of_notMem {s t : P} (h : s ≤ t) (a : A) (hs : s ∈ I a) (ht : t ∉ I a) :
    structureMap V h (basis s ⟨a, hs⟩) = 0

namespace IntervalDecomposition

variable {V W : P ⥤ ModuleCat.{v} k} {I : A → Set P} (D : IntervalDecomposition V I)

/-- The basis vector of the bar `a` at `t`; it is zero if `t ∉ I a`. -/
def gen (t : P) (a : A) : V.obj t := if h : t ∈ I a then D.basis t ⟨a, h⟩ else 0

/-- The coordinate of the bar `a` at `t`; it is zero if `t ∉ I a`. -/
def coord (t : P) (a : A) : V.obj t →ₗ[k] k :=
  if h : t ∈ I a then (D.basis t).coord ⟨a, h⟩ else 0

theorem gen_of_mem {t : P} {a : A} (h : t ∈ I a) : D.gen t a = D.basis t ⟨a, h⟩ := dite_eq_left h

theorem gen_of_notMem {t : P} {a : A} (h : t ∉ I a) : D.gen t a = 0 := dite_eq_right h

theorem coord_of_mem {t : P} {a : A} (h : t ∈ I a) : D.coord t a = (D.basis t).coord ⟨a, h⟩ :=
  dite_eq_left h

theorem coord_of_notMem {t : P} {a : A} (h : t ∉ I a) : D.coord t a = 0 := dite_eq_right h

theorem mem_of_coord_ne_zero {t : P} {a : A} {x : V.obj t} (h : D.coord t a x ≠ 0) : t ∈ I a := by
  by_contra h'
  exact h (by rw [D.coord_of_notMem h', LinearMap.zero_apply])

theorem gen_ne_zero {t : P} {a : A} (h : t ∈ I a) : D.gen t a ≠ 0 := by
  rw [D.gen_of_mem h]; exact (D.basis t).ne_zero _

theorem coord_gen (t : P) (a b : A) :
    D.coord t b (D.gen t a) = if a = b ∧ t ∈ I a then 1 else 0 := by
  by_cases ha : t ∈ I a
  · by_cases hb : t ∈ I b
    · rw [D.gen_of_mem ha, D.coord_of_mem hb, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_apply]
      simp [ha]
    · rw [D.coord_of_notMem hb, LinearMap.zero_apply, ite_eq_right]
      rintro ⟨rfl, h⟩
      exact hb h
  · rw [D.gen_of_notMem ha, map_zero, ite_eq_right fun h ↦ ha h.2]

theorem coord_gen_self {t : P} {a : A} (h : t ∈ I a) : D.coord t a (D.gen t a) = 1 := by
  simp [coord_gen, h]

theorem coord_gen_of_ne (t : P) {a b : A} (h : a ≠ b) : D.coord t b (D.gen t a) = 0 := by
  simp [coord_gen, h]

/-- Vectors with the same coordinates are equal. -/
theorem ext_coord {t : P} {x y : V.obj t} (h : ∀ a, D.coord t a x = D.coord t a y) : x = y := by
  refine (D.basis t).repr.injective (Finsupp.ext fun a ↦ ?_)
  have := h a.1
  rwa [D.coord_of_mem a.2] at this

/-- Two linear maps that agree on the basis vectors are equal. -/
theorem hom_ext_gen {t : P} {M : Type*} [AddCommMonoid M] [Module k M] {f g : V.obj t →ₗ[k] M}
    (h : ∀ a, t ∈ I a → f (D.gen t a) = g (D.gen t a)) : f = g :=
  (D.basis t).ext fun a ↦ by simpa [D.gen_of_mem a.2] using h a.1 a.2

/-- A vector lies in every subspace that contains the basis vectors of its support. -/
theorem mem_of_gen_mem {t : P} {x : V.obj t} {U : Submodule k (V.obj t)}
    (h : ∀ a, D.coord t a x ≠ 0 → D.gen t a ∈ U) : x ∈ U := by
  rw [← (D.basis t).linearCombination_repr x, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun a ha ↦ U.smul_mem _ ?_
  rw [← D.gen_of_mem a.2]
  refine h a.1 ?_
  rw [D.coord_of_mem a.2]
  exact Finsupp.mem_support_iff.1 ha

theorem structureMap_gen {s t : P} (h : s ≤ t) {a : A} (hs : s ∈ I a) :
    structureMap V h (D.gen s a) = D.gen t a := by
  rw [D.gen_of_mem hs]
  by_cases ht : t ∈ I a
  · rw [D.gen_of_mem ht, D.map_basis_of_mem h a hs ht]
  · rw [D.gen_of_notMem ht, D.map_basis_of_notMem h a hs ht]

theorem coord_structureMap {s t : P} (h : s ≤ t) {a : A} (ht : t ∈ I a) (x : V.obj s) :
    D.coord t a (structureMap V h x) = D.coord s a x := by
  refine LinearMap.congr_fun (f := D.coord t a ∘ₗ structureMap V h) (D.hom_ext_gen fun b hb ↦ ?_) x
  rw [LinearMap.comp_apply, D.structureMap_gen h hb, coord_gen, coord_gen]
  by_cases hab : b = a
  · subst hab; simp [ht, hb]
  · simp [hab]

include D in
/-- The bars of an interval decomposition are order-connected. -/
theorem ordConnected (a : A) : (I a).OrdConnected := by
  refine ⟨fun s hs u hu t ht ↦ ?_⟩
  by_contra h
  apply D.gen_ne_zero hu
  rw [← D.structureMap_gen (ht.1.trans ht.2) hs, ← structureMap_structureMap V ht.1 ht.2,
    D.structureMap_gen ht.1 hs, D.gen_of_notMem h, map_zero]

/-- The image of `V_s → V_t` consists of the vectors supported on bars that contain `s`. -/
theorem mem_range_structureMap_iff {s t : P} (h : s ≤ t) {x : V.obj t} :
    x ∈ LinearMap.range (structureMap V h) ↔ ∀ a, D.coord t a x ≠ 0 → s ∈ I a := by
  constructor
  · rintro ⟨y, rfl⟩ a ha
    have ht := D.mem_of_coord_ne_zero ha
    rw [D.coord_structureMap h ht] at ha
    exact D.mem_of_coord_ne_zero ha
  · exact fun hx ↦ D.mem_of_gen_mem fun a ha ↦ ⟨_, D.structureMap_gen h (hx a ha)⟩

/-- The kernel of `V_s → V_t` consists of the vectors supported on bars that do not contain
`t`. -/
theorem mem_ker_structureMap_iff {s t : P} (h : s ≤ t) {x : V.obj s} :
    x ∈ LinearMap.ker (structureMap V h) ↔ ∀ a, D.coord s a x ≠ 0 → t ∉ I a := by
  constructor
  · intro hx a ha ht
    rw [← D.coord_structureMap h ht, LinearMap.mem_ker.1 hx, map_zero] at ha
    exact ha rfl
  · refine fun hx ↦ D.mem_of_gen_mem fun a ha ↦ ?_
    rw [LinearMap.mem_ker, D.structureMap_gen h (D.mem_of_coord_ne_zero ha),
      D.gen_of_notMem (hx a ha)]

/-- Transport of an interval decomposition along an isomorphism. -/
def ofIso (e : V ≅ W) : IntervalDecomposition W I where
  basis t := (D.basis t).map (e.app t).toLinearEquiv
  map_basis_of_mem h a hs ht := by
    rw [Basis.map_apply, Basis.map_apply, ← D.map_basis_of_mem h a hs ht]
    exact (app_structureMap e.hom h _).symm
  map_basis_of_notMem h a hs ht := by
    rw [Basis.map_apply]
    refine (app_structureMap e.hom h _).symm.trans ?_
    rw [D.map_basis_of_notMem h a hs ht, map_zero]

/-- Reindexing of an interval decomposition. -/
def reindex {B : Type*} {J : B → Set P} (e : A ≃ B) (h : ∀ a, J (e a) = I a) :
    IntervalDecomposition V J where
  basis t := (D.basis t).reindex (e.subtypeEquiv fun a ↦ by rw [h])
  map_basis_of_mem {s t} hst b hs ht := by
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [h] at hs ht
    simpa using D.map_basis_of_mem hst a hs ht
  map_basis_of_notMem {s t} hst b hs ht := by
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [h] at hs ht
    simpa using D.map_basis_of_notMem hst a hs ht

/-- Pullback of an interval decomposition along a monotone map of the index sets. -/
def comp {Q : Type*} [Preorder Q] (F : Q ⥤ P) :
    IntervalDecomposition (F ⋙ V) fun a ↦ F.obj ⁻¹' I a where
  basis t := D.basis (F.obj t)
  map_basis_of_mem h a hs ht := D.map_basis_of_mem (leOfHom (F.map (homOfLE h))) a hs ht
  map_basis_of_notMem h a hs ht := D.map_basis_of_notMem (leOfHom (F.map (homOfLE h))) a hs ht

include D in
/-- In a pointwise finite-dimensional module, finitely many bars contain a given index. -/
theorem finite_bars [IsPointwiseFinite V] (t : P) : {a | t ∈ I a}.Finite :=
  Module.Finite.finite_basis (D.basis t)

include D in
theorem isPointwiseFinite (h : ∀ t, {a | t ∈ I a}.Finite) : IsPointwiseFinite V := fun t ↦
  have : Finite {a // t ∈ I a} := h t
  Module.Finite.of_basis (D.basis t)

include D in
/-- The rank of `V_s → V_t` is the number of bars that contain `s` and `t`. -/
theorem finrank_range_structureMap [IsPointwiseFinite V] {s t : P} (h : s ≤ t) :
    finrank k (LinearMap.range (structureMap V h)) = {a | s ∈ I a ∧ t ∈ I a}.ncard := by
  have hfin : {a | s ∈ I a ∧ t ∈ I a}.Finite := (D.finite_bars t).subset fun a ha ↦ ha.2
  have := hfin.fintype
  let g : {a | s ∈ I a ∧ t ∈ I a} → LinearMap.range (structureMap V h) :=
    fun a ↦ ⟨D.gen t a.1, D.gen s a.1, D.structureMap_gen h a.2.1⟩
  have hg : LinearIndependent k g := by
    refine LinearIndependent.of_comp (LinearMap.range (structureMap V h)).subtype ?_
    have h1 := (D.basis t).linearIndependent.comp
      (fun a : {a | s ∈ I a ∧ t ∈ I a} ↦ (⟨a.1, a.2.2⟩ : {a // t ∈ I a}))
      fun a b hab ↦ Subtype.ext (by simpa using hab)
    have h2 : (LinearMap.range (structureMap V h)).subtype ∘ g = D.basis t ∘
        fun a : {a | s ∈ I a ∧ t ∈ I a} ↦ (⟨a.1, a.2.2⟩ : {a // t ∈ I a}) :=
      funext fun a ↦ D.gen_of_mem a.2.2
    rw [h2]
    exact h1
  have hspan : ⊤ ≤ Submodule.span k (Set.range g) := by
    rintro ⟨x, hx⟩ -
    have h1 : x ∈ (Submodule.span k (Set.range g)).map
        (LinearMap.range (structureMap V h)).subtype := by
      refine D.mem_of_gen_mem fun a ha ↦ ?_
      have hs := (D.mem_range_structureMap_iff h).1 hx a ha
      exact ⟨g ⟨a, hs, D.mem_of_coord_ne_zero ha⟩, Submodule.subset_span ⟨_, rfl⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h1
    rwa [← show y = ⟨x, hx⟩ from Subtype.ext hyx]
  rw [finrank_eq_card_basis (Basis.mk hg hspan), Set.ncard_eq_toFinset_card', Set.toFinset_card]

end IntervalDecomposition

end Decomposition

section Barcode

variable (k : Type u) [Field k] {P : Type*} [Preorder P] {A : Type w} (I : A → Set P)

/-- The transition map of a barcode: basis vectors of bars that contain `t` are preserved, all
others are sent to zero. -/
def barcodeMap (s t : P) : ({a // s ∈ I a} →₀ k) →ₗ[k] ({a // t ∈ I a} →₀ k) :=
  Finsupp.linearCombination k fun a ↦ if h : t ∈ I a.1 then Finsupp.single ⟨a.1, h⟩ 1 else 0

omit [Preorder P] in
variable {I} in
theorem barcodeMap_single {s t : P} (a : A) (h : s ∈ I a) :
    barcodeMap k I s t (Finsupp.single ⟨a, h⟩ 1) =
      if h : t ∈ I a then Finsupp.single ⟨a, h⟩ 1 else 0 := by
  simp [barcodeMap]

/-- The persistence module with the barcode `I`: the direct sum of the interval modules of the
order-connected sets `I a`. The vector space at `t` has the basis `{a | t ∈ I a}`. -/
def barcodeModule [hI : ∀ a, (I a).OrdConnected] : P ⥤ ModuleCat.{max u w} k where
  obj t := ModuleCat.of k ({a // t ∈ I a} →₀ k)
  map {s t} _ := ModuleCat.ofHom (barcodeMap k I s t)
  map_id t := by
    refine ModuleCat.hom_ext (Finsupp.basisSingleOne.ext fun a ↦ ?_)
    exact Finsupp.coe_basisSingleOne (R := k) ▸
      (barcodeMap_single k a.1 a.2).trans (dite_eq_left a.2)
  map_comp {r s t} f g := by
    refine ModuleCat.hom_ext (Finsupp.basisSingleOne.ext fun a ↦ ?_)
    simp only [Finsupp.coe_basisSingleOne, ModuleCat.hom_ofHom, ModuleCat.hom_comp,
      LinearMap.comp_apply]
    rw [barcodeMap_single, barcodeMap_single]
    by_cases hs : s ∈ I a.1
    · rw [dite_eq_left hs, barcodeMap_single]
    · rw [dite_eq_right hs, map_zero, dite_eq_right fun ht ↦
        hs ((hI a.1).out a.2 ht ⟨leOfHom f, leOfHom g⟩)]

/-- The interval decomposition of `barcodeModule k I`. -/
def barcodeDecomposition [∀ a, (I a).OrdConnected] :
    IntervalDecomposition (barcodeModule k I) I where
  basis t := Finsupp.basisSingleOne
  map_basis_of_mem {s t} h a hs ht := by
    exact (congrArg (barcodeMap k I s t) (congrFun Finsupp.coe_basisSingleOne _)).trans
      (((barcodeMap_single k a hs).trans (dite_eq_left ht)).trans
        (congrFun Finsupp.coe_basisSingleOne _).symm)
  map_basis_of_notMem {s t} h a hs ht := by
    exact (congrArg (barcodeMap k I s t) (congrFun Finsupp.coe_basisSingleOne _)).trans
      ((barcodeMap_single k a hs).trans (dite_eq_right ht))

variable {k I}

/-- Two persistence modules with the same barcode are isomorphic. -/
def IntervalDecomposition.iso {V W : P ⥤ ModuleCat.{v} k} (D : IntervalDecomposition V I)
    (E : IntervalDecomposition W I) : V ≅ W :=
  have aux {V W : P ⥤ ModuleCat.{v} k} (D : IntervalDecomposition V I)
      (E : IntervalDecomposition W I) {s t : P} (h : s ≤ t) (x : V.obj s) :
      (D.basis t).equiv (E.basis t) (Equiv.refl _) (structureMap V h x) =
        structureMap W h ((D.basis s).equiv (E.basis s) (Equiv.refl _) x) := by
    refine LinearMap.congr_fun (f := ((D.basis t).equiv (E.basis t) (Equiv.refl _)).toLinearMap ∘ₗ
      structureMap V h) (g := structureMap W h ∘ₗ
      ((D.basis s).equiv (E.basis s) (Equiv.refl _)).toLinearMap) ((D.basis s).ext fun a ↦ ?_) x
    by_cases ht : t ∈ I a.1
    · simp [D.map_basis_of_mem h a.1 a.2 ht, E.map_basis_of_mem h a.1 a.2 ht]
    · simp [D.map_basis_of_notMem h a.1 a.2 ht, E.map_basis_of_notMem h a.1 a.2 ht]
  { hom := homMk V W (fun t ↦ ((D.basis t).equiv (E.basis t) (Equiv.refl _)).toLinearMap) (aux D E)
    inv := homMk W V (fun t ↦ ((E.basis t).equiv (D.basis t) (Equiv.refl _)).toLinearMap) (aux E D)
    hom_inv_id := by
      ext t x
      exact ((D.basis t).equiv (E.basis t) (Equiv.refl _)).symm_apply_apply x
    inv_hom_id := by
      ext t x
      exact ((E.basis t).equiv (D.basis t) (Equiv.refl _)).symm_apply_apply x }

/-- A persistence module has the barcode `I` if and only if it is isomorphic to the direct sum
`barcodeModule k I` of the interval modules of the sets `I a`. -/
theorem nonempty_intervalDecomposition_iff [∀ a, (I a).OrdConnected]
    {V : P ⥤ ModuleCat.{max u w} k} :
    Nonempty (IntervalDecomposition V I) ↔ Nonempty (V ≅ barcodeModule k I) :=
  ⟨fun ⟨D⟩ ↦ ⟨D.iso (barcodeDecomposition k I)⟩,
    fun ⟨e⟩ ↦ ⟨(barcodeDecomposition k I).ofIso e.symm⟩⟩

variable (k) in
/-- The interval module of an order-connected set `S`: the field `k` at the indices in `S`, with
identity maps between them, and zero elsewhere. -/
abbrev intervalModule (S : Set P) [S.OrdConnected] : P ⥤ ModuleCat.{u} k :=
  barcodeModule k fun _ : Unit ↦ S

end Barcode

section Endomorphisms

variable (k : Type u) [Field k] {P : Type*} [LinearOrder P]

/-- The interval modules are the persistence modules whose barcode has one element. -/
theorem nonempty_iso_intervalModule_iff (S : Set P) [S.OrdConnected] {V : P ⥤ ModuleCat.{u} k} :
    Nonempty (V ≅ intervalModule k S) ↔ Nonempty (IntervalDecomposition V fun _ : Unit ↦ S) :=
  nonempty_intervalDecomposition_iff.symm

/-- The scalar endomorphisms of an interval module. -/
def intervalModuleScalar (S : Set P) [S.OrdConnected] : k →+* End (intervalModule k S) where
  toFun c := .of (homMk (intervalModule k S) (intervalModule k S)
    (fun t ↦ c • LinearMap.id) fun h x ↦ by simp)
  map_one' := by ext t x; exact one_smul k _
  map_mul' c d := by ext t x; exact (smul_smul c d _).symm
  map_zero' := by ext t x; exact zero_smul k _
  map_add' c d := by ext t x; exact add_smul c d _

theorem intervalModuleScalar_bijective (S : Set P) [S.OrdConnected] (hS : S.Nonempty) :
    Function.Bijective (intervalModuleScalar k S) := by
  let D := barcodeDecomposition k fun _ : Unit ↦ S
  obtain ⟨t₀, ht₀⟩ := hS
  constructor
  · intro c d hcd
    have h1 : c • D.gen t₀ () = d • D.gen t₀ () :=
      LinearMap.congr_fun (congrArg (fun f : End (intervalModule k S) ↦
        (f.asHom.app t₀).hom) hcd) (D.gen t₀ ())
    have h2 := congrArg (D.coord t₀ ()) h1
    rwa [map_smul, map_smul, D.coord_gen_self ht₀, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one] at h2
  · rintro ⟨f⟩
    let c (t : P) : k := D.coord t () ((f.app t).hom (D.gen t ()))
    have hle {s t : P} (h : s ≤ t) (hs : s ∈ S) (ht : t ∈ S) : c t = c s := by
      change D.coord t () ((f.app t).hom (D.gen t ())) = _
      rw [← D.structureMap_gen h hs, app_structureMap f, D.coord_structureMap h ht]
    have hc {t : P} (ht : t ∈ S) : c t = c t₀ :=
      (le_total t t₀).elim (fun h ↦ (hle h ht ht₀).symm) fun h ↦ hle h ht₀ ht
    refine ⟨c t₀, ?_⟩
    refine End.ext (NatTrans.ext (funext fun t ↦ ModuleCat.hom_ext (D.hom_ext_gen fun _ ht ↦ ?_)))
    refine D.ext_coord fun _ ↦ ?_
    change D.coord t () (c t₀ • D.gen t ()) = c t
    rw [map_smul, D.coord_gen_self ht, hc ht, smul_eq_mul, mul_one]

/-- **Endomorphisms of interval modules**: the endomorphism ring of the interval module of a
nonempty interval of a linear order is the field `k`. -/
def intervalModuleEndEquiv (S : Set P) [S.OrdConnected] (hS : S.Nonempty) :
    k ≃+* End (intervalModule k S) :=
  RingEquiv.ofBijective _ (intervalModuleScalar_bijective k S hS)

/-- The endomorphism ring of an interval module is a local ring. -/
theorem isLocalRing_end_intervalModule (S : Set P) [S.OrdConnected] (hS : S.Nonempty) :
    IsLocalRing (End (intervalModule k S)) :=
  have := (intervalModuleEndEquiv k S hS).injective.nontrivial
  .of_surjective' (intervalModuleEndEquiv k S hS : k →+* End (intervalModule k S))
    (intervalModuleEndEquiv k S hS).surjective

end Endomorphisms

end TopComb.PersistenceModules
