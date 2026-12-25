module

public import TopComb.Cohomology.BorelDimension.ThomClass
public import TopComb.Cohomology.ThomArbitraryBase

@[expose] public section

/-!
# Thom classes mod 2 of local products of pairs

Let `(E, Z) → Y` be a pair over `Y` that is locally a product with a fibre pair `(F, A)`, and
suppose that `H^*(F, A; 𝔽₂)` is one-dimensional in the degree `r ≥ 1` and zero in the other
degrees. Then there is exactly one class `u ∈ Hʳ(E, Z; 𝔽₂)` whose restriction to every fibre is
nonzero (`existsUnique_isThomClass`), and `a ↦ π^* a ⌣ u` is an isomorphism
`Hᵖ(Y; 𝔽₂) ≅ Hᵖ⁺ʳ(E, Z; 𝔽₂)` (`IsThomClass.bijective_pullbackCup`). The base is arbitrary; in
particular it need not be connected, compact or paracompact.

The local classes are glued by the Mayer–Vietoris sequence over finite unions of trivializing
sets, where classes of degree `r` are determined by the restrictions to the fibres
(`eq_zero_of_forall_fiber`), and the finite unions are combined by
`TopComb.existsUnique_coverPair`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Set TopCat Topology TauCeti AlgebraicTopology

namespace TopComb.HyperplaneCut

open ConePair BorelDimension

variable {E Y : TopCat.{0}}

/-! ### Injectivity in the Mayer–Vietoris sequence -/

section Union

variable {k : Type} [Field k] (π : E ⟶ Y) (Z : Set E)

/-- An element of a biproduct of modules with vanishing components is zero. -/
private theorem eq_zero_of_biprod {P Q : ModuleCat.{0} k} {z : ↑(P ⊞ Q)}
    (h₁ : (biprod.fst : P ⊞ Q ⟶ P) z = 0) (h₂ : (biprod.snd : P ⊞ Q ⟶ Q) z = 0) : z = 0 := by
  have h := ConcreteCategory.congr_hom (biprod.total (X := P) (Y := Q)) z
  refine h.symm.trans ?_
  change (biprod.inl : P ⟶ P ⊞ Q) ((biprod.fst : P ⊞ Q ⟶ P) z) +
    (biprod.inr : Q ⟶ P ⊞ Q) ((biprod.snd : P ⊞ Q ⟶ Q) z) = 0
  rw [h₁, h₂, map_zero, map_zero, add_zero]

/-- Let `U` and `V` be open in their union `S ⊆ Y`. If the cohomology over `U ∩ V` vanishes in
degree `n`, then a class of degree `n + 1` over `S` that vanishes over `U` and over `V` is zero. -/
theorem eq_zero_of_union {U V S : Set Y} (hS : U ∪ V = S)
    (hU : IsOpen (Subtype.val ⁻¹' U : Set S)) (hV : IsOpen (Subtype.val ⁻¹' V : Set S)) {n : ℕ}
    (h0 : Subsingleton ((overPair π Z (U ∩ V)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) n))
    (c : (overPair π Z S).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) (n + 1))
    (ha : TopPair.singularCohomologyMap (overPairMap π (hS ▸ subset_union_left : U ⊆ S))
      (n + 1) c = 0)
    (hb : TopPair.singularCohomologyMap (overPairMap π (hS ▸ subset_union_right : V ⊆ S))
      (n + 1) c = 0) : c = 0 := by
  subst hS
  have hCA : π ⁻¹' U ∩ Z ⊆ π ⁻¹' U := inter_subset_left
  have hDB : π ⁻¹' V ∩ Z ⊆ π ⁻¹' V := inter_subset_left
  have ho {W : Set Y} (hW : IsOpen (Subtype.val ⁻¹' W : Set ↥(U ∪ V))) :
      IsOpen (Subtype.val ⁻¹' (π ⁻¹' W) : Set ↥(π ⁻¹' U ∪ π ⁻¹' V)) :=
    hW.preimage (π.hom.restrictPreimage (U ∪ V)).continuous
  have ho' {W : Set Y} (hW : IsOpen (Subtype.val ⁻¹' W : Set ↥(U ∪ V))) :
      IsOpen (Subtype.val ⁻¹' (π ⁻¹' W ∩ Z) : Set ↥(π ⁻¹' U ∩ Z ∪ π ⁻¹' V ∩ Z)) := by
    have h : (Subtype.val ⁻¹' (π ⁻¹' W ∩ Z) : Set ↥(π ⁻¹' U ∩ Z ∪ π ⁻¹' V ∩ Z)) =
        inclusion (union_subset_union hCA hDB) ⁻¹' (Subtype.val ⁻¹' (π ⁻¹' W)) := by
      ext x
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.2.elim (fun h ↦ h.2) fun h ↦ h.2⟩⟩
    rw [h]
    exact (ho hW).preimage (continuous_inclusion _)
  let e := restrictPreimagePairUnionIso π Z U V
  have hU₁ : TopPair.ofInclusionMap hCA (union_subset_union hCA hDB)
      (ContinuousMap.inclusion subset_union_left) (fun _ hx ↦ subset_union_left hx) ≫ e.hom =
        overPairMap (Z := Z) π (subset_union_left : U ⊆ U ∪ V) := by
    rw [← Iso.eq_comp_inv]
    exact TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ Subtype.ext (by
      rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
      erw [restrictPreimagePairUnionIso_inv_fst_apply, overPairMap_fst_apply,
        TopPair.ofInclusionMap_fst_apply]
      rfl))
  have hV₁ : TopPair.ofInclusionMap hDB (union_subset_union hCA hDB)
      (ContinuousMap.inclusion subset_union_right) (fun _ hx ↦ subset_union_right hx) ≫ e.hom =
        overPairMap (Z := Z) π (subset_union_right : V ⊆ U ∪ V) := by
    rw [← Iso.eq_comp_inv]
    exact TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ Subtype.ext (by
      rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
      erw [restrictPreimagePairUnionIso_inv_fst_apply, overPairMap_fst_apply,
        TopPair.ofInclusionMap_fst_apply]
      rfl))
  set d := TopPair.singularCohomologyMap e.hom (n + 1) c with hd
  suffices h : d = 0 by
    have h' := congrArg (TopPair.singularCohomologyMap e.inv (n + 1)) h
    rwa [hd, ← TopPair.singularCohomologyMap_comp_apply, Iso.inv_hom_id,
      TopPair.singularCohomologyMap_id, map_zero] at h'
  have hdU : singularCohomologyPairMayerVietorisToBiprod (ModuleCat.of k k) k (ModuleCat.of k k)
      hCA hDB (n + 1) d = 0 := by
    have h₁ : (singularCohomologyPairMayerVietorisToBiprod (ModuleCat.of k k) k
        (ModuleCat.of k k) hCA hDB (n + 1) ≫ biprod.fst) d = 0 := by
      rw [singularCohomologyPairMayerVietorisToBiprod_fst, hd,
        ← TopPair.singularCohomologyMap_comp_apply, hU₁, ha]
    have h₂ : (singularCohomologyPairMayerVietorisToBiprod (ModuleCat.of k k) k
        (ModuleCat.of k k) hCA hDB (n + 1) ≫ biprod.snd) d = 0 := by
      rw [singularCohomologyPairMayerVietorisToBiprod_snd, hd,
        ← TopPair.singularCohomologyMap_comp_apply, hV₁, hb]
    exact eq_zero_of_biprod h₁ h₂
  obtain ⟨x, hxd⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (singularCohomologyPairMayerVietoris_exact₁ (ModuleCat.of k k) k (ModuleCat.of k k) hCA hDB
      (ho hU) (ho hV) (ho' hU) (ho' hV) n (n + 1)) d hdU
  have hx : x = 0 := by
    let e' := restrictPreimagePairInterIso π Z U V
    have h : TopPair.singularCohomologyMap (e'.hom ≫ e'.inv) n x = 0 := by
      rw [TopPair.singularCohomologyMap_comp_apply]
      exact (congrArg _ (h0.elim _ 0)).trans (map_zero _)
    rwa [Iso.hom_inv_id, TopPair.singularCohomologyMap_id] at h
  rw [← hxd, hx]
  exact map_zero _

end Union

/-! ### Fibres of a product chart -/

section Chart

variable {F : TopCat.{0}} {A : Set F} {π : E ⟶ Y} {Z : Set E} {S : Set Y}

/-- The homeomorphism of the fibre pair `(F, A)` with the part of `(E, Z)` over a point of the
domain of a product chart, as a map of pairs. -/
def fiberChart (C : PairChart A π Z S) (x : C.base) :
    TopPair.ofSubset A ⟶ overPair π Z {((C.baseHomeo x : S) : Y)} :=
  TopPair.ofHom (ofHom ⟨fun y ↦ ⟨C.total (x, y), C.proj (x, y)⟩, by fun_prop⟩)
    (ofHom ⟨fun y ↦ ⟨C.total (x, y.1), C.proj (x, y.1), (C.mem_iff (x, y.1)).2 y.2⟩,
      by fun_prop⟩) rfl

theorem fiberChart_comp (C : PairChart A π Z S) (x : C.base) :
    fiberChart C x ≫ restrictPreimagePairMap π Z _ = C.fiber x :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun y ↦ by
    have h₁ : TopPair.Hom.fst (C.fiber x) y = _ := TopPair.ofSubsetMap_fst_apply _ _ y
    rw [h₁, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
    exact restrictPreimagePairMap_fst_apply π Z {((C.baseHomeo x : S) : Y)}
      ⟨C.total (x, y), C.proj (x, y)⟩)

/-- The second coordinate of the inverse chart inverts `fiberChart`. -/
private theorem total_symm_snd (C : PairChart A π Z S) (x : C.base) (e : E)
    (he : π e = ((C.baseHomeo x : S) : Y)) (heS : e ∈ π ⁻¹' S) :
    C.total (x, (C.total.symm ⟨e, heS⟩).2) = ⟨e, heS⟩ := by
  have h : (C.total.symm ⟨e, heS⟩).1 = x := C.baseHomeo.injective (Subtype.ext (by
    rw [← C.proj, C.total.apply_symm_apply]
    exact he))
  conv_lhs => rw [← h]
  exact C.total.apply_symm_apply _

/-- The restriction of a pair over a point is isomorphic to the fibre pair of a chart. -/
theorem isIso_fiberChart {k : Type} [Field k] (C : PairChart A π Z S) (x : C.base) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      (fiberChart C x) n) := by
  let y₀ : Y := ((C.baseHomeo x : S) : Y)
  have hS (e : π ⁻¹' {y₀}) : (e : E) ∈ π ⁻¹' S := by
    have h : π e = y₀ := e.2
    rw [mem_preimage, h]
    exact (C.baseHomeo x).2
  let ψ : C(π ⁻¹' {y₀}, F) := ⟨fun e ↦ (C.total.symm ⟨e, hS e⟩).2, by fun_prop⟩
  have hψ (e : π ⁻¹' {y₀}) : (C.total (x, ψ e) : E) = e :=
    congrArg Subtype.val (total_symm_snd C x e e.2 (hS e))
  have hψ' (y : F) (h) : ψ ⟨C.total (x, y), h⟩ = y :=
    congrArg Prod.snd (C.total.symm_apply_apply (x, y))
  let e₁ : F ≃ₜ π ⁻¹' {y₀} :=
    { toFun y := ⟨C.total (x, y), C.proj (x, y)⟩
      invFun := ψ
      left_inv y := hψ' y _
      right_inv e := Subtype.ext (hψ e) }
  let e₂ : A ≃ₜ ↥(π ⁻¹' {y₀} ∩ Z) :=
    { toFun y := ⟨C.total (x, y.1), C.proj (x, y.1), (C.mem_iff (x, y.1)).2 y.2⟩
      invFun e := ⟨ψ ⟨e, e.2.1⟩, (C.mem_iff (x, _)).1 (by rw [hψ]; exact e.2.2)⟩
      left_inv y := Subtype.ext (hψ' y.1 _)
      right_inv e := Subtype.ext (hψ ⟨e, e.2.1⟩) }
  have h₁ : IsIso (TopPair.Hom.fst (fiberChart C x)) :=
    (isoOfHomeo (X := F) (Y := TopCat.of (π ⁻¹' {y₀})) e₁).isIso_hom
  have h₂ : IsIso (TopPair.Hom.snd (fiberChart C x)) :=
    (isoOfHomeo (X := TopCat.of A) (Y := TopCat.of ↥(π ⁻¹' {y₀} ∩ Z)) e₂).isIso_hom
  exact TopPair.isIso_singularCohomologyMap_of_forall_isIso _
    (fun m ↦ isIso_singularCohomologyMap_of_isIso _ m)
    (fun m ↦ isIso_singularCohomologyMap_of_isIso _ m) n

/-- Below the degree of the generator the cohomology over a chart vanishes. -/
theorem subsingleton_of_chart {k : Type} [Field k] {r : ℕ}
    {g : (TopPair.ofSubset A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r}
    (hg : IsGenerator (k := k) g) (C : PairChart A π Z S) {n : ℕ} (hn : n < r) :
    Subsingleton ((overPair π Z S).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) n) := by
  have hi := (ConcreteCategory.isIso_iff_bijective _).1 (C.isIso_pairMap (k := k) n)
  let c := TopPair.singularCohomologyMap (sndPair C.base A) r g
  have hb := bijective_pairLerayHirsch_prodPair C.base A (oneClass c) (fun x p ↦ by
    have hc : TopPair.singularCohomologyMap (fiberIncl x A) r c = g := by
      rw [← TopPair.singularCohomologyMap_comp_apply, fiberIncl_comp_sndPair,
        TopPair.singularCohomologyMap_id]
      rfl
    rw [show (fun i ↦ TopPair.singularCohomologyMap (fiberIncl x A) p (oneClass c p i)) =
      oneClass g p from funext fun i ↦ by rw [singularCohomologyMap_oneClass, hc]]
    exact hg p) n
  have : IsEmpty (LHIndex (fun p ↦ PLift (p = r)) n) := ⟨fun ⟨⟨⟨p, q⟩, h⟩, ⟨h'⟩⟩ ↦ by
    simp only at h h'
    omega⟩
  have hs : Subsingleton (LHSource (ModuleCat.of k k) (ι := fun p ↦ PLift (p = r)) C.base n) :=
    ⟨fun a b ↦ funext fun j ↦ isEmptyElim j⟩
  exact ⟨fun a b ↦ hi.1 (hb.2.subsingleton.elim _ _)⟩

end Chart

/-! ### Classes with nonzero restrictions to the fibres -/

section Thom

variable {F : TopCat.{0}} {A : Set F} {r : ℕ}

local notation "𝔽₂" => ModuleCat.of (ZMod 2) (ZMod 2)

/-- Over `𝔽₂` a generator of the cohomology of a pair is the only nonzero class of its degree. -/
theorem eq_of_isGenerator {P : TopPair.{0}} {g : P.singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ r}
    (hg : IsGenerator (k := ZMod 2) g) {a : P.singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ r} (ha : a ≠ 0) :
    a = g := by
  have h : a ∈ Submodule.span (ZMod 2) (range (oneClass g r)) := (hg r).2 Submodule.mem_top
  have hr : range (oneClass g r) = {g} := by
    ext x
    exact ⟨fun ⟨⟨h⟩, hx⟩ ↦ hx.symm, fun hx ↦ ⟨⟨rfl⟩, hx.symm⟩⟩
  rw [hr, Submodule.mem_span_singleton] at h
  obtain ⟨c, rfl⟩ := h
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
  · exact absurd (zero_smul _ _) ha
  · exact one_smul _ _

variable (π : E ⟶ Y) (Z : Set E)

/-- A Thom class of the pair over `S ⊆ Y`: the restriction to every fibre is nonzero. -/
def IsThomOver (S : Set Y) (v : (overPair π Z S).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ r) : Prop :=
  ∀ y (hy : y ∈ S), TopPair.singularCohomologyMap
    (overPairMap π (singleton_subset_iff.2 hy)) r v ≠ 0

/-- A Thom class mod 2 of a pair `(E, Z)` over `Y`: a class whose restriction to every fibre is
nonzero. -/
def IsThomClass (v : (TopPair.ofSubset Z).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ r) : Prop :=
  ∀ y : Y, TopPair.singularCohomologyMap (restrictPreimagePairMap π Z {y}) r v ≠ 0

variable {π Z}

theorem IsThomOver.restrict {S T : Set Y} (h : S ⊆ T)
    {v : (overPair π Z T).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ r} (hv : IsThomOver π Z T v) :
    IsThomOver π Z S (TopPair.singularCohomologyMap (overPairMap π h) r v) := fun y hy ↦ by
  rw [← TopPair.singularCohomologyMap_comp_apply, overPairMap_comp]
  exact hv y (h hy)

/-- The restriction to a fibre can be read off from a chart. -/
theorem singularCohomologyMap_fiber_ne_zero_iff {S : Set Y} (C : PairChart A π Z S) (x : C.base)
    (v : (TopPair.ofSubset Z).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ r) :
    TopPair.singularCohomologyMap (C.fiber x) r v ≠ 0 ↔
      TopPair.singularCohomologyMap
        (restrictPreimagePairMap π Z {((C.baseHomeo x : S) : Y)}) r v ≠ 0 := by
  have hi := (ConcreteCategory.isIso_iff_bijective _).1 (isIso_fiberChart (k := ZMod 2) C x r)
  rw [← fiberChart_comp, TopPair.singularCohomologyMap_comp_apply]
  exact not_congr ((congrArg _ (map_zero _).symm).to_iff.trans hi.1.eq_iff)

variable (A π Z) in
/-- A pair `(E, Z)` over `Y` is a local product with fibre pair `(F, A)` for the open covering `V`
of `Y` if there are product charts over all open subsets of the members of `V`. -/
structure IsLocalProduct {κ : Type} (V : κ → Set Y) : Prop where
  isOpen (i : κ) : IsOpen (V i)
  iUnion : ⋃ i, V i = univ
  chart (i : κ) (T : Set Y) (hT : IsOpen T) (hTV : T ⊆ V i) : Nonempty (PairChart A π Z T)

variable {g : (TopPair.ofSubset A).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ r}
  (hg : IsGenerator (k := ZMod 2) g)

include hg in
/-- Two classes over a point of the domain of a chart that are nonzero agree. -/
theorem eq_of_chart {S : Set Y} (C : PairChart A π Z S) {y : Y} (hy : y ∈ S)
    {a b : (overPair π Z {y}).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ r} (ha : a ≠ 0) (hb : b ≠ 0) :
    a = b := by
  obtain ⟨x, hx⟩ := C.baseHomeo.surjective ⟨y, hy⟩
  obtain rfl : ((C.baseHomeo x : S) : Y) = y := congrArg Subtype.val hx
  have hi := (ConcreteCategory.isIso_iff_bijective _).1 (isIso_fiberChart (k := ZMod 2) C x r)
  have h {c : (overPair π Z {((C.baseHomeo x : S) : Y)}).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ r}
      (hc : c ≠ 0) : TopPair.singularCohomologyMap (fiberChart C x) r c = g :=
    eq_of_isGenerator hg fun h0 ↦ hc (hi.1 (h0.trans (map_zero _).symm))
  exact hi.1 ((h ha).trans (h hb).symm)

include hg in
/-- There is a Thom class over the domain of a chart. -/
theorem exists_isThomOver_chart {S : Set Y} (C : PairChart A π Z S) :
    ∃ v : (overPair π Z S).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ r, IsThomOver π Z S v := by
  have hi := (ConcreteCategory.isIso_iff_bijective _).1 (C.isIso_pairMap (k := ZMod 2) r)
  obtain ⟨v, hv⟩ := hi.2 (TopPair.singularCohomologyMap (sndPair C.base A) r g)
  refine ⟨v, fun y hy h0 ↦ hg.ne_zero ?_⟩
  obtain ⟨x, hx⟩ := C.baseHomeo.surjective ⟨y, hy⟩
  obtain rfl : ((C.baseHomeo x : S) : Y) = y := congrArg Subtype.val hx
  have h : fiberIncl x A ≫ C.pairMap =
      fiberChart C x ≫ overPairMap π (singleton_subset_iff.2 (C.baseHomeo x).2) :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun y ↦ by
      have h := fiberIncl_fst_apply x A y
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, h]
      exact (overPairMap_fst_apply π Z (singleton_subset_iff.2 (C.baseHomeo x).2)
        ⟨C.total (x, y), C.proj (x, y)⟩).symm)
  have h₁ := congrArg (TopPair.singularCohomologyMap (fiberIncl x A) r) hv
  rw [← TopPair.singularCohomologyMap_comp_apply, h, TopPair.singularCohomologyMap_comp_apply, h0,
    map_zero, ← TopPair.singularCohomologyMap_comp_apply, fiberIncl_comp_sndPair,
    TopPair.singularCohomologyMap_id] at h₁
  exact h₁.symm

variable {κ : Type} {V : κ → Set Y} (hV : IsLocalProduct A π Z V)

include hg hV in
/-- **Detection on the fibres.** Let `r ≥ 1`. A class of degree `r` over an open subset of a finite
union of trivializing sets is zero if its restrictions to all fibres are zero. -/
theorem eq_zero_of_forall_fiber (hr : 0 < r) (s : Finset κ) : ∀ (S : Set Y), IsOpen S →
    S ⊆ ⋃ i ∈ s, V i → ∀ v : (overPair π Z S).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ r,
      (∀ y (hy : y ∈ S), TopPair.singularCohomologyMap
        (overPairMap π (singleton_subset_iff.2 hy)) r v = 0) → v = 0 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  induction s using Finset.induction_on with
  | empty =>
    intro S _ hS v _
    obtain rfl : S = ∅ := subset_empty_iff.1 (by simpa using hS)
    have : IsEmpty (overPair π Z (∅ : Set Y)).fst := ⟨fun x ↦ x.2⟩
    have hz := (HomologicalComplex.homologyFunctor _ _ (m + 1)).map_isZero
      (isZero_singularCochainComplex_of_isEmpty (k := ZMod 2) 𝔽₂ 𝔽₂ (overPair π Z (∅ : Set Y)))
    exact (ModuleCat.subsingleton_of_isZero hz).elim _ _
  | insert i s _ ih =>
    intro S hSo hS v hv
    have hU : IsOpen (S ∩ ⋃ i ∈ s, V i) :=
      hSo.inter (isOpen_biUnion fun i _ ↦ hV.isOpen i)
    have hW : IsOpen (S ∩ V i) := hSo.inter (hV.isOpen i)
    have hu : (S ∩ ⋃ i ∈ s, V i) ∪ S ∩ V i = S := by
      rw [← inter_union_distrib_left, inter_eq_left, union_comm]
      simpa using hS
    obtain ⟨C₁⟩ := hV.chart i ((S ∩ ⋃ i ∈ s, V i) ∩ (S ∩ V i)) (hU.inter hW)
      (inter_subset_right.trans inter_subset_right)
    obtain ⟨C₂⟩ := hV.chart i (S ∩ V i) hW inter_subset_right
    refine eq_zero_of_union π Z hu (hU.preimage continuous_subtype_val)
      (hW.preimage continuous_subtype_val) (subsingleton_of_chart hg C₁ m.lt_succ_self) v
      (ih _ hU inter_subset_right _ fun y hy ↦ ?_) (eq_zero_of_chart hg C₂ _ fun y hy ↦ ?_)
    all_goals
      rw [← TopPair.singularCohomologyMap_comp_apply, overPairMap_comp]
      exact hv y hy.1

include hg hV in
/-- Over an open subset of a finite union of trivializing sets there is exactly one Thom class. -/
theorem existsUnique_isThomOver (hr : 0 < r) (s : Finset κ) :
    ∃! v : (overPair π Z (⋃ i ∈ s, V i)).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ r,
      IsThomOver π Z _ v := by
  classical
  have hloc (y : Y) : ∃ i, y ∈ V i := mem_iUnion.1 (hV.iUnion ▸ mem_univ y)
  have hun {S : Set Y} (hS : IsOpen S) {s : Finset κ} (hs : S ⊆ ⋃ i ∈ s, V i)
      {a b : (overPair π Z S).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ r} (ha : IsThomOver π Z S a)
      (hb : IsThomOver π Z S b) : a = b :=
    sub_eq_zero.1 (eq_zero_of_forall_fiber hg hV hr s S hS hs _ fun y hy ↦ by
      obtain ⟨i, hi⟩ := hloc y
      obtain ⟨C⟩ := hV.chart i (V i) (hV.isOpen i) subset_rfl
      rw [map_sub, sub_eq_zero]
      exact eq_of_chart hg C hi (ha y hy) (hb y hy))
  have ho (s : Finset κ) : IsOpen (⋃ i ∈ s, V i) := isOpen_biUnion fun i _ ↦ hV.isOpen i
  refine existsUnique_of_exists_of_unique ?_ fun a b ha hb ↦ hun (ho s) subset_rfl ha hb
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun y hy ↦ by simp at hy⟩
  | insert i s _ ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨C⟩ := hV.chart i (V i) (hV.isOpen i) subset_rfl
    obtain ⟨b, hb⟩ := exists_isThomOver_chart hg C
    have hu : (⋃ i ∈ s, V i) ∪ V i = ⋃ j ∈ insert i s, V j := by
      rw [Finset.set_biUnion_insert, union_comm]
    obtain ⟨c, hc₁, hc₂⟩ := exists_glue_overPair π Z hu ((ho s).preimage continuous_subtype_val)
      ((hV.isOpen i).preimage continuous_subtype_val) a b
      (hun ((ho s).inter (hV.isOpen i)) inter_subset_left (ha.restrict _) (hb.restrict _))
    refine ⟨c, fun y hy ↦ ?_⟩
    rcases hu.symm ▸ hy with hy' | hy'
    · have h := ha y hy'
      rwa [← hc₁, ← TopPair.singularCohomologyMap_comp_apply, overPairMap_comp] at h
    · have h := hb y hy'
      rwa [← hc₂, ← TopPair.singularCohomologyMap_comp_apply, overPairMap_comp] at h

/-- Restriction to the part over the whole base is an isomorphism. -/
private theorem bijective_restrict_univ (n : ℕ) : Function.Bijective
    (TopPair.singularCohomologyMap (R := 𝔽₂) (k := ZMod 2) (M := 𝔽₂)
      (restrictPreimagePairMap π Z univ) n) :=
  have := isIso_restrictPreimagePairMap π Z (S := univ) fun _ ↦ mem_univ _
  ((TopPair.singularCohomologyFunctor _ (ZMod 2) _ n).mapIso
    (asIso (restrictPreimagePairMap π Z univ)).op).toLinearEquiv.bijective

private theorem isThomClass_iff_univ
    (v : (TopPair.ofSubset Z).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ r) :
    IsThomClass π Z v ↔
      IsThomOver π Z univ
        (TopPair.singularCohomologyMap (restrictPreimagePairMap π Z univ) r v) := by
  have e (y : Y) : TopPair.singularCohomologyMap (R := 𝔽₂) (k := ZMod 2) (M := 𝔽₂)
      (overPairMap (Z := Z) π (singleton_subset_iff.2 (mem_univ y))) r
        (TopPair.singularCohomologyMap (restrictPreimagePairMap π Z univ) r v) =
      TopPair.singularCohomologyMap (restrictPreimagePairMap π Z {y}) r v := by
    rw [← TopPair.singularCohomologyMap_comp_apply,
      ofInclusionMap_inclusion_comp_restrictPreimagePairMap (h := subset_univ _)]
  exact ⟨fun h y _ ↦ by rw [e]; exact h y, fun h y ↦ by rw [← e]; exact h y (mem_univ y)⟩

include hg hV in
/-- **Existence and uniqueness of the Thom class mod 2.** Let `(E, Z) → Y` be a local product with
fibre pair `(F, A)`, where `H^*(F, A; 𝔽₂)` is one-dimensional and concentrated in a degree
`r ≥ 1`. Then exactly one class in `Hʳ(E, Z; 𝔽₂)` has nonzero restrictions to all fibres. -/
theorem existsUnique_isThomClass (hr : 0 < r) :
    ∃! v : (TopPair.ofSubset Z).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ r, IsThomClass π Z v := by
  choose y hy hy' using fun s ↦ existsUnique_isThomOver hg hV hr s
  have hsub {s t : Finset κ} (hst : s ⊆ t) : ⋃ i ∈ s, V i ⊆ ⋃ i ∈ t, V i :=
    biUnion_subset_biUnion_left (Finset.coe_subset.2 hst)
  obtain ⟨x, hx, hx'⟩ := existsUnique_coverPair (k := ZMod 2) 𝔽₂ π Z hV.isOpen hV.iUnion r y
    (fun {s t} hst ↦ hy' s _ ((hy t).restrict (hsub hst)))
  have hxT : IsThomOver π Z univ x := fun b _ ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hV.iUnion ▸ mem_univ b)
    have hb : b ∈ ⋃ j ∈ ({i} : Finset κ), V j := by simpa using hi
    have h := hy {i} b hb
    rw [← hx {i}, ← TopPair.singularCohomologyMap_comp_apply] at h
    have e : overPairMap (Z := Z) π (singleton_subset_iff.2 hb) ≫
        coverPairMap π Z (subset_univ _) = overPairMap π (singleton_subset_iff.2 (mem_univ b)) :=
      overPairMap_comp π Z (singleton_subset_iff.2 hb) (subset_univ _)
    rwa [e] at h
  obtain ⟨v, hv⟩ := (bijective_restrict_univ (π := π) (Z := Z) r).2 x
  refine ⟨v, (isThomClass_iff_univ v).2 (hv ▸ hxT), fun w hw ↦ ?_⟩
  refine (bijective_restrict_univ r).1 ((hx' _ fun s ↦ ?_).trans hv.symm)
  exact hy' s _ (((isThomClass_iff_univ w).1 hw).restrict (subset_univ _))

include hg hV in
/-- **The Thom isomorphism mod 2 for a local product of pairs**: for a Thom class `u` the map
`Hᵖ(Y; 𝔽₂) → Hᵐ(E, Z; 𝔽₂)`, `a ↦ π^* a ⌣ u`, `m = p + r`, is bijective. -/
theorem IsThomClass.bijective_pullbackCup
    {v : (TopPair.ofSubset Z).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ r} (hv : IsThomClass π Z v)
    {p m : ℕ} (h : p + r = m) :
    Function.Bijective ((TopPair.ofSubset Z).pullbackCup 𝔽₂ π r p m h v) := by
  refine bijective_pullbackCup_of_oneClass π v p m h ?_
  refine bijective_pairLerayHirsch_of_localProduct (A := A) π Z (oneClass v) hV.isOpen hV.iUnion
    (fun T hT ⟨i, hTi⟩ ↦ ?_) m
  obtain ⟨C⟩ := hV.chart i T hT hTi
  refine ⟨C, fun x p ↦ ?_⟩
  have hx := eq_of_isGenerator hg ((singularCohomologyMap_fiber_ne_zero_iff C x v).2 (hv _))
  rw [show (fun i ↦ TopPair.singularCohomologyMap (C.fiber x) p (oneClass v p i)) =
    oneClass g p from funext fun i ↦ by rw [singularCohomologyMap_oneClass, hx]]
  exact hg p

include hg hV in
/-- The cohomology of the pair vanishes below the degree of the Thom class. -/
theorem subsingleton_of_isLocalProduct (hr : 0 < r) {m : ℕ} (hm : m < r) :
    Subsingleton ((TopPair.ofSubset Z).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ m) := by
  obtain ⟨v, hv, -⟩ := existsUnique_isThomClass hg hV hr
  have hb := bijective_pairLerayHirsch_of_localProduct (A := A) π Z (oneClass v) hV.isOpen
    hV.iUnion (fun T hT ⟨i, hTi⟩ ↦ by
      obtain ⟨C⟩ := hV.chart i T hT hTi
      refine ⟨C, fun x p ↦ ?_⟩
      have hx := eq_of_isGenerator hg ((singularCohomologyMap_fiber_ne_zero_iff C x v).2 (hv _))
      rw [show (fun i ↦ TopPair.singularCohomologyMap (C.fiber x) p (oneClass v p i)) =
        oneClass g p from funext fun i ↦ by rw [singularCohomologyMap_oneClass, hx]]
      exact hg p) m
  have : IsEmpty (LHIndex (fun p ↦ PLift (p = r)) m) := ⟨fun ⟨⟨⟨p, q⟩, h⟩, ⟨h'⟩⟩ ↦ by
    simp only at h h'
    omega⟩
  have hs : Subsingleton (LHSource (ModuleCat.of (ZMod 2) (ZMod 2))
      (ι := fun p ↦ PLift (p = r)) Y m) := ⟨fun a b ↦ funext fun j ↦ isEmptyElim j⟩
  exact hb.2.subsingleton

end Thom

end TopComb.HyperplaneCut
