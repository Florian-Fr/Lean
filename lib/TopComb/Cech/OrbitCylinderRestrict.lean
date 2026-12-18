module

public import TopComb.Cech.OrbitCylinderTaut

/-!
# The part of the mapping cylinder of an orbit map over a closed set

Bredon, *Introduction to Compact Transformation Groups*, proof of Lemma III.10.4 (p. 161): over
the complement `B_N` of the interior of a neighbourhood `N*` of `X^T`, the part of `M_π` over
`B_N` is the disk bundle of the free part `π⁻¹(B_N)` over `B_N`, and the face `X` is its circle
bundle. This file identifies the part of `M_π` over a closed set `B ⊆ X*` with the mapping cylinder
of the orbit map of the invariant subspace `P = π⁻¹(B)`, and the orbit space of `P` with `B`.

* `TopComb.MappingCylinder.cylHomeomorph`: homeomorphisms `a : X ≃ₜ X'`, `b : Y ≃ₜ Y'` with
  `g ∘ a = b ∘ f` induce `M_f ≃ₜ M_g`.
* `TopComb.MappingCylinder.restrictCylHomeomorph`: for a closed `C ⊆ Y`, the mapping cylinder of
  the restriction `f⁻¹(C) → C` of `f` is homeomorphic to the part `proj⁻¹(C)` of `M_f` over `C`.
* `TopComb.Cech.orbitPreimage`: the invariant subspace `π⁻¹(B)` of `X`;
  `TopComb.Cech.orbitPreimageQuotientHomeomorph`: its orbit space is homeomorphic to `B`.
* `TopComb.Cech.orbitCylRestrictHomeomorph`: `M_{π_P} ≃ₜ proj⁻¹(B)` for closed `B`, carrying the
  face `P` onto the face `X` over `B`, and the part over a set of orbits of `P` onto the part over
  the corresponding subset of `B` (`TopComb.Cech.preimage_orbitCylRestrictHomeomorph`).
* `TopComb.Cech.orbitCylOutsideIso`: the excised pair `(M_π|B_N, X|B_N ∪ M_A|B_N ∪ M_π|∂)` has
  the cohomology of the pair `(M_{π_P}, P ∪ M_{π_P}|E)` with `P = π⁻¹(B_N)` and `E` the orbits
  of `P` over `A* ∪ ∂`; the action on `P` is free in the semifree case
  (`TopComb.Cech.orbitPreimage_smul_eq_self`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction unitInterval TauCeti TauCeti.MappingCylinder Pointwise

universe u v

namespace TopComb

namespace MappingCylinder

section Map

variable {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] {f : C(X, Y)} {g : C(X', Y')}

/-- **The map of mapping cylinders of a commutative square** `g ∘ a = b ∘ f`:
`[t, x] ↦ [t, a x]`, `[y] ↦ [b y]`. -/
def cylMap (a : C(X, X')) (b : C(Y, Y')) (h : ∀ x, g (a x) = b (f x)) :
    C(MappingCylinder f, MappingCylinder g) :=
  lift ((mkCyl g).comp ((ContinuousMap.id I).prodMap a)) ((mkBase g).comp b) fun x => by
    show mkCyl g (1, a x) = mkBase g (b (f x))
    rw [mkCyl_one, h]

theorem cylMap_mkCyl (a : C(X, X')) (b : C(Y, Y')) (h : ∀ x, g (a x) = b (f x)) (q : I × X) :
    cylMap a b h (mkCyl f q) = mkCyl g (q.1, a q.2) :=
  lift_mkCyl _ q

theorem cylMap_mkBase (a : C(X, X')) (b : C(Y, Y')) (h : ∀ x, g (a x) = b (f x)) (y : Y) :
    cylMap a b h (mkBase f y) = mkBase g (b y) :=
  lift_mkBase _ y

theorem proj_cylMap (a : C(X, X')) (b : C(Y, Y')) (h : ∀ x, g (a x) = b (f x))
    (m : MappingCylinder f) : proj g (cylMap a b h m) = b (proj f m) := by
  induction m using ind with
  | cyl q => rw [cylMap_mkCyl, proj_mkCyl, proj_mkCyl]; exact h q.2
  | base y => rw [cylMap_mkBase, proj_mkBase, proj_mkBase]

theorem cylMap_cylMap {a : C(X, X')} {b : C(Y, Y')} {h : ∀ x, g (a x) = b (f x)}
    {a' : C(X', X)} {b' : C(Y', Y)} {h' : ∀ x', f (a' x') = b' (g x')}
    (ha : ∀ x, a' (a x) = x) (hb : ∀ y, b' (b y) = y) (m : MappingCylinder f) :
    cylMap a' b' h' (cylMap a b h m) = m := by
  induction m using ind with
  | cyl q =>
    rw [cylMap_mkCyl, cylMap_mkCyl]
    exact congrArg (mkCyl f) (Prod.ext rfl (ha q.2))
  | base y =>
    rw [cylMap_mkBase, cylMap_mkBase]
    exact congrArg (mkBase f) (hb y)

/-- **Homeomorphic maps have homeomorphic mapping cylinders**: homeomorphisms `a : X ≃ₜ X'` and
`b : Y ≃ₜ Y'` with `g ∘ a = b ∘ f` induce `M_f ≃ₜ M_g`. -/
def cylHomeomorph (a : X ≃ₜ X') (b : Y ≃ₜ Y') (h : ∀ x, g (a x) = b (f x)) :
    MappingCylinder f ≃ₜ MappingCylinder g where
  toFun := cylMap ⟨a, a.continuous⟩ ⟨b, b.continuous⟩ h
  invFun := cylMap ⟨a.symm, a.symm.continuous⟩ ⟨b.symm, b.symm.continuous⟩ fun x' => by
    show f (a.symm x') = b.symm (g x')
    rw [← a.apply_symm_apply x', h, b.symm_apply_apply, a.apply_symm_apply]
  left_inv := cylMap_cylMap a.symm_apply_apply b.symm_apply_apply
  right_inv := cylMap_cylMap a.apply_symm_apply b.apply_symm_apply
  continuous_toFun := (cylMap _ _ _).continuous
  continuous_invFun := (cylMap _ _ _).continuous

theorem cylHomeomorph_apply (a : X ≃ₜ X') (b : Y ≃ₜ Y') (h : ∀ x, g (a x) = b (f x))
    (m : MappingCylinder f) :
    cylHomeomorph a b h m = cylMap ⟨a, a.continuous⟩ ⟨b, b.continuous⟩ h m :=
  rfl

end Map

section Restrict

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (C : Set Y)

/-- **The mapping cylinder of `f` restricted over `C`, mapped into `M_f`.** -/
def restrictCyl : C(MappingCylinder (f.restrictPreimage C), MappingCylinder f) :=
  cylMap ⟨Subtype.val, continuous_subtype_val⟩ ⟨Subtype.val, continuous_subtype_val⟩
    fun _ => rfl

variable {f C}

theorem restrictCyl_mkCyl (q : I × f ⁻¹' C) :
    restrictCyl f C (mkCyl _ q) = mkCyl f (q.1, q.2.1) :=
  cylMap_mkCyl _ _ _ q

theorem restrictCyl_mkBase (y : C) : restrictCyl f C (mkBase _ y) = mkBase f y.1 :=
  cylMap_mkBase _ _ _ y

theorem proj_restrictCyl (m : MappingCylinder (f.restrictPreimage C)) :
    proj f (restrictCyl f C m) = (proj _ m).1 :=
  proj_cylMap _ _ _ m

variable (f C)

theorem injective_restrictCyl : Function.Injective (restrictCyl f C) := by
  intro m₁ m₂ h
  induction m₁ using ind with
  | cyl q₁ =>
    induction m₂ using ind with
    | cyl q₂ =>
      rw [restrictCyl_mkCyl, restrictCyl_mkCyl, mkCyl_eq_mkCyl_iff] at h
      obtain ⟨s, x⟩ := q₁
      obtain ⟨t, y⟩ := q₂
      rw [mkCyl_eq_mkCyl_iff]
      rcases h with ⟨hst, hxy⟩ | ⟨hs, ht, hf⟩
      · exact Or.inl ⟨hst, Subtype.ext hxy⟩
      · exact Or.inr ⟨hs, ht, Subtype.ext hf⟩
    | base y =>
      rw [restrictCyl_mkCyl, restrictCyl_mkBase, mkCyl_eq_mkBase_iff] at h
      obtain ⟨s, x⟩ := q₁
      rw [mkCyl_eq_mkBase_iff]
      exact ⟨h.1, Subtype.ext h.2⟩
  | base y =>
    induction m₂ using ind with
    | cyl q₂ =>
      rw [restrictCyl_mkCyl, restrictCyl_mkBase, eq_comm, mkCyl_eq_mkBase_iff] at h
      obtain ⟨t, x⟩ := q₂
      rw [eq_comm, mkCyl_eq_mkBase_iff]
      exact ⟨h.1, Subtype.ext h.2⟩
    | base y' =>
      rw [restrictCyl_mkBase, restrictCyl_mkBase, mkBase_inj] at h
      exact congrArg (mkBase _) (Subtype.ext h)

/-- The image of the restricted mapping cylinder is the part `proj⁻¹(C)` of `M_f` over `C`. -/
theorem range_restrictCyl : range (restrictCyl f C) = proj f ⁻¹' C := by
  refine Subset.antisymm ?_ fun m hm => ?_
  · rintro _ ⟨m, rfl⟩
    rw [mem_preimage, proj_restrictCyl]
    exact (proj _ m).2
  · induction m using ind with
    | cyl q =>
      rw [mem_preimage, proj_mkCyl] at hm
      exact ⟨mkCyl _ (q.1, ⟨q.2, hm⟩), restrictCyl_mkCyl _⟩
    | base y =>
      rw [mem_preimage, proj_mkBase] at hm
      exact ⟨mkBase _ ⟨y, hm⟩, restrictCyl_mkBase _⟩

theorem mkCyl_preimage_image_restrictCyl (Z : Set (MappingCylinder (f.restrictPreimage C))) :
    mkCyl f ⁻¹' (restrictCyl f C '' Z) =
      Prod.map id Subtype.val '' (mkCyl (f.restrictPreimage C) ⁻¹' Z) := by
  ext ⟨t, x⟩
  constructor
  · rintro ⟨m, hm, he⟩
    have hx : f x ∈ C := by
      have := congrArg (proj f) he
      rw [proj_restrictCyl, proj_mkCyl] at this
      exact this ▸ (proj _ m).2
    refine ⟨(t, ⟨x, hx⟩), ?_, rfl⟩
    rw [mem_preimage, ← injective_restrictCyl f C
      (he.trans (restrictCyl_mkCyl (t, ⟨x, hx⟩)).symm)]
    exact hm
  · rintro ⟨⟨s, y⟩, hy, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    exact ⟨_, hy, restrictCyl_mkCyl _⟩

theorem mkBase_preimage_image_restrictCyl (Z : Set (MappingCylinder (f.restrictPreimage C))) :
    mkBase f ⁻¹' (restrictCyl f C '' Z) =
      Subtype.val '' (mkBase (f.restrictPreimage C) ⁻¹' Z) := by
  ext y
  constructor
  · rintro ⟨m, hm, he⟩
    have hy : y ∈ C := by
      have := congrArg (proj f) he
      rw [proj_restrictCyl, proj_mkBase] at this
      exact this ▸ (proj _ m).2
    refine ⟨⟨y, hy⟩, ?_, rfl⟩
    rw [mem_preimage, ← injective_restrictCyl f C
      (he.trans (restrictCyl_mkBase ⟨y, hy⟩).symm)]
    exact hm
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, restrictCyl_mkBase _⟩

variable {C}

/-- **The restricted mapping cylinder is a closed subspace** of `M_f`, for a closed `C`. -/
theorem isClosedEmbedding_restrictCyl (hC : IsClosed C) :
    IsClosedEmbedding (restrictCyl f C) := by
  refine .of_continuous_injective_isClosedMap (restrictCyl f C).continuous
    (injective_restrictCyl f C) fun Z hZ => isClosed_of_preimages ?_ ?_
  · rw [mkCyl_preimage_image_restrictCyl]
    exact (IsClosedEmbedding.id.prodMap (hC.preimage f.continuous).isClosedEmbedding_subtypeVal
      ).isClosedMap _ (hZ.preimage (mkCyl _).continuous)
  · rw [mkBase_preimage_image_restrictCyl]
    exact hC.isClosedEmbedding_subtypeVal.isClosedMap _ (hZ.preimage (mkBase _).continuous)

/-- **The part of `M_f` over a closed set** `C ⊆ Y` is homeomorphic to the mapping cylinder of
the restriction `f⁻¹(C) → C` of `f`. -/
def restrictCylHomeomorph (hC : IsClosed C) :
    MappingCylinder (f.restrictPreimage C) ≃ₜ (proj f ⁻¹' C : Set (MappingCylinder f)) :=
  (isClosedEmbedding_restrictCyl f hC).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_restrictCyl f C))

theorem coe_restrictCylHomeomorph (hC : IsClosed C) (m : MappingCylinder (f.restrictPreimage C)) :
    (restrictCylHomeomorph f hC m : MappingCylinder f) = restrictCyl f C m :=
  rfl

/-- The face `X` of `M_f` meets the restricted cylinder in its face `f⁻¹(C)`. -/
theorem restrictCyl_preimage_range_incl :
    restrictCyl f C ⁻¹' range (incl f) = range (incl (f.restrictPreimage C)) := by
  ext m
  induction m using ind with
  | cyl q =>
    obtain ⟨s, x⟩ := q
    rw [mem_preimage, restrictCyl_mkCyl, mkCyl_mem_range_incl_iff, mkCyl_mem_range_incl_iff]
  | base y =>
    rw [mem_preimage, restrictCyl_mkBase]
    exact iff_of_false (mkBase_notMem_range_incl _) (mkBase_notMem_range_incl _)

theorem restrictCyl_preimage_proj_preimage (E : Set Y) :
    restrictCyl f C ⁻¹' (proj f ⁻¹' E) = proj (f.restrictPreimage C) ⁻¹' (Subtype.val ⁻¹' E) := by
  ext m
  rw [mem_preimage, mem_preimage, proj_restrictCyl]
  rfl

end Restrict

end MappingCylinder

namespace Cech

open TopComb.MappingCylinder

section Orbit

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

theorem orbitMk_smul (g : G) (x : X) : orbitMk G X (g • x) = orbitMk G X x :=
  Quotient.sound (orbitRel_apply.2 (mem_orbit x g))

/-- **The part `π⁻¹(B)` of `X` over `B ⊆ X/G`**, an invariant subspace. -/
def orbitPreimage (B : Set (orbitRel.Quotient G X)) : SubMulAction G X where
  carrier := orbitMk G X ⁻¹' B
  smul_mem' g x hx := by
    show orbitMk G X (g • x) ∈ B
    rw [orbitMk_smul]
    exact hx

theorem mem_orbitPreimage {B : Set (orbitRel.Quotient G X)} {x : X} :
    x ∈ orbitPreimage B ↔ orbitMk G X x ∈ B :=
  Iff.rfl

/-- The subspace `π⁻¹(B)` as a subset of `X`. -/
def orbitPreimageHomeomorph (B : Set (orbitRel.Quotient G X)) :
    orbitPreimage B ≃ₜ (orbitMk G X ⁻¹' B : Set X) :=
  Homeomorph.refl _

/-- The map `π⁻¹(B)/G → B` induced by `π`. -/
def orbitPreimageQuotientMap (B : Set (orbitRel.Quotient G X)) :
    orbitRel.Quotient G (orbitPreimage B) → B :=
  Quotient.lift (fun x => ⟨orbitMk G X x.1, x.2⟩) fun a b hab => by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
    exact Subtype.ext (orbitMk_smul g b.1)

theorem orbitPreimageQuotientMap_mk (B : Set (orbitRel.Quotient G X)) (x : orbitPreimage B) :
    orbitPreimageQuotientMap B (orbitMk G _ x) = ⟨orbitMk G X x.1, x.2⟩ :=
  rfl

theorem bijective_orbitPreimageQuotientMap (B : Set (orbitRel.Quotient G X)) :
    Function.Bijective (orbitPreimageQuotientMap B) := by
  refine ⟨fun q₁ q₂ h => ?_, fun y => ?_⟩
  · induction q₁ using Quotient.inductionOn with
    | h a =>
      induction q₂ using Quotient.inductionOn with
      | h b =>
        have h' : orbitMk G X a.1 = orbitMk G X b.1 := congrArg Subtype.val h
        obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h'))
        exact Quotient.sound (orbitRel_apply.2 (mem_orbit_iff.2 ⟨g, Subtype.ext hg⟩))
  · obtain ⟨x, hx⟩ := isQuotientMap_orbitMk.surjective y.1
    exact ⟨orbitMk G _ ⟨x, show orbitMk G X x ∈ B from hx ▸ y.2⟩, Subtype.ext hx⟩

/-- **Over the complement of the fixed set the action is free** in the semifree case: if only the
identity fixes a point outside `X^G` and `B` misses `π(X^G)`, then `G` acts freely on
`π⁻¹(B)`. -/
theorem orbitPreimage_smul_eq_self {B : Set (orbitRel.Quotient G X)}
    (hfree : ∀ (g : G) (x : X), x ∉ fixedPoints G X → g • x = x → g = 1)
    (hB : Disjoint B (orbitMk G X '' fixedPoints G X)) (g : G) (x : orbitPreimage B)
    (hx : g • x = x) : g = 1 :=
  hfree g x.1 (fun hF => hB.ne_of_mem x.2 ⟨x.1, hF, rfl⟩ rfl) (congrArg Subtype.val hx)

variable [ContinuousConstSMul G X]

/-- **The orbit space of `π⁻¹(B)` is `B`**: the map induced by `π` is a homeomorphism. -/
def orbitPreimageQuotientHomeomorph (B : Set (orbitRel.Quotient G X)) :
    orbitRel.Quotient G (orbitPreimage B) ≃ₜ B :=
  (Equiv.ofBijective _ (bijective_orbitPreimageQuotientMap B)).toHomeomorphOfContinuousOpen
    (Continuous.quotient_lift
      ((continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _) _)
    fun U hU => by
      have ho : IsOpenMap fun x : orbitPreimage B => (⟨orbitMk G X x.1, x.2⟩ : B) :=
        (isOpenQuotientMap_quotientMk.restrictPreimage B).isOpenMap
      have he : orbitPreimageQuotientMap B '' U =
          (fun x : orbitPreimage B => (⟨orbitMk G X x.1, x.2⟩ : B)) ''
            (orbitMk G _ ⁻¹' U) := by
        conv_lhs => rw [← image_preimage_eq U
          (isQuotientMap_orbitMk (G := G) (X := orbitPreimage B)).surjective]
        rw [image_image]
        rfl
      exact he ▸ ho _ (hU.preimage (orbitMk G _).continuous)

theorem orbitPreimageQuotientHomeomorph_mk (B : Set (orbitRel.Quotient G X))
    (x : orbitPreimage B) :
    orbitPreimageQuotientHomeomorph B (orbitMk G _ x) = ⟨orbitMk G X x.1, x.2⟩ :=
  rfl

theorem orbitPreimage_square (B : Set (orbitRel.Quotient G X)) (x : orbitPreimage B) :
    (orbitMk G X).restrictPreimage B (orbitPreimageHomeomorph B x) =
      orbitPreimageQuotientHomeomorph B (orbitMk G (orbitPreimage B) x) :=
  rfl

/-- **The part of `M_π` over a closed set `B ⊆ X*`** is homeomorphic to the mapping cylinder of
the orbit map of `P = π⁻¹(B)`: `[t, x] ↦ [t, x]`, and the base `P/G` is identified with `B`. -/
def orbitCylRestrictHomeomorph {B : Set (orbitRel.Quotient G X)} (hB : IsClosed B) :
    OrbitCyl G (orbitPreimage B) ≃ₜ (proj (orbitMk G X) ⁻¹' B : Set (OrbitCyl G X)) :=
  (cylHomeomorph (orbitPreimageHomeomorph B) (orbitPreimageQuotientHomeomorph B)
    (orbitPreimage_square B)).trans (restrictCylHomeomorph (orbitMk G X) hB)

theorem coe_orbitCylRestrictHomeomorph_mkCyl {B : Set (orbitRel.Quotient G X)}
    (hB : IsClosed B) (q : I × orbitPreimage B) :
    (orbitCylRestrictHomeomorph hB (mkCyl (orbitMk G (orbitPreimage B)) q) : OrbitCyl G X) =
      mkCyl _ (q.1, q.2.1) := by
  exact (congrArg (restrictCyl (orbitMk G X) B) (cylMap_mkCyl _ _ _ q)).trans
    (restrictCyl_mkCyl _)

theorem proj_orbitCylRestrictHomeomorph {B : Set (orbitRel.Quotient G X)} (hB : IsClosed B)
    (m : OrbitCyl G (orbitPreimage B)) :
    proj (orbitMk G X) (orbitCylRestrictHomeomorph hB m) =
      (orbitPreimageQuotientHomeomorph B (proj (orbitMk G (orbitPreimage B)) m)).1 := by
  exact (proj_restrictCyl _).trans (congrArg Subtype.val (proj_cylMap _ _ _ m))

/-- **The relative sets of the Thom pair**: under `M_{π_P} ≃ₜ M_π|B`, the face `X` together with
the part of `M_π` over `E ⊆ X*` corresponds to the face `P` together with the part of `M_{π_P}`
over the orbits of `P` lying over `E`. -/
theorem preimage_orbitCylRestrictHomeomorph {B : Set (orbitRel.Quotient G X)} (hB : IsClosed B)
    (E : Set (orbitRel.Quotient G X)) :
    orbitCylRestrictHomeomorph hB ⁻¹'
        (Subtype.val ⁻¹' (orbitCylBottom G X ∪ proj (orbitMk G X) ⁻¹' E)) =
      orbitCylBottom G (orbitPreimage B) ∪ proj (orbitMk G (orbitPreimage B)) ⁻¹'
        (orbitPreimageQuotientHomeomorph B ⁻¹' (Subtype.val ⁻¹' E)) := by
  have h₁ := restrictCyl_preimage_range_incl (orbitMk G X) (C := B)
  ext m
  simp only [mem_preimage, mem_union, proj_orbitCylRestrictHomeomorph]
  refine or_congr_left ?_
  show restrictCyl _ B (cylMap _ _ _ m) ∈ range (incl (orbitMk G X)) ↔
    m ∈ range (incl (orbitMk G (orbitPreimage B)))
  rw [← mem_preimage, h₁]
  induction m using ind with
  | cyl q =>
    obtain ⟨s, x⟩ := q
    rw [cylMap_mkCyl, mkCyl_mem_range_incl_iff, mkCyl_mem_range_incl_iff]
  | base y =>
    rw [cylMap_mkBase]
    exact iff_of_false (mkBase_notMem_range_incl _) (mkBase_notMem_range_incl _)

end Orbit

section Outside

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

omit [ContinuousConstSMul G X] in
/-- **The part of `M_π|B` over `A ∪ ∂`**: for an invariant `A`, the set `X ∪ M_A ∪ M_π|D` of
`M_π` is `X ∪ M_π|(π A ∪ D)`. -/
theorem orbitCylBottom_union_eq {A : Set X} (hA : ∀ g : G, g • A ⊆ A)
    (D : Set (orbitRel.Quotient G X)) :
    orbitCylBottom G X ∪ orbitCylOver G X A ∪ proj (orbitMk G X) ⁻¹' D =
      orbitCylBottom G X ∪ proj (orbitMk G X) ⁻¹' (orbitMk G X '' A ∪ D) := by
  rw [orbitCylOver_eq_preimage hA, preimage_union, union_assoc]

/-- **The excised pair as the pair of a mapping cylinder of a free orbit map**: for `N ⊆ X*` with
closed complement of its interior, `B_N = X* ∖ int N`, and an invariant `A ⊆ X`,
`Ȟⁿ(M_π|B_N, X|B_N ∪ M_A|B_N ∪ M_π|∂) ≅ Ȟⁿ(M_{π_P}, P ∪ M_{π_P}|E)` with `P = π⁻¹(B_N)`,
`∂ = N ∖ int N` and `E ⊆ P/G` the orbits over `π A ∪ ∂`. -/
def orbitCylOutsideIso {A : Set X} (hA : ∀ g : G, g • A ⊆ A) (N : Set (orbitRel.Quotient G X)) :
    cohomology PUnit.{1} (orbitCylOutside N)
        (Subtype.val ⁻¹' (orbitCylBottom G X ∪ orbitCylOver G X A ∪
          proj (orbitMk G X) ⁻¹' (N \ interior N))) M n ≅
      cohomology PUnit.{1} (OrbitCyl G (orbitPreimage (interior N)ᶜ))
        (orbitCylBottom G _ ∪ proj (orbitMk G _) ⁻¹'
          (orbitPreimageQuotientHomeomorph (interior N)ᶜ ⁻¹'
            (Subtype.val ⁻¹' (orbitMk G X '' A ∪ N \ interior N)))) M n :=
  cohomologyIsoOfHomeomorph .rel M n (orbitCylRestrictHomeomorph isOpen_interior.isClosed_compl)
    (by rw [orbitCylBottom_union_eq hA, preimage_orbitCylRestrictHomeomorph])

end Outside

end Cech

end TopComb
