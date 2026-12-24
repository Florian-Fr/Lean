module

public import TopComb.TransformationGroups.FundamentalOrbit
public import TopComb.TransformationGroups.TopologicalGroup
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Orbit categories: endomorphisms, automorphism groups and the order on isomorphism classes

For a compact group `G` and a `G`-space `X`, as in (10.14), Exercises 6 and 7, of Chapter I of
T. tom Dieck, *Transformation Groups* (de Gruyter, 1987):

* the categories `Or(G)`, `Or(G, 𝔉)`, `Or(G, X)`, `Tr(G, X)`, `Tr₀(G, X)` and `Q₀(G, X)` are
  EI-categories (for `π₀(G, X)`, `π₁(G, X)` and `π₁ᵈ(G, X)` see `FundamentalOrbit` and
  `DiscreteFundamental`);
* `isoClassPartialOrder C`: in an EI-category the relation "there is a morphism `x → y`" is a
  partial order on the isomorphism classes of objects;
* `OrbitComponent.nonempty_hom_mk_iff`: for `π₀(G, X)` this order in terms of the components of the
  fixed point sets;
* `Transport.autEquiv`, `ComponentTransport.autEquiv`, `ComponentQuotient.autEquiv`: the
  automorphism groups in `Tr(G, X)`, `Tr₀(G, X)` and `Q₀(G, X)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology MulAction

namespace TopComb

/-! ### The order on isomorphism classes -/

section Order

variable (C : Type*) [Category* C]

/-- **The order on the isomorphism classes of an EI-category**: `[x] ≤ [y]` if there is a morphism
`x → y`. -/
@[instance_reducible]
def isoClassPartialOrder [IsEICategory C] : PartialOrder (Quotient (isIsomorphicSetoid C)) where
  le := Quotient.lift₂ (fun x y => Nonempty (x ⟶ y)) (by
    rintro x y x' y' ⟨e⟩ ⟨d⟩
    exact propext ⟨fun ⟨f⟩ => ⟨e.inv ≫ f ≫ d.hom⟩, fun ⟨f⟩ => ⟨e.hom ≫ f ≫ d.inv⟩⟩)
  le_refl := by
    rintro ⟨x⟩
    exact ⟨𝟙 x⟩
  le_trans := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨f⟩ ⟨g⟩
    exact ⟨f ≫ g⟩
  le_antisymm := by
    rintro ⟨x⟩ ⟨y⟩ ⟨f⟩ ⟨g⟩
    have : IsIso (f ≫ g) := IsEICategory.isIso_of_endo _
    have : IsIso f := IsEICategory.isIso_of_isIso_comp f g this
    exact Quotient.sound ⟨asIso f⟩

theorem isoClassPartialOrder_le_iff [IsEICategory C] (x y : C) :
    (isoClassPartialOrder C).le (Quotient.mk _ x) (Quotient.mk _ y) ↔ Nonempty (x ⟶ y) :=
  Iff.rfl

variable {C} in
/-- A full subcategory of an EI-category is an EI-category. -/
instance isEICategory_fullSubcategory [IsEICategory C] (P : ObjectProperty C) :
    IsEICategory P.FullSubcategory where
  isIso_of_endo {x} f := by
    have : IsIso (P.ι.map f) := IsEICategory.isIso_of_endo (P.ι.map f)
    exact isIso_of_fully_faithful P.ι f

end Order

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type*} [TopologicalSpace X] [MulAction G X]

/-! ### Endomorphisms are isomorphisms -/

section EI

variable [CompactSpace G]

/-- `Or(G)` is an EI-category for a compact group `G`. -/
instance isEICategory_orbitCat : IsEICategory (OrbitCat G) where
  isIso_of_endo {x} f := by
    obtain ⟨⟨e, he⟩, _⟩ := equivariantHomeomorph_of_equivariantMap_of_equivariantMap
      x.isClosed_sub (OrbitCat.toMap f) (OrbitCat.toMap f)
    refine ⟨OrbitCat.ofMap e.symm.toEquivariantMap, OrbitCat.hom_ext fun q => ?_,
      OrbitCat.hom_ext fun q => ?_⟩
    · change e.symm (OrbitCat.toMap f q) = q
      rw [← congrFun he q]
      exact e.toHomeomorph.symm_apply_apply _
    · change OrbitCat.toMap f (e.symm q) = q
      rw [← congrFun he _]
      exact e.toHomeomorph.apply_symm_apply _

/-- `Or(G, X)` is an EI-category for a compact group `G`. -/
instance isEICategory_orbitOver : IsEICategory (OrbitOver G X) where
  isIso_of_endo f := (OrbitOver.isIso_iff f).2 (IsEICategory.isIso_of_endo _)

/-- `Tr(G, X)` is an EI-category for a compact group `G`. -/
instance isEICategory_transport : IsEICategory (Transport G X) where
  isIso_of_endo {x} g := by
    refine (Transport.isIso_iff g).2 ⟨?_, ?_⟩
    · exact (mem_normalizer_iff_forall_conj_mem (OrbitOver.isClosed_sub x)).2 g.2.1
    · exact (OrbitOver.comp_homogeneousMap_eq_iff (G := G) (X := X) x g.1 g.2.1).1 g.2.2

omit [CompactSpace G] in
/-- An endomorphism `g` in `Tr₀(G, X)` of an object with subgroup `H` is an isomorphism if `g`
normalizes `H`. -/
theorem ComponentTransport.isIso_of_mem_normalizer {x : ComponentTransport G X} (g : x ⟶ x)
    (hg : g.1 ∈ Subgroup.normalizer (OrbitComponent.sub x : Set G)) : IsIso g := by
  have hi := conj_mem_of_mem_normalizer _ (Subgroup.inv_mem _ hg)
  refine ⟨⟨g.1⁻¹, hi, ?_⟩, Subtype.ext (inv_mul_cancel g.1), Subtype.ext (mul_inv_cancel g.1)⟩
  refine (congrArg _ g.2.2.symm).trans ?_
  rw [← EquivariantHomotopyClasses.precomp_comp,
    ← homogeneousMap_mul g.2.1 hi (mul_conj_mem g.2.1 hi)]
  refine Eq.trans ?_ (EquivariantHomotopyClasses.precomp_id (OrbitComponent.cls x))
  congr 1
  rw [← homogeneousMap_one (H := OrbitComponent.sub x) one_conj_mem]
  congr 1
  exact mul_inv_cancel g.1

/-- `Tr₀(G, X)` is an EI-category for a compact group `G`. -/
instance isEICategory_componentTransport : IsEICategory (ComponentTransport G X) where
  isIso_of_endo {x} g := ComponentTransport.isIso_of_mem_normalizer g
    ((mem_normalizer_iff_forall_conj_mem (OrbitComponent.isClosed_sub x)).2 g.2.1)

omit [CompactSpace G] in
/-- The morphisms of `Q₀(G, X)` are the images of the morphisms of `Tr₀(G, X)`. -/
theorem ComponentQuotient.exists_map_eq {x y : ComponentTransport G X}
    (φ : ComponentQuotient.ofComponentTransport.obj x ⟶
      ComponentQuotient.ofComponentTransport.obj y) :
    ∃ g : x ⟶ y, ComponentQuotient.ofComponentTransport.map g = φ := by
  obtain ⟨φ, g, hg⟩ := φ
  exact ⟨g, Subtype.ext (MonoidHom.ext fun h => Subtype.ext (hg h).symm)⟩

/-- `Q₀(G, X)` is an EI-category for a compact group `G`. -/
instance isEICategory_componentQuotient : IsEICategory (ComponentQuotient G X) where
  isIso_of_endo {x} φ := by
    obtain ⟨g, rfl⟩ := ComponentQuotient.exists_map_eq
      (x := (show ComponentTransport G X from x)) (y := (show ComponentTransport G X from x)) φ
    have : IsIso g := IsEICategory.isIso_of_endo g
    exact Functor.map_isIso ComponentQuotient.ofComponentTransport g

end EI

/-! ### The order for `π₀(G, X)` -/

section Components

variable [ContinuousSMul G X]

/-- **The order for `π₀(G, X)`**: for `G`-maps `x : G/H → X` and `y : G/K → X`, let `c` be the path
component of `x(eH)` in `X^H` and `d` the path component of `y(eK)` in `X^K`. There is a morphism
`[x] → [y]` in `π₀(G, X)` if and only if there is `g ∈ G` with `g H g⁻¹ ⊆ K` and `g⁻¹ d ⊆ c`. -/
theorem OrbitComponent.nonempty_hom_mk_iff {H K : Subgroup G} (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (x : EquivariantMap G (G ⧸ H) X) (y : EquivariantMap G (G ⧸ K) X) :
    Nonempty ((⟨H, hH, EquivariantHomotopyClasses.mk x⟩ : OrbitComponent G X) ⟶
      ⟨K, hK, EquivariantHomotopyClasses.mk y⟩) ↔
    ∃ g : G, (∀ h ∈ H, g * h * g⁻¹ ∈ K) ∧ ∀ b : {a : X // ∀ k ∈ K, k • a = a},
      Joined b (fixedPointEquiv K y) →
        ∃ a : {a : X // ∀ h ∈ H, h • a = a}, (a : X) = g⁻¹ • (b : X) ∧
          Joined a (fixedPointEquiv H x) := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨g, hg, rfl⟩ := exists_eq_homogeneousMap σ
    refine ⟨g, hg, fun b hb => ?_⟩
    let m : {a : X // ∀ k ∈ K, k • a = a} → {a : X // ∀ h ∈ H, h • a = a} := fun b =>
      ⟨g⁻¹ • (b : X), fun h hh => by
        have h1 := b.2 _ (hg h hh)
        rw [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul] at h1
        exact h1⟩
    have hm : Continuous m := (continuous_subtype_val.const_smul g⁻¹).subtype_mk _
    refine ⟨m b, rfl, (hb.map hm).trans ?_⟩
    have h2 := (ComponentTransport.precomp_eq_iff x y g hg).1 hσ
    have h3 : fixedPointEquiv H (y.comp (homogeneousMap H K g hg)) = m (fixedPointEquiv K y) :=
      Subtype.ext (ComponentTransport.fixedPointEquiv_comp_homogeneousMap y g hg)
    exact h3 ▸ h2
  · rintro ⟨g, hg, h⟩
    obtain ⟨a, ha, hj⟩ := h (fixedPointEquiv K y) (Joined.refl _)
    refine ⟨⟨homogeneousMap H K g hg, (ComponentTransport.precomp_eq_iff x y g hg).2 ?_⟩⟩
    have h3 : fixedPointEquiv H (y.comp (homogeneousMap H K g hg)) = a :=
      Subtype.ext ((ComponentTransport.fixedPointEquiv_comp_homogeneousMap y g hg).trans ha.symm)
    exact h3 ▸ hj

end Components

/-! ### Automorphism groups -/

section Aut

/-- **Automorphisms in `Tr(G, X)`**: the automorphism group of `x : G/H → X` is the isotropy group
of the point `x(eH)` in `N(H)`. -/
def Transport.autEquiv (x : Transport G X) :
    Aut x ≃* (Subgroup.normalizer (OrbitOver.sub x : Set G) ⊓
      stabilizer G (OrbitOver.map x ((1 : G) : G ⧸ OrbitOver.sub x)) : Subgroup G) where
  toFun e := ⟨e.asIso.hom.1, (Transport.isIso_iff e.asIso.hom).1 inferInstance⟩
  invFun g :=
    have hn := conj_mem_of_mem_normalizer _ g.2.1
    let f : x ⟶ x := ⟨g, hn,
      (OrbitOver.comp_homogeneousMap_eq_iff (G := G) (X := X) x g hn).2 g.2.2⟩
    .of (@asIso _ _ _ _ f ((Transport.isIso_iff f).2 g.2))
  left_inv _ := Aut.ext (Iso.ext rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The subgroup of `N(H)` of the elements `g` which preserve the component of `x(eH)` in `X^H`:
those `g` which define an endomorphism in `Tr₀(G, X)` of the object `x`. -/
def ComponentTransport.componentStabilizer (x : ComponentTransport G X) : Subgroup G where
  carrier := {g | ∃ hg : g ∈ Subgroup.normalizer (OrbitComponent.sub x : Set G),
    EquivariantHomotopyClasses.precomp (homogeneousMap _ _ g (conj_mem_of_mem_normalizer _ hg))
      (OrbitComponent.cls x) = OrbitComponent.cls x}
  one_mem' := ⟨one_mem _, (𝟙 x : x ⟶ x).2.2⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    let f : x ⟶ x := ⟨a, conj_mem_of_mem_normalizer _ ha, ha'⟩
    let g : x ⟶ x := ⟨b, conj_mem_of_mem_normalizer _ hb, hb'⟩
    exact ⟨mul_mem ha hb, (g ≫ f).2.2⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    let f : x ⟶ x := ⟨a, conj_mem_of_mem_normalizer _ ha, ha'⟩
    have := ComponentTransport.isIso_of_mem_normalizer f ha
    have h1 : (inv f).1 = a⁻¹ :=
      eq_inv_of_mul_eq_one_left (congrArg Subtype.val (IsIso.hom_inv_id f))
    refine ⟨inv_mem ha, ?_⟩
    have h2 := (inv f).2.2
    simpa only [h1] using h2

/-- **Automorphisms in `Tr₀(G, X)`**: the automorphism group of `(H, c)` consists of the elements of
`N(H)` which preserve the component `c` of `X^H`. -/
def ComponentTransport.autEquiv (x : ComponentTransport G X) :
    Aut x ≃* ComponentTransport.componentStabilizer x where
  toFun e := ⟨e.asIso.hom.1, by
    have h1 : e.asIso.inv.1 * e.asIso.hom.1 = 1 := congrArg Subtype.val e.asIso.hom_inv_id
    have h2 : e.asIso.inv.1 = e.asIso.hom.1⁻¹ := eq_inv_of_mul_eq_one_left h1
    refine ⟨Subgroup.mem_normalizer_iff.2 fun h => ⟨e.asIso.hom.2.1 h, fun hh => ?_⟩,
      e.asIso.hom.2.2⟩
    have h3 := e.asIso.inv.2.1 _ hh
    rw [h2] at h3
    simpa [mul_assoc] using h3⟩
  invFun g :=
    let f : x ⟶ x := ⟨g, conj_mem_of_mem_normalizer _ g.2.choose, g.2.choose_spec⟩
    .of (@asIso _ _ _ _ f (ComponentTransport.isIso_of_mem_normalizer f g.2.choose))
  left_inv _ := Aut.ext (Iso.ext rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem ComponentTransport.autEquiv_apply (x : ComponentTransport G X) (e : Aut x) :
    (ComponentTransport.autEquiv x e : G) = e.asIso.hom.1 := rfl

/-- For `x : G/H → X`, an element `g ∈ N(H)` preserves the component of `x(eH)` in `X^H` if and only
if `g x(eH)` lies in this component. -/
theorem ComponentTransport.mem_componentStabilizer_iff [ContinuousSMul G X] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (x : EquivariantMap G (G ⧸ H) X) (g : G) :
    g ∈ ComponentTransport.componentStabilizer (G := G) (X := X)
      (⟨H, hH, EquivariantHomotopyClasses.mk x⟩ : OrbitComponent G X) ↔
    g ∈ Subgroup.normalizer (H : Set G) ∧ ∃ a : {a : X // ∀ h ∈ H, h • a = a},
      (a : X) = g • x ((1 : G) : G ⧸ H) ∧ Joined a (fixedPointEquiv H x) := by
  rw [← inv_mem_iff]
  constructor
  · rintro ⟨hg, h⟩
    refine ⟨inv_mem_iff.1 hg, _, ?_, (ComponentTransport.precomp_eq_iff x x g⁻¹
      (conj_mem_of_mem_normalizer _ hg)).1 h⟩
    rw [ComponentTransport.fixedPointEquiv_comp_homogeneousMap, inv_inv]
  · rintro ⟨hg, a, ha, h⟩
    refine ⟨inv_mem hg, (ComponentTransport.precomp_eq_iff x x g⁻¹
      (conj_mem_of_mem_normalizer _ (inv_mem hg))).2 ?_⟩
    have h1 : fixedPointEquiv H (x.comp (homogeneousMap H H g⁻¹
        (conj_mem_of_mem_normalizer _ (inv_mem hg)))) = a := by
      refine Subtype.ext ?_
      rw [ComponentTransport.fixedPointEquiv_comp_homogeneousMap, inv_inv, ha]
    exact h1 ▸ h

/-- The homomorphism `Aut_{Tr₀}(H, c) → Aut_{Q₀}(H, c)`. -/
def ComponentQuotient.autHom (x : ComponentTransport G X) :
    ComponentTransport.componentStabilizer x →*
      Aut (ComponentQuotient.ofComponentTransport.obj x) :=
  (ComponentQuotient.ofComponentTransport.mapAut x).comp
    (ComponentTransport.autEquiv x).symm.toMonoidHom

theorem ComponentQuotient.autHom_surjective (x : ComponentTransport G X) :
    Function.Surjective (ComponentQuotient.autHom x) := by
  intro e
  obtain ⟨g, hg⟩ := ComponentQuotient.exists_map_eq e.asIso.hom
  obtain ⟨g', hg'⟩ := ComponentQuotient.exists_map_eq e.asIso.inv
  have hn : g.1 ∈ Subgroup.normalizer (OrbitComponent.sub x : Set G) := by
    refine Subgroup.mem_normalizer_iff.2 fun h => ⟨g.2.1 h, fun hh => ?_⟩
    have h1 : ∀ k : OrbitComponent.sub x, g.1 * (g'.1 * k * g'.1⁻¹) * g.1⁻¹ = k := by
      intro k
      have h2 : ComponentQuotient.ofComponentTransport.map g' ≫
          ComponentQuotient.ofComponentTransport.map g = 𝟙 _ := by
        rw [hg, hg', e.asIso.inv_hom_id]
      exact congrArg (fun φ : ComponentQuotient.ofComponentTransport.obj x ⟶
        ComponentQuotient.ofComponentTransport.obj x =>
          ((φ.1 k : OrbitComponent.sub x) : G)) h2
    have h3 := h1 ⟨_, hh⟩
    have h4 : g'.1 * (g.1 * h * g.1⁻¹) * g'.1⁻¹ = h := by
      have := congrArg (fun t => g.1⁻¹ * t * g.1) h3
      simpa [mul_assoc] using this
    exact h4 ▸ g'.2.1 _ hh
  refine ⟨⟨g.1, hn, g.2.2⟩, Aut.ext (Iso.ext hg)⟩

theorem ComponentQuotient.mem_ker_autHom (x : ComponentTransport G X)
    (g : ComponentTransport.componentStabilizer x) :
    g ∈ (ComponentQuotient.autHom x).ker ↔
      (g : G) ∈ Subgroup.centralizer (OrbitComponent.sub x : Set G) := by
  have h1 : g ∈ (ComponentQuotient.autHom x).ker ↔
      ∀ h ∈ OrbitComponent.sub x, (g : G) * h * (g : G)⁻¹ = (1 : G) * h * (1 : G)⁻¹ := by
    rw [MonoidHom.mem_ker]
    constructor
    · intro h k hk
      have h2 := congrArg (fun e : Aut (ComponentQuotient.ofComponentTransport.obj x) =>
        ((e.asIso.hom.1 ⟨k, hk⟩ : OrbitComponent.sub x) : G)) h
      refine h2.trans ?_
      rw [one_mul, inv_one, mul_one]
      rfl
    · intro h
      refine Aut.ext (Iso.ext (Subtype.ext (MonoidHom.ext fun k : OrbitComponent.sub x =>
        Subtype.ext ((h k k.2).trans ?_))))
      rw [one_mul, inv_one, mul_one]
      rfl
  rw [h1, conj_eq_conj_iff, inv_one, one_mul]

/-- The elements which centralize `H` form a normal subgroup of the group of the elements of `N(H)`
which preserve `c`. -/
instance ComponentQuotient.normal_centralizer (x : ComponentTransport G X) :
    ((Subgroup.centralizer (OrbitComponent.sub x : Set G)).subgroupOf
      (ComponentTransport.componentStabilizer x)).Normal := by
  have h : (Subgroup.centralizer (OrbitComponent.sub x : Set G)).subgroupOf
      (ComponentTransport.componentStabilizer x) = (ComponentQuotient.autHom x).ker :=
    Subgroup.ext fun g => (ComponentQuotient.mem_ker_autHom x g).symm
  rw [h]
  infer_instance

/-- **Automorphisms in `Q₀(G, X)`**: the automorphism group of `(H, c)` is the quotient of the group
of the elements of `N(H)` which preserve `c` by its intersection with the centralizer of `H`. -/
def ComponentQuotient.autEquiv (x : ComponentTransport G X) :
    ComponentTransport.componentStabilizer x ⧸
      (Subgroup.centralizer (OrbitComponent.sub x : Set G)).subgroupOf
        (ComponentTransport.componentStabilizer x) ≃*
      Aut (ComponentQuotient.ofComponentTransport.obj x) :=
  have h : (Subgroup.centralizer (OrbitComponent.sub x : Set G)).subgroupOf
      (ComponentTransport.componentStabilizer x) = (ComponentQuotient.autHom x).ker :=
    Subgroup.ext fun g => (ComponentQuotient.mem_ker_autHom x g).symm
  (QuotientGroup.quotientMulEquivOfEq h).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (ComponentQuotient.autHom_surjective x))

end Aut

end TopComb
