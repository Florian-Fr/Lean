module

public import TopComb.Cech.OrbitCylinderAction

/-!
# The quotient of the mapping cylinder of an orbit map by a subgroup

Bredon, *Introduction to Compact Transformation Groups*, proof of Lemma III.10.4 (p. 161):
"`M_π/H` is the mapping cylinder of `X/H → X/T = X*`". For a subgroup `H` of `G`, the orbit
space of `M_π` under `H` is homeomorphic to the mapping cylinder `M_ρ` of the map
`ρ : X/H → X/G` (`TopComb.Cech.orbitCylQuotientHomeomorph`), and the homeomorphism carries
`(X ∪ M_π|E)/H` onto the face `X/H` of `M_ρ` together with the part of `M_ρ` over `E ⊆ X*`
(`TopComb.Cech.preimage_orbitCylQuotientHomeomorph`); for `E = π(X^G)` this is `X'/H`.

* `TopComb.MappingCylinder.cylMap_preimage_range_incl`,
  `TopComb.MappingCylinder.cylMap_preimage_proj_preimage`: the map of mapping cylinders of a
  square pulls the face and the parts over subsets of the base back to the same.
* `TopComb.Cech.subOrbitMap X H : C(X/H, X/G)`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory TauCeti TauCeti.MappingCylinder Pointwise unitInterval

universe u v

namespace TopComb

namespace MappingCylinder

variable {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] {f : C(X, Y)} {g : C(X', Y')}

/-- The face of `M_g` pulls back to the face of `M_f` under the map of a square. -/
theorem cylMap_preimage_range_incl (a : C(X, X')) (b : C(Y, Y')) (h : ∀ x, g (a x) = b (f x)) :
    cylMap a b h ⁻¹' range (incl g) = range (incl f) := by
  ext m
  induction m using ind with
  | cyl q =>
    obtain ⟨s, x⟩ := q
    rw [mem_preimage, cylMap_mkCyl, mkCyl_mem_range_incl_iff, mkCyl_mem_range_incl_iff]
  | base y =>
    rw [mem_preimage, cylMap_mkBase]
    exact iff_of_false (mkBase_notMem_range_incl _) (mkBase_notMem_range_incl _)

/-- The part of `M_g` over `E` pulls back to the part of `M_f` over `b⁻¹(E)`. -/
theorem cylMap_preimage_proj_preimage (a : C(X, X')) (b : C(Y, Y')) (h : ∀ x, g (a x) = b (f x))
    (E : Set Y') : cylMap a b h ⁻¹' (proj g ⁻¹' E) = proj f ⁻¹' (b ⁻¹' E) := by
  ext m
  rw [mem_preimage, mem_preimage, proj_cylMap]
  rfl

theorem cylMap_preimage_bottom_union (a : C(X, X')) (b : C(Y, Y')) (h : ∀ x, g (a x) = b (f x))
    (E : Set Y') :
    cylMap a b h ⁻¹' (range (incl g) ∪ proj g ⁻¹' E) = range (incl f) ∪ proj f ⁻¹' (b ⁻¹' E) := by
  rw [preimage_union, cylMap_preimage_range_incl, cylMap_preimage_proj_preimage]

end MappingCylinder

namespace Cech

open TopComb.MappingCylinder

section Quotient

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (H : Subgroup G)

variable (X) in
/-- **The map `ρ : X/H → X/G`** induced by the identity of `X`. -/
def subOrbitMap : C(orbitRel.Quotient H X, orbitRel.Quotient G X) :=
  ⟨Quotient.lift (fun x => orbitMk G X x) fun a b hab => by
      obtain ⟨h, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
      exact orbitMk_smul (h : G) b,
    (orbitMk G X).continuous.quotient_lift _⟩

omit [ContinuousConstSMul G X] in
theorem subOrbitMap_orbitMk (x : X) :
    subOrbitMap X H (orbitMk H X x) = ContinuousMap.id _ (orbitMk G X x) :=
  rfl

/-- `[t, x] ↦ [t, Hx]`, from `M_π` to the mapping cylinder `M_ρ` of `ρ : X/H → X/G`. -/
def orbitCylToSub : C(OrbitCyl G X, MappingCylinder (subOrbitMap X H)) :=
  cylMap (orbitMk H X) (ContinuousMap.id _) (subOrbitMap_orbitMk H)

omit [ContinuousConstSMul G X] in
theorem orbitCylToSub_mkCyl (q : I × X) :
    orbitCylToSub H (mkCyl _ q) = mkCyl _ (q.1, orbitMk H X q.2) :=
  cylMap_mkCyl _ _ _ q

omit [ContinuousConstSMul G X] in
theorem orbitCylToSub_mkBase (y : orbitRel.Quotient G X) :
    orbitCylToSub H (mkBase _ y) = mkBase _ y :=
  cylMap_mkBase _ _ _ y

theorem orbitCylToSub_smul (h : H) (m : OrbitCyl G X) :
    orbitCylToSub H (h • m) = orbitCylToSub H m := by
  induction m using ind with
  | cyl q =>
    obtain ⟨t, x⟩ := q
    show orbitCylToSub H ((h : G) • mkCyl _ (t, x)) = _
    rw [orbitCyl_smul_mkCyl, orbitCylToSub_mkCyl, orbitCylToSub_mkCyl]
    exact congrArg (fun ξ => mkCyl (subOrbitMap X H) (t, ξ)) (orbitMk_smul h x)
  | base y =>
    show orbitCylToSub H ((h : G) • mkBase _ y) = _
    rw [orbitCyl_smul_mkBase]

/-- `M_π/H → M_ρ`. -/
def orbitCylQuotToSub :
    C(orbitRel.Quotient H (OrbitCyl G X), MappingCylinder (subOrbitMap X H)) :=
  ⟨Quotient.lift (orbitCylToSub H) fun a b hab => by
      obtain ⟨h, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
      exact orbitCylToSub_smul H h b,
    (orbitCylToSub H).continuous.quotient_lift _⟩

theorem orbitCylQuotToSub_mk (m : OrbitCyl G X) :
    orbitCylQuotToSub H (orbitMk H _ m) = orbitCylToSub H m :=
  rfl

theorem isQuotientMap_prodMap_orbitMk :
    IsQuotientMap ((ContinuousMap.id I).prodMap (orbitMk H X)) :=
  (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_quotientMk).isQuotientMap

theorem factorsThrough_orbitCylQuot :
    Function.FactorsThrough ((orbitMk H (OrbitCyl G X)).comp (mkCyl (orbitMk G X)))
      ((ContinuousMap.id I).prodMap (orbitMk H X)) := by
  rintro ⟨t, x⟩ ⟨s, y⟩ he
  obtain ⟨rfl, hxy⟩ := Prod.ext_iff.1 he
  obtain ⟨h, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hxy.symm))
  show orbitMk H _ (mkCyl _ (t, x)) = orbitMk H _ (mkCyl _ (t, (h : G) • x))
  rw [← orbitCyl_smul_mkCyl (h : G) (t, x)]
  exact (orbitMk_smul h _).symm

/-- `[t, Hx] ↦ H[t, x]` on the cylinder of `M_ρ`. -/
def subCylToQuot : C(I × orbitRel.Quotient H X, orbitRel.Quotient H (OrbitCyl G X)) :=
  (isQuotientMap_prodMap_orbitMk (X := X) H).lift
    ((orbitMk H (OrbitCyl G X)).comp (mkCyl (orbitMk G X))) (factorsThrough_orbitCylQuot (X := X) H)

theorem subCylToQuot_mk (t : I) (x : X) :
    subCylToQuot H (t, orbitMk H X x) = orbitMk H _ (mkCyl (orbitMk G X) (t, x)) :=
  DFunLike.congr_fun ((isQuotientMap_prodMap_orbitMk (X := X) H).lift_comp
    ((orbitMk H (OrbitCyl G X)).comp (mkCyl (orbitMk G X)))
    (factorsThrough_orbitCylQuot (X := X) H)) (t, x)

theorem subCylToQuot_one (ξ : orbitRel.Quotient H X) :
    subCylToQuot H (1, ξ) =
      ((orbitMk H (OrbitCyl G X)).comp (mkBase (orbitMk G X))) (subOrbitMap X H ξ) := by
  induction ξ using Quotient.inductionOn with
  | h x =>
    show subCylToQuot H (1, orbitMk H X x) = _
    rw [subCylToQuot_mk, mkCyl_one]
    rfl

/-- `M_ρ → M_π/H`. -/
def subToOrbitCylQuot :
    C(MappingCylinder (subOrbitMap X H), orbitRel.Quotient H (OrbitCyl G X)) :=
  lift (subCylToQuot H) ((orbitMk H (OrbitCyl G X)).comp (mkBase (orbitMk G X)))
    (subCylToQuot_one H)

/-- **`M_π/H` is the mapping cylinder of `X/H → X*`** (Bredon, p. 161), by `H[t, x] ↦ [t, Hx]`
and the identity of the base. -/
def orbitCylQuotientHomeomorph :
    orbitRel.Quotient H (OrbitCyl G X) ≃ₜ MappingCylinder (subOrbitMap X H) where
  toFun := orbitCylQuotToSub H
  invFun := subToOrbitCylQuot H
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h m =>
      show subToOrbitCylQuot H (orbitCylToSub H m) = orbitMk H _ m
      induction m using ind with
      | cyl q =>
        obtain ⟨t, x⟩ := q
        rw [orbitCylToSub_mkCyl]
        exact (lift_mkCyl _ (t, orbitMk H X x)).trans (subCylToQuot_mk H t x)
      | base y =>
        rw [orbitCylToSub_mkBase]
        exact lift_mkBase _ y
  right_inv m := by
    induction m using ind with
    | cyl q =>
      obtain ⟨t, ξ⟩ := q
      induction ξ using Quotient.inductionOn with
      | h x =>
        show orbitCylQuotToSub H (subToOrbitCylQuot H (mkCyl _ (t, orbitMk H X x))) = _
        rw [show subToOrbitCylQuot H (mkCyl _ (t, orbitMk H X x)) =
          orbitMk H _ (mkCyl (orbitMk G X) (t, x)) from
            (lift_mkCyl _ (t, orbitMk H X x)).trans (subCylToQuot_mk H t x),
          orbitCylQuotToSub_mk, orbitCylToSub_mkCyl]
        rfl
    | base y =>
      show orbitCylQuotToSub H (subToOrbitCylQuot H (mkBase _ y)) = _
      rw [show subToOrbitCylQuot H (mkBase _ y) = orbitMk H _ (mkBase (orbitMk G X) y) from
          lift_mkBase _ y, orbitCylQuotToSub_mk, orbitCylToSub_mkBase]
  continuous_toFun := (orbitCylQuotToSub H).continuous
  continuous_invFun := (subToOrbitCylQuot H).continuous

theorem orbitCylQuotientHomeomorph_mk (m : OrbitCyl G X) :
    orbitCylQuotientHomeomorph H (orbitMk H _ m) = orbitCylToSub H m :=
  rfl

/-- **The sets `(X ∪ M_π|E)/H`** (Bredon, p. 161, `X'/H`): under `M_π/H ≅ M_ρ`, the image of the
face `X` together with the part of `M_π` over `E ⊆ X*` is the face `X/H` of `M_ρ` together with
the part of `M_ρ` over `E`. For `E = π(X^G)` the set is `X'`
(`TopComb.Cech.orbitCylAug_eq_bottom_union`), and for `E = π(X^G) ∪ π(A)` it is `X' ∪ M_A`. -/
theorem preimage_orbitCylQuotientHomeomorph (E : Set (orbitRel.Quotient G X)) :
    orbitCylQuotientHomeomorph H ⁻¹'
        (range (incl (subOrbitMap X H)) ∪ proj (subOrbitMap X H) ⁻¹' E) =
      orbitMk H (OrbitCyl G X) '' (orbitCylBottom G X ∪ proj (orbitMk G X) ⁻¹' E) := by
  have hinv : ∀ h : H, h • (orbitCylBottom G X ∪ proj (orbitMk G X) ⁻¹' E) ⊆
      orbitCylBottom G X ∪ proj (orbitMk G X) ⁻¹' E := by
    rintro h _ ⟨m, hm | hm, rfl⟩
    · obtain ⟨x, rfl⟩ := hm
      show (h : G) • incl _ x ∈ _
      rw [orbitCyl_smul_incl]
      exact Or.inl ⟨_, rfl⟩
    · show (h : G) • m ∈ _
      refine Or.inr ?_
      rw [mem_preimage, proj_orbitCyl_smul]
      exact hm
  ext q
  induction q using Quotient.inductionOn with
  | h m =>
    show orbitCylToSub H m ∈ range (incl (subOrbitMap X H)) ∪ proj (subOrbitMap X H) ⁻¹' E ↔
      orbitMk H (OrbitCyl G X) m ∈
        orbitMk H (OrbitCyl G X) '' (orbitCylBottom G X ∪ proj (orbitMk G X) ⁻¹' E)
    rw [← mem_preimage (f := orbitCylToSub H), orbitCylToSub, cylMap_preimage_bottom_union,
      ← mem_preimage (f := orbitMk H (OrbitCyl G X)), orbitMk_preimage_image hinv]
    rfl

omit [ContinuousConstSMul G X] in
/-- `X' = X ∪ M_π|π(X^G)`. -/
theorem orbitCylAug_eq_bottom_union :
    orbitCylAug G X =
      orbitCylBottom G X ∪ proj (orbitMk G X) ⁻¹' (orbitMk G X '' fixedPoints G X) := by
  rw [orbitCylAug, orbitCylFixed, orbitCylOver_eq_preimage smul_fixedPoints_subset]

end Quotient

end Cech

end TopComb
