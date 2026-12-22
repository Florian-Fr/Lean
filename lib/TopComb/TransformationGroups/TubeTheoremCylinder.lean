module

public import TopComb.Cech.MappingCylinder
public import TopComb.TransformationGroups.SectionNaturality
public import TopComb.TransformationGroups.AssociatedBundle

/-!
# Mapping cylinders and balanced products

Let a group `S` act on spaces `X₀`, `Y₀`, `P`, and let `f : X₀ → Y₀` be an `S`-equivariant map.
Suppose that `S` acts on the mapping cylinder `M_f` preserving its structure:
`s [t, x] = [t, s x]` and `s y = s y` on the base. Then the mapping cylinder of the map
`f ×_S P : X₀ ×_S P → Y₀ ×_S P`, `[x, p] ↦ [f x, p]`, is homeomorphic to `M_f ×_S P` by
`[t, [x, p]] ↦ [[t, x], p]` and `[y, p] ↦ [y, p]`, provided `X₀` and `Y₀` are compact Hausdorff
spaces (`TopComb.balancedCylinderHomeomorph`). This is the last part of the Tube Theorem of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Theorem
V.4.2 (pp. 242–244): `M_π ×_S X ≅ M_{π ×_S X}` over `I × B`.

**Proof.** The map is continuous since `[0, 1]` is locally compact, so that
`[0, 1] × (X₀ ×_S P)` carries the quotient topology of `[0, 1] × X₀ × P`. For its inverse, the
map `((I × X₀) ⊕ Y₀) × P → M_f × P` is a closed map (the product of a proper map, a map from a
compact space to a Hausdorff space, with the identity), hence a quotient map: `M_f × P` carries
the quotient topology, and so does `M_f ×_S P`.

* `TopComb.balancedProductMapLeft`: the map `f ×_S P`;
* `TopComb.balancedCylinderHomeomorph`, with `_mkCyl`, `_mkBase`, `_symm_mk_mkCyl`,
  `_symm_mk_mkBase`;
* `TopComb.balancedCylinderHomeomorph_smul`: equivariance for actions of a second group `G`
  commuting with `S`, acting on the mapping cylinders in the same way.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti TauCeti.MappingCylinder unitInterval

namespace TopComb

section BalancedCylinder

variable {S : Type*} [Group S] {X₀ Y₀ P : Type*} [TopologicalSpace X₀] [TopologicalSpace Y₀]
  [TopologicalSpace P] [MulAction S X₀] [MulAction S Y₀] [MulAction S P]
  {f : C(X₀, Y₀)} (hf : ∀ (s : S) x, f (s • x) = s • f x)

variable (P) in
/-- **The map `f ×_S P`**: `[x, p] ↦ [f x, p]`. -/
def balancedProductMapLeft : C(BalancedProduct S X₀ P, BalancedProduct S Y₀ P) where
  toFun := balancedProductMap f hf id fun _ _ => rfl
  continuous_toFun := continuous_balancedProductMap hf _ f.continuous continuous_id

@[simp]
theorem balancedProductMapLeft_mk (x : X₀) (p : P) :
    balancedProductMapLeft P hf (BalancedProduct.mk S x p) = BalancedProduct.mk S (f x) p :=
  rfl

/-- The inverse at a fixed point `p`: `[t, x] ↦ [t, [x, p]]`, `y ↦ [y, p]`. -/
def balancedCylinderInvAt (p : P) :
    C(MappingCylinder f, MappingCylinder (balancedProductMapLeft P hf)) :=
  lift ((mkCyl (balancedProductMapLeft P hf)).comp
      ⟨fun q : I × X₀ => (q.1, BalancedProduct.mk S q.2 p), continuous_fst.prodMk
        (continuous_quotient_mk'.comp (continuous_snd.prodMk continuous_const))⟩)
    ((mkBase (balancedProductMapLeft P hf)).comp
      ⟨fun y : Y₀ => BalancedProduct.mk S y p,
        continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)⟩)
    fun x => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, mkCyl_one]
      rfl

theorem balancedCylinderInvAt_mkCyl (p : P) (q : I × X₀) :
    balancedCylinderInvAt hf p (mkCyl f q) =
      mkCyl (balancedProductMapLeft P hf) (q.1, BalancedProduct.mk S q.2 p) :=
  lift_mkCyl _ _

theorem balancedCylinderInvAt_mkBase (p : P) (y : Y₀) :
    balancedCylinderInvAt hf p (mkBase f y) =
      mkBase (balancedProductMapLeft P hf) (BalancedProduct.mk S y p) :=
  lift_mkBase _ _

/-- The quotient map `((I × X₀) ⊕ Y₀) × P → M_f × P`, for compact Hausdorff `X₀`, `Y₀`. -/
theorem isQuotientMap_sumElim_prodMap [CompactSpace X₀] [CompactSpace Y₀] [T2Space X₀]
    [T2Space Y₀] :
    IsQuotientMap (Prod.map (Sum.elim (mkCyl f) (mkBase f)) (id : P → P)) := by
  have hq := isQuotientMap_sumElim_mkCyl_mkBase (f := f)
  have hp : IsProperMap (Sum.elim (mkCyl f) (mkBase f)) := hq.continuous.isProperMap
  exact (hp.prodMap isProperMap_id).isClosedMap.isQuotientMap
    (hq.continuous.prodMap continuous_id) (hq.surjective.prodMap surjective_id)

theorem continuous_balancedCylinderInv [CompactSpace X₀] [CompactSpace Y₀] [T2Space X₀]
    [T2Space Y₀] :
    Continuous fun q : MappingCylinder f × P => balancedCylinderInvAt hf q.2 q.1 := by
  rw [isQuotientMap_sumElim_prodMap.continuous_iff]
  have h : ((fun q : MappingCylinder f × P => balancedCylinderInvAt hf q.2 q.1) ∘
      Prod.map (Sum.elim (mkCyl f) (mkBase f)) id) =
      Sum.elim (fun q : (I × X₀) × P =>
          mkCyl (balancedProductMapLeft P hf) (q.1.1, BalancedProduct.mk S q.1.2 q.2))
        (fun q : Y₀ × P => mkBase (balancedProductMapLeft P hf) (BalancedProduct.mk S q.1 q.2)) ∘
        Homeomorph.sumProdDistrib := by
    funext ⟨a, p⟩
    cases a with
    | inl q => exact balancedCylinderInvAt_mkCyl hf p q
    | inr y => exact balancedCylinderInvAt_mkBase hf p y
  rw [h]
  refine Continuous.comp ?_ Homeomorph.sumProdDistrib.continuous
  refine Continuous.sumElim ?_ ?_
  · exact (mkCyl _).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_quotient_mk'.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  · exact (mkBase _).continuous.comp continuous_quotient_mk'

variable [MulAction S (MappingCylinder f)]
  (hcyl : ∀ (s : S) (q : I × X₀), s • mkCyl f q = mkCyl f (q.1, s • q.2))
  (hbase : ∀ (s : S) (y : Y₀), s • mkBase f y = mkBase f (s • y))

/-- The map `[x, p] ↦ [[t, x], p]` at a fixed level `t`. -/
def balancedLevel (t : I) : BalancedProduct S X₀ P → BalancedProduct S (MappingCylinder f) P :=
  balancedProductMap (fun x => mkCyl f (t, x)) (fun s x => (hcyl s (t, x)).symm) id
    fun _ _ => rfl

/-- The map `[y, p] ↦ [[y], p]` on the base. -/
def balancedBase : C(BalancedProduct S Y₀ P, BalancedProduct S (MappingCylinder f) P) where
  toFun := balancedProductMap (mkBase f) (fun s y => (hbase s y).symm) id fun _ _ => rfl
  continuous_toFun := continuous_balancedProductMap _ _ (mkBase f).continuous continuous_id

/-- The cylinder part `(t, [x, p]) ↦ [[t, x], p]`. -/
def balancedCylPart : C(I × BalancedProduct S X₀ P, BalancedProduct S (MappingCylinder f) P) where
  toFun q := balancedLevel hcyl q.1 q.2
  continuous_toFun := by
    refine (isQuotientMap_quotient_mk' (s := orbitRel S (X₀ × P))).continuous_lift_prod_right
      (g := fun q : I × BalancedProduct S X₀ P => balancedLevel hcyl q.1 q.2) ?_
    exact continuous_quotient_mk'.comp
      (((mkCyl f).continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))

/-- The forward map `M_{f ×_S P} → M_f ×_S P`. -/
def balancedCylinderMap :
    C(MappingCylinder (balancedProductMapLeft P hf), BalancedProduct S (MappingCylinder f) P) :=
  lift (balancedCylPart hcyl) (balancedBase hbase) fun z => by
    induction z using Quotient.inductionOn with
    | h q =>
      show BalancedProduct.mk S (mkCyl f (1, q.1)) q.2 = BalancedProduct.mk S (mkBase f (f q.1)) q.2
      rw [mkCyl_one]

theorem balancedCylinderMap_mkCyl (t : I) (x : X₀) (p : P) :
    balancedCylinderMap hf hcyl hbase
        (mkCyl (balancedProductMapLeft P hf) (t, BalancedProduct.mk S x p)) =
      BalancedProduct.mk S (mkCyl f (t, x)) p :=
  lift_mkCyl _ _

theorem balancedCylinderMap_mkBase (y : Y₀) (p : P) :
    balancedCylinderMap hf hcyl hbase
        (mkBase (balancedProductMapLeft P hf) (BalancedProduct.mk S y p)) =
      BalancedProduct.mk S (mkBase f y) p :=
  lift_mkBase _ _

include hcyl hbase in
theorem balancedCylinderInvAt_smul (s : S) (p : P) (m : MappingCylinder f) :
    balancedCylinderInvAt hf (s • p) (s • m) = balancedCylinderInvAt hf p m := by
  induction m using ind with
  | cyl q =>
    rw [hcyl, balancedCylinderInvAt_mkCyl, balancedCylinderInvAt_mkCyl]
    exact congrArg (fun z => mkCyl (balancedProductMapLeft P hf) (q.1, z))
      ((BalancedProduct.mk_smul_left s q.2 (s • p)).trans (by rw [inv_smul_smul]))
  | base y =>
    rw [hbase, balancedCylinderInvAt_mkBase, balancedCylinderInvAt_mkBase]
    exact congrArg (mkBase (balancedProductMapLeft P hf))
      ((BalancedProduct.mk_smul_left s y (s • p)).trans (by rw [inv_smul_smul]))

include hcyl hbase in
/-- The inverse map `M_f ×_S P → M_{f ×_S P}`. -/
def balancedCylinderInv [CompactSpace X₀] [CompactSpace Y₀] [T2Space X₀] [T2Space Y₀] :
    C(BalancedProduct S (MappingCylinder f) P, MappingCylinder (balancedProductMapLeft P hf)) where
  toFun := Quotient.lift (fun q => balancedCylinderInvAt hf q.2 q.1) fun a b ⟨s, hs⟩ => by
    rw [← hs]
    exact balancedCylinderInvAt_smul hf hcyl hbase s b.2 b.1
  continuous_toFun :=
    continuous_quot_lift _ (continuous_balancedCylinderInv hf)

/-- **The mapping cylinder of `f ×_S P`** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Theorem V.4.2, p. 244). For compact Hausdorff `X₀`, `Y₀` and an action of `S`
on `M_f` given by `s [t, x] = [t, s x]` and `s y = s y`, the map `[t, [x, p]] ↦ [[t, x], p]`,
`[y, p] ↦ [y, p]` is a homeomorphism `M_{f ×_S P} ≅ M_f ×_S P`. -/
def balancedCylinderHomeomorph [CompactSpace X₀] [CompactSpace Y₀] [T2Space X₀] [T2Space Y₀] :
    MappingCylinder (balancedProductMapLeft P hf) ≃ₜ BalancedProduct S (MappingCylinder f) P where
  toFun := balancedCylinderMap hf hcyl hbase
  invFun := balancedCylinderInv hf hcyl hbase
  left_inv m := by
    induction m using ind with
    | cyl q =>
      obtain ⟨t, z⟩ := q
      induction z using Quotient.inductionOn with
      | h xp =>
        rw [balancedCylinderMap_mkCyl hf hcyl hbase t xp.1 xp.2]
        exact balancedCylinderInvAt_mkCyl hf xp.2 (t, xp.1)
    | base z =>
      induction z using Quotient.inductionOn with
      | h yp =>
        rw [balancedCylinderMap_mkBase hf hcyl hbase yp.1 yp.2]
        exact balancedCylinderInvAt_mkBase hf yp.2 yp.1
  right_inv z := by
    induction z using Quotient.inductionOn with
    | h mp =>
      obtain ⟨m, p⟩ := mp
      show balancedCylinderMap hf hcyl hbase (balancedCylinderInvAt hf p m) =
        BalancedProduct.mk S m p
      induction m using ind with
      | cyl q => rw [balancedCylinderInvAt_mkCyl, balancedCylinderMap_mkCyl]
      | base y => rw [balancedCylinderInvAt_mkBase, balancedCylinderMap_mkBase]
  continuous_toFun := (balancedCylinderMap hf hcyl hbase).continuous
  continuous_invFun := (balancedCylinderInv hf hcyl hbase).continuous

variable [CompactSpace X₀] [CompactSpace Y₀] [T2Space X₀] [T2Space Y₀]

@[simp]
theorem balancedCylinderHomeomorph_mkCyl (t : I) (x : X₀) (p : P) :
    balancedCylinderHomeomorph hf hcyl hbase
        (mkCyl (balancedProductMapLeft P hf) (t, BalancedProduct.mk S x p)) =
      BalancedProduct.mk S (mkCyl f (t, x)) p :=
  balancedCylinderMap_mkCyl hf hcyl hbase t x p

@[simp]
theorem balancedCylinderHomeomorph_mkBase (y : Y₀) (p : P) :
    balancedCylinderHomeomorph hf hcyl hbase
        (mkBase (balancedProductMapLeft P hf) (BalancedProduct.mk S y p)) =
      BalancedProduct.mk S (mkBase f y) p :=
  balancedCylinderMap_mkBase hf hcyl hbase y p

theorem balancedCylinderHomeomorph_symm_mk_mkCyl (q : I × X₀) (p : P) :
    (balancedCylinderHomeomorph hf hcyl hbase).symm (BalancedProduct.mk S (mkCyl f q) p) =
      mkCyl (balancedProductMapLeft P hf) (q.1, BalancedProduct.mk S q.2 p) :=
  balancedCylinderInvAt_mkCyl hf p q

theorem balancedCylinderHomeomorph_symm_mk_mkBase (y : Y₀) (p : P) :
    (balancedCylinderHomeomorph hf hcyl hbase).symm (BalancedProduct.mk S (mkBase f y) p) =
      mkBase (balancedProductMapLeft P hf) (BalancedProduct.mk S y p) :=
  balancedCylinderInvAt_mkBase hf p y

/-- The height is preserved: the height of `[m, p]` is the height of `m`. -/
theorem balancedCylinderHomeomorph_height (m : MappingCylinder (balancedProductMapLeft P hf))
    {z : MappingCylinder f} {p : P}
    (hz : balancedCylinderHomeomorph hf hcyl hbase m = BalancedProduct.mk S z p) :
    TopComb.MappingCylinder.height _ m = TopComb.MappingCylinder.height f z := by
  rw [← (balancedCylinderHomeomorph hf hcyl hbase).symm_apply_apply m, hz]
  induction z using ind with
  | cyl q =>
    rw [balancedCylinderHomeomorph_symm_mk_mkCyl, TopComb.MappingCylinder.height_mkCyl,
      TopComb.MappingCylinder.height_mkCyl]
  | base y =>
    rw [balancedCylinderHomeomorph_symm_mk_mkBase, TopComb.MappingCylinder.height_mkBase,
      TopComb.MappingCylinder.height_mkBase]

/-- **The homeomorphism `M_{f ×_S P} ≅ M_f ×_S P` lies over `P/S`**: if `m ↦ [z, x]`, then the
retraction of `m` to `Y₀ ×_S P` lies over the image of `x`, for any `S`-invariant `p : P → B`. -/
theorem balancedCylinderHomeomorph_proj {B : Type*} (p : P → B)
    (hp : ∀ (s : S) x, p (s • x) = p x) (m : MappingCylinder (balancedProductMapLeft P hf))
    {z : MappingCylinder f} {x : P}
    (hz : balancedCylinderHomeomorph hf hcyl hbase m = BalancedProduct.mk S z x) :
    balancedProj S Y₀ p (proj _ m) = p x := by
  rw [← (balancedCylinderHomeomorph hf hcyl hbase).symm_apply_apply m, hz]
  induction z using ind with
  | cyl q =>
    rw [balancedCylinderHomeomorph_symm_mk_mkCyl, proj_mkCyl, balancedProductMapLeft_mk,
      balancedProj_mk hp]
  | base y =>
    rw [balancedCylinderHomeomorph_symm_mk_mkBase, proj_mkBase, balancedProj_mk hp]

/-- **Equivariance.** Let a second group `G` act on `M_{f ×_S P}` and on `M_f ×_S P`, by
`g [t, [x, p]] = [t, [g x, p]]`, `g [y, p] = [g y, p]` and `g [[t, x], p] = [[t, g x], p]`,
`g [y, p] = [g y, p]`. Then the homeomorphism `M_{f ×_S P} ≅ M_f ×_S P` is equivariant. -/
theorem balancedCylinderHomeomorph_smul {G : Type*} [SMul G X₀] [SMul G Y₀]
    [SMul G (MappingCylinder (balancedProductMapLeft P hf))]
    [SMul G (BalancedProduct S (MappingCylinder f) P)]
    (hG₁ : ∀ (g : G) (t : I) (x : X₀) (p : P),
      g • mkCyl (balancedProductMapLeft P hf) (t, BalancedProduct.mk S x p) =
        mkCyl (balancedProductMapLeft P hf) (t, BalancedProduct.mk S (g • x) p))
    (hG₂ : ∀ (g : G) (y : Y₀) (p : P),
      g • mkBase (balancedProductMapLeft P hf) (BalancedProduct.mk S y p) =
        mkBase (balancedProductMapLeft P hf) (BalancedProduct.mk S (g • y) p))
    (hG₃ : ∀ (g : G) (t : I) (x : X₀) (p : P),
      g • BalancedProduct.mk S (mkCyl f (t, x)) p = BalancedProduct.mk S (mkCyl f (t, g • x)) p)
    (hG₄ : ∀ (g : G) (y : Y₀) (p : P),
      g • BalancedProduct.mk S (mkBase f y) p = BalancedProduct.mk S (mkBase f (g • y)) p)
    (g : G) (m : MappingCylinder (balancedProductMapLeft P hf)) :
    balancedCylinderHomeomorph hf hcyl hbase (g • m) =
      g • balancedCylinderHomeomorph hf hcyl hbase m := by
  induction m using ind with
  | cyl q =>
    obtain ⟨t, z⟩ := q
    induction z using Quotient.inductionOn with
    | h xp =>
      change balancedCylinderHomeomorph hf hcyl hbase
          (g • mkCyl (balancedProductMapLeft P hf) (t, BalancedProduct.mk S xp.1 xp.2)) =
        g • balancedCylinderHomeomorph hf hcyl hbase
          (mkCyl (balancedProductMapLeft P hf) (t, BalancedProduct.mk S xp.1 xp.2))
      rw [hG₁, balancedCylinderHomeomorph_mkCyl, balancedCylinderHomeomorph_mkCyl, hG₃]
  | base z =>
    induction z using Quotient.inductionOn with
    | h yp =>
      change balancedCylinderHomeomorph hf hcyl hbase
          (g • mkBase (balancedProductMapLeft P hf) (BalancedProduct.mk S yp.1 yp.2)) =
        g • balancedCylinderHomeomorph hf hcyl hbase
          (mkBase (balancedProductMapLeft P hf) (BalancedProduct.mk S yp.1 yp.2))
      rw [hG₂, balancedCylinderHomeomorph_mkBase, balancedCylinderHomeomorph_mkBase, hG₄]

end BalancedCylinder

/-! ### Actions preserving the structure of a mapping cylinder -/

section Preserves

variable {L : Type*} [Group L] {X₀ Y₀ : Type*} [TopologicalSpace X₀] [TopologicalSpace Y₀]
  {f : C(X₀, Y₀)}

variable (L f) in
/-- **An action on `M_f` preserving the cylinder structure**: every element acts by
`[t, x] ↦ [t, u x]` and `y ↦ v y` for maps `u : X₀ → X₀`, `v : Y₀ → Y₀`. -/
def PreservesCylinder [SMul L (MappingCylinder f)] : Prop :=
  ∀ l : L, (∃ u : X₀ → X₀, ∀ q : I × X₀, l • mkCyl f q = mkCyl f (q.1, u q.2)) ∧
    ∃ v : Y₀ → Y₀, ∀ y, l • mkBase f y = mkBase f (v y)

theorem mkCyl_zero_injective : Injective fun x : X₀ => mkCyl f ((0 : I), x) := fun x x' h =>
  congrArg Prod.snd (TopComb.MappingCylinder.eq_of_mkCyl_eq (p := ((0 : I), x')) (by simp) h)

namespace PreservesCylinder

variable [MulAction L (MappingCylinder f)] (h : PreservesCylinder L f)

/-- The action on `X₀` of an action on `M_f` preserving the cylinder structure. -/
@[instance_reducible] def sourceAction : MulAction L X₀ where
  smul l := Classical.choose (h l).1
  one_smul x := mkCyl_zero_injective (f := f) (by
    have h₁ := Classical.choose_spec (h 1).1 (0, x)
    rw [one_smul] at h₁
    exact h₁.symm)
  mul_smul l l' x := mkCyl_zero_injective (f := f) (by
    have h₁ := Classical.choose_spec (h (l * l')).1 (0, x)
    have h₂ := Classical.choose_spec (h l').1 (0, x)
    have h₃ := Classical.choose_spec (h l).1 (0, Classical.choose (h l').1 x)
    rw [mul_smul, h₂, h₃] at h₁
    exact h₁.symm)

/-- The action on `Y₀` of an action on `M_f` preserving the cylinder structure. -/
@[instance_reducible] def targetAction : MulAction L Y₀ where
  smul l := Classical.choose (h l).2
  one_smul y := mkBase_injective (f := f) (by
    have h₁ := Classical.choose_spec (h 1).2 y
    rw [one_smul] at h₁
    exact h₁.symm)
  mul_smul l l' y := mkBase_injective (f := f) (by
    have h₁ := Classical.choose_spec (h (l * l')).2 y
    have h₂ := Classical.choose_spec (h l').2 y
    have h₃ := Classical.choose_spec (h l).2 (Classical.choose (h l').2 y)
    rw [mul_smul, h₂, h₃] at h₁
    exact h₁.symm)

theorem smul_mkCyl (l : L) (q : I × X₀) :
    letI := h.sourceAction
    l • mkCyl f q = mkCyl f (q.1, l • q.2) :=
  Classical.choose_spec (h l).1 q

theorem smul_mkBase (l : L) (y : Y₀) :
    letI := h.targetAction
    l • mkBase f y = mkBase f (l • y) :=
  Classical.choose_spec (h l).2 y

/-- The map `f` is equivariant for the actions on `X₀` and `Y₀`. -/
theorem map_smul (l : L) (x : X₀) :
    letI := h.sourceAction
    letI := h.targetAction
    f (l • x) = l • f x := by
  let := h.sourceAction
  let := h.targetAction
  refine mkBase_injective (f := f) ?_
  rw [← smul_mkBase h, ← mkCyl_one, ← mkCyl_one, smul_mkCyl h]

/-- If the action commutes with an action of `G` on `M_f` of the form `g [t, x] = [t, g x]`,
`g y = g y`, then so do the actions on `X₀` and `Y₀`. -/
theorem smulCommClass_source {G : Type*} [SMul G X₀] [SMul G (MappingCylinder f)]
    [SMulCommClass G L (MappingCylinder f)]
    (hG : ∀ (g : G) (q : I × X₀), g • mkCyl f q = mkCyl f (q.1, g • q.2)) :
    letI := h.sourceAction
    SMulCommClass G L X₀ := by
  let := h.sourceAction
  refine ⟨fun g l x => mkCyl_zero_injective (f := f) ?_⟩
  calc mkCyl f ((0 : I), g • l • x) = g • l • mkCyl f ((0 : I), x) := by
        rw [smul_mkCyl h, hG]
    _ = l • g • mkCyl f ((0 : I), x) := smul_comm g l _
    _ = mkCyl f ((0 : I), l • g • x) := by rw [hG, smul_mkCyl h]

theorem smulCommClass_target {G : Type*} [SMul G Y₀] [SMul G (MappingCylinder f)]
    [SMulCommClass G L (MappingCylinder f)]
    (hG : ∀ (g : G) (y : Y₀), g • mkBase f y = mkBase f (g • y)) :
    letI := h.targetAction
    SMulCommClass G L Y₀ := by
  let := h.targetAction
  refine ⟨fun g l y => mkBase_injective (f := f) ?_⟩
  calc mkBase f (g • l • y) = g • l • mkBase f y := by rw [smul_mkBase h, hG]
    _ = l • g • mkBase f y := smul_comm g l _
    _ = mkBase f (l • g • y) := by rw [hG, smul_mkBase h]

end PreservesCylinder

end Preserves

/-! ### The `G`-map `f ×_S P` -/

section Equivariant

variable {G S : Type*} [Group G] [Group S] {X₀ Y₀ P : Type*} [TopologicalSpace X₀]
  [TopologicalSpace Y₀] [TopologicalSpace P] [MulAction G X₀] [MulAction G Y₀] [MulAction S X₀]
  [MulAction S Y₀] [MulAction S P] [SMulCommClass G S X₀] [SMulCommClass G S Y₀]

attribute [local instance] balancedProductSMulLeft

/-- The action `g [x, p] = [g x, p]` of `G` on `X₀ ×_S P` is by homeomorphisms. -/
theorem continuousConstSMul_balancedProductSMulLeft [ContinuousConstSMul G X₀] :
    ContinuousConstSMul G (BalancedProduct S X₀ P) :=
  ⟨fun g => continuous_balancedProductMap (fun s x => smul_comm g s x) (fun _ _ => rfl)
    (continuous_const_smul g) continuous_id⟩

/-- **The `G`-map `f ×_S P : X₀ ×_S P → Y₀ ×_S P`** of a map `f` equivariant for `G` and `S`
(Bredon, *Introduction to Compact Transformation Groups*, p. 244: `φ = π ×_S X`). -/
def balancedEquivariantMap (P : Type*) [TopologicalSpace P] [MulAction S P]
    (φ : EquivariantMap G X₀ Y₀) (hf : ∀ (s : S) x, φ (s • x) = s • φ x) :
    EquivariantMap G (BalancedProduct S X₀ P) (BalancedProduct S Y₀ P) where
  toContinuousMap := balancedProductMapLeft P (f := φ.toContinuousMap) hf
  map_smul' g z := by
    induction z using Quotient.inductionOn with
    | h q => exact congrArg (BalancedProduct.mk S · q.2) (φ.map_smul g q.1)

theorem balancedEquivariantMap_toContinuousMap (φ : EquivariantMap G X₀ Y₀)
    (hf : ∀ (s : S) x, φ (s • x) = s • φ x) :
    (balancedEquivariantMap P φ hf).toContinuousMap =
      balancedProductMapLeft P (f := φ.toContinuousMap) hf :=
  rfl

variable [ContinuousConstSMul G X₀] [ContinuousConstSMul G Y₀]
  [CompactSpace X₀] [CompactSpace Y₀] [T2Space X₀] [T2Space Y₀]
  (φ : EquivariantMap G X₀ Y₀) (hf : ∀ (s : S) x, φ (s • x) = s • φ x)
  [MulAction S (MappingCylinder φ.toContinuousMap)]
  [SMulCommClass G S (MappingCylinder φ.toContinuousMap)]
  (hcyl : ∀ (s : S) (q : I × X₀),
    s • mkCyl φ.toContinuousMap q = mkCyl φ.toContinuousMap (q.1, s • q.2))
  (hbase : ∀ (s : S) (y : Y₀), s • mkBase φ.toContinuousMap y = mkBase φ.toContinuousMap (s • y))

/-- **The `G`-equivariant homeomorphism `M_{f ×_S P} ≅ M_f ×_S P`** (Bredon, *Introduction to
Compact Transformation Groups*, proof of Theorem V.4.2, p. 244), for the actions of `G` on the
mapping cylinders by `g [t, x] = [t, g x]` and on `M_f ×_S P` by `g [m, p] = [g m, p]`. -/
def balancedCylinderEquivariantHomeomorph :
    haveI := continuousConstSMul_balancedProductSMulLeft (G := G) (S := S) (X₀ := X₀) (P := P)
    haveI := continuousConstSMul_balancedProductSMulLeft (G := G) (S := S) (X₀ := Y₀) (P := P)
    EquivariantHomeomorph G (MappingCylinder (balancedEquivariantMap P φ hf).toContinuousMap)
      (BalancedProduct S (MappingCylinder φ.toContinuousMap) P) :=
  haveI := continuousConstSMul_balancedProductSMulLeft (G := G) (S := S) (X₀ := X₀) (P := P)
  haveI := continuousConstSMul_balancedProductSMulLeft (G := G) (S := S) (X₀ := Y₀) (P := P)
  { toHomeomorph := balancedCylinderHomeomorph (f := φ.toContinuousMap) hf hcyl hbase
    map_smul' := fun g m =>
      letI : SMul G (MappingCylinder (balancedProductMapLeft P (f := φ.toContinuousMap) hf)) :=
        (inferInstance : MulAction G
          (MappingCylinder (balancedEquivariantMap P φ hf).toContinuousMap)).toSMul
      balancedCylinderHomeomorph_smul hf hcyl hbase
      (fun g t x p => TopComb.MappingCylinder.smul_mkCyl g t _)
      (fun g y p => TopComb.MappingCylinder.smul_mkBase g _)
      (fun g t x p => by
        rw [smul_balancedProduct_mk, TopComb.MappingCylinder.smul_mkCyl])
      (fun g y p => by
        rw [smul_balancedProduct_mk, TopComb.MappingCylinder.smul_mkBase]) g m }

theorem balancedCylinderEquivariantHomeomorph_apply
    (m : MappingCylinder (balancedEquivariantMap P φ hf).toContinuousMap) :
    balancedCylinderEquivariantHomeomorph φ hf hcyl hbase m =
      balancedCylinderHomeomorph (f := φ.toContinuousMap) hf hcyl hbase m :=
  rfl

end Equivariant

end TopComb
