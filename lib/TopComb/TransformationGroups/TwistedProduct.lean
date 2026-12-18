module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import TauCeti.Topology.Covering.BalancedProduct.Basic
public import TopComb.TransformationGroups.OrbitSpace
import Mathlib.Tactic.Group

/-!
# Twisted products

Twisted products of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), Chapter II, Sections 2 and 3.

The twisted product `X ×_G Y` of a right `G`-space `X` and a left `G`-space `Y` is TauCeti's
balanced product `TauCeti.BalancedProduct G X Y`, the quotient of `X × Y` by the diagonal action;
a right action is read as the left action `g • x = x g⁻¹`. In these terms:

* `isOpenQuotientMap_balancedProduct_mk`: the class map is an open quotient map;
* `balancedProductSMulRight`, `balancedProductSMulLeft`: actions on `X ×_H Y` induced by
  commuting actions on one factor, and `balancedProductAssocHomeomorph`, the canonical
  homeomorphism `(X ×_H Y) ×_K Z ≅ X ×_H (Y ×_K Z)` (Proposition II.2.3 of the book).

For a subgroup `H` of `G` and an `H`-space `A`, `TwistedProduct H A` is the book's `G ×_H A`, the
quotient of `G × A` by `(g h, a) ∼ (g, h a)`. It is the balanced product of `G`, on which `H` acts
by left multiplication, and `A`; the book's class `[g, a]` (`TwistedProduct.mk g a`) is the class
of `(g⁻¹, a)`. `G` acts by `g • [g', a] = [g g', a]`.

* `TwistedProduct.isClosedEmbedding_mk_one`: `a ↦ [e, a]` is a closed embedding for closed `H`;
* `TwistedProduct.stabilizer_mk_one`: the isotropy group of `[e, a]` is `H_a` (display (3.4));
* `TwistedProduct.subgroupHomeomorph`: `G ×_K B ≅ G ×_H (H ×_K B)` (Proposition II.3.1);
* `TwistedProduct.isEmbedding_twistedSMul`, `TwistedProduct.isHomeomorph_twistedSMul_fiber`: for
  compact `G`, `[g, a] ↦ g • a` is an embedding under closedness and injectivity conditions; in
  particular an equivariant map `f : X → G ⧸ H` presents `X` as `G ×_H f⁻¹(eH)` (Proposition
  II.3.2);
* `TwistedProduct.orbitQuotientHomeomorph`: `A / H ≅ (G ×_H A) / G` (Proposition II.3.3).

`isClosedMap_smul_restrict` is the closedness of the action map of a compact group (Theorem I.1.2
of the book) for the action on an invariant subset.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise TauCeti Function

namespace TopComb

/-! ### Balanced products -/

section Balanced

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- The class map `X × Y → X ×_G Y` is an open quotient map when `G` acts by homeomorphisms. -/
theorem isOpenQuotientMap_balancedProduct_mk [TopologicalSpace X] [TopologicalSpace Y]
    [ContinuousConstSMul G X] [ContinuousConstSMul G Y] :
    IsOpenQuotientMap (Quotient.mk (orbitRel G (X × Y))) :=
  MulAction.isOpenQuotientMap_quotientMk

variable (G X Y) in
/-- An action of `K` on `Y` commuting with the action of `G` induces the action
`k • [x, y] = [x, k • y]` on `X ×_G Y`. -/
abbrev balancedProductSMulRight (K : Type*) [Group K] [MulAction K Y] [SMulCommClass G K Y] :
    MulAction K (BalancedProduct G X Y) where
  smul k := Quotient.map' (Prod.map id (k • ·)) fun _ _ ⟨g, hg⟩ =>
    ⟨g, by rw [← hg]; ext <;> simp [smul_comm g k]⟩
  one_smul z := Quotient.inductionOn z fun ⟨x, y⟩ =>
    congrArg (BalancedProduct.mk G x) (one_smul K y)
  mul_smul k k' z := Quotient.inductionOn z fun ⟨x, y⟩ =>
    congrArg (BalancedProduct.mk G x) (mul_smul k k' y)

variable (G X Y) in
/-- An action of `K` on `X` commuting with the action of `G` induces the action
`k • [x, y] = [k • x, y]` on `X ×_G Y`. -/
abbrev balancedProductSMulLeft (K : Type*) [Group K] [MulAction K X] [SMulCommClass K G X] :
    MulAction K (BalancedProduct G X Y) where
  smul k := Quotient.map' (Prod.map (k • ·) id) fun _ _ ⟨g, hg⟩ =>
    ⟨g, by rw [← hg]; ext <;> simp [smul_comm k g]⟩
  one_smul z := Quotient.inductionOn z fun ⟨x, y⟩ =>
    congrArg (BalancedProduct.mk G · y) (one_smul K x)
  mul_smul k k' z := Quotient.inductionOn z fun ⟨x, y⟩ =>
    congrArg (BalancedProduct.mk G · y) (mul_smul k k' x)

section SMulLeft

variable {K : Type*} [Group K] [MulAction K X] [SMulCommClass K G X]

attribute [local instance] balancedProductSMulLeft

theorem smul_balancedProduct_mk (k : K) (x : X) (y : Y) :
    k • BalancedProduct.mk G x y = BalancedProduct.mk G (k • x) y :=
  rfl

end SMulLeft

section Assoc

variable {H K X Y Z : Type*} [Group H] [Group K] [MulAction H X] [MulAction H Y] [MulAction K Y]
  [SMulCommClass H K Y] [MulAction K Z]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

attribute [local instance] balancedProductSMulRight balancedProductSMulLeft

/-- The map `[[x, y], z] ↦ [x, [y, z]]`. -/
def balancedProductAssocFun :
    BalancedProduct K (BalancedProduct H X Y) Z → BalancedProduct H X (BalancedProduct K Y Z) :=
  Quotient.lift
    (fun p : BalancedProduct H X Y × Z =>
      Quotient.lift (fun q : X × Y => BalancedProduct.mk H q.1 (BalancedProduct.mk K q.2 p.2))
        (fun _ _ hq => by
          obtain ⟨h, rfl⟩ := hq
          change BalancedProduct.mk H (h • _) (h • BalancedProduct.mk K _ p.2) = _
          rw [BalancedProduct.mk_smul_left, inv_smul_smul]) p.1)
    (fun _ b hq => by
      obtain ⟨k, rfl⟩ := hq
      obtain ⟨p, z⟩ := b
      induction p using Quotient.inductionOn with
      | h q =>
        exact congrArg (BalancedProduct.mk H q.1)
          ((BalancedProduct.mk_smul_left (E := Y) (A := Z) k q.2 (k • z)).trans
            (by rw [inv_smul_smul])))

/-- The map `[x, [y, z]] ↦ [[x, y], z]`. -/
def balancedProductAssocInv :
    BalancedProduct H X (BalancedProduct K Y Z) → BalancedProduct K (BalancedProduct H X Y) Z :=
  Quotient.lift
    (fun p : X × BalancedProduct K Y Z =>
      Quotient.lift (fun q : Y × Z => BalancedProduct.mk K (BalancedProduct.mk H p.1 q.1) q.2)
        (fun _ _ hq => by
          obtain ⟨k, rfl⟩ := hq
          change BalancedProduct.mk K (k • BalancedProduct.mk H p.1 _) (k • _) = _
          rw [BalancedProduct.mk_smul_left, inv_smul_smul]) p.2)
    (fun _ b hq => by
      obtain ⟨h, rfl⟩ := hq
      obtain ⟨x, w⟩ := b
      induction w using Quotient.inductionOn with
      | h q =>
        exact congrArg (BalancedProduct.mk K · q.2)
          ((BalancedProduct.mk_smul_left (E := X) (A := Y) h x (h • q.1)).trans
            (by rw [inv_smul_smul])))

/-- The canonical homeomorphism `(X ×_H Y) ×_K Z ≅ X ×_H (Y ×_K Z)`, `[[x, y], z] ↦ [x, [y, z]]`,
for a right `H`-space `X`, a left `H`- and right `K`-space `Y` and a left `K`-space `Z`
(Proposition II.2.3 of Bredon, *Introduction to Compact Transformation Groups*). The actions are
continuous; the right actions are read as left actions. -/
def balancedProductAssocHomeomorph [ContinuousConstSMul H X] [ContinuousConstSMul H Y]
    [ContinuousConstSMul K Y] [ContinuousConstSMul K Z] :
    BalancedProduct K (BalancedProduct H X Y) Z ≃ₜ BalancedProduct H X (BalancedProduct K Y Z) where
  toFun := balancedProductAssocFun
  invFun := balancedProductAssocInv
  left_inv w := Quotient.inductionOn w fun ⟨p, z⟩ => Quotient.inductionOn p fun _ => rfl
  right_inv w := Quotient.inductionOn w fun ⟨x, p⟩ => Quotient.inductionOn p fun _ => rfl
  continuous_toFun := by
    unfold balancedProductAssocFun
    apply Continuous.quotient_lift
    have hq : IsOpenQuotientMap (Prod.map (Quotient.mk (orbitRel H (X × Y))) (id : Z → Z)) :=
      isOpenQuotientMap_balancedProduct_mk.prodMap .id
    rw [hq.isQuotientMap.continuous_iff]
    change Continuous fun r : (X × Y) × Z =>
      BalancedProduct.mk H r.1.1 (BalancedProduct.mk K r.1.2 r.2)
    exact continuous_quotient_mk'.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_quotient_mk'.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  continuous_invFun := by
    unfold balancedProductAssocInv
    apply Continuous.quotient_lift
    have hq : IsOpenQuotientMap (Prod.map (id : X → X) (Quotient.mk (orbitRel K (Y × Z)))) :=
      IsOpenQuotientMap.id.prodMap isOpenQuotientMap_balancedProduct_mk
    rw [hq.isQuotientMap.continuous_iff]
    change Continuous fun r : X × (Y × Z) =>
      BalancedProduct.mk K (BalancedProduct.mk H r.1 r.2.1) r.2.2
    exact continuous_quotient_mk'.comp ((continuous_quotient_mk'.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))

variable [ContinuousConstSMul H X] [ContinuousConstSMul H Y] [ContinuousConstSMul K Y]
  [ContinuousConstSMul K Z]

@[simp]
theorem balancedProductAssocHomeomorph_mk (x : X) (y : Y) (z : Z) :
    balancedProductAssocHomeomorph (BalancedProduct.mk K (BalancedProduct.mk H x y) z) =
      BalancedProduct.mk H x (BalancedProduct.mk K y z) :=
  rfl

end Assoc

end Balanced

/-- A point lies in the saturation `G(S) = G • S` exactly when a translate lies in `S`. -/
theorem mem_univ_smul_iff {G X : Type*} [Group G] [MulAction G X] {S : Set X} {x : X} :
    x ∈ (univ : Set G) • S ↔ ∃ g : G, g⁻¹ • x ∈ S := by
  rw [Set.mem_smul]
  constructor
  · rintro ⟨g, -, s, hs, rfl⟩
    exact ⟨g, by rwa [inv_smul_smul]⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, mem_univ _, _, hg, smul_inv_smul g x⟩

/-! ### The closedness of the action map -/

section ClosedAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
  [TopologicalSpace X] [ContinuousSMul G X]

/-- A `SubMulAction` of a continuous action carries a continuous action. -/
instance subMulAction_continuousSMul {M X : Type*} [Monoid M] [TopologicalSpace M]
    [TopologicalSpace X] [MulAction M X] [ContinuousSMul M X] (p : SubMulAction M X) :
    ContinuousSMul M p :=
  ⟨((continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

/-- The action map of a compact group, restricted to an invariant subset `U`, is a closed map
`G × U → U` (Theorem I.1.2 of Bredon, *Introduction to Compact Transformation Groups*, for the
`G`-space `U`): `isClosedMap_smul_of_compactSpace` for the action on `U`. -/
theorem isClosedMap_smul_restrict [CompactSpace G] (U : Set X)
    (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) :
    IsClosedMap fun p : G × U => (⟨p.1 • (p.2 : X), hU p.1 _ p.2.2⟩ : U) :=
  isClosedMap_smul_of_compactSpace (G := G)
    (X := (⟨U, fun g _ hx => hU g _ hx⟩ : SubMulAction G X))

end ClosedAction

/-! ### The twisted product `G ×_H A` -/

variable {G : Type*} [Group G] (H : Subgroup G) (A : Type*) [MulAction H A]

/-- The twisted product `G ×_H A` of Bredon, *Introduction to Compact Transformation Groups*,
Section II.3: the quotient of `G × A` by `(g h, a) ∼ (g, h • a)` for `h ∈ H`. It is TauCeti's
balanced product of `G`, on which `H` acts by left multiplication, and `A`; the class `[g, a]`
(`TwistedProduct.mk g a`) is the class of `(g⁻¹, a)`. -/
def TwistedProduct : Type _ :=
  BalancedProduct H G A

namespace TwistedProduct

instance [TopologicalSpace G] [TopologicalSpace A] : TopologicalSpace (TwistedProduct H A) :=
  inferInstanceAs (TopologicalSpace (BalancedProduct H G A))

variable {H A}

/-- The class `[g, a]` of `(g, a)` in `G ×_H A`. -/
def mk (g : G) (a : A) : TwistedProduct H A :=
  BalancedProduct.mk H g⁻¹ a

theorem mk_mul_smul (g : G) (h : H) (a : A) :
    (mk (g * h) a : TwistedProduct H A) = mk g (h • a) := by
  have : (g * h)⁻¹ = h⁻¹ • g⁻¹ := by rw [mul_inv_rev]; rfl
  rw [mk, this, BalancedProduct.mk_smul_left, inv_inv]
  rfl

theorem mk_eq_mk_iff {g g' : G} {a a' : A} :
    (mk g a : TwistedProduct H A) = mk g' a' ↔ ∃ h : H, g' = g * h ∧ a = h • a' := by
  change BalancedProduct.mk H g⁻¹ a = BalancedProduct.mk H g'⁻¹ a' ↔ _
  rw [BalancedProduct.mk_eq_mk_iff]
  refine exists_congr fun h => and_congr ?_ eq_comm
  change (h : G) * g'⁻¹ = g⁻¹ ↔ _
  constructor
  · intro hh
    calc g' = ((h : G) * g'⁻¹)⁻¹ * h := by group
      _ = g * h := by rw [hh, inv_inv]
  · intro hh
    rw [hh]
    group

@[elab_as_elim]
theorem ind {p : TwistedProduct H A → Prop} (hp : ∀ g a, p (mk g a)) (z : TwistedProduct H A) :
    p z :=
  Quotient.inductionOn (motive := p) z fun ⟨e, a⟩ => by
    simpa [mk] using hp e⁻¹ a

theorem mk_surjective (z : TwistedProduct H A) : ∃ g a, mk g a = z :=
  ind (p := fun z => ∃ g a, mk g a = z) (fun g a => ⟨g, a, rfl⟩) z

/-- A map out of `G ×_H A`, given on classes. -/
def lift {Z : Sort*} (F : G → A → Z) (hF : ∀ (g : G) (h : H) (a : A), F (g * h) a = F g (h • a)) :
    TwistedProduct H A → Z :=
  Quotient.lift (fun p : G × A => F p.1⁻¹ p.2) fun p q ⟨h, hpq⟩ => by
    rw [← hpq]
    change F ((h : G) * q.1)⁻¹ (h • q.2) = F q.1⁻¹ q.2
    rw [mul_inv_rev, show ((h : G))⁻¹ = ((h⁻¹ : H) : G) from rfl, hF, inv_smul_smul]

@[simp]
theorem lift_mk {Z : Sort*} (F : G → A → Z)
    (hF : ∀ (g : G) (h : H) (a : A), F (g * h) a = F g (h • a))
    (g : G) (a : A) :
    lift F hF (mk g a : TwistedProduct H A) = F g a := by
  change F g⁻¹⁻¹ a = F g a
  rw [inv_inv]

theorem lift_eq_iff {Z : Sort*} {F F' : TwistedProduct H A → Z} :
    F = F' ↔ ∀ g a, F (mk g a) = F' (mk g a) :=
  ⟨fun h _ _ => h ▸ rfl, fun h => funext (ind h)⟩

/-! #### The left action of `G` -/

instance : SMul G (TwistedProduct H A) :=
  ⟨fun g => lift (fun g' a => mk (g * g') a) fun g' h a => by rw [← mul_assoc, mk_mul_smul]⟩

@[simp]
theorem smul_mk (g g' : G) (a : A) : g • (mk g' a : TwistedProduct H A) = mk (g * g') a :=
  lift_mk _ _ _ _

instance : MulAction G (TwistedProduct H A) where
  one_smul := ind fun g a => by rw [smul_mk, one_mul]
  mul_smul g g' := ind fun g'' a => by rw [smul_mk, smul_mk, smul_mk, mul_assoc]

theorem mk_eq_smul_mk_one (g : G) (a : A) : (mk g a : TwistedProduct H A) = g • mk 1 a := by
  rw [smul_mk, mul_one]

theorem mk_one_smul (h : H) (a : A) :
    (mk 1 (h • a) : TwistedProduct H A) = (h : G) • mk 1 a := by
  rw [← mk_mul_smul, smul_mk, one_mul, mul_one]

/-! #### Topology -/

section Topology

variable [TopologicalSpace G] [TopologicalSpace A]

/-- The class map `G × A → G ×_H A`, `(g, a) ↦ [g, a]`. -/
def mk' (p : G × A) : TwistedProduct H A :=
  mk p.1 p.2

theorem continuous_lift [ContinuousInv G] {Z : Type*} [TopologicalSpace Z] {F : G → A → Z}
    {hF : ∀ (g : G) (h : H) (a : A), F (g * h) a = F g (h • a)}
    (hc : Continuous fun p : G × A => F p.1 p.2) : Continuous (lift F hF) :=
  Continuous.quotient_lift (hc.comp (continuous_fst.inv.prodMk continuous_snd)) _

variable [IsTopologicalGroup G]

theorem continuous_mk' : Continuous (mk' : G × A → TwistedProduct H A) :=
  continuous_quotient_mk'.comp (continuous_fst.inv.prodMk continuous_snd)

theorem continuous_mk_one : Continuous fun a : A => (mk 1 a : TwistedProduct H A) :=
  continuous_mk'.comp (continuous_const.prodMk continuous_id)

variable [ContinuousConstSMul H A]

/-- The class map `G × A → G ×_H A` is an open quotient map. -/
theorem isOpenQuotientMap_mk' : IsOpenQuotientMap (mk' : G × A → TwistedProduct H A) := by
  let e : G × A ≃ₜ G × A := (Homeomorph.inv G).prodCongr (Homeomorph.refl A)
  have : (mk' : G × A → TwistedProduct H A) = Quotient.mk (orbitRel H (G × A)) ∘ e := rfl
  rw [this]
  exact (isOpenQuotientMap_balancedProduct_mk (G := H) (X := G) (Y := A)).comp
    e.isOpenQuotientMap

/-- A map on `Y × (G ×_H A)` is continuous if it is continuous on `Y × (G × A)`. -/
theorem continuous_prod_iff {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Y × TwistedProduct H A → Z} :
    Continuous f ↔ Continuous fun q : Y × (G × A) => f (q.1, mk q.2.1 q.2.2) :=
  ((IsOpenQuotientMap.id (X := Y)).prodMap isOpenQuotientMap_mk').isQuotientMap.continuous_iff

instance : ContinuousSMul G (TwistedProduct H A) := by
  refine ⟨continuous_prod_iff.mpr ?_⟩
  simp only [smul_mk]
  exact continuous_mk'.comp ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd))

end Topology

/-! #### Induced maps -/

section Map

variable {A' : Type*} [MulAction H A']

/-- The map `G ×_H f : G ×_H A → G ×_H A'` induced by an `H`-equivariant map `f`,
`[g, a] ↦ [g, f a]`. -/
def map (f : A → A') (hf : ∀ (h : H) (a : A), f (h • a) = h • f a) :
    TwistedProduct H A → TwistedProduct H A' :=
  BalancedProduct.mapRight f hf

@[simp]
theorem map_mk (f : A → A') (hf : ∀ (h : H) (a : A), f (h • a) = h • f a) (g : G) (a : A) :
    map f hf (mk g a) = mk g (f a) :=
  BalancedProduct.mapRight_mk f hf g⁻¹ a

theorem map_smul (f : A → A') (hf : ∀ (h : H) (a : A), f (h • a) = h • f a) (g : G)
    (z : TwistedProduct H A) :
    map f hf (g • z) = g • map f hf z :=
  ind (p := fun z => map f hf (g • z) = g • map f hf z) (fun g' a => by simp) z

theorem map_injective {f : A → A'} {hf : ∀ (h : H) (a : A), f (h • a) = h • f a}
    (hfi : Injective f) : Injective (map f hf) := by
  intro z z'
  obtain ⟨g, a, rfl⟩ := mk_surjective z
  obtain ⟨g', a', rfl⟩ := mk_surjective z'
  simp only [map_mk, mk_eq_mk_iff]
  rintro ⟨h, rfl, hh⟩
  exact ⟨h, rfl, hfi (by rw [hh, hf])⟩

variable [TopologicalSpace G] [TopologicalSpace A] [TopologicalSpace A']

theorem continuous_map {f : A → A'} {hf : ∀ (h : H) (a : A), f (h • a) = h • f a}
    (hfc : Continuous f) : Continuous (map f hf) :=
  BalancedProduct.continuous_mapRight f hf hfc

/-- `G ×_H f` is open when `f` is (Proposition II.2.1 of Bredon, *Introduction to Compact
Transformation Groups*, for `G ×_H A`). -/
theorem isOpenMap_map [ContinuousMul G] [ContinuousConstSMul H A'] {f : A → A'}
    {hf : ∀ (h : H) (a : A), f (h • a) = h • f a} (hfo : IsOpenMap f) : IsOpenMap (map f hf) :=
  BalancedProduct.isOpenMap_mapRight f hf hfo

/-- The homeomorphism `G ×_H A ≃ₜ G ×_H A'` induced by an equivariant homeomorphism. -/
def mapHomeomorph (e : A ≃ₜ A') (he : ∀ (h : H) (a : A), e (h • a) = h • e a) :
    TwistedProduct H A ≃ₜ TwistedProduct H A' where
  toFun := map e he
  invFun := map e.symm fun h a' => by
    rw [e.symm_apply_eq, he, e.apply_symm_apply]
  left_inv := ind fun g a => by simp
  right_inv := ind fun g a => by simp
  continuous_toFun := continuous_map e.continuous
  continuous_invFun := continuous_map e.symm.continuous

@[simp]
theorem mapHomeomorph_mk (e : A ≃ₜ A') (he : ∀ (h : H) (a : A), e (h • a) = h • e a) (g : G)
    (a : A) :
    mapHomeomorph e he (mk g a) = mk g (e a) :=
  map_mk _ _ g a

end Map

/-! #### The inclusion `a ↦ [e, a]` and the isotropy groups -/

/-- The isotropy group of `[e, a]` in `G ×_H A` is the isotropy group `H_a` of `a` in `H`
(display (3.4) of Bredon, *Introduction to Compact Transformation Groups*, Section II.3). -/
theorem stabilizer_mk_one (a : A) :
    stabilizer G (mk 1 a : TwistedProduct H A) = (stabilizer H a).map H.subtype := by
  ext g
  rw [mem_stabilizer_iff, smul_mk, mul_one, mk_eq_mk_iff, Subgroup.mem_map]
  constructor
  · rintro ⟨h, hh, ha⟩
    refine ⟨h⁻¹, ?_, ?_⟩
    · exact inv_smul_eq_iff.mpr ha
    · simp only [Subgroup.subtype_apply, Subgroup.coe_inv]
      exact (eq_inv_of_mul_eq_one_left hh.symm).symm
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h⁻¹, by simp, ?_⟩
    exact (inv_smul_eq_iff.mpr (mem_stabilizer_iff.mp hh).symm).symm

theorem mk_one_injective : Injective fun a : A => (mk 1 a : TwistedProduct H A) := by
  intro a a' haa
  obtain ⟨h, hh, ha⟩ := mk_eq_mk_iff.mp haa
  have : h = 1 := Subtype.ext (by simpa using hh.symm)
  rwa [this, one_smul] at ha

/-- For a closed subgroup `H`, the map `a ↦ [e, a]` is a closed embedding of `A` in `G ×_H A`
(Bredon, *Introduction to Compact Transformation Groups*, p. 80, states that it is an embedding
for compact `H`). The preimage in `G × A` of the image of a closed set `C` is the image of the
closed set `{(h, b) | h • b ∈ C}` under the closed embedding `H × A → G × A`. -/
theorem isClosedEmbedding_mk_one [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace A]
    [ContinuousSMul H A] (hH : IsClosed (H : Set G)) :
    IsClosedEmbedding fun a : A => (mk 1 a : TwistedProduct H A) := by
  refine .of_continuous_injective_isClosedMap continuous_mk_one mk_one_injective fun C hC => ?_
  rw [← (isOpenQuotientMap_mk' (H := H) (A := A)).isQuotientMap.isClosed_preimage]
  have hset : (mk' : G × A → TwistedProduct H A) ⁻¹' ((fun a : A => mk 1 a) '' C) =
      Prod.map Subtype.val id '' {p : H × A | p.1 • p.2 ∈ C} := by
    ext ⟨g, b⟩
    simp only [mem_preimage, mem_image, mk', mk_eq_mk_iff, mem_ofPred_eq, Prod.exists,
      Prod.map_apply, id_eq, Prod.mk.injEq, one_mul]
    constructor
    · rintro ⟨c, hc, h, rfl, rfl⟩
      exact ⟨h, b, hc, rfl, rfl⟩
    · rintro ⟨h, b', hc, rfl, rfl⟩
      exact ⟨_, hc, h, rfl, rfl⟩
  rw [hset]
  exact (hH.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id).isClosedMap _
    (hC.preimage continuous_smul)

/-! #### Proposition II.3.1 -/

section Subgroup

variable {K : Subgroup G} (B : Type*) [MulAction K B]

/-- For `K ≤ H`, a `K`-space `B` as a space acted on by `K` regarded as a subgroup of `H`. -/
abbrev subgroupOfMulAction (hKH : K ≤ H) : MulAction (K.subgroupOf H) B :=
  MulAction.compHom B (Subgroup.subgroupOfEquivOfLe hKH).toMonoidHom

/-- The map `G ×_K B → G ×_H (H ×_K B)`, `[g, b] ↦ [g, [e, b]]`. -/
def subgroupFun (hKH : K ≤ H) :
    letI := subgroupOfMulAction B hKH
    TwistedProduct K B → TwistedProduct H (TwistedProduct (K.subgroupOf H) B) :=
  letI := subgroupOfMulAction B hKH
  lift (fun g b => mk g (mk 1 b)) fun g k b => by
    let k'' : K.subgroupOf H := ⟨⟨k, hKH k.2⟩, k.2⟩
    change mk (g * ((⟨k, hKH k.2⟩ : H) : G)) _ = _
    rw [mk_mul_smul, smul_mk, mul_one, show (⟨k, hKH k.2⟩ : H) = 1 * (k'' : H) from
      (one_mul _).symm, mk_mul_smul]
    rfl

theorem subgroupFun_mk (hKH : K ≤ H) (g : G) (b : B) :
    letI := subgroupOfMulAction B hKH
    subgroupFun B hKH (mk g b) = mk g (mk 1 b) := by
  let _ := subgroupOfMulAction B hKH
  exact lift_mk _ _ g b

/-- The inverse of `subgroupHomeomorph` on `G × (H ×_K B)`: `(g, [h, b]) ↦ [g h, b]`. -/
def subgroupInvAux (hKH : K ≤ H) (g : G) :
    letI := subgroupOfMulAction B hKH
    TwistedProduct (K.subgroupOf H) B → TwistedProduct K B :=
  letI := subgroupOfMulAction B hKH
  lift (fun h b => (mk (g * h) b : TwistedProduct K B)) fun h k'' b => by
    change mk (g * ((h : G) * ((k'' : H) : G))) b =
      mk (g * h) ((Subgroup.subgroupOfEquivOfLe hKH k'') • b)
    rw [← mul_assoc]
    exact mk_mul_smul (g * h) (Subgroup.subgroupOfEquivOfLe hKH k'') b

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace B] [ContinuousConstSMul K B]

/-- The canonical `G`-equivariant homeomorphism `G ×_K B ≅ G ×_H (H ×_K B)`,
`[g, b] ↦ [g, [e, b]]`, for `K ≤ H` (Proposition II.3.1 of Bredon, *Introduction to Compact
Transformation Groups*). -/
def subgroupHomeomorph (hKH : K ≤ H) :
    letI := subgroupOfMulAction B hKH
    TwistedProduct K B ≃ₜ TwistedProduct H (TwistedProduct (K.subgroupOf H) B) :=
  letI := subgroupOfMulAction B hKH
  haveI : ContinuousConstSMul (K.subgroupOf H) B :=
    ⟨fun k => continuous_const_smul (Subgroup.subgroupOfEquivOfLe hKH k)⟩
  { toFun := subgroupFun B hKH
    invFun := lift (subgroupInvAux B hKH) fun g h w => by
      induction w using ind with
      | hp h' b => simp only [subgroupInvAux, smul_mk, lift_mk, Subgroup.coe_mul, mul_assoc]
    left_inv := ind fun g b => by simp [subgroupFun_mk, subgroupInvAux]
    right_inv := ind fun g w => by
      induction w using ind with
      | hp h b =>
        simp only [subgroupInvAux, lift_mk, subgroupFun_mk]
        rw [mk_mul_smul, smul_mk, mul_one]
    continuous_toFun := continuous_lift (continuous_mk'.comp (continuous_fst.prodMk
      (continuous_mk_one.comp continuous_snd)))
    continuous_invFun := by
      refine continuous_lift (continuous_prod_iff.mpr ?_)
      simp only [subgroupInvAux, lift_mk]
      exact continuous_mk'.comp ((continuous_fst.mul (continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)) }

theorem subgroupHomeomorph_mk (hKH : K ≤ H) (g : G) (b : B) :
    letI := subgroupOfMulAction B hKH
    subgroupHomeomorph B hKH (mk g b) = mk g (mk 1 b) := by
  exact subgroupFun_mk B hKH g b

theorem subgroupHomeomorph_smul (hKH : K ≤ H) (g : G) (z : TwistedProduct K B) :
    letI := subgroupOfMulAction B hKH
    subgroupHomeomorph B hKH (g • z) = g • subgroupHomeomorph B hKH z := by
  induction z using ind with
  | hp g' b => simp only [smul_mk, subgroupHomeomorph_mk]

end Subgroup

/-! #### Proposition II.3.3 -/

section OrbitQuotient

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace A]

/-- The homeomorphism `A / H ≅ (G ×_H A) / G`, `H(a) ↦ G[e, a]` (Proposition II.3.3 of Bredon,
*Introduction to Compact Transformation Groups*). -/
def orbitQuotientHomeomorph :
    orbitRel.Quotient H A ≃ₜ orbitRel.Quotient G (TwistedProduct H A) where
  toFun := Quotient.map' (fun a => mk 1 a) fun a b hab => by
    obtain ⟨h, rfl⟩ := hab
    exact ⟨(h : G), (mk_one_smul h b).symm⟩
  invFun := Quotient.lift
    (lift (fun _ a => (Quotient.mk _ a : orbitRel.Quotient H A)) fun g h a =>
      Quotient.sound (orbitRel_apply.mpr ⟨h⁻¹, inv_smul_smul h a⟩))
    fun z w hzw => by
      obtain ⟨g, rfl⟩ := hzw
      induction w using ind with
      | hp g' a => simp only [smul_mk, lift_mk]
  left_inv q := Quotient.inductionOn q fun a => by
    change lift _ _ (mk 1 a) = _
    rw [lift_mk]
  right_inv q := Quotient.inductionOn q fun z => by
    induction z using ind with
    | hp g a =>
      exact Quotient.sound (orbitRel_apply.mpr ⟨g⁻¹, by
        change g⁻¹ • mk g a = mk 1 a
        rw [smul_mk, inv_mul_cancel]⟩)
  continuous_toFun := continuous_mk_one.quotient_map' _
  continuous_invFun :=
    (continuous_lift (continuous_quotient_mk'.comp continuous_snd)).quotient_lift _

theorem orbitQuotientHomeomorph_mk (a : A) :
    orbitQuotientHomeomorph (H := H) (Quotient.mk _ a) =
      (Quotient.mk _ (mk 1 a : TwistedProduct H A) : orbitRel.Quotient G (TwistedProduct H A)) :=
  rfl

end OrbitQuotient

/-! #### The map `[g, s] ↦ g • s` and Proposition II.3.2 -/

section TwistedSMul

variable {X : Type*} [MulAction G X]

/-- The map `G ×_H S → X`, `[g, s] ↦ g • s`, for an `H`-invariant subset `S` of a `G`-set `X`. -/
def twistedSMul (S : SubMulAction H X) : TwistedProduct H S → X :=
  lift (fun g s => g • (s : X)) fun g h s => by rw [mul_smul]; rfl

variable (S : SubMulAction H X)

@[simp]
theorem twistedSMul_mk (g : G) (s : S) : twistedSMul S (mk g s) = g • (s : X) :=
  lift_mk _ _ _ _

theorem twistedSMul_smul (g : G) (z : TwistedProduct H S) :
    twistedSMul S (g • z) = g • twistedSMul S z := by
  induction z using ind with
  | hp g' s => rw [smul_mk, twistedSMul_mk, twistedSMul_mk, mul_smul]

theorem range_twistedSMul : range (twistedSMul S) = (univ : Set G) • (S : Set X) := by
  ext x
  rw [mem_univ_smul_iff]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨g, s, rfl⟩ := mk_surjective z
    exact ⟨g, by simp⟩
  · rintro ⟨g, hg⟩
    exact ⟨mk g ⟨_, hg⟩, by simp⟩

theorem twistedSMul_injective {S : SubMulAction H X}
    (hinj : ∀ (g : G) (s : S), g • (s : X) ∈ S → g ∈ H) : Injective (twistedSMul S) := by
  intro z z' hzz
  obtain ⟨g, s, rfl⟩ := mk_surjective z
  obtain ⟨g', s', rfl⟩ := mk_surjective z'
  simp only [twistedSMul_mk] at hzz
  have hmem : (g'⁻¹ * g) • (s : X) ∈ S := by
    rw [mul_smul, hzz, inv_smul_smul]
    exact s'.2
  have hH : g⁻¹ * g' ∈ H := by
    simpa using H.inv_mem (hinj _ s hmem)
  refine mk_eq_mk_iff.mpr ⟨⟨_, hH⟩, by simp, Subtype.ext ?_⟩
  change (s : X) = (g⁻¹ * g') • (s' : X)
  rw [mul_smul, ← hzz, inv_smul_smul]

/-- The fibre `f⁻¹(eH)` of an equivariant map `f : X → G ⧸ H`, an `H`-invariant set. -/
def fiberSubMulAction (f : X → G ⧸ H) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    SubMulAction H X where
  carrier := f ⁻¹' {((1 : G) : G ⧸ H)}
  smul_mem' h x hx := by
    simp only [mem_preimage, mem_singleton_iff] at hx ⊢
    change f ((h : G) • x) = _
    rw [hf, hx, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq]
    simp

theorem mem_fiberSubMulAction {f : X → G ⧸ H} {hf : ∀ (g : G) (x : X), f (g • x) = g • f x}
    {x : X} : x ∈ fiberSubMulAction f hf ↔ f x = ((1 : G) : G ⧸ H) :=
  Iff.rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X]

theorem continuous_twistedSMul : Continuous (twistedSMul S) :=
  continuous_lift (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))

/-- For a compact group `G`, an `H`-invariant set `S` closed in its saturation `G(S)`, and
`g S ∩ S ≠ ∅ → g ∈ H`, the map `G ×_H S → X`, `[g, s] ↦ g • s`, is an embedding with image
`G(S)` (the closedness argument in the proof of Proposition II.3.2 of Bredon, *Introduction to
Compact Transformation Groups*). -/
theorem isEmbedding_twistedSMul [CompactSpace G] {S : SubMulAction H X}
    (hS : IsClosed (((↑) : ↥((univ : Set G) • (S : Set X)) → X) ⁻¹' S))
    (hinj : ∀ (g : G) (s : S), g • (s : X) ∈ S → g ∈ H) : IsEmbedding (twistedSMul S) := by
  set U := (univ : Set G) • (S : Set X) with hUdef
  have hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U := by
    intro g x hx
    obtain ⟨g', hg'⟩ := mem_univ_smul_iff.mp hx
    exact mem_univ_smul_iff.mpr ⟨g * g', by rwa [mul_inv_rev, mul_smul, inv_smul_smul]⟩
  have hSU : ∀ s : S, (s : X) ∈ U := fun s => mem_univ_smul_iff.mpr ⟨1, by simp⟩
  have hrange : ∀ z, twistedSMul S z ∈ U := fun z => by
    rw [hUdef, ← range_twistedSMul]
    exact mem_range_self z
  let φ : TwistedProduct H S → U := codRestrict (twistedSMul S) U hrange
  let ι : S → U := codRestrict (fun s : S => (s : X)) U hSU
  have hι : IsClosedEmbedding ι := by
    refine ⟨IsEmbedding.subtypeVal.codRestrict U hSU, ?_⟩
    convert hS using 1
    ext ⟨x, hx⟩
    simp only [mem_range, mem_preimage]
    constructor
    · rintro ⟨s, hs⟩
      have : (s : X) = x := congrArg Subtype.val hs
      exact this ▸ s.2
    · intro hxS
      exact ⟨⟨x, hxS⟩, rfl⟩
  let act : G × U → U := fun p => ⟨p.1 • (p.2 : X), hU p.1 _ p.2.2⟩
  have hact : IsClosedMap act := isClosedMap_smul_restrict U hU
  have hφ : IsClosedEmbedding φ := by
    refine .of_continuous_injective_isClosedMap ((continuous_twistedSMul S).codRestrict hrange)
      (fun z z' h => twistedSMul_injective hinj (congrArg Subtype.val h)) fun C hC => ?_
    have hcomp : act ∘ Prod.map id ι = φ ∘ mk' := by
      ext p
      simp [act, ι, φ, mk']
    have hsurj : Surjective (mk' : G × S → TwistedProduct H S) := fun z => by
      obtain ⟨g, s, rfl⟩ := mk_surjective z
      exact ⟨(g, s), rfl⟩
    have : φ '' C = act '' (Prod.map id ι '' (mk' ⁻¹' C)) := by
      rw [← image_comp, hcomp, image_comp, image_preimage_eq C hsurj]
    rw [this]
    exact hact _ ((IsClosedEmbedding.id.prodMap hι).isClosedMap _
      (hC.preimage continuous_mk'))
  exact IsEmbedding.subtypeVal.comp hφ.isEmbedding

/-- An equivariant map `f : X → G ⧸ H` to the coset space of a closed subgroup of a compact group
presents `X` as `G ×_H f⁻¹(eH)`: the map `[g, a] ↦ g • a` is a homeomorphism (Proposition II.3.2
of Bredon, *Introduction to Compact Transformation Groups*). -/
theorem isHomeomorph_twistedSMul_fiber [CompactSpace G] (hH : IsClosed (H : Set G))
    (f : X → G ⧸ H) (hfc : Continuous f) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    IsHomeomorph (twistedSMul (fiberSubMulAction f hf)) := by
  have : T1Space (G ⧸ H) := QuotientGroup.t1Space_iff.mpr hH
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨isEmbedding_twistedSMul ?_ ?_, ?_⟩
  · exact ((isClosed_singleton.preimage hfc).preimage continuous_subtype_val)
  · intro g s hgs
    have h1 := (mem_fiberSubMulAction.mp hgs)
    rw [hf, mem_fiberSubMulAction.mp s.2, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one,
      QuotientGroup.eq] at h1
    simpa using h1
  · intro x
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (f x)
    have hx : g⁻¹ • x ∈ fiberSubMulAction f hf := by
      rw [mem_fiberSubMulAction, hf, ← hg, MulAction.Quotient.smul_coe, smul_eq_mul,
        inv_mul_cancel]
    exact ⟨mk g ⟨_, hx⟩, by simp⟩

end TwistedSMul

end TwistedProduct

end TopComb
