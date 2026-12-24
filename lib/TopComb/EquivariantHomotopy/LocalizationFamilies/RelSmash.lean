module

public import TopComb.EquivariantHomotopy.FamilyHomology.FamilyPair
public import TopComb.EquivariantHomotopy.StableLocalization.DirectLimits

/-!
# The smash product of a pair of `G`-spaces with a pointed `G`-space

Let `E = (E₁, E₂)` be a pair of `G`-spaces and `X` a pointed `G`-space with base point `x₀`. The
pointed `G`-space `E ∧ X = E₁ × X / (E₂ × X ∪ E₁ × {x₀})` (`TopComb.PointedGSpace.relSmash E X`) is
used to define homology with families for theories on pointed `G`-spaces: for `X = Y⁺` it is the
quotient of `E₁ × Y` by `E₂ × Y`, so that `h(E ∧ Y⁺)` is the group `h((E₁, E₂) × Y)` of T. tom
Dieck, *Transformation Groups*, de Gruyter, 1987, p. 150.

* `RelSmash.desc`, `RelSmash.homotopic_of`: maps and homotopies on `E ∧ X`;
* `RelSmash.map`: `E ∧ X` is a functor in `E` and in `X`; homotopic maps of pairs induce homotopic
  maps (`RelSmash.homotopic_map_left`);
* `RelSmash.point`: the map `X → E ∧ X`, `x ↦ e ∧ x`, of a fixed point `e` of `E₁`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval

universe u v

namespace TopComb

namespace PointedGSpace

/-! ### Homotopies of morphisms -/

section Homotopic

variable {G : Type v} [Group G] {X Y Z : PointedGSpace.{u} G}

theorem Homotopic.rfl' {f : X ⟶ Y} : Homotopic f f := PointedEquivariantHomotopic.refl _

theorem Homotopic.symm {f g : X ⟶ Y} (h : Homotopic f g) : Homotopic g f :=
  PointedEquivariantHomotopic.symm h

theorem Homotopic.trans {f g k : X ⟶ Y} (h : Homotopic f g) (h' : Homotopic g k) :
    Homotopic f k :=
  PointedEquivariantHomotopic.trans h h'

theorem Homotopic.comp {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (h : Homotopic f f') (h' : Homotopic g g') :
    Homotopic (f ≫ g) (f' ≫ g') :=
  PointedEquivariantHomotopic.comp h' h

theorem Homotopic.of_eq {f g : X ⟶ Y} (h : f = g) : Homotopic f g := h ▸ Homotopic.rfl'

/-- Morphisms of pointed `G`-spaces are equal if they agree on all points. -/
theorem hom_ext_apply {f g : X ⟶ Y} (h : ∀ x, (map f).1 x = (map g).1 x) : f = g :=
  Subtype.ext (EquivariantMap.ext h)

/-- A continuous family of pointed `G`-maps is a homotopy between its ends. -/
theorem homotopic_mk {f₀ f₁ : X ⟶ Y} (H : I × X → Y) (hH : Continuous H)
    (h0 : ∀ x, H (0, x) = (map f₀).1 x) (h1 : ∀ x, H (1, x) = (map f₁).1 x)
    (hG : ∀ t (g : G) x, H (t, g • x) = g • H (t, x)) (hb : ∀ t, H (t, X.pt) = Y.pt) :
    Homotopic f₀ f₁ :=
  ⟨{  toFun := H
      continuous_toFun := hH
      map_zero_left := h0
      map_one_left := h1
      prop' := hG }, hb⟩

theorem map_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (map (f ≫ g)).1 x = (map g).1 ((map f).1 x) := rfl

end Homotopic

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The subspace `E₂ × X ∪ E₁ × {x₀}` of `E₁ × X`. -/
def relSmashSub (E : GTopPair G) (X : PointedGSpace.{u} G) : SubMulAction G (E.carrier × X) where
  carrier := {p | p.1 ∈ E.sub ∨ p.2 = X.pt}
  smul_mem' g p hp := hp.imp (E.sub.smul_mem g) fun h ↦ by
    rw [Prod.smul_snd, h, X.smul_pt]

/-- **The smash product `E ∧ X = E₁ × X / (E₂ × X ∪ E₁ × {x₀})`** of a pair `E = (E₁, E₂)` of
`G`-spaces and a pointed `G`-space `X`. -/
def relSmash (E : GTopPair G) (X : PointedGSpace.{u} G) : PointedGSpace.{u} G :=
  ⟨Collapse (relSmashSub E X), Collapse.pt _, Collapse.smul_pt⟩

end PointedGSpace

open PointedGSpace

namespace RelSmash

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The point `e ∧ x` of `E ∧ X`. -/
def mk (E : GTopPair G) (X : PointedGSpace.{u} G) (e : E.carrier) (x : X) : relSmash E X :=
  Collapse.mk (relSmashSub E X) (e, x)

variable {E E' E'' : GTopPair G} {X X' X'' : PointedGSpace.{u} G}

theorem mk_of_mem {e : E.carrier} (he : e ∈ E.sub) (x : X) : mk E X e x = (relSmash E X).pt :=
  Collapse.mk_of_mem (Or.inl he)

theorem mk_pt (e : E.carrier) : mk E X e X.pt = (relSmash E X).pt :=
  Collapse.mk_of_mem (Or.inr rfl)

theorem smul_mk (g : G) (e : E.carrier) (x : X) : g • mk E X e x = mk E X (g • e) (g • x) := rfl

theorem continuous_mk : Continuous fun p : E.carrier × X ↦ mk E X p.1 p.2 :=
  Collapse.continuous_mk

/-- Continuity of `z ↦ e(z) ∧ x(z)`. -/
theorem _root_.Continuous.relSmash_mk {Z : Type*} [TopologicalSpace Z] {e : Z → E.carrier}
    {x : Z → X} (he : Continuous e) (hx : Continuous x) : Continuous fun z ↦ mk E X (e z) (x z) :=
  continuous_mk.comp (he.prodMk hx)

@[elab_as_elim]
theorem induction {p : relSmash E X → Prop} (h : ∀ e x, p (mk E X e x))
    (hpt : p (relSmash E X).pt) (z : relSmash E X) : p z :=
  Collapse.induction (E := relSmashSub E X) (fun q ↦ h q.1 q.2) hpt z

/-- Continuity of functions on `W × (E ∧ X)` for a locally compact space `W`. -/
theorem continuous_prod_iff {W Z : Type*} [TopologicalSpace W] [LocallyCompactSpace W]
    [TopologicalSpace Z] {g : W × relSmash E X → Z} :
    Continuous g ↔ (Continuous fun p : W × (E.carrier × X) ↦ g (p.1, mk E X p.2.1 p.2.2)) ∧
      Continuous fun w : W ↦ g (w, (relSmash E X).pt) := by
  refine AdjunctionSpace.continuous_prod_iff.trans (and_congr_right fun _ ↦
    ⟨fun h ↦ h.comp (continuous_id.prodMk continuous_const), fun h ↦ h.comp continuous_fst⟩)

/-- The pointed `G`-map `E ∧ X → B`, `e ∧ x ↦ F(e, x)`. -/
def desc {B : PointedGSpace.{u} G} (F : E.carrier → X → B)
    (hF : Continuous fun p : E.carrier × X ↦ F p.1 p.2)
    (hG : ∀ (g : G) e x, F (g • e) (g • x) = g • F e x) (hE : ∀ e ∈ E.sub, ∀ x, F e x = B.pt)
    (hx : ∀ e, F e X.pt = B.pt) : relSmash E X ⟶ B :=
  ⟨Collapse.descendEquivariant ⟨⟨fun p ↦ F p.1 p.2, hF⟩, fun g p ↦ hG g p.1 p.2⟩ B.smul_pt (by
    rintro ⟨e, x⟩ (h | h)
    · exact hE e h x
    · obtain rfl : x = X.pt := h
      exact hx e), rfl⟩

@[simp]
theorem desc_mk {B : PointedGSpace.{u} G} (F : E.carrier → X → B) (hF hG hE hx) (e x) :
    (PointedGSpace.map (desc F hF hG hE hx)).1 (mk E X e x) = F e x := rfl

/-- Two morphisms on `E ∧ X` which agree on the points `e ∧ x` are equal. -/
theorem hom_ext {B : PointedGSpace.{u} G} {f₀ f₁ : relSmash E X ⟶ B}
    (h : ∀ e x, (PointedGSpace.map f₀).1 (mk E X e x) = (PointedGSpace.map f₁).1 (mk E X e x)) :
    f₀ = f₁ :=
  hom_ext_apply fun z ↦ by
    induction z using induction with
    | h e x => exact h e x
    | hpt => exact f₀.2.trans f₁.2.symm

/-- Two morphisms on `E ∧ X` are homotopic if there is a homotopy on `E₁ × X` which is constant on
`E₂ × X ∪ E₁ × {x₀}`. -/
theorem homotopic_of {B : PointedGSpace.{u} G} {f₀ f₁ : relSmash E X ⟶ B}
    (F : I → E.carrier → X → B) (hF : Continuous fun p : I × (E.carrier × X) ↦ F p.1 p.2.1 p.2.2)
    (hG : ∀ (g : G) t e x, F t (g • e) (g • x) = g • F t e x)
    (hE : ∀ t, ∀ e ∈ E.sub, ∀ x, F t e x = B.pt) (hx : ∀ t e, F t e X.pt = B.pt)
    (h0 : ∀ e x, F 0 e x = (PointedGSpace.map f₀).1 (mk E X e x))
    (h1 : ∀ e x, F 1 e x = (PointedGSpace.map f₁).1 (mk E X e x)) : Homotopic f₀ f₁ :=
  ⟨Collapse.descendHomotopy
    { toFun := fun p ↦ F p.1 p.2.1 p.2.2
      continuous_toFun := hF
      map_zero_left := fun p ↦ h0 p.1 p.2
      map_one_left := fun p ↦ h1 p.1 p.2
      prop' := fun t g p ↦ hG g t p.1 p.2 } B.smul_pt (by
      rintro t ⟨e, x⟩ (h | h)
      · exact hE t e h x
      · obtain rfl : x = X.pt := h
        exact hx t e) f₀.2 f₁.2, fun _ ↦ rfl⟩

/-- **The map `E ∧ X → E' ∧ X'`** of a map of pairs `E → E'` and a pointed `G`-map `X → X'`. -/
def map (e : E ⟶ E') (f : X ⟶ X') : relSmash E X ⟶ relSmash E' X' :=
  desc (fun a x ↦ mk E' X' (e.toMap a) ((PointedGSpace.map f).1 x))
    ((e.toMap.continuous.comp continuous_fst).relSmash_mk
      ((PointedGSpace.map f).1.continuous.comp continuous_snd))
    (fun g a x ↦ by rw [e.toMap.map_smul, (PointedGSpace.map f).1.map_smul, smul_mk])
    (fun a ha x ↦ mk_of_mem (e.mapsTo a ha) _)
    fun a ↦ (congrArg (mk E' X' _) (PointedGSpace.map f).2).trans (mk_pt _)

@[simp]
theorem map_mk (e : E ⟶ E') (f : X ⟶ X') (a : E.carrier) (x : X) :
    (PointedGSpace.map (map e f)).1 (mk E X a x) =
      mk E' X' (e.toMap a) ((PointedGSpace.map f).1 x) := rfl

theorem map_id (E : GTopPair G) (X : PointedGSpace.{u} G) : map (𝟙 E) (𝟙 X) = 𝟙 _ :=
  hom_ext fun _ _ ↦ rfl

theorem map_comp (e : E ⟶ E') (e' : E' ⟶ E'') (f : X ⟶ X') (f' : X' ⟶ X'') :
    map (e ≫ e') (f ≫ f') = map e f ≫ map e' f' :=
  hom_ext fun _ _ ↦ rfl

/-- The maps induced by `E → E'` and by `X → X'` commute. -/
theorem map_comp_map (e : E ⟶ E') (f : X ⟶ X') :
    map (𝟙 E) f ≫ map e (𝟙 X') = map e (𝟙 X) ≫ map (𝟙 E') f :=
  hom_ext fun _ _ ↦ rfl

/-- The functor `X ↦ E ∧ X`. -/
@[simps]
def functor (E : GTopPair G) : PointedGSpace.{u} G ⥤ PointedGSpace.{u} G where
  obj X := relSmash E X
  map f := map (𝟙 E) f
  map_id X := map_id E X
  map_comp f f' := map_comp (𝟙 E) (𝟙 E) f f'

/-- Homotopic maps of pairs induce homotopic maps. -/
theorem homotopic_map_left {e₀ e₁ : E ⟶ E'} (H : GTopPair.GHomotopic e₀ e₁)
    (X : PointedGSpace.{u} G) : Homotopic (map e₀ (𝟙 X)) (map e₁ (𝟙 X)) := by
  obtain ⟨F, h0, h1, hG, hs⟩ := H
  refine homotopic_of (fun t a x ↦ mk E' X (F (t, a)) x)
    ((F.continuous.comp (by fun_prop)).relSmash_mk (by fun_prop))
    (fun g t a x ↦ by rw [hG, smul_mk]) (fun t a ha x ↦ mk_of_mem (hs t a ha) x)
    (fun t a ↦ mk_pt _) (fun a x ↦ ?_) fun a x ↦ ?_
  · rw [h0]
    rfl
  · rw [h1]
    rfl

/-- Homotopic pointed maps induce homotopic maps. -/
theorem homotopic_map_right (E : GTopPair G) {f₀ f₁ : X ⟶ X'} (H : Homotopic f₀ f₁) :
    Homotopic (map (𝟙 E) f₀) (map (𝟙 E) f₁) := by
  obtain ⟨F, hF⟩ := H
  refine homotopic_of (fun t a x ↦ mk E X' a (F (t, x)))
    ((by fun_prop : Continuous fun p : I × (E.carrier × X) ↦ p.2.1).relSmash_mk
      (F.continuous.comp (by fun_prop)))
    (fun g t a x ↦ by rw [F.map_smul, smul_mk]) (fun t a ha x ↦ mk_of_mem ha _)
    (fun t a ↦ (congrArg (mk E X' a) (hF t)).trans (mk_pt a)) (fun a x ↦ ?_) fun a x ↦ ?_
  · rw [F.apply_zero]
    rfl
  · rw [F.apply_one]
    rfl

/-! ### The inclusion at a fixed point -/

/-- **The map `X → E ∧ X`, `x ↦ e ∧ x`**, of a fixed point `e ∈ E₁`. -/
def point (E : GTopPair G) (e : E.carrier) (he : ∀ g : G, g • e = e) (X : PointedGSpace.{u} G) :
    X ⟶ relSmash E X :=
  ⟨⟨⟨fun x ↦ mk E X e x, continuous_const.relSmash_mk continuous_id⟩, fun g x ↦ by
    change mk E X e (g • x) = g • mk E X e x
    rw [smul_mk, he]⟩, mk_pt e⟩

@[simp]
theorem point_apply (e : E.carrier) (he : ∀ g : G, g • e = e) (x : X) :
    (PointedGSpace.map (point E e he X)).1 x = mk E X e x := rfl

/-- The map `X → E ∧ X` is natural in `X`. -/
theorem point_naturality (e : E.carrier) (he : ∀ g : G, g • e = e) (f : X ⟶ X') :
    f ≫ point E e he X' = point E e he X ≫ map (𝟙 E) f :=
  hom_ext_apply fun _ ↦ rfl

/-- The maps `X → E ∧ X` are compatible with maps of pairs. -/
theorem point_comp_map (e : E.carrier) (he : ∀ g : G, g • e = e) (φ : E ⟶ E') :
    point E e he X ≫ map φ (𝟙 X) =
      point E' (φ.toMap e) (fun g ↦ by rw [← φ.toMap.map_smul, he]) X :=
  hom_ext_apply fun _ ↦ rfl

/-- If `E₁` is a classifying space, then the homotopy class of `X → E ∧ X` does not depend on the
fixed point. -/
theorem point_homotopic {𝔉 : Set (Subgroup G)} (hE : IsFamilyClassifying 𝔉 E.carrier)
    {e e' : E.carrier} (he : ∀ g : G, g • e = e) (he' : ∀ g : G, g • e' = e')
    (X : PointedGSpace.{u} G) : Homotopic (point E e he X) (point E e' he' X) := by
  obtain ⟨F⟩ := hE.equivariantHomotopic (EquivariantMap.constOfFixed G PUnit.{1} e he)
    (EquivariantMap.constOfFixed G PUnit.{1} e' he')
  have hF : ∀ t (g : G), g • F (t, PUnit.unit) = F (t, PUnit.unit) := fun t g ↦
    (F.map_smul t g PUnit.unit).symm
  exact ⟨{
    toFun := fun p ↦ mk E X (F (p.1, PUnit.unit)) p.2
    continuous_toFun := (F.continuous.comp (by fun_prop)).relSmash_mk continuous_snd
    map_zero_left := fun x ↦ congrArg (mk E X · x) (F.apply_zero _)
    map_one_left := fun x ↦ congrArg (mk E X · x) (F.apply_one _)
    prop' := fun t g x ↦ by
      change mk E X _ (g • x) = g • mk E X _ x
      rw [smul_mk, hF] }, fun t ↦ mk_pt _⟩

/-! ### Pairs with empty subspace -/

/-- The projection `(F, ∅) ∧ X → X`, `f ∧ x ↦ x`. -/
def proj (F : Type u) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    (X : PointedGSpace.{u} G) : relSmash (GTopPair.ofSpace F) X ⟶ X :=
  desc (fun _ x ↦ x) continuous_snd (fun _ _ _ ↦ rfl) (fun _ he ↦ he.elim) fun _ ↦ rfl

@[simp]
theorem proj_mk (F : Type u) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    (f : F) (x : X) :
    (PointedGSpace.map (proj F X)).1 (mk (GTopPair.ofSpace F) X f x) = x := rfl

/-- The projection is natural. -/
theorem proj_naturality (F : Type u) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    (f : X ⟶ X') : map (𝟙 (GTopPair.ofSpace F)) f ≫ proj F X' = proj F X ≫ f :=
  hom_ext fun _ _ ↦ rfl

end RelSmash

end TopComb
