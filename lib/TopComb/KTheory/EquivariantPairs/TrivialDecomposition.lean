module

public import TauCeti.CategoryTheory.Semisimple.DualBasis
public import TopComb.KTheory.EquivariantPairs.GroupChange
public import TopComb.KTheory.EquivariantPairs.SimpleRepresentations

/-!
# Equivariant bundles on spaces with trivial action

Let `G` be a finite group and let `Y` be a space with trivial action of `G`. A `G`-bundle on `Y` is
the direct sum of the bundles `S ⊗ E_S`, where `S` runs through the simple representations and the
bundles `E_S = Hom_G(S, E)` have trivial action. On the level of classes this is
`TopComb.BurnsideRing.exists_sum_smul_underlying`: `[E] = ∑_S [S] · κ[E_S]`, where
`κ : K(Y) → K_G(Y)` equips a complex vector bundle with the trivial action.

* `TopComb.BurnsideRing.TrivialGSpace G Y`: the space `Y` with the trivial action of `G`.
* `TopComb.BurnsideRing.ComplexK Y`: the Grothendieck ring of complex vector bundles on `Y`, that
  is, of the equivariant bundles for the trivial group.
* `TopComb.BurnsideRing.inflateK G Y`: the homomorphism `κ : K(Y) → K_G(Y)`.

Compare G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), Proposition (2.2).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology
open scoped MonoidalCategory Classical

namespace TauCeti.SplitK0

universe w₁ v₁ u₁

/-! ### Sums of classes -/

/-- If the identity of `E` is a sum of `f_j ≫ g_j` with `g_j ≫ f_k = δ_jk`, then the class of `E` is
the sum of the classes of the objects through which these morphisms factor. -/
theorem of_eq_sum_of_orthogonal {C : Type u₁} [Category.{v₁} C] [EssentiallySmall.{w₁} C]
    [Preadditive C] [HasBinaryBiproducts C] [HasZeroObject C] {J : Type*} [Fintype J]
    {E : C} (P : J → C) (f : ∀ j, E ⟶ P j)
    (g : ∀ j, P j ⟶ E) (h1 : ∑ j, f j ≫ g j = 𝟙 E)
    (h2 : ∀ j k, g j ≫ f k = if h : j = k then eqToHom (congrArg P h) else 0) :
    (of E : SplitK0.{w₁} C) = ∑ j, of (P j) := by
  have : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  let e := Fintype.equivFin J
  have h3 : (of (⨁ P ∘ e.symm) : SplitK0.{w₁} C) = ∑ j, of (P j) := by
    rw [of_biproduct]
    exact e.symm.sum_comp fun j ↦ (of (P j) : SplitK0.{w₁} C)
  rw [← h3]
  refine of_congr ⟨biproduct.lift fun i ↦ f (e.symm i), biproduct.desc fun i ↦ g (e.symm i), ?_, ?_⟩
  · rw [biproduct.lift_desc, ← h1]
    exact e.symm.sum_comp fun j ↦ f j ≫ g j
  · refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun k ↦ ?_
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.comp_id, h2,
      biproduct.ι_π, EmbeddingLike.apply_eq_iff_eq]

theorem sum_comp_sum {C : Type*} [Category* C] [Preadditive C] {J K : Type*} [Fintype J] [Fintype K]
    {A B D : C} (f : J → (A ⟶ B)) (g : K → (B ⟶ D)) :
    (∑ j, f j) ≫ (∑ k, g k) = ∑ j, ∑ k, f j ≫ g k := by
  rw [Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ ↦ Preadditive.comp_sum _ _ _

/-- A retract `E` of an object `V` whose idempotent `e` is, in terms of a decomposition of `V` into
multiples of the objects `S_j`, given by matrices of endomorphisms of the unit object: the class of
`E` is the sum of the classes of `S_j ⊗ Q_j`, where `Q_j` is the image of the matrix. -/
theorem of_eq_sum_tensor {C : Type u₁} [Category.{v₁} C] [EssentiallySmall.{w₁} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [HasBinaryBiproducts C] [HasZeroObject C]
    {J : Type*} [Fintype J]
    {E V : C} {i : E ⟶ V} {p : V ⟶ E} (hip : i ≫ p = 𝟙 E) (S Q : J → C) {n : J → Type*}
    [∀ j, Fintype (n j)] (b : ∀ j, n j → (S j ⟶ V)) (d : ∀ j, n j → (V ⟶ S j))
    (hbd : ∑ j, ∑ k, d j k ≫ b j k = 𝟙 V) (α : ∀ j, n j → (Q j ⟶ 𝟙_ C))
    (β : ∀ j, n j → (𝟙_ C ⟶ Q j)) (hαβ : ∀ j, ∑ k, α j k ≫ β j k = 𝟙 (Q j))
    (h0 : ∀ j j', j ≠ j' → ∀ k l, b j k ≫ (p ≫ i) ≫ d j' l = 0)
    (h1 : ∀ j k l, b j k ≫ (p ≫ i) ≫ d j l = (ρ_ (S j)).inv ≫ S j ◁ (β j k ≫ α j l) ≫ (ρ_ _).hom) :
    (of E : SplitK0.{w₁} C) = ∑ j, of (S j ⊗ Q j) := by
  have hsum : ∑ j, (∑ k, d j k ≫ b j k) ≫ (p ≫ i) ≫ ∑ l, d j l ≫ b j l = p ≫ i := by
    have h2 : ∑ j, ∑ j', (∑ k, d j k ≫ b j k) ≫ (p ≫ i) ≫ ∑ l, d j' l ≫ b j' l = p ≫ i := by
      rw [← sum_comp_sum (fun j ↦ ∑ k, d j k ≫ b j k)
        (fun j ↦ (p ≫ i) ≫ ∑ l, d j l ≫ b j l), ← Preadditive.comp_sum, hbd]
      exact (Category.id_comp _).trans (Category.comp_id _)
    refine Eq.trans ?_ h2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    symm
    refine Finset.sum_eq_single j (fun j' _ hj ↦ ?_) fun h ↦ absurd (Finset.mem_univ j) h
    rw [Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have h3 := h0 j j' hj.symm k l
    rw [Category.assoc, ← Category.assoc (p ≫ i), ← Category.assoc (b j k), h3, zero_comp,
      comp_zero]
  refine of_eq_sum_of_orthogonal (fun j ↦ S j ⊗ Q j)
    (fun j ↦ ∑ k, i ≫ d j k ≫ (ρ_ _).inv ≫ S j ◁ β j k)
    (fun j ↦ ∑ k, S j ◁ α j k ≫ (ρ_ _).hom ≫ b j k ≫ p) ?_ fun j j' ↦ ?_
  · have h2 (j : J) : (∑ k, i ≫ d j k ≫ (ρ_ _).inv ≫ S j ◁ β j k) ≫
        (∑ l, S j ◁ α j l ≫ (ρ_ _).hom ≫ b j l ≫ p) =
        i ≫ ((∑ k, d j k ≫ b j k) ≫ (p ≫ i) ≫ ∑ l, d j l ≫ b j l) ≫ p := by
      rw [sum_comp_sum, Preadditive.comp_sum, sum_comp_sum, Preadditive.sum_comp]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have h3 := h1 j k l
      rw [MonoidalCategory.whiskerLeft_comp] at h3
      simp only [Category.assoc] at h3 ⊢
      rw [reassoc_of% h3]
    rw [Finset.sum_congr rfl fun j _ ↦ h2 j, ← Preadditive.comp_sum, ← Preadditive.sum_comp, hsum,
      Category.assoc, hip, Category.comp_id, hip]
  · rw [sum_comp_sum]
    by_cases h : j = j'
    · subst h
      have h4 : 𝟙 (S j ⊗ Q j) = S j ◁ ((∑ k, α j k ≫ β j k) ≫ ∑ l, α j l ≫ β j l) := by
        rw [hαβ, Category.comp_id, MonoidalCategory.whiskerLeft_id]
      rw [dite_eq_left rfl, eqToHom_refl, h4]
      simp only [sum_comp_sum, whiskerLeft_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have h3 := h1 j k l
      simp only [Category.assoc] at h3 ⊢
      rw [reassoc_of% h3]
      simp
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      have h3 := h0 j j' h k l
      simp only [Category.assoc] at h3 ⊢
      rw [reassoc_of% h3]
      simp

end TauCeti.SplitK0

namespace TopComb.BurnsideRing

universe u v w

/-! ### Trivial actions -/

/-- The space `Y` with the trivial action of `G`. -/
def TrivialGSpace (_G : Type u) (Y : Type v) : Type v := Y

instance (G : Type u) (Y : Type v) [TopologicalSpace Y] : TopologicalSpace (TrivialGSpace G Y) :=
  inferInstanceAs (TopologicalSpace Y)

instance (G : Type u) (Y : Type v) [TopologicalSpace Y] [CompactSpace Y] :
    CompactSpace (TrivialGSpace G Y) := inferInstanceAs (CompactSpace Y)

instance (G : Type u) (Y : Type v) [TopologicalSpace Y] [T2Space Y] :
    T2Space (TrivialGSpace G Y) := inferInstanceAs (T2Space Y)

instance (G : Type u) [Group G] (Y : Type v) : MulAction G (TrivialGSpace G Y) where
  smul _ y := y
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem TrivialGSpace.smul_eq {G : Type u} [Group G] {Y : Type v} (g : G) (y : TrivialGSpace G Y) :
    g • y = y := rfl

/-- **The Grothendieck ring of complex vector bundles on `Y`**, as the equivariant K-ring for the
trivial group. -/
abbrev ComplexK (Y : Type v) [TopologicalSpace Y] : Type _ :=
  ContinuousK Unit (TrivialGSpace Unit Y)

section Inflation

variable (G : Type u) [Group G] (Y : Type v) [TopologicalSpace Y]

/-- The identity of `Y` as a map which is equivariant along `G → 1`. -/
def inflateMap : TrivialGSpace G Y →ₑ[(1 : G →* Unit)] TrivialGSpace Unit Y where
  toFun y := y
  map_smul' _ _ := rfl

/-- The identity of `Y` as a map which is equivariant along `1 → G`. -/
def underlyingMap : TrivialGSpace Unit Y →ₑ[(1 : Unit →* G)] TrivialGSpace G Y where
  toFun y := y
  map_smul' _ _ := rfl

/-- The functor which equips a complex vector bundle with the trivial action. -/
def inflateFunctor : ContinuousBundle Unit (TrivialGSpace Unit Y) ⥤
    ContinuousBundle G (TrivialGSpace G Y) := resPull (inflateMap G Y) continuous_id

instance : (inflateFunctor G Y).Additive where
  map_add := hom_ext_onFibre fun _ ↦ rfl

/-- The homomorphism `κ : K(Y) → K_G(Y)` which equips a complex vector bundle with the trivial
action. -/
def inflateK : ComplexK Y →+* ContinuousK G (TrivialGSpace G Y) :=
  resK (inflateMap G Y) continuous_id

/-- The homomorphism `K_G(Y) → K(Y)` which forgets the action. -/
def underlyingK : ContinuousK G (TrivialGSpace G Y) →+* ComplexK Y :=
  resK (underlyingMap G Y) continuous_id

theorem inflateK_of (Q : ContinuousBundle Unit (TrivialGSpace Unit Y)) :
    inflateK G Y (SplitK0.of Q) = SplitK0.of ((inflateFunctor G Y).obj Q) :=
  resK_of (inflateMap G Y) continuous_id Q

theorem underlyingK_inflateK (a : ComplexK Y) : underlyingK G Y (inflateK G Y a) = a := by
  refine (resK_resK (inflateMap G Y) continuous_id (underlyingMap G Y) continuous_id
    (χ := MonoidHom.id Unit) ⟨fun y ↦ y, fun _ _ ↦ rfl⟩ continuous_id (fun _ ↦ rfl)
    (fun _ ↦ rfl) a).trans ?_
  exact resK_eq_self _ _ (fun _ ↦ rfl) a

end Inflation

/-! ### Isotypic decomposition -/

section Decomposition

open ContinuousBundle

variable {G : Type u} [Group G] {Y : Type v} [TopologicalSpace Y]

/-- The value of a morphism of product bundles on a space with trivial action, as a homomorphism of
representations. -/
def valueHom {V W : FDRep ℂ G} (u : (trivial G (TrivialGSpace G Y)).obj V ⟶
    (trivial G (TrivialGSpace G Y)).obj W) (y : Y) : V ⟶ W where
  hom := onFibre u y
  comm g := by
    have h := fibreMap_naturality u.val g y
    exact h

/-- The multiplication by a continuous function on the unit bundle. -/
def scalarHom (f : C(Y, ℂ)) : 𝟙_ (ContinuousBundle G (TrivialGSpace G Y)) ⟶ 𝟙_ _ := by
  refine ⟨homOfFun (V := 𝟙_ (FDRep ℂ G)) (W := 𝟙_ (FDRep ℂ G)) (X := TrivialGSpace G Y)
    (fun y ↦ f y • 𝟙 _) fun g y ↦ ?_, ?_⟩
  · rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
    rfl
  · have h : MatrixContinuous fun y : TrivialGSpace G Y ↦ f y • 𝟙 (𝟙_ (FDRep ℂ G)).V :=
      MatrixContinuous.smul_fun f.continuous (.const _)
    exact fun l ↦ (h l).congr fun y ↦ congrArg l
      ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem onFibre_sum {X : Type*} [TopologicalSpace X] [MulAction G X] {E F : ContinuousBundle G X}
    {J : Type*} (s : Finset J) (u : J → (E ⟶ F)) (x : X) :
    onFibre (∑ j ∈ s, u j) x = ∑ j ∈ s, onFibre (u j) x := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons j s hj ih => rw [Finset.sum_cons, Finset.sum_cons, onFibre_add, ih]

theorem onFibre_scalarHom (f : C(Y, ℂ)) (y : Y) :
    onFibre (scalarHom (G := G) f) (y : TrivialGSpace G Y) = f y • 𝟙 (𝟙_ (FGModuleCat ℂ)) := rfl

theorem smul_id_comp_smul_id {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] (A : C)
    (r s : ℂ) : (r • 𝟙 A) ≫ (s • 𝟙 A) = (r * s) • 𝟙 A := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]

theorem sum_scalarHom_comp {J : Type*} [Fintype J] (a b : J → C(Y, ℂ)) (c : C(Y, ℂ))
    (h : ∀ y, ∑ m, a m y * b m y = c y) :
    ∑ m, scalarHom (G := G) (a m) ≫ scalarHom (b m) = scalarHom c := by
  refine hom_ext_onFibre fun y ↦ ?_
  have h1 (m : J) : onFibre (scalarHom (G := G) (a m) ≫ scalarHom (b m)) y =
      (a m y * b m y) • 𝟙 (𝟙_ (FGModuleCat ℂ)) :=
    smul_id_comp_smul_id (𝟙_ (FGModuleCat ℂ)) (a m y) (b m y)
  rw [onFibre_sum]
  exact (Finset.sum_congr rfl fun m _ ↦ h1 m).trans
    (Finset.sum_smul.symm.trans (congrArg (· • 𝟙 (𝟙_ (FGModuleCat ℂ))) (h y)))

omit [TopologicalSpace Y] in
theorem scalarHom_aux {S : FDRep ℂ G} (c : ℂ) :
    (ρ_ S.V).inv ≫ S.V ◁ (c • 𝟙 (𝟙_ (FGModuleCat ℂ))) ≫ (ρ_ S.V).hom = c • 𝟙 S.V := by
  rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]

/-- On a product bundle the multiplication by a function is given by the unit bundle. -/
theorem comp_eq_scalarHom {S V : FDRep ℂ G} (e : (trivial G (TrivialGSpace G Y)).obj V ⟶
    (trivial G (TrivialGSpace G Y)).obj V) (b : S ⟶ V) (d : V ⟶ S) (f : C(Y, ℂ))
    (h : ∀ y, b ≫ valueHom e y ≫ d = f y • 𝟙 S) :
    (trivial G _).map b ≫ e ≫ (trivial G _).map d =
      (ρ_ ((trivial G _).obj S)).inv ≫ (trivial G _).obj S ◁ scalarHom f ≫ (ρ_ _).hom := by
  refine hom_ext_onFibre fun y ↦ ?_
  exact (congrArg (fun m : S ⟶ S ↦ m.hom) (h y)).trans (scalarHom_aux (f y)).symm

variable [Finite G]

/-- **Isotypic decomposition.** The class of a `G`-bundle on a space `Y` with trivial action is a
sum of products of classes of representations with classes of complex vector bundles on `Y`. -/
theorem exists_sum_smul_inflateK [Fintype (SimpleClasses (FDRep ℂ G))]
    (E : ContinuousBundle G (TrivialGSpace G Y)) :
    ∃ a : SimpleClasses (FDRep ℂ G) → ComplexK Y, (SplitK0.of E : ContinuousK G _) =
      ∑ S, (SplitK0.of S.repr : repRing ℂ G) • inflateK G Y (a S) := by
  let V := E.ambient
  let T := trivial G (TrivialGSpace G Y)
  let b (S : SimpleClasses (FDRep ℂ G)) := Module.finBasis ℂ (S.repr ⟶ V)
  let e : T.obj V ⟶ T.obj V := E.projection ≫ E.inclusion
  have he : e ≫ e = e := by
    change (E.projection ≫ E.inclusion) ≫ E.projection ≫ E.inclusion = _
    rw [Category.assoc, reassoc_of% E.inclusion_projection]
  have hS (S : SimpleClasses (FDRep ℂ G)) : 𝟙 S.repr ≠ 0 := id_ne_zero S.repr
  -- the matrix entries of the idempotent
  have hex (S : SimpleClasses (FDRep ℂ G)) (k l) : ∃ f : C(Y, ℂ), ∀ y : Y,
      b S k ≫ valueHom e y ≫ (b S).homDual l = f y • 𝟙 S.repr := by
    have h1 (y : Y) := (b S).comp_homDual (b S k ≫ valueHom e y) l
    obtain ⟨φ, hφ⟩ : ∃ φ : (S.repr.V ⟶ S.repr.V) →ₗ[ℂ] ℂ, φ (𝟙 _) = 1 :=
      Module.Projective.exists_dual_eq_one ℂ fun h ↦ hS S (Action.Hom.ext h)
    have h2 : MatrixContinuous fun y : TrivialGSpace G Y ↦
        (b S k).hom ≫ onFibre e y ≫ ((b S).homDual l).hom :=
      (MatrixContinuous.const _).comp (MatrixContinuous.comp E.regular (.const _))
    refine ⟨⟨fun y ↦ (b S).repr (b S k ≫ valueHom e y) l, (h2 φ).congr fun y ↦ ?_⟩, fun y ↦ ?_⟩
    · have h3 := congrArg (fun m : S.repr ⟶ S.repr ↦ φ m.hom) (h1 y)
      have h4 : φ (((b S).repr (b S k ≫ valueHom e y) l • 𝟙 S.repr : S.repr ⟶ S.repr)).hom =
          (b S).repr (b S k ≫ valueHom e y) l := by
        change φ (((b S).repr (b S k ≫ valueHom e y) l) • 𝟙 S.repr.V) = _
        rw [map_smul, hφ, smul_eq_mul, mul_one]
      rw [← h4, ← h3, Category.assoc]
      rfl
    · rw [← Category.assoc, h1 y]
      rfl
  choose f hf using hex
  have hne (S S' : SimpleClasses (FDRep ℂ G)) (h : S ≠ S') (m : S.repr ⟶ S'.repr) : m = 0 :=
    have := SimpleClasses.homOrthogonal_repr (D := FDRep ℂ G) h
    Subsingleton.elim _ _
  have hid := sum_sum_homDual_comp_eq_id (k := ℂ) V b
  -- the matrices are idempotent
  have hff (S : SimpleClasses (FDRep ℂ G)) (k l) (y : Y) :
      ∑ m, f S k m y * f S m l y = f S k l y := by
    have hy : valueHom e y ≫ valueHom e y = valueHom e y :=
      Action.Hom.ext (congrArg (fun m ↦ onFibre (X := TrivialGSpace G Y) m y) he)
    have h1 : (∑ m, f S k m y * f S m l y) • 𝟙 S.repr = f S k l y • 𝟙 S.repr := by
      rw [← hf S k l y, ← hy]
      calc (∑ m, f S k m y * f S m l y) • 𝟙 S.repr
          = ∑ m, (b S k ≫ valueHom e y ≫ (b S).homDual m) ≫
              b S m ≫ valueHom e y ≫ (b S).homDual l := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [hf, hf, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
        _ = ∑ S', ∑ m, (b S k ≫ valueHom e y ≫ (b S').homDual m) ≫
              b S' m ≫ valueHom e y ≫ (b S).homDual l := by
            symm
            apply Finset.sum_eq_single S
            · intro S' _ h
              refine Finset.sum_eq_zero fun m _ ↦ ?_
              rw [hne S S' h.symm (b S k ≫ _), zero_comp]
            · exact fun h ↦ absurd (Finset.mem_univ S) h
        _ = b S k ≫ valueHom e y ≫ (∑ S', ∑ m, (b S').homDual m ≫ b S' m) ≫
              valueHom e y ≫ (b S).homDual l := by
            simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
        _ = _ := by rw [hid, Category.id_comp, Category.assoc]
    have h2 : (∑ m, f S k m y * f S m l y - f S k l y) • 𝟙 S.repr = 0 := by
      rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (hS S))
  -- the bundles defined by the matrices
  have hQ (S : SimpleClasses (FDRep ℂ G)) : ∃ (Q : ContinuousBundle Unit (TrivialGSpace Unit Y))
      (α : ∀ _ : Fin (Module.finrank ℂ (S.repr ⟶ V)), Q ⟶ 𝟙_ _) (β : ∀ _ : Fin _, 𝟙_ _ ⟶ Q),
      ∑ k, α k ≫ β k = 𝟙 Q ∧ ∀ k l, β k ≫ α l = scalarHom (f S k l) := by
    let n := Module.finrank ℂ (S.repr ⟶ V)
    have : HasFiniteBiproducts (FDRep ℂ Unit) := Abelian.hasFiniteBiproducts
    let B : FDRep ℂ Unit := ⨁ fun _ : Fin n ↦ 𝟙_ (FDRep ℂ Unit)
    let T₁ := trivial Unit (TrivialGSpace Unit Y)
    let π (k : Fin n) : T₁.obj B ⟶ 𝟙_ _ :=
      T₁.map (biproduct.π (fun _ : Fin n ↦ 𝟙_ (FDRep ℂ Unit)) k)
    let ι (k : Fin n) : 𝟙_ _ ⟶ T₁.obj B :=
      T₁.map (biproduct.ι (fun _ : Fin n ↦ 𝟙_ (FDRep ℂ Unit)) k)
    have hι (k l) : ι k ≫ π l = if k = l then 𝟙 _ else 0 := by
      refine (T₁.map_comp _ _).symm.trans ((congrArg T₁.map (biproduct.ι_π _ k l)).trans ?_)
      split_ifs with h
      · exact T₁.map_id _
      · exact T₁.map_zero _ _
    have hπ : ∑ k, π k ≫ ι k = 𝟙 _ := by
      have h := congrArg T₁.map (biproduct.total (f := fun _ : Fin n ↦ 𝟙_ (FDRep ℂ Unit)))
      rw [T₁.map_sum, T₁.map_id] at h
      exact (Finset.sum_congr rfl fun k _ ↦ (T₁.map_comp _ _).symm).trans h
    let P : T₁.obj B ⟶ T₁.obj B := ∑ k, ∑ l, π k ≫ scalarHom (f S k l) ≫ ι l
    have hP (k l) : ι k ≫ P ≫ π l = scalarHom (f S k l) := by
      have h : ι k ≫ P ≫ π l =
          ∑ k', ∑ l', (ι k ≫ π k') ≫ scalarHom (f S k' l') ≫ ι l' ≫ π l := by
        simp only [P, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      rw [h, Finset.sum_eq_single k, Finset.sum_eq_single l, hι, hι, ite_eq_left rfl,
        ite_eq_left rfl,
        Category.id_comp, Category.comp_id]
      · intro l' _ hl
        rw [hι l' l, ite_eq_right hl, comp_zero, comp_zero]
      · exact fun h ↦ absurd (Finset.mem_univ l) h
      · intro k' _ hk
        refine Finset.sum_eq_zero fun l' _ ↦ ?_
        rw [hι k k', ite_eq_right hk.symm, zero_comp]
      · exact fun h ↦ absurd (Finset.mem_univ k) h
    have hf2 (k l) : ∑ m, scalarHom (G := Unit) (f S k m) ≫ scalarHom (f S m l) =
        scalarHom (f S k l) := by
      exact sum_scalarHom_comp _ _ _ (hff S k l)
    have hPP : P ≫ P = P := by
      have h (m : T₁.obj B ⟶ T₁.obj B) : m = ∑ k, ∑ l, π k ≫ (ι k ≫ m ≫ π l) ≫ ι l := by
        have h' : m = (∑ k, π k ≫ ι k) ≫ m ≫ ∑ l, π l ≫ ι l := by
          rw [hπ, Category.id_comp, Category.comp_id]
        refine h'.trans ?_
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Preadditive.comp_sum, Category.assoc]
      rw [h (P ≫ P)]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have h' : ι k ≫ (P ≫ P) ≫ π l = ι k ≫ (P ≫ (∑ m, π m ≫ ι m) ≫ P) ≫ π l := by
        rw [hπ, Category.id_comp]
      have h2 : ι k ≫ (P ≫ (∑ m, π m ≫ ι m) ≫ P) ≫ π l =
          ∑ m, (ι k ≫ P ≫ π m) ≫ ι m ≫ P ≫ π l := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      rw [h', h2]
      simp only [hP]
      exact congrArg (fun m ↦ π k ≫ m ≫ ι l) (hf2 k l)
    obtain ⟨Q, a, b, hab, hba⟩ := IsIdempotentComplete.idempotents_split _ P hPP
    refine ⟨Q, fun k ↦ a ≫ π k, fun k ↦ ι k ≫ b, ?_, fun k l ↦ ?_⟩
    · have h3 : ∑ k, (a ≫ π k) ≫ ι k ≫ b = a ≫ (∑ k, π k ≫ ι k) ≫ b := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      rw [h3, hπ, Category.id_comp, hab]
    · rw [Category.assoc, reassoc_of% hba, hP]
  choose Q α β h1 h2 using hQ
  refine ⟨fun S ↦ SplitK0.of (Q S), ?_⟩
  let R := inflateFunctor G Y
  let α' (S : SimpleClasses (FDRep ℂ G)) (k : Fin (Module.finrank ℂ (S.repr ⟶ V))) :
      R.obj (Q S) ⟶ 𝟙_ _ := R.map (α S k)
  let β' (S : SimpleClasses (FDRep ℂ G)) (k : Fin (Module.finrank ℂ (S.repr ⟶ V))) :
      𝟙_ _ ⟶ R.obj (Q S) := R.map (β S k)
  have h3 : (SplitK0.of E : ContinuousK G _) = ∑ S, SplitK0.of (T.obj S.repr ⊗ R.obj (Q S)) := by
    refine SplitK0.of_eq_sum_tensor E.inclusion_projection _ _ (fun S k ↦ T.map (b S k))
      (fun S k ↦ T.map ((b S).homDual k)) ?_ α' β'
      (fun S ↦ ?_) (fun S S' h k l ↦ ?_) fun S k l ↦ ?_
    · have h4 (S : SimpleClasses (FDRep ℂ G)) (k) :
          T.map ((b S).homDual k) ≫ T.map (b S k) = T.map ((b S).homDual k ≫ b S k) :=
        (T.map_comp _ _).symm
      simp only [h4, ← T.map_sum]
      exact (congrArg T.map hid).trans (T.map_id V)
    · refine Eq.trans ?_ ((congrArg R.map (h1 S)).trans (R.map_id _))
      rw [R.map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (R.map_comp _ _).symm
    · refine hom_ext_onFibre fun y ↦ ?_
      exact congrArg (fun m : S.repr ⟶ S'.repr ↦ m.hom)
        (hne S S' h (b S k ≫ valueHom e y ≫ (b S').homDual l))
    · have h5 : β' S k ≫ α' S l = scalarHom (f S k l) :=
        (R.map_comp _ _).symm.trans (congrArg R.map (h2 S k l))
      rw [h5]
      exact comp_eq_scalarHom e (b S k) ((b S).homDual l) (f S k l) (hf S k l)
  rw [h3]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  refine Eq.trans ?_ (Algebra.smul_def _ _).symm
  exact (SplitK0.of_mul_of _ _).symm.trans
    (congrArg₂ (· * ·) (productBundleK_of G _ S.repr).symm (inflateK_of G Y (Q S)).symm)

end Decomposition

end TopComb.BurnsideRing
