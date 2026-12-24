module

public import TopComb.BurnsideRing.CartanContinuousMaps
public import TopComb.BurnsideRing.CartanContinuousRetract

/-!
# Equivariant K-theory of a disjoint union

Let `Y` be a `G`-space which is the disjoint union of two open `G`-subspaces, given by equivariant
open embeddings `i : X → Y` and `j : X' → Y`. Then the restrictions define an isomorphism
`K_G(Y) ≅ K_G(X) × K_G(X')`. We prove that they are jointly injective
(`TopComb.BurnsideRing.eq_of_pull_eq`) and that each class on `X` is the restriction of a class
on `Y` whose restriction to `X'` is zero (`TopComb.BurnsideRing.exists_extension_by_zero`).

The proofs use the extension by zero of morphisms between product bundles, `extendHom`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology
open scoped Classical

namespace TopComb.BurnsideRing

universe u v w w'

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]
  {Y : Type w} [TopologicalSpace Y] [MulAction G Y] {X' : Type w'} [TopologicalSpace X']
  [MulAction G X']

/-! ### Extension by zero of morphisms of product bundles -/

section Extension

/-- The linear map of the fibres over `x` of a morphism of product bundles. -/
def fibreMap {X : Type*} [MulAction G X] {V W : FDRep ℂ G}
    (f : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj W) (x : X) : V.V ⟶ W.V :=
  f.app (ActionCategory.objEquiv G X x)

/-- The action of `g` on a representation as a morphism. -/
def actionHom (V : FDRep ℂ G) (g : G) : V.V ⟶ V.V := (Action.ρ V g).asHom

variable (i : X →[G] Y) {V W Z : FDRep ℂ G}

omit [TopologicalSpace X] in
theorem fibreMap_naturality (f : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj W)
    (g : G) (x : X) : actionHom V g ≫ fibreMap f (g • x) = fibreMap f x ≫ actionHom W g := by
  let a : ActionCategory.objEquiv G X x ⟶ ActionCategory.objEquiv G X (g • x) :=
    Functor.Elements.homMk g rfl
  exact f.naturality a

omit [TopologicalSpace X] in
theorem fibreMap_ext {f f' : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj W}
    (h : ∀ x, fibreMap f x = fibreMap f' x) : f = f' :=
  NatTrans.ext (funext fun x ↦ h x.back)

omit [TopologicalSpace X] in
theorem fibreMap_comp (f : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj W)
    (f' : (fromPointBundle ℂ G X).obj W ⟶ (fromPointBundle ℂ G X).obj Z) (x : X) :
    fibreMap (f ≫ f') x = fibreMap f x ≫ fibreMap f' x := rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The linear maps of a morphism of product bundles on `X`, extended by zero to `Y`. -/
def extendFun (f : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj W) (y : Y) :
    V.V ⟶ W.V :=
  if h : ∃ x, i x = y then fibreMap f h.choose else 0

variable {i} (hi : Function.Injective i)

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem extendFun_of_notMem (f : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj W)
    {y : Y} (hy : y ∉ Set.range i) : extendFun i f y = 0 :=
  dite_eq_right hy

include hi

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem extendFun_apply (f : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj W)
    (x : X) : extendFun i f (i x) = fibreMap f x := by
  have h : ∃ x', i x' = i x := ⟨x, rfl⟩
  rw [extendFun, dite_eq_left h, hi h.choose_spec]

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem extendFun_naturality (f : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj W)
    (g : G) (y : Y) : actionHom V g ≫ extendFun i f (g • y) =
      extendFun i f y ≫ actionHom W g := by
  by_cases h : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := h
    rw [← map_smul, extendFun_apply hi, extendFun_apply hi, fibreMap_naturality]
  · have h' : g • y ∉ Set.range i := by
      rintro ⟨x, hx⟩
      exact h ⟨g⁻¹ • x, by rw [map_smul, hx, inv_smul_smul]⟩
    rw [extendFun_of_notMem f h, extendFun_of_notMem f h', comp_zero, zero_comp]

/-- The extension by zero of a morphism of product bundles along an injective equivariant map. -/
def extendHom (f : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj W) :
    (fromPointBundle ℂ G Y).obj V ⟶ (fromPointBundle ℂ G Y).obj W where
  app y := extendFun i f y.back
  naturality {y y'} a := by
    have ha : (a.hom : G) • y.back = y'.back := a.map_val
    refine Eq.trans ?_ (extendFun_naturality hi f a.hom y.back)
    rw [ha]
    rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem fibreMap_extendHom (f : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj W)
    (x : X) : fibreMap (extendHom hi f) (i x) = fibreMap f x := extendFun_apply hi f x

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem fibreMap_extendHom_of_notMem
    (f : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj W)
    {y : Y} (hy : y ∉ Set.range i) : fibreMap (extendHom hi f) y = 0 := extendFun_of_notMem f hy

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem extendHom_comp (f : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj W)
    (f' : (fromPointBundle ℂ G X).obj W ⟶ (fromPointBundle ℂ G X).obj Z) :
    extendHom hi (f ≫ f') = extendHom hi f ≫ extendHom hi f' := by
  refine fibreMap_ext fun y ↦ ?_
  rw [fibreMap_comp]
  by_cases h : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := h
    rw [fibreMap_extendHom, fibreMap_extendHom, fibreMap_extendHom, fibreMap_comp]
  · rw [fibreMap_extendHom_of_notMem hi _ h, fibreMap_extendHom_of_notMem hi _ h, zero_comp]

/-- The extension by zero along an open embedding with closed image is continuous. -/
theorem regular_extendHom (ho : IsOpenEmbedding i) (hc : IsClosed (Set.range i))
    {f : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj W} (hf : Regular f) :
    Regular (extendHom hi f) := by
  intro l
  change Continuous fun y ↦ l (extendFun i f y)
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  by_cases h : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := h
    refine ho.continuousAt_iff.1 (((hf l).congr fun x ↦ ?_).continuousAt)
    exact (congrArg l (extendFun_apply hi f x)).symm
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hc.isOpen_compl.mem_nhds h] with z hz
    rw [extendFun_of_notMem f hz, map_zero]

end Extension

/-! ### Gluing -/

section Gluing

open ContinuousBundle

variable (i : X →[G] Y) (j : X' →[G] Y)

/-- The space `Y` is the disjoint union of the open subspaces `i(X)` and `j(X')`. -/
structure IsClopenDecomposition : Prop where
  left : IsOpenEmbedding i
  right : IsOpenEmbedding j
  isCompl : IsCompl (Set.range i) (Set.range j)

variable {i j} (h : IsClopenDecomposition i j)

namespace IsClopenDecomposition

include h

theorem symm : IsClopenDecomposition j i := ⟨h.right, h.left, h.isCompl.symm⟩

theorem isClosed_left : IsClosed (Set.range i) := by
  rw [← isOpen_compl_iff, h.isCompl.compl_eq]
  exact h.right.isOpen_range

theorem notMem_left (x : X') : j x ∉ Set.range i :=
  fun hx ↦ Set.disjoint_left.1 h.isCompl.disjoint hx ⟨x, rfl⟩

theorem exists_eq (y : Y) : (∃ x, i x = y) ∨ ∃ x, j x = y := by
  have := h.isCompl.sup_eq_top
  exact (Set.ext_iff.1 this y).2 trivial

end IsClopenDecomposition

/-- Morphisms of bundles on `Y` are equal if their restrictions to `X` and `X'` are equal. -/
theorem hom_ext_of_pull {E F : ContinuousBundle G Y} {u v : E ⟶ F}
    (h1 : (pull i h.left.continuous).map u = (pull i h.left.continuous).map v)
    (h2 : (pull j h.right.continuous).map u = (pull j h.right.continuous).map v) : u = v := by
  refine Subtype.ext (NatTrans.ext (funext fun y ↦ ?_))
  rcases h.exists_eq y.back with ⟨x, hx⟩ | ⟨x, hx⟩
  · obtain rfl : ActionCategory.objEquiv G Y (i x) = y :=
      (ActionCategory.objEquiv G Y).symm.injective hx
    exact congrArg (fun u ↦ NatTrans.app u.val (ActionCategory.objEquiv G X x)) h1
  · obtain rfl : ActionCategory.objEquiv G Y (j x) = y :=
      (ActionCategory.objEquiv G Y).symm.injective hx
    exact congrArg (fun u ↦ NatTrans.app u.val (ActionCategory.objEquiv G X' x)) h2

/-- The morphism of the ambient product bundles on `Y` given by morphisms on `X` and `X'`. -/
def glueAmbient {E F : ContinuousBundle G Y}
    (a : (pull i h.left.continuous).obj E ⟶ (pull i h.left.continuous).obj F)
    (b : (pull j h.right.continuous).obj E ⟶ (pull j h.right.continuous).obj F) :
    (fromPointBundle ℂ G Y).obj E.ambient ⟶ (fromPointBundle ℂ G Y).obj F.ambient :=
  extendHom (V := E.ambient) (W := F.ambient) h.left.injective
      (((pull i h.left.continuous).obj E).proj ≫ a.val ≫
        ((pull i h.left.continuous).obj F).incl) +
    extendHom (V := E.ambient) (W := F.ambient) h.right.injective
      (((pull j h.right.continuous).obj E).proj ≫ b.val ≫
        ((pull j h.right.continuous).obj F).incl)

/-- The morphism of bundles on `Y` with given restrictions to `X` and `X'`. -/
def glueHom {E F : ContinuousBundle G Y}
    (a : (pull i h.left.continuous).obj E ⟶ (pull i h.left.continuous).obj F)
    (b : (pull j h.right.continuous).obj E ⟶ (pull j h.right.continuous).obj F) : E ⟶ F :=
  ⟨E.incl ≫ glueAmbient h a b ≫ F.proj, by
    change Regular (E.proj ≫ (E.incl ≫ glueAmbient h a b ≫ F.proj) ≫ F.incl)
    have h1 : Regular (glueAmbient h a b) :=
      (regular_extendHom h.left.injective h.left h.isClosed_left a.property).add
        (regular_extendHom h.right.injective h.right h.symm.isClosed_left b.property)
    simpa only [Category.assoc] using E.regular.comp (h1.comp F.regular)⟩

theorem fibreMap_glueAmbient {E F : ContinuousBundle G Y}
    (a : (pull i h.left.continuous).obj E ⟶ (pull i h.left.continuous).obj F)
    (b : (pull j h.right.continuous).obj E ⟶ (pull j h.right.continuous).obj F) (x : X) :
    fibreMap (glueAmbient h a b) (i x) = fibreMap (((pull i h.left.continuous).obj E).proj ≫
      a.val ≫ ((pull i h.left.continuous).obj F).incl) x := by
  refine (congrArg₂ (· + ·) (fibreMap_extendHom h.left.injective _ x)
    (fibreMap_extendHom_of_notMem h.right.injective _ (h.symm.notMem_left x))).trans (add_zero _)

theorem pull_glueHom_left {E F : ContinuousBundle G Y}
    (a : (pull i h.left.continuous).obj E ⟶ (pull i h.left.continuous).obj F)
    (b : (pull j h.right.continuous).obj E ⟶ (pull j h.right.continuous).obj F) :
    (pull i h.left.continuous).map (glueHom h a b) = a := by
  let E' := (pull i h.left.continuous).obj E
  let F' := (pull i h.left.continuous).obj F
  have h1 : E'.incl ≫ (E'.proj ≫ a.val ≫ F'.incl) ≫ F'.proj = a.val := by
    rw [Category.assoc, ContinuousBundle.retract_assoc, Category.assoc, F'.retract,
      Category.comp_id]
  refine Subtype.ext (Eq.trans (NatTrans.ext (funext fun x ↦ ?_)) h1)
  exact congrArg (fun m ↦ E'.incl.app x ≫ m ≫ F'.proj.app x) (fibreMap_glueAmbient h a b x.back)

theorem glueHom_symm {E F : ContinuousBundle G Y}
    (a : (pull i h.left.continuous).obj E ⟶ (pull i h.left.continuous).obj F)
    (b : (pull j h.right.continuous).obj E ⟶ (pull j h.right.continuous).obj F) :
    glueHom h.symm b a = glueHom h a b :=
  Subtype.ext (congrArg (fun m ↦ E.incl ≫ m ≫ F.proj) (add_comm _ _))

theorem pull_glueHom_right {E F : ContinuousBundle G Y}
    (a : (pull i h.left.continuous).obj E ⟶ (pull i h.left.continuous).obj F)
    (b : (pull j h.right.continuous).obj E ⟶ (pull j h.right.continuous).obj F) :
    (pull j h.right.continuous).map (glueHom h a b) = b := by
  rw [← glueHom_symm]
  exact pull_glueHom_left h.symm b a

/-- **Gluing of isomorphisms.** -/
def glueIso {E F : ContinuousBundle G Y}
    (a : (pull i h.left.continuous).obj E ≅ (pull i h.left.continuous).obj F)
    (b : (pull j h.right.continuous).obj E ≅ (pull j h.right.continuous).obj F) : E ≅ F where
  hom := glueHom h a.hom b.hom
  inv := glueHom h a.inv b.inv
  hom_inv_id := hom_ext_of_pull h
    (by rw [Functor.map_comp, pull_glueHom_left, pull_glueHom_left, a.hom_inv_id,
      CategoryTheory.Functor.map_id])
    (by rw [Functor.map_comp, pull_glueHom_right, pull_glueHom_right, b.hom_inv_id,
      CategoryTheory.Functor.map_id])
  inv_hom_id := hom_ext_of_pull h
    (by rw [Functor.map_comp, pull_glueHom_left, pull_glueHom_left, a.inv_hom_id,
      CategoryTheory.Functor.map_id])
    (by rw [Functor.map_comp, pull_glueHom_right, pull_glueHom_right, b.inv_hom_id,
      CategoryTheory.Functor.map_id])

/-! ### The K-groups -/

/-- Two bundles on `Y` with the same class on `X` become isomorphic on `X` after addition of a
product bundle on `Y`. -/
theorem exists_iso_pull_add {X : Type v} [TopologicalSpace X] [MulAction G X] (i : X →[G] Y)
    (hi : Continuous i) (E F : ContinuousBundle G Y)
    (hEF : pullContinuousK i hi (SplitK0.of E) = pullContinuousK i hi (SplitK0.of F)) :
    ∃ U : FDRep ℂ G, Nonempty ((pull i hi).obj E ⊞ (trivial G X).obj U ≅
      (pull i hi).obj F ⊞ (trivial G X).obj U) := by
  rw [pullContinuousK_of, pullContinuousK_of, SplitK0.of_eq_of_iff] at hEF
  obtain ⟨Z, ⟨e⟩⟩ := hEF
  obtain ⟨Z', ⟨e'⟩⟩ := Z.exists_complement
  refine ⟨Z.ambient, ⟨biprod.mapIso (.refl _) e'.symm ≪≫ (biprod.associator _ _ _).symm ≪≫
    biprod.mapIso e (.refl _) ≪≫ biprod.associator _ _ _ ≪≫ biprod.mapIso (.refl _) e'⟩⟩

/-- Addition of a larger bundle. -/
def biprodIsoOfIso {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {P Q S S' T : C} (e : P ⊞ S ≅ Q ⊞ S) (t : T ≅ S ⊞ S') : P ⊞ T ≅ Q ⊞ T :=
  biprod.mapIso (.refl _) t ≪≫ (biprod.associator _ _ _).symm ≪≫ biprod.mapIso e (.refl _) ≪≫
    biprod.associator _ _ _ ≪≫ biprod.mapIso (.refl _) t.symm

/-- Two splittings of an idempotent are isomorphic. -/
def splittingIso {C : Type*} [Category* C] {P Q D : C} {e : D ⟶ D} {a : P ⟶ D} {b : D ⟶ P}
    (hab : a ≫ b = 𝟙 P) (hba : b ≫ a = e) {a' : Q ⟶ D} {b' : D ⟶ Q} (hab' : a' ≫ b' = 𝟙 Q)
    (hba' : b' ≫ a' = e) : P ≅ Q where
  hom := a ≫ b'
  inv := a' ≫ b
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc b', hba', ← hba, Category.assoc, hab, Category.comp_id,
      hab]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc b, hba, ← hba', Category.assoc, hab', Category.comp_id,
      hab']

/-- Functors preserve splittings of idempotents. -/
theorem map_splitting {C C' : Type*} [Category* C] [Category* C'] (K : C ⥤ C') {P D : C}
    {e : D ⟶ D} {a : P ⟶ D} {b : D ⟶ P} (hab : a ≫ b = 𝟙 P) (hba : b ≫ a = e) :
    K.map a ≫ K.map b = 𝟙 _ ∧ K.map b ≫ K.map a = K.map e :=
  ⟨by rw [← K.map_comp, hab, K.map_id], by rw [← K.map_comp, hba]⟩

/-- **The restrictions to `X` and `X'` are jointly injective on `K_G(Y)`.** -/
theorem eq_of_pull_eq {x y : ContinuousK G Y}
    (h1 : pullContinuousK i h.left.continuous x = pullContinuousK i h.left.continuous y)
    (h2 : pullContinuousK j h.right.continuous x = pullContinuousK j h.right.continuous y) :
    x = y := by
  obtain ⟨E, F, hEF⟩ := SplitK0.exists_eq_sub (x - y)
  rw [← sub_eq_zero, ← map_sub, hEF, map_sub, sub_eq_zero] at h1 h2
  rw [← sub_eq_zero, hEF, sub_eq_zero, SplitK0.of_eq_of_iff]
  obtain ⟨U, ⟨u⟩⟩ := exists_iso_pull_add i h.left.continuous E F h1
  obtain ⟨U', ⟨u'⟩⟩ := exists_iso_pull_add j h.right.continuous E F h2
  have := preservesBinaryBiproducts_of_preservesBiproducts (pull i h.left.continuous)
  have := preservesBinaryBiproducts_of_preservesBiproducts (pull j h.right.continuous)
  have := preservesBinaryBiproducts_of_preservesBiproducts (trivial G X)
  have := preservesBinaryBiproducts_of_preservesBiproducts (trivial G X')
  refine ⟨(trivial G Y).obj (U ⊞ U'), ⟨glueIso h ?_ ?_⟩⟩
  · exact (pull i h.left.continuous).mapBiprod _ _ ≪≫
      biprodIsoOfIso u ((trivial G X).mapBiprod U U') ≪≫
        ((pull i h.left.continuous).mapBiprod _ _).symm
  · exact (pull j h.right.continuous).mapBiprod _ _ ≪≫
      biprodIsoOfIso u' ((trivial G X').mapBiprod U U' ≪≫ biprod.braiding _ _) ≪≫
        ((pull j h.right.continuous).mapBiprod _ _).symm

/-- **Extension by zero.** Each class on `X` is the restriction of a class on `Y` whose restriction
to `X'` is zero. -/
theorem exists_extension_by_zero (x : ContinuousK G X) :
    ∃ y : ContinuousK G Y, pullContinuousK i h.left.continuous y = x ∧
      pullContinuousK j h.right.continuous y = 0 := by
  have key (E : ContinuousBundle G X) : ∃ y : ContinuousK G Y,
      pullContinuousK i h.left.continuous y = SplitK0.of E ∧
        pullContinuousK j h.right.continuous y = 0 := by
    let q := extendHom h.left.injective (E.proj ≫ E.incl)
    have hq : Regular (𝟙 ((fromPointBundle ℂ G Y).obj E.ambient) ≫ q ≫ 𝟙 _) := by
      rw [Category.id_comp, Category.comp_id]
      exact regular_extendHom h.left.injective h.left h.isClosed_left E.regular
    let e : (trivial G Y).obj E.ambient ⟶ (trivial G Y).obj E.ambient := ⟨q, hq⟩
    have he : e ≫ e = e := Subtype.ext (by
      change q ≫ q = q
      rw [← extendHom_comp, E.idempotent])
    obtain ⟨F, a, b, hab, hba⟩ := IsIdempotentComplete.idempotents_split _ e he
    have h1 : (pull i h.left.continuous).map e = E.projection ≫ E.inclusion :=
      Subtype.ext (fibreMap_ext fun x ↦ fibreMap_extendHom h.left.injective _ x)
    have h2 : (pull j h.right.continuous).map e = 0 :=
      Subtype.ext (fibreMap_ext fun x ↦ fibreMap_extendHom_of_notMem h.left.injective _
        (h.notMem_left x))
    refine ⟨SplitK0.of F, ?_, ?_⟩
    · rw [pullContinuousK_of]
      obtain ⟨h3, h4⟩ := map_splitting (pull i h.left.continuous) hab hba
      exact SplitK0.of_congr (splittingIso h3 h4 E.inclusion_projection h1.symm)
    · rw [pullContinuousK_of]
      obtain ⟨h3, h4⟩ := map_splitting (pull j h.right.continuous) hab hba
      refine SplitK0.of_eq_zero_of_isZero ((IsZero.iff_id_eq_zero _).2 ?_)
      calc 𝟙 ((pull j h.right.continuous).obj F)
          = (pull j h.right.continuous).map a ≫ ((pull j h.right.continuous).map b ≫
              (pull j h.right.continuous).map a) ≫ (pull j h.right.continuous).map b := by
            rw [Category.assoc, h3, Category.comp_id, h3]
        _ = 0 := by rw [h4, h2, zero_comp, comp_zero]
  obtain ⟨E, F, rfl⟩ := SplitK0.exists_eq_sub x
  obtain ⟨y, h1, h2⟩ := key E
  obtain ⟨z, h3, h4⟩ := key F
  exact ⟨y - z, by rw [map_sub, h1, h3], by rw [map_sub, h2, h4, sub_zero]⟩

end Gluing

end TopComb.BurnsideRing
