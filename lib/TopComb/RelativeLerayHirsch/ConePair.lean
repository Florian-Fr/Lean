module

public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TopComb.Cohomology.LerayHirschCover

/-!
# The cone on a subspace, relatively

For a subset `A` of a space `F` let `K = F ∪ CA` be the union of `F` and the cone on `A`, here with
the coarse topology: the points are the pairs `(t, x)`, `0 < t ≤ 1`, with `x ∈ A` or `t = 1`, and
the cone point with `t = 0`. The open subset `K₀ = {t < 1}` is contractible, and for every space `S`
the maps of pairs

`(S × F, S × A) ← (S × K₁, S × (K₁ ∩ K₀)) → (S × K, S × K₀)`, `K₁ = {t > 0}`,

induce isomorphisms in singular cohomology: the first one, `(t, x) ↦ x`, consists of homotopy
equivalences, the second one is an excision. There is no condition on `A ⊆ F`.

* `ConePair.prodPair S B`: the pair `(S × X, S × B)`;
* `ConePair.isIso_prodPairMap_of_homotopyEquiv`: products of `S` with homotopy equivalences;
* `ConePair.isIso_toBase`, `ConePair.isIso_toCone`: the two isomorphisms;
* `ConePair.contractibleSpace_tip`: `K₀` is contractible.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology TopCat

universe w

namespace TopComb.ConePair

/-! ### Products of a space with a pair -/

section Product

variable (S : TopCat.{w}) {X Y Z : TopCat.{w}}

/-- The pair `(S × X, S × B)`. -/
abbrev prodPair (B : Set X) : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (S × X)) (Prod.snd ⁻¹' B)

/-- The map of pairs `S × (X, B) ⟶ S × (Y, B')` induced by `g : (X, B) ⟶ (Y, B')`. -/
def prodPairMap (g : X ⟶ Y) {B : Set X} {B' : Set Y} (hg : MapsTo g B B') :
    prodPair S B ⟶ prodPair S B' :=
  TopPair.ofSubsetMap (X := TopCat.of (S × X)) (Y := TopCat.of (S × Y))
    (TopCat.ofHom ((ContinuousMap.id S).prodMap g.hom)) fun _ h ↦ hg h

@[simp]
theorem prodPairMap_fst_apply (g : X ⟶ Y) {B : Set X} {B' : Set Y} (hg : MapsTo g B B')
    (p : S × X) : TopPair.Hom.fst (prodPairMap S g hg) p = (p.1, g p.2) :=
  TopPair.ofSubsetMap_fst_apply _ _ _

variable {S} in
/-- The inclusion `(X, B) ⟶ S × (X, B)` of the fibre over `x`. -/
def fiberIncl (x : S) (B : Set X) : TopPair.ofSubset B ⟶ prodPair S B :=
  TopPair.ofSubsetMap (Y := TopCat.of (S × X))
    (TopCat.ofHom ((ContinuousMap.const X x).prodMk (ContinuousMap.id X))) fun _ h ↦ h

variable {S} in
@[simp]
theorem fiberIncl_fst_apply (x : S) (B : Set X) (y : X) :
    TopPair.Hom.fst (fiberIncl x B) y = (x, y) :=
  TopPair.ofSubsetMap_fst_apply _ _ _

theorem fiberIncl_comp_prodPairMap (x : S) (g : X ⟶ Y) {B : Set X} {B' : Set Y}
    (hg : MapsTo g B B') :
    fiberIncl x B ≫ prodPairMap S g hg = TopPair.ofSubsetMap g hg ≫ fiberIncl x B' :=
  TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ rfl

/-- The product of a space with a homotopy equivalence of pairs induces isomorphisms in
cohomology. -/
theorem isIso_prodPairMap_of_homotopyEquiv (g : X ⟶ Y) {B : Set X} {B' : Set Y}
    (hg : MapsTo g B B') (e : ContinuousMap.HomotopyEquiv X Y) (he : e.toFun = g.hom)
    (e' : ContinuousMap.HomotopyEquiv B B') (he' : ∀ b, (e'.toFun b : Y) = g b)
    (k : Type w) [CommRing k] (M : ModuleCat.{w} k) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M)
      (prodPairMap S g hg) n) := by
  refine TopPair.isIso_singularCohomologyMap_of_forall_isIso _ (fun m ↦ ?_) (fun m ↦ ?_) n
  · have h := ((ContinuousMap.HomotopyEquiv.refl S).prodCongr e).isIso_singularCohomologyMap
      (ModuleCat.of k k) k M m
    have h₁ : TopPair.Hom.fst (prodPairMap S g hg) =
        TopCat.ofHom ((ContinuousMap.HomotopyEquiv.refl S).prodCongr e).toFun :=
      TopCat.ext fun p ↦ (prodPairMap_fst_apply S g hg p).trans
        (Prod.ext rfl (DFunLike.congr_fun he p.2).symm)
    rw [h₁]
    exact h
  · let H {W : TopCat.{w}} (C : Set W) :
        ((Prod.snd ⁻¹' C : Set (S × W)) : Type w) ≃ₜ S × C :=
      { toFun := fun p ↦ (p.1.1, ⟨p.1.2, p.2⟩)
        invFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have h := (((H B).toHomotopyEquiv.trans ((ContinuousMap.HomotopyEquiv.refl S).prodCongr
      e')).trans (H B').symm.toHomotopyEquiv).isIso_singularCohomologyMap (ModuleCat.of k k) k M m
    have h₁ : TopPair.Hom.snd (prodPairMap S g hg) = TopCat.ofHom (((H B).toHomotopyEquiv.trans
        ((ContinuousMap.HomotopyEquiv.refl S).prodCongr e')).trans
          (H B').symm.toHomotopyEquiv).toFun :=
      TopCat.ext fun p ↦ Subtype.ext ((TopPair.ofSubsetMap_snd_apply _ _ p).trans
        (Prod.ext rfl (he' ⟨p.1.2, p.2⟩).symm))
    rw [h₁]
    exact h

/-- A map of pairs induces isomorphisms in cohomology if its product with a point does. -/
theorem isIso_ofSubsetMap_of_prod (g : X ⟶ Y) {B : Set X} {B' : Set Y} (hg : MapsTo g B B')
    (k : Type w) [CommRing k] (M : ModuleCat.{w} k) (n : ℕ)
    (h : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M)
      (prodPairMap (TopCat.of PUnit.{w + 1}) g hg) n)) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M)
      (TopPair.ofSubsetMap g hg) n) := by
  have hi {W : TopCat.{w}} (C : Set W) : IsIso (TopPair.singularCohomologyMap
      (R := ModuleCat.of k k) (k := k) (M := M)
      (fiberIncl (S := TopCat.of PUnit.{w + 1}) PUnit.unit C) n) := by
    refine TopPair.isIso_singularCohomologyMap_of_forall_isIso _ (fun m ↦ ?_) (fun m ↦ ?_) n
    · have h₁ : TopPair.Hom.fst (fiberIncl (S := TopCat.of PUnit.{w + 1}) PUnit.unit C) =
          TopCat.ofHom (Homeomorph.punitProd W).symm.toHomotopyEquiv.toFun :=
        TopCat.ext fun p ↦ fiberIncl_fst_apply _ _ _
      rw [h₁]
      exact ((Homeomorph.punitProd W).symm.toHomotopyEquiv).isIso_singularCohomologyMap
        (ModuleCat.of k k) k M m
    · let H : C ≃ₜ ((Prod.snd ⁻¹' C : Set (PUnit.{w + 1} × W)) : Type w) :=
        { toFun := fun p ↦ ⟨(PUnit.unit, p.1), p.2⟩
          invFun := fun p ↦ ⟨p.1.2, p.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      have h₁ : TopPair.Hom.snd (fiberIncl (S := TopCat.of PUnit.{w + 1}) PUnit.unit C) =
          TopCat.ofHom H.toHomotopyEquiv.toFun :=
        TopCat.ext fun p ↦ Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ p)
      rw [h₁]
      exact H.toHomotopyEquiv.isIso_singularCohomologyMap (ModuleCat.of k k) k M m
  have h₁ := congrArg (fun f ↦ TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := M) f n) (fiberIncl_comp_prodPairMap (TopCat.of PUnit.{w + 1}) PUnit.unit g hg)
  simp only [TopPair.singularCohomologyMap_comp] at h₁
  have h₂ := hi B
  have h₃ := hi B'
  have h₄ : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M)
      (fiberIncl (S := TopCat.of PUnit.{w + 1}) PUnit.unit B') n ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap g hg) n) := by
    rw [← h₁]
    infer_instance
  exact IsIso.of_isIso_comp_left (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := M) (fiberIncl (S := TopCat.of PUnit.{w + 1}) PUnit.unit B') n) _

end Product

/-! ### A space with an additional point -/

/-- The space `F` with an additional point `∗` whose only neighbourhood is the whole space. -/
def PointExt (F : Type w) : Type w := Option F

/-- The additional point. -/
def PointExt.pt {F : Type w} : PointExt F := (none : Option F)

/-- The points of `F`. -/
def PointExt.of {F : Type w} (x : F) : PointExt F := (some x : Option F)

theorem PointExt.of_injective {F : Type w} : Function.Injective (PointExt.of (F := F)) :=
  Option.some_injective F

theorem PointExt.of_ne_pt {F : Type w} (x : F) : PointExt.of x ≠ PointExt.pt :=
  Option.some_ne_none x

theorem PointExt.eq_pt_or {F : Type w} (y : PointExt F) : y = PointExt.pt ∨ ∃ x, y = .of x := by
  cases y with
  | none => exact Or.inl rfl
  | some x => exact Or.inr ⟨x, rfl⟩

section PointExt

variable {F : Type w} [TopologicalSpace F]

instance : TopologicalSpace (PointExt F) where
  IsOpen U := IsOpen (PointExt.of ⁻¹' U) ∧ (PointExt.pt ∈ U → U = univ)
  isOpen_univ := ⟨isOpen_univ, fun _ ↦ rfl⟩
  isOpen_inter := fun U V hU hV ↦ ⟨hU.1.inter hV.1, fun h ↦ by
    rw [hU.2 h.1, hV.2 h.2, univ_inter]⟩
  isOpen_sUnion := fun s hs ↦ by
    refine ⟨?_, fun ⟨U, hU, h⟩ ↦ univ_subset_iff.1 ((hs U hU).2 h ▸ subset_sUnion_of_mem hU)⟩
    rw [preimage_sUnion]
    exact isOpen_biUnion fun U hU ↦ (hs U hU).1

theorem continuous_pointExt {Z : Type*} [TopologicalSpace Z] {f : Z → PointExt F}
    (h : ∀ U : Set F, IsOpen U → IsOpen {z | ∃ x ∈ U, f z = .of x}) : Continuous f := by
  refine ⟨fun U hU ↦ ?_⟩
  by_cases h₀ : PointExt.pt ∈ U
  · rw [hU.2 h₀, preimage_univ]
    exact isOpen_univ
  · convert h _ hU.1 using 1
    ext z
    constructor
    · intro hz
      rcases (f z).eq_pt_or with hf | ⟨x, hf⟩
      · exact absurd (hf ▸ hz) h₀
      · exact ⟨x, by rwa [mem_preimage, hf] at hz, hf⟩
    · rintro ⟨x, hx, hz⟩
      change f z ∈ U
      rw [hz]
      exact hx

theorem isOpen_setOf_eq_some {Z : Type*} [TopologicalSpace Z] {f : Z → PointExt F}
    (hf : Continuous f) {U : Set F} (hU : IsOpen U) : IsOpen {z | ∃ x ∈ U, f z = .of x} := by
  have h : IsOpen (PointExt.of '' U) := by
    refine ⟨?_, fun ⟨x, _, hx⟩ ↦ absurd hx (PointExt.of_ne_pt x)⟩
    rwa [preimage_image_eq _ PointExt.of_injective]
  convert h.preimage hf using 1
  ext z
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ eq_comm

end PointExt

/-! ### The union of a space and the cone on a subspace -/

variable {F : TopCat.{w}} (A : Set F)

/-- The points of `F ∪ CA`: the cone point, and the pairs `(t, x)`, `0 < t ≤ 1`, with `x ∈ A` or
`t = 1`. -/
def IsConePoint (p : ℝ × PointExt F) : Prop :=
  (p.1 = 0 ∧ p.2 = .pt) ∨ ∃ x : F, p.2 = .of x ∧ 0 < p.1 ∧ p.1 ≤ 1 ∧ (x ∈ A ∨ p.1 = 1)

/-- The union `K = F ∪ CA` of `F` and the cone on `A`, with the coarse topology. -/
def Cone : TopCat.{w} := TopCat.of (ULift.{w} {p : ℝ × PointExt F // IsConePoint A p})

namespace Cone

variable {A}

/-- The cone coordinate. -/
def height (p : Cone A) : ℝ := p.down.1.1

/-- The coordinate in `F ∪ {∗}`. -/
def label (p : Cone A) : PointExt F := p.down.1.2

theorem continuous_height : Continuous (height (A := A)) :=
  continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)

theorem continuous_label : Continuous (label (A := A)) :=
  continuous_snd.comp (continuous_subtype_val.comp continuous_uliftDown)

/-- The point with given coordinates. -/
def mk (t : ℝ) (y : PointExt F) (h : IsConePoint A (t, y)) : Cone A := ⟨⟨(t, y), h⟩⟩

theorem continuous_mk {Z : Type*} [TopologicalSpace Z] {t : Z → ℝ} {y : Z → PointExt F}
    (ht : Continuous t) (hy : Continuous y) (h : ∀ z, IsConePoint A (t z, y z)) :
    Continuous fun z ↦ (mk (t z) (y z) (h z) : Cone A) :=
  continuous_uliftUp.comp ((ht.prodMk hy).subtype_mk _)

theorem ext {p q : Cone A} (h₁ : height p = height q) (h₂ : label p = label q) : p = q :=
  congrArg ULift.up (Subtype.ext (Prod.ext h₁ h₂) : p.down = q.down)

theorem exists_label {p : Cone A} (hp : 0 < height p) :
    ∃ x : F, label p = .of x ∧ height p ≤ 1 ∧ (x ∈ A ∨ height p = 1) := by
  rcases p.down.2 with h | ⟨x, h₁, -, h₂⟩
  · exact absurd h.1 hp.ne'
  · exact ⟨x, h₁, h₂⟩

theorem height_nonneg (p : Cone A) : 0 ≤ height p := by
  rcases p.down.2 with h | ⟨x, -, h, -⟩
  exacts [h.1.ge, h.le]

theorem label_eq_none {p : Cone A} (hp : ¬0 < height p) : label p = .pt := by
  rcases p.down.2 with h | ⟨x, -, h, -⟩
  exacts [h.2, absurd h hp]

end Cone

open Cone

/-- The open cone `K₀ = {t < 1}`. -/
def tip : Set (Cone A) := {p | height p < 1}

/-- The complement `K₁ = {t > 0}` of the cone point. -/
def away : Set (Cone A) := {p | 0 < height p}

theorem isOpen_tip : IsOpen (tip A) := isOpen_lt continuous_height continuous_const

theorem isOpen_away : IsOpen (away A) := isOpen_lt continuous_const continuous_height

/-- The open cone is contractible. -/
instance contractibleSpace_tip : ContractibleSpace (tip A) := by
  classical
  have h₀ : IsConePoint A (0, .pt) := Or.inl ⟨rfl, rfl⟩
  let c : tip A := ⟨mk 0 .pt h₀, show (0 : ℝ) < 1 from one_pos⟩
  let y (z : unitInterval × tip A) : PointExt F :=
    if 0 < (1 - (z.1 : ℝ)) * height z.2.1 then label z.2.1 else .pt
  have ht : Continuous fun z : unitInterval × tip A ↦ (1 - (z.1 : ℝ)) * height z.2.1 :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_height.comp (continuous_subtype_val.comp continuous_snd))
  have hy : Continuous y := by
    refine continuous_pointExt fun U hU ↦ ?_
    have h₁ : {z | ∃ x ∈ U, y z = .of x} = {z | 0 < (1 - (z.1 : ℝ)) * height z.2.1} ∩
        {z | ∃ x ∈ U, label z.2.1 = .of x} := by
      ext z
      by_cases hz : 0 < (1 - (z.1 : ℝ)) * height z.2.1
      · have : y z = label z.2.1 := ite_eq_left hz
        simp [this, hz]
      · have : y z = .pt := ite_eq_right hz
        simp only [mem_ofPred_eq, this, mem_inter_iff, hz, false_and, iff_false]
        rintro ⟨x, -, hx⟩
        exact PointExt.of_ne_pt x hx.symm
    rw [h₁]
    exact (isOpen_lt continuous_const ht).inter (isOpen_setOf_eq_some
      (continuous_label.comp (continuous_subtype_val.comp continuous_snd)) hU)
  have hK (z : unitInterval × tip A) : IsConePoint A ((1 - (z.1 : ℝ)) * height z.2.1, y z) := by
    by_cases hz : 0 < (1 - (z.1 : ℝ)) * height z.2.1
    · have hp : 0 < height z.2.1 := (height_nonneg z.2.1).lt_of_ne' fun h ↦ by simp [h] at hz
      obtain ⟨x, h₁, h₂, h₃⟩ := exists_label hp
      refine Or.inr ⟨x, (ite_eq_left hz).trans h₁, hz, ?_, Or.inl ?_⟩
      · nlinarith [z.1.2.1, z.1.2.2]
      · exact h₃.resolve_right (ne_of_lt z.2.2)
    · refine Or.inl ⟨le_antisymm (not_lt.1 hz) ?_, ite_eq_right hz⟩
      exact mul_nonneg (by linarith [z.1.2.2]) (height_nonneg _)
  have hlt (z : unitInterval × tip A) : mk _ _ (hK z) ∈ tip A := by
    change (1 - (z.1 : ℝ)) * height z.2.1 < 1
    have h₁ : height z.2.1 < 1 := z.2.2
    nlinarith [z.1.2.1, z.1.2.2, height_nonneg z.2.1]
  refine (contractible_iff_id_nullhomotopic _).2 ⟨c, ⟨{
    toFun := fun z ↦ ⟨mk _ _ (hK z), hlt z⟩
    continuous_toFun := (continuous_mk ht hy hK).subtype_mk _
    map_zero_left := fun p ↦ Subtype.ext (Cone.ext ?_ ?_)
    map_one_left := fun p ↦ Subtype.ext (Cone.ext ?_ ?_) }⟩⟩
  · change (1 - ((0 : unitInterval) : ℝ)) * height p.1 = height p.1
    simp
  · change y (0, p) = label p.1
    by_cases hz : 0 < (1 - (((0 : unitInterval), p).1 : ℝ)) * height p.1
    · exact ite_eq_left hz
    · refine (ite_eq_right hz).trans (label_eq_none (by simpa using hz)).symm
  · change (1 - ((1 : unitInterval) : ℝ)) * height p.1 = 0
    simp
  · refine ite_eq_right ?_
    simp

/-- The part `K₁ ∩ K₀` of `K₁`. -/
def awayTip : Set (TopCat.of (away A)) := {p | height p.1 < 1}

/-- The projection `K₁ → F`, `(t, x) ↦ x`. -/
def awayProj : TopCat.of (away A) ⟶ F :=
  TopCat.ofHom ⟨fun p ↦ (exists_label p.2).choose, by
    refine continuous_def.2 fun U hU ↦ ?_
    convert isOpen_setOf_eq_some (continuous_label.comp
      (continuous_subtype_val (p := (· ∈ away A)))) hU using 1
    ext p
    have h := (exists_label p.2).choose_spec.1
    constructor
    · exact fun hp ↦ ⟨_, hp, h⟩
    · rintro ⟨x, hx, hp⟩
      have : (exists_label p.2).choose = x := PointExt.of_injective (h.symm.trans hp)
      exact show (exists_label p.2).choose ∈ U by rwa [this]⟩

variable {A}

theorem label_eq (p : away A) : label p.1 = .of (awayProj A p) :=
  (exists_label p.2).choose_spec.1

theorem awayProj_eq {p : away A} {x : F} (h : label p.1 = .of x) : awayProj A p = x :=
  PointExt.of_injective ((label_eq p).symm.trans h)

theorem height_le_one (p : away A) : height p.1 ≤ 1 := (exists_label p.2).choose_spec.2.1

theorem awayProj_mem (p : away A) : awayProj A p ∈ A ∨ height p.1 = 1 :=
  (exists_label p.2).choose_spec.2.2

theorem mapsTo_awayProj : MapsTo (awayProj A) (awayTip A) A := fun p hp ↦
  (awayProj_mem p).resolve_right (ne_of_lt hp)

theorem continuous_some : Continuous (fun x : F ↦ PointExt.of x) :=
  continuous_pointExt fun U hU ↦ by
    convert hU using 1
    ext x
    exact ⟨fun ⟨y, hy, h⟩ ↦ PointExt.of_injective h ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩

/-- The point `(t, x)` of `K₁`. -/
def awayMk (t : ℝ) (x : F) (h₀ : 0 < t) (h₁ : t ≤ 1) (h : x ∈ A ∨ t = 1) : away A :=
  ⟨mk t (.of x) (Or.inr ⟨x, rfl, h₀, h₁, h⟩), h₀⟩

theorem continuous_awayMk {Z : Type*} [TopologicalSpace Z] {t : Z → ℝ} {x : Z → F}
    (ht : Continuous t) (hx : Continuous x) (h₀ : ∀ z, 0 < t z) (h₁ : ∀ z, t z ≤ 1)
    (h : ∀ z, x z ∈ A ∨ t z = 1) :
    Continuous fun z ↦ (awayMk (t z) (x z) (h₀ z) (h₁ z) (h z) : away A) :=
  (continuous_mk ht (continuous_some.comp hx) _).subtype_mk _

theorem awayProj_awayMk (t : ℝ) (x : F) (h₀ h₁ h) :
    awayProj A (awayMk t x h₀ h₁ h) = x := awayProj_eq rfl

theorem away_ext {p q : away A} (h₁ : height p.1 = height q.1)
    (h₂ : awayProj A p = awayProj A q) : p = q :=
  Subtype.ext (Cone.ext h₁ (by rw [label_eq, label_eq, h₂]))

variable (A)

omit A in
theorem homotopic_of_eq {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f g : C(Y, Z)}
    (h : ∀ y, f y = g y) : f.Homotopic g := by
  rw [ContinuousMap.ext h]

/-- The point of height `(1 - s) t₀ + s t` over the label of a point of height `t`. -/
def slide (t₀ : ℝ) (h₀ : 0 < t₀) (h₁ : t₀ ≤ 1) (s : unitInterval) (p : away A)
    (h : awayProj A p ∈ A ∨ t₀ = 1) : away A :=
  awayMk ((1 - (s : ℝ)) * t₀ + s * height p.1) (awayProj A p)
    (by
      have h₂ : 0 < height p.1 := p.2
      rcases (s.2.1 : (0 : ℝ) ≤ s).eq_or_lt with h₃ | h₃
      · rw [← h₃]
        linarith
      · nlinarith [s.2.2, mul_pos h₃ h₂])
    (by nlinarith [s.2.1, s.2.2, height_le_one p])
    (by
      rcases h with h | h
      · exact Or.inl h
      · exact (awayProj_mem p).imp_right fun h' ↦ by
          rw [h, h']
          ring)

theorem continuous_slide {Z : Type*} [TopologicalSpace Z] {t₀ : ℝ} (h₀ : 0 < t₀) (h₁ : t₀ ≤ 1)
    {s : Z → unitInterval} {p : Z → away A} (hs : Continuous s) (hp : Continuous p)
    (h : ∀ z, awayProj A (p z) ∈ A ∨ t₀ = 1) :
    Continuous fun z ↦ slide A t₀ h₀ h₁ (s z) (p z) (h z) := by
  have h₂ : Continuous fun z ↦ (s z : ℝ) := continuous_subtype_val.comp hs
  refine continuous_awayMk ?_ ((awayProj A).hom.continuous.comp hp) _ _ _
  exact ((continuous_const.sub h₂).mul continuous_const).add
    (h₂.mul (continuous_height.comp (continuous_subtype_val.comp hp)))

theorem slide_zero (t₀ : ℝ) (h₀ h₁) (p : away A) (h) :
    slide A t₀ h₀ h₁ 0 p h = awayMk t₀ (awayProj A p) h₀ h₁ h :=
  away_ext (show (1 - ((0 : unitInterval) : ℝ)) * t₀ + ((0 : unitInterval) : ℝ) * height p.1 = t₀ by
    simp) ((awayProj_awayMk _ _ _ _ _).trans (awayProj_awayMk _ _ _ _ _).symm)

theorem slide_one (t₀ : ℝ) (h₀ h₁) (p : away A) (h) : slide A t₀ h₀ h₁ 1 p h = p :=
  away_ext (show (1 - ((1 : unitInterval) : ℝ)) * t₀ + ((1 : unitInterval) : ℝ) * height p.1 =
    height p.1 by simp) (awayProj_awayMk _ _ _ _ _)

theorem slide_mem_awayTip {t₀ : ℝ} (h₀ : 0 < t₀) (h₁ : t₀ < 1) (s : unitInterval)
    (p : awayTip A) (h) : slide A t₀ h₀ h₁.le s p.1 h ∈ awayTip A := by
  change (1 - (s : ℝ)) * t₀ + s * height p.1.1 < 1
  have h₂ : height p.1.1 < 1 := p.2
  rcases (s.2.2 : (s : ℝ) ≤ 1).eq_or_lt with h₃ | h₃
  · rw [h₃]
    linarith
  · nlinarith [s.2.1]

/-- The projection `K₁ → F` is a homotopy equivalence. -/
def awayEquiv : ContinuousMap.HomotopyEquiv (away A) F where
  toFun := (awayProj A).hom
  invFun := ⟨fun x ↦ awayMk 1 x one_pos le_rfl (Or.inr rfl),
    continuous_awayMk continuous_const continuous_id _ _ _⟩
  left_inv := ⟨{
    toFun := fun z ↦ slide A 1 one_pos le_rfl z.1 z.2 (Or.inr rfl)
    continuous_toFun := continuous_slide A _ _ continuous_fst continuous_snd _
    map_zero_left := fun p ↦ slide_zero A 1 _ _ p _
    map_one_left := fun p ↦ slide_one A 1 _ _ p _ }⟩
  right_inv := homotopic_of_eq fun x ↦ awayProj_awayMk 1 x one_pos le_rfl (Or.inr rfl)

/-- The projection `K₁ ∩ K₀ → A`. -/
def awayTipProj : C(awayTip A, A) :=
  ⟨fun p ↦ ⟨awayProj A p.1, mapsTo_awayProj p.2⟩,
    ((awayProj A).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The projection `K₁ ∩ K₀ → A` is a homotopy equivalence. -/
def awayTipEquiv : ContinuousMap.HomotopyEquiv (awayTip A) A where
  toFun := awayTipProj A
  invFun := ⟨fun x ↦ ⟨awayMk (1 / 2) x.1 one_half_pos one_half_lt_one.le (Or.inl x.2),
      show (1 / 2 : ℝ) < 1 from one_half_lt_one⟩,
    (continuous_awayMk continuous_const continuous_subtype_val _ _ _).subtype_mk _⟩
  left_inv := ⟨{
    toFun := fun z ↦ ⟨slide A (1 / 2) one_half_pos one_half_lt_one.le z.1 z.2.1
      (Or.inl (mapsTo_awayProj z.2.2)), slide_mem_awayTip A _ one_half_lt_one _ z.2 _⟩
    continuous_toFun := (continuous_slide A _ _ continuous_fst
      (continuous_subtype_val.comp continuous_snd) _).subtype_mk _
    map_zero_left := fun p ↦ Subtype.ext (slide_zero A (1 / 2) one_half_pos
      one_half_lt_one.le p.1 (Or.inl (mapsTo_awayProj p.2)))
    map_one_left := fun p ↦ Subtype.ext (slide_one A (1 / 2) one_half_pos
      one_half_lt_one.le p.1 (Or.inl (mapsTo_awayProj p.2))) }⟩
  right_inv := homotopic_of_eq fun x ↦ Subtype.ext
    (awayProj_awayMk (1 / 2) x.1 one_half_pos one_half_lt_one.le (Or.inl x.2))

theorem awayTipEquiv_apply (p : awayTip A) :
    ((awayTipEquiv A).toFun p : F) = awayProj A p.1 := rfl

/-- The inclusion `K₁ → K`. -/
def awayIncl : TopCat.of (away A) ⟶ Cone A := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

theorem mapsTo_awayIncl : MapsTo (awayIncl A) (awayTip A) (tip A) := fun _ h ↦ h

/-- The map `S × (K₁, K₁ ∩ K₀) → S × (F, A)` induces isomorphisms in cohomology. -/
theorem isIso_toBase (S : TopCat.{w}) (k : Type w) [CommRing k] (M : ModuleCat.{w} k) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M)
      (prodPairMap S (awayProj A) mapsTo_awayProj) n) :=
  isIso_prodPairMap_of_homotopyEquiv S _ _ (awayEquiv A) rfl (awayTipEquiv A)
    (awayTipEquiv_apply A) k M n

/-- The map `S × (K₁, K₁ ∩ K₀) → S × (K, K₀)` induces isomorphisms in cohomology. -/
theorem isIso_toCone (S : TopCat.{w}) (k : Type w) [CommRing k] (M : ModuleCat.{w} k) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M)
      (prodPairMap S (awayIncl A) (mapsTo_awayIncl A)) n) := by
  have hfst : TopPair.Hom.fst (prodPairMap S (awayIncl A) (mapsTo_awayIncl A)) =
      TopCat.ofHom ((ContinuousMap.id S).prodMap (awayIncl A).hom) := TopPair.ofSubsetMap_fst _ _
  refine TopPair.isIso_singularCohomologyMap_of_open_cover _ (by
      rw [hfst]
      exact IsEmbedding.id.prodMap IsEmbedding.subtypeVal) (fun x hx ↦ ?_)
    (fun b : Bool ↦ bif b then (Prod.snd ⁻¹' tip A : Set (S × Cone A)) else Prod.snd ⁻¹' away A)
    (fun b ↦ ?_) ?_ (fun b ↦ ?_) n
  · rw [TopPair.range_ofSubset_map] at hx ⊢
    rw [hfst] at hx
    exact hx
  · cases b
    exacts [(isOpen_away A).preimage continuous_snd, (isOpen_tip A).preimage continuous_snd]
  · refine eq_univ_of_forall fun p ↦ mem_iUnion.2 ?_
    by_cases h : height p.2 < 1
    · exact ⟨true, h⟩
    · exact ⟨false, one_pos.trans_le (not_lt.1 h)⟩
  · cases b
    · rw [hfst]
      exact Or.inr fun p hp ↦ ⟨(p.1, ⟨p.2, hp⟩), rfl⟩
    · exact Or.inl TopPair.range_ofSubset_map.ge

end TopComb.ConePair
