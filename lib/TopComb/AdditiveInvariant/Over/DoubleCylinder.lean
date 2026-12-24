module

public import TopComb.AdditiveInvariant.GComplex.Objects
public import TopComb.GCW.Adjunction
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The double mapping cylinder of `G`-maps

Let `k : Z₀ → Z₁` and `l : Z₀ → Z₂` be `G`-maps, `G` a locally compact group. The double mapping
cylinder `M = Z₁ ∪ (I × Z₀) ∪ Z₂` is the adjunction space of `Z₁ ⊔ Z₂ ← {0, 1} × Z₀ ⊆ I × Z₀`.

* `TopComb.GSpaceCat.doubleCylinder k l`, with the inclusions `cylLeft`, `cylRight` of `Z₁`, `Z₂`,
  and the level function `cylLevel : M → [0, 1]`.
* `GSpaceCat.gHomotopic_of_isPushout`: homotopies out of a pushout of `G`-spaces.
* `GSpaceCat.exists_isGHomotopyEquiv_doubleCylinder`: if `k` is a `G`-cofibration and `P` is a
  pushout of `k` and `l`, the projection `M → P` is a `G`-homotopy equivalence.
* `isGHomotopyEquiv_cylLower`, `isGHomotopyEquiv_cylUpper`: the inclusions of `Z₁` into the part of
  level `< 2/3` and of `Z₂` into the part of level `> 1/3` are `G`-homotopy equivalences;
  `cylMiddle` is the open embedding of `(1/3, 2/3) × Z₀`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

namespace TopComb

universe u

local notation "I" => unitInterval

namespace GSpaceCat

variable {G : Type u} [Group G] [TopologicalSpace G]

/-! ### Homotopies out of a pushout -/

theorem GHomotopic.symm {Z X : GSpaceCat.{u} G} {f₀ f₁ : Z ⟶ X}
    (h : GHomotopic f₀ f₁) : GHomotopic f₁ f₀ := by
  obtain ⟨H, hH⟩ := h
  refine ⟨H.symm, fun t a x ↦ ?_⟩
  rw [ContinuousMap.Homotopy.symm_apply, ContinuousMap.Homotopy.symm_apply]
  exact hH _ _ _

theorem GHomotopic.trans {Z X : GSpaceCat.{u} G} {f₀ f₁ f₂ : Z ⟶ X}
    (h : GHomotopic f₀ f₁) (h' : GHomotopic f₁ f₂) :
    GHomotopic f₀ f₂ := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨K, hK⟩ := h'
  refine ⟨H.trans K, fun t a x ↦ ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  exacts [hH _ _ _, hK _ _ _]

/-- The space of paths in a `G`-space. -/
def pathSpace (T : GSpaceCat.{u} G) : GSpaceCat.{u} G where
  carrier := C(I, T)

/-- The evaluation of paths at a time. -/
def pathEval (T : GSpaceCat.{u} G) (t : I) : pathSpace T ⟶ T where
  toFun := ⟨fun γ : C(I, T) ↦ γ t, by fun_prop⟩
  map_smul _ _ := rfl

/-- An equivariant homotopy as a map into the path space. -/
def toPathSpace {Z T : GSpaceCat.{u} G} (h : C(I × Z, T))
    (hG : ∀ t (g : G) z, h (t, g • z) = g • h (t, z)) : Z ⟶ pathSpace T where
  toFun := (h.comp ContinuousMap.prodSwap).curry
  map_smul g z := ContinuousMap.ext fun t ↦ hG t g z

/-- A map into the path space as an equivariant homotopy. -/
def ofPathSpace {Z T : GSpaceCat.{u} G} (Φ : Z ⟶ pathSpace T) : C(I × Z, T) :=
  (ContinuousMap.uncurry Φ.toFun).comp ContinuousMap.prodSwap

theorem ofPathSpace_apply {Z T : GSpaceCat.{u} G} (Φ : Z ⟶ pathSpace T) (t : I) (z : Z) :
    ofPathSpace Φ (t, z) = (show C(I, T) from Φ.toFun z) t := rfl

theorem ofPathSpace_smul {Z T : GSpaceCat.{u} G} (Φ : Z ⟶ pathSpace T) (t : I) (g : G) (z : Z) :
    ofPathSpace Φ (t, g • z) = g • ofPathSpace Φ (t, z) := by
  rw [ofPathSpace_apply, ofPathSpace_apply, Φ.map_smul]
  rfl

variable {Z₀ Z₁ Z₂ P T : GSpaceCat.{u} G}

theorem hom_ext_apply {Z T : GSpaceCat.{u} G} {f g : Z ⟶ T} (h : ∀ z, f.toFun z = g.toFun z) :
    f = g := Hom.ext (ContinuousMap.ext h)

theorem comp_apply {X Y Z : GSpaceCat.{u} G} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

/-- **Homotopies out of a pushout**: `f₀, f₁ : P → T` are `G`-homotopic when their restrictions to
`Z₁` and `Z₂` are, by homotopies which agree on `Z₀`. -/
theorem gHomotopic_of_isPushout {k : Z₀ ⟶ Z₁} {l : Z₀ ⟶ Z₂} {j₁ : Z₁ ⟶ P} {j₂ : Z₂ ⟶ P}
    (hP : IsPushout k l j₁ j₂) {f₀ f₁ : P ⟶ T} (h₁ : C(I × Z₁, T)) (h₂ : C(I × Z₂, T))
    (hG₁ : ∀ t (g : G) z, h₁ (t, g • z) = g • h₁ (t, z))
    (hG₂ : ∀ t (g : G) z, h₂ (t, g • z) = g • h₂ (t, z))
    (h : ∀ t a, h₁ (t, k.toFun a) = h₂ (t, l.toFun a))
    (h₁0 : ∀ z, h₁ (0, z) = f₀.toFun (j₁.toFun z)) (h₁1 : ∀ z, h₁ (1, z) = f₁.toFun (j₁.toFun z))
    (h₂0 : ∀ z, h₂ (0, z) = f₀.toFun (j₂.toFun z)) (h₂1 : ∀ z, h₂ (1, z) = f₁.toFun (j₂.toFun z)) :
    GHomotopic f₀ f₁ := by
  have hw : k ≫ toPathSpace h₁ hG₁ = l ≫ toPathSpace h₂ hG₂ :=
    hom_ext_apply fun a ↦ ContinuousMap.ext fun t ↦ h t a
  let Φ := hP.desc _ _ hw
  have e₁ : j₁ ≫ Φ = toPathSpace h₁ hG₁ := hP.inl_desc _ _ hw
  have e₂ : j₂ ≫ Φ = toPathSpace h₂ hG₂ := hP.inr_desc _ _ hw
  have hev : ∀ (t : I) (f : P ⟶ T), (∀ z, h₁ (t, z) = f.toFun (j₁.toFun z)) →
      (∀ z, h₂ (t, z) = f.toFun (j₂.toFun z)) → Φ ≫ pathEval T t = f := by
    intro t f h1 h2
    refine hP.hom_ext ?_ ?_
    · rw [← Category.assoc, e₁]
      exact hom_ext_apply h1
    · rw [← Category.assoc, e₂]
      exact hom_ext_apply h2
  refine ⟨⟨ofPathSpace Φ, fun z ↦ ?_, fun z ↦ ?_⟩, fun t g z ↦ ofPathSpace_smul Φ t g z⟩
  · exact congrArg (fun f : P ⟶ T ↦ f.toFun z) (hev 0 f₀ h₁0 h₂0)
  · exact congrArg (fun f : P ⟶ T ↦ f.toFun z) (hev 1 f₁ h₁1 h₂1)

/-! ### Deformations into a subspace -/

/-- A map with values in an invariant subset. -/
def codRestrict {M : GSpaceCat.{u} G} (j : Z₁ ⟶ M) (U : SubMulAction G M)
    (h : ∀ z, j.toFun z ∈ U) : Z₁ ⟶ ofSub U where
  toFun := ⟨fun z ↦ ⟨j.toFun z, h z⟩, by fun_prop⟩
  map_smul g z := Subtype.ext (j.map_smul g z)

/-- The inclusion of an invariant subset. -/
def subIncl {M : GSpaceCat.{u} G} (U : SubMulAction G M) : ofSub U ⟶ M where
  toFun := ⟨Subtype.val, continuous_subtype_val⟩
  map_smul _ _ := rfl

/-- If `M` has a homotopy `D` starting at the identity which preserves `U`, fixes the subspace `Z₁`
and ends on `U` in `Z₁`, then `Z₁ → U` is a `G`-homotopy equivalence. -/
theorem isGHomotopyEquiv_codRestrict {M : GSpaceCat.{u} G} {j : Z₁ ⟶ M} (hj : IsEmbedding j.toFun)
    {U : SubMulAction G M} (hU : ∀ z, j.toFun z ∈ U) (D : C(I × M, M))
    (hG : ∀ t (g : G) m, D (t, g • m) = g • D (t, m)) (h0 : ∀ m, D (0, m) = m)
    (hDU : ∀ t, ∀ m ∈ U, D (t, m) ∈ U) (h1 : ∀ m ∈ U, D (1, m) ∈ range j.toFun)
    (hfix : ∀ t z, D (t, j.toFun z) = j.toFun z) :
    IsGHomotopyEquiv (codRestrict j U hU) := by
  let r₀ : U → Z₁ := fun m ↦ (h1 m m.2).choose
  have hr₀ : ∀ m : U, j.toFun (r₀ m) = D (1, m) := fun m ↦ (h1 m m.2).choose_spec
  have hrc : Continuous r₀ := by
    rw [hj.continuous_iff]
    exact (D.continuous.comp (by fun_prop : Continuous fun m : U ↦ ((1 : I), (m : M)))).congr
      fun m ↦ (hr₀ m).symm
  let r : ofSub U ⟶ Z₁ := ⟨⟨r₀, hrc⟩, fun g m ↦ hj.injective (by
    change U at m
    change j.toFun (r₀ (g • m)) = j.toFun (g • r₀ m)
    rw [j.map_smul, hr₀, hr₀]
    exact hG 1 g m)⟩
  refine ⟨r, ?_, ?_⟩
  · have : codRestrict j U hU ≫ r = 𝟙 _ := hom_ext_apply fun z ↦ hj.injective (by
      change j.toFun (r₀ ⟨j.toFun z, hU z⟩) = j.toFun z
      rw [hr₀]
      exact hfix 1 z)
    rw [this]
    exact gHomotopic_refl _
  · let K : C(I × U, U) := ⟨fun p ↦ ⟨D (unitInterval.symm p.1, p.2), hDU _ _ p.2.2⟩, by fun_prop⟩
    refine ⟨⟨K, fun m : U ↦ Subtype.ext ?_, fun m : U ↦ Subtype.ext ?_⟩,
      fun t g (m : U) ↦ Subtype.ext ?_⟩
    · change D (unitInterval.symm 0, m.1) = j.toFun (r₀ m)
      rw [unitInterval.symm_zero, hr₀]
    · change D (unitInterval.symm 1, m.1) = m.1
      rw [unitInterval.symm_one, h0]
    · exact hG _ g m

/-! ### The double mapping cylinder -/

section Cylinder

instance _root_.TopComb.continuousSMul_sum {Y₁ Y₂ : Type*} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] [MulAction G Y₁] [MulAction G Y₂] [ContinuousSMul G Y₁]
    [ContinuousSMul G Y₂] : ContinuousSMul G (Y₁ ⊕ Y₂) :=
  ⟨continuous_prod_sum_iff.2 ⟨continuous_inl.comp continuous_smul,
    continuous_inr.comp continuous_smul⟩⟩

variable (k : Z₀ ⟶ Z₁) (l : Z₀ ⟶ Z₂)

/-- The product `I × Z₀` with the action on the second factor. -/
def intervalProd (Z₀ : GSpaceCat.{u} G) : GSpaceCat.{u} G :=
  letI : MulAction G (I × Z₀) :=
    { smul := fun g p ↦ (p.1, g • p.2)
      one_smul := fun p ↦ Prod.ext rfl (one_smul G p.2)
      mul_smul := fun g h p ↦ Prod.ext rfl (mul_smul g h p.2) }
  { carrier := I × Z₀
    cont := ⟨(continuous_snd.fst).prodMk (continuous_fst.smul continuous_snd.snd)⟩ }

/-- The ends `{0, 1} × Z₀`. -/
def cylEnds (Z₀ : GSpaceCat.{u} G) : Set (intervalProd Z₀) :=
  {p | (show I × Z₀ from p).1 = 0 ∨ (show I × Z₀ from p).1 = 1}

theorem isClosed_cylEnds : IsClosed (cylEnds Z₀) :=
  (isClosed_eq (continuous_fst (X := I) (Y := Z₀)) continuous_const).union
    (isClosed_eq (continuous_fst (X := I) (Y := Z₀)) continuous_const)

open Classical in
/-- The attaching map `{0, 1} × Z₀ → Z₁ ⊔ Z₂` given by `k` and `l`. -/
def cylAttach (p : cylEnds Z₀) : Z₁ ⊕ Z₂ :=
  if (show I × Z₀ from p.1).1 = 0 then .inl (k.toFun (show I × Z₀ from p.1).2)
  else .inr (l.toFun (show I × Z₀ from p.1).2)

theorem cylAttach_zero (a : Z₀) :
    cylAttach k l ⟨((0 : I), a), .inl rfl⟩ = .inl (k.toFun a) := ite_eq_left rfl

theorem cylAttach_one (a : Z₀) :
    cylAttach k l ⟨((1 : I), a), .inr rfl⟩ = .inr (l.toFun a) :=
  ite_eq_right one_ne_zero

theorem continuous_cylAttach : Continuous (cylAttach k l) := by
  have h1 : Continuous fun p : cylEnds Z₀ ↦ (show I × Z₀ from p.1).1 :=
    (continuous_fst (X := I) (Y := Z₀)).comp continuous_subtype_val
  have h2 : Continuous fun p : cylEnds Z₀ ↦ (show I × Z₀ from p.1).2 :=
    (continuous_snd (X := I) (Y := Z₀)).comp continuous_subtype_val
  have hc : IsClopen {p : cylEnds Z₀ | (show I × Z₀ from p.1).1 = 0} := by
    refine ⟨isClosed_eq h1 continuous_const, isClosed_compl_iff.1 ?_⟩
    convert isClosed_eq h1 (continuous_const (y := (1 : I))) using 1
    ext p
    rcases p.2 with h | h
    · exact ⟨fun h' ↦ absurd h h', fun h' ↦ absurd (h.symm.trans h') zero_ne_one⟩
    · exact ⟨fun _ ↦ h, fun h' h'' ↦ one_ne_zero (h.symm.trans h'')⟩
  refine Continuous.if (fun p hp ↦ ?_) (continuous_inl.comp (k.toFun.continuous.comp h2))
    (continuous_inr.comp (l.toFun.continuous.comp h2))
  rw [hc.frontier_eq] at hp
  exact hp.elim

theorem isEquivariantGluing_cylAttach :
    AdjunctionSpace.IsEquivariantGluing G (cylEnds Z₀) (cylAttach k l) where
  smul_mem _ _ ha := ha
  map_smul g := by
    rintro ⟨⟨t, a⟩, ht⟩
    have ht' : t = 0 ∨ t = 1 := ht
    rcases ht' with ht' | ht' <;> subst ht'
    · exact (cylAttach_zero k l (g • a)).trans ((congrArg Sum.inl (k.map_smul g a)).trans
        (congrArg (g • ·) (cylAttach_zero k l a)).symm)
    · exact (cylAttach_one k l (g • a)).trans ((congrArg Sum.inr (l.map_smul g a)).trans
        (congrArg (g • ·) (cylAttach_one k l a)).symm)

variable [LocallyCompactSpace G]

/-- The **double mapping cylinder** `Z₁ ∪ (I × Z₀) ∪ Z₂` of `k : Z₀ → Z₁` and `l : Z₀ → Z₂`. -/
def doubleCylinder : GSpaceCat.{u} G :=
  letI := AdjunctionSpace.mulAction (isEquivariantGluing_cylAttach k l)
  { carrier := AdjunctionSpace (cylEnds Z₀) (cylAttach k l)
    cont := AdjunctionSpace.continuousSMul (isEquivariantGluing_cylAttach k l) }

/-- The inclusion of `Z₁`. -/
def cylLeft : Z₁ ⟶ doubleCylinder k l where
  toFun := ⟨fun z ↦ AdjunctionSpace.inr (.inl z),
    AdjunctionSpace.continuous_inr.comp continuous_inl⟩
  map_smul _ _ := rfl

/-- The inclusion of `Z₂`. -/
def cylRight : Z₂ ⟶ doubleCylinder k l where
  toFun := ⟨fun z ↦ AdjunctionSpace.inr (.inr z),
    AdjunctionSpace.continuous_inr.comp continuous_inr⟩
  map_smul _ _ := rfl

/-- The point of `M` of level `t` over `a ∈ Z₀`. -/
def cylPt (t : I) (a : Z₀) : doubleCylinder k l :=
  AdjunctionSpace.inl (show intervalProd Z₀ from (t, a))

theorem continuous_cylPt : Continuous fun p : I × Z₀ ↦ cylPt k l p.1 p.2 :=
  AdjunctionSpace.continuous_inl

theorem cylPt_smul (t : I) (g : G) (a : Z₀) : cylPt k l t (g • a) = g • cylPt k l t a := rfl

theorem cylMid_zero (a : Z₀) :
    cylPt k l (0 : I) a = (cylLeft k l).toFun (k.toFun a) :=
  (AdjunctionSpace.inl_eq_inr_of_mem (f := cylAttach k l) (x := ((0 : I), a)) (.inl rfl)).trans
    (congrArg AdjunctionSpace.inr (cylAttach_zero k l a))

theorem cylMid_one (a : Z₀) :
    cylPt k l (1 : I) a = (cylRight k l).toFun (l.toFun a) :=
  (AdjunctionSpace.inl_eq_inr_of_mem (f := cylAttach k l) (x := ((1 : I), a)) (.inr rfl)).trans
    (congrArg AdjunctionSpace.inr (cylAttach_one k l a))

theorem isEmbedding_cylLeft : IsEmbedding (cylLeft k l).toFun :=
  (AdjunctionSpace.isClosedEmbedding_inr isClosed_cylEnds
    (continuous_cylAttach k l)).isEmbedding.comp IsEmbedding.inl

theorem isEmbedding_cylRight : IsEmbedding (cylRight k l).toFun :=
  (AdjunctionSpace.isClosedEmbedding_inr isClosed_cylEnds
    (continuous_cylAttach k l)).isEmbedding.comp IsEmbedding.inr

variable {k l} in
/-- Every point of `M` lies in one of the three parts. -/
theorem doubleCylinder_cases {p : doubleCylinder k l → Prop}
    (h₁ : ∀ z, p ((cylLeft k l).toFun z)) (h₂ : ∀ z, p ((cylRight k l).toFun z))
    (h₀ : ∀ (t : I) (a : Z₀), p (cylPt k l t a)) (m : doubleCylinder k l) : p m := by
  rcases AdjunctionSpace.inl_or_inr (A := cylEnds Z₀) (f := cylAttach k l) m with
    ⟨⟨t, a⟩, rfl⟩ | ⟨z | z, rfl⟩
  exacts [h₀ t a, h₁ z, h₂ z]

variable {k l} in
/-- Continuous maps out of `M`. -/
theorem exists_cylDesc {Y : Type u} [TopologicalSpace Y] (p₁ : C(Z₁, Y)) (p₂ : C(Z₂, Y))
    (p₀ : C(I × Z₀, Y)) (h0 : ∀ a, p₀ (0, a) = p₁ (k.toFun a))
    (h1 : ∀ a, p₀ (1, a) = p₂ (l.toFun a)) :
    ∃ F : C(doubleCylinder k l, Y), (∀ z, F ((cylLeft k l).toFun z) = p₁ z) ∧
      (∀ z, F ((cylRight k l).toFun z) = p₂ z) ∧
      ∀ t a, F (cylPt k l t a) = p₀ (t, a) :=
  ⟨AdjunctionSpace.desc (A := cylEnds Z₀) (f := cylAttach k l) p₀
    ⟨Sum.elim p₁ p₂, p₁.continuous.sumElim p₂.continuous⟩ (by
      rintro ⟨⟨t, a⟩, ht⟩
      have ht' : t = 0 ∨ t = 1 := ht
      rcases ht' with ht' | ht' <;> subst ht'
      · exact (h0 a).trans (congrArg (Sum.elim p₁ p₂) (cylAttach_zero k l a)).symm
      · exact (h1 a).trans (congrArg (Sum.elim p₁ p₂) (cylAttach_one k l a)).symm),
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

variable {k l} in
/-- Homotopies out of `M`. -/
theorem exists_cylDesc_homotopy {Y : Type u} [TopologicalSpace Y] (p₁ : C(I × Z₁, Y))
    (p₂ : C(I × Z₂, Y)) (p₀ : C(I × (I × Z₀), Y)) (h0 : ∀ s a, p₀ (s, 0, a) = p₁ (s, k.toFun a))
    (h1 : ∀ s a, p₀ (s, 1, a) = p₂ (s, l.toFun a)) :
    ∃ F : C(I × doubleCylinder k l, Y), (∀ s z, F (s, (cylLeft k l).toFun z) = p₁ (s, z)) ∧
      (∀ s z, F (s, (cylRight k l).toFun z) = p₂ (s, z)) ∧
      ∀ s t a, F (s, cylPt k l t a) = p₀ (s, t, a) := by
  obtain ⟨F, h₁, h₂, h₀⟩ := exists_cylDesc (k := k) (l := l) (Y := C(I, Y))
    (p₁.comp ContinuousMap.prodSwap).curry (p₂.comp ContinuousMap.prodSwap).curry
    (p₀.comp ContinuousMap.prodSwap).curry (fun a ↦ ContinuousMap.ext fun s ↦ h0 s a)
    fun a ↦ ContinuousMap.ext fun s ↦ h1 s a
  exact ⟨(ContinuousMap.uncurry F).comp ContinuousMap.prodSwap,
    fun s z ↦ DFunLike.congr_fun (h₁ z) s, fun s z ↦ DFunLike.congr_fun (h₂ z) s,
    fun s t a ↦ DFunLike.congr_fun (h₀ t a) s⟩

/-! ### The level function and the two open parts -/

theorem exists_cylLevel : ∃ F : C(doubleCylinder k l, ULift.{u} I),
    (∀ z, F ((cylLeft k l).toFun z) = ⟨0⟩) ∧ (∀ z, F ((cylRight k l).toFun z) = ⟨1⟩) ∧
      ∀ t a, F (cylPt k l t a) = ⟨t⟩ :=
  exists_cylDesc (Y := ULift.{u} I) (ContinuousMap.const _ ⟨0⟩) (ContinuousMap.const _ ⟨1⟩)
    ⟨fun p ↦ ⟨p.1⟩, continuous_uliftUp.comp continuous_fst⟩ (fun _ ↦ rfl) fun _ ↦ rfl

/-- The level of a point of `M`: `0` on `Z₁`, `1` on `Z₂` and `t` on `{t} × Z₀`. -/
def cylLevel (m : doubleCylinder k l) : ℝ := ((exists_cylLevel k l).choose m).down

theorem continuous_cylLevel : Continuous (cylLevel k l) := by
  unfold cylLevel
  fun_prop

@[simp] theorem cylLevel_left (z : Z₁) : cylLevel k l ((cylLeft k l).toFun z) = 0 := by
  rw [cylLevel, (exists_cylLevel k l).choose_spec.1]
  rfl

@[simp] theorem cylLevel_right (z : Z₂) : cylLevel k l ((cylRight k l).toFun z) = 1 := by
  rw [cylLevel, (exists_cylLevel k l).choose_spec.2.1]
  rfl

@[simp] theorem cylLevel_mid (t : I) (a : Z₀) :
    cylLevel k l (cylPt k l t a) = t := by
  rw [cylLevel, (exists_cylLevel k l).choose_spec.2.2]

theorem cylLevel_smul (g : G) (m : doubleCylinder k l) :
    cylLevel k l (g • m) = cylLevel k l m := by
  induction m using doubleCylinder_cases with
  | h₁ z => rw [← (cylLeft k l).map_smul, cylLevel_left, cylLevel_left]
  | h₂ z => rw [← (cylRight k l).map_smul, cylLevel_right, cylLevel_right]
  | h₀ t a =>
    rw [← cylPt_smul, cylLevel_mid, cylLevel_mid]

/-- The part of `M` of level in a set `S`. -/
def cylPart (S : Set ℝ) : SubMulAction G (doubleCylinder k l) where
  carrier := {m | cylLevel k l m ∈ S}
  smul_mem' g m hm := by
    change cylLevel k l (g • m) ∈ S
    rwa [cylLevel_smul]

/-- A reparametrization of the cylinder coordinate gives a homotopy of `M`. -/
theorem exists_cylDeform (φ : C(I × I, I)) (h0 : ∀ s, φ (s, 0) = 0) (h1 : ∀ s, φ (s, 1) = 1) :
    ∃ D : C(I × doubleCylinder k l, doubleCylinder k l),
      (∀ s z, D (s, (cylLeft k l).toFun z) = (cylLeft k l).toFun z) ∧
      (∀ s z, D (s, (cylRight k l).toFun z) = (cylRight k l).toFun z) ∧
      (∀ s t a, D (s, cylPt k l t a) = cylPt k l (φ (s, t)) a) ∧
      ∀ s (g : G) m, D (s, g • m) = g • D (s, m) := by
  obtain ⟨D, h₁, h₂, h₀⟩ := exists_cylDesc_homotopy (k := k) (l := l)
    ((cylLeft k l).toFun.comp ContinuousMap.snd) ((cylRight k l).toFun.comp ContinuousMap.snd)
    ⟨fun p ↦ cylPt k l (φ (p.1, p.2.1)) p.2.2, (continuous_cylPt k l).comp
      (by fun_prop : Continuous fun p : I × (I × Z₀) ↦ (φ (p.1, p.2.1), p.2.2))⟩
    (fun s a ↦ by
      change cylPt k l (φ (s, 0)) a = _
      rw [h0]
      exact cylMid_zero k l a) (fun s a ↦ by
      change cylPt k l (φ (s, 1)) a = _
      rw [h1]
      exact cylMid_one k l a)
  replace h₁ : ∀ s z, D (s, (cylLeft k l).toFun z) = (cylLeft k l).toFun z := h₁
  replace h₂ : ∀ s z, D (s, (cylRight k l).toFun z) = (cylRight k l).toFun z := h₂
  replace h₀ : ∀ s t a, D (s, cylPt k l t a) = cylPt k l (φ (s, t)) a := h₀
  refine ⟨D, h₁, h₂, h₀, fun s g m ↦ ?_⟩
  induction m using doubleCylinder_cases with
  | h₁ z => rw [← (cylLeft k l).map_smul, h₁, h₁, (cylLeft k l).map_smul]
  | h₂ z => rw [← (cylRight k l).map_smul, h₂, h₂, (cylRight k l).map_smul]
  | h₀ t a =>
    rw [← cylPt_smul, h₀, h₀, cylPt_smul]

theorem isGHomotopyEquiv_cylLower : IsGHomotopyEquiv
    (codRestrict (cylLeft k l) (cylPart k l (Iio (2 / 3))) fun z ↦ by
      change cylLevel k l _ ∈ Iio (2 / 3 : ℝ)
      rw [cylLevel_left, mem_Iio]
      norm_num) := by
  let φ : C(I × I, I) := ⟨fun p ↦ projIcc 0 1 zero_le_one (p.2 - 2 * p.1 * (1 - p.2)), by fun_prop⟩
  have hφ : ∀ s t : I, ((φ (s, t) : I) : ℝ) = max 0 (min 1 ((t : ℝ) - 2 * s * (1 - t))) :=
    fun s t ↦ coe_projIcc _ _ zero_le_one _
  have hle : ∀ s t : I, ((φ (s, t) : I) : ℝ) ≤ t := fun s t ↦ by
    rw [hφ]
    refine max_le t.2.1 (min_le_of_right_le ?_)
    nlinarith [s.2.1, t.2.2]
  have hφ0 : ∀ s, φ (s, 0) = 0 := fun s ↦ Subtype.ext (by
    rw [hφ]
    refine max_eq_left (min_le_of_right_le ?_)
    have := s.2.1
    simpa using this)
  have hφ1 : ∀ s, φ (s, 1) = 1 := fun s ↦ Subtype.ext (by simp [hφ])
  obtain ⟨D, h₁, h₂, h₀, hG⟩ := exists_cylDeform k l φ hφ0 hφ1
  refine isGHomotopyEquiv_codRestrict (isEmbedding_cylLeft k l) _ D hG (fun m ↦ ?_)
    (fun s m hm ↦ ?_) (fun m hm ↦ ?_) h₁
  · induction m using doubleCylinder_cases with
    | h₁ z => exact h₁ 0 z
    | h₂ z => exact h₂ 0 z
    | h₀ t a =>
      rw [h₀]
      congr 2
      refine Subtype.ext ?_
      rw [hφ]
      simp [t.2.1, t.2.2]
  · change cylLevel k l _ < _ at hm
    change cylLevel k l _ < _
    induction m using doubleCylinder_cases with
    | h₁ z => rwa [h₁]
    | h₂ z => rwa [h₂]
    | h₀ t a =>
      rw [cylLevel_mid] at hm
      rw [h₀, cylLevel_mid]
      exact (hle s t).trans_lt hm
  · change cylLevel k l _ < _ at hm
    induction m using doubleCylinder_cases with
    | h₁ z => exact ⟨z, (h₁ 1 z).symm⟩
    | h₂ z =>
      rw [cylLevel_right] at hm
      norm_num at hm
    | h₀ t a =>
      rw [cylLevel_mid] at hm
      refine ⟨k.toFun a, ?_⟩
      rw [h₀, ← cylMid_zero]
      congr 2
      refine Subtype.ext ?_
      rw [hφ]
      refine (max_eq_left (min_le_of_right_le ?_)).symm
      rw [Icc.coe_one, Icc.coe_zero]
      linarith

theorem isGHomotopyEquiv_cylUpper : IsGHomotopyEquiv
    (codRestrict (cylRight k l) (cylPart k l (Ioi (1 / 3))) fun z ↦ by
      change cylLevel k l _ ∈ Ioi (1 / 3 : ℝ)
      rw [cylLevel_right, mem_Ioi]
      norm_num) := by
  let φ : C(I × I, I) := ⟨fun p ↦ projIcc 0 1 zero_le_one (p.2 + 2 * p.1 * p.2), by fun_prop⟩
  have hφ : ∀ s t : I, ((φ (s, t) : I) : ℝ) = max 0 (min 1 ((t : ℝ) + 2 * s * t)) :=
    fun s t ↦ coe_projIcc _ _ zero_le_one _
  have hle : ∀ s t : I, (t : ℝ) ≤ ((φ (s, t) : I) : ℝ) := fun s t ↦ by
    rw [hφ]
    refine le_max_of_le_right (le_min t.2.2 ?_)
    nlinarith [s.2.1, t.2.1, mul_nonneg s.2.1 t.2.1]
  have hφ0 : ∀ s, φ (s, 0) = 0 := fun s ↦ Subtype.ext (by simp [hφ])
  have hφ1 : ∀ s, φ (s, 1) = 1 := fun s ↦ Subtype.ext (by
    refine le_antisymm (φ (s, 1)).2.2 (hle s 1))
  obtain ⟨D, h₁, h₂, h₀, hG⟩ := exists_cylDeform k l φ hφ0 hφ1
  refine isGHomotopyEquiv_codRestrict (isEmbedding_cylRight k l) _ D hG (fun m ↦ ?_)
    (fun s m hm ↦ ?_) (fun m hm ↦ ?_) h₂
  · induction m using doubleCylinder_cases with
    | h₁ z => exact h₁ 0 z
    | h₂ z => exact h₂ 0 z
    | h₀ t a =>
      rw [h₀]
      congr 2
      refine Subtype.ext ?_
      rw [hφ]
      simp [t.2.1, t.2.2]
  · change _ < cylLevel k l _ at hm
    change _ < cylLevel k l _
    induction m using doubleCylinder_cases with
    | h₁ z => rwa [h₁]
    | h₂ z => rwa [h₂]
    | h₀ t a =>
      rw [cylLevel_mid] at hm
      rw [h₀, cylLevel_mid]
      exact hm.trans_le (hle s t)
  · change _ < cylLevel k l _ at hm
    induction m using doubleCylinder_cases with
    | h₁ z =>
      rw [cylLevel_left] at hm
      norm_num at hm
    | h₂ z => exact ⟨z, (h₂ 1 z).symm⟩
    | h₀ t a =>
      rw [cylLevel_mid] at hm
      refine ⟨l.toFun a, ?_⟩
      rw [h₀, ← cylMid_one]
      congr 2
      refine Subtype.ext ?_
      have h4 : min 1 ((t : ℝ) + 2 * ((1 : I) : ℝ) * t) = 1 := min_eq_left (by
        rw [Icc.coe_one]
        linarith)
      rw [hφ, h4]
      simp

/-- The product `(1/3, 2/3) × Z₀`. -/
def middleProd (Z₀ : GSpaceCat.{u} G) : GSpaceCat.{u} G :=
  letI : MulAction G (Ioo (1 / 3 : ℝ) (2 / 3) × Z₀) :=
    { smul := fun g p ↦ (p.1, g • p.2)
      one_smul := fun p ↦ Prod.ext rfl (one_smul G p.2)
      mul_smul := fun g h p ↦ Prod.ext rfl (mul_smul g h p.2) }
  { carrier := Ioo (1 / 3 : ℝ) (2 / 3) × Z₀
    cont := ⟨(continuous_snd.fst).prodMk (continuous_fst.smul continuous_snd.snd)⟩ }

/-- The inclusion of `(1/3, 2/3)` into `I`. -/
def middleIncl (t : Ioo (1 / 3 : ℝ) (2 / 3)) : I :=
  ⟨t, by linarith [t.2.1], by linarith [t.2.2]⟩

/-- The map `(1/3, 2/3) × Z₀ → M`. -/
def cylMiddle : middleProd Z₀ ⟶ doubleCylinder k l where
  toFun := ⟨fun p : Ioo (1 / 3 : ℝ) (2 / 3) × Z₀ ↦ cylPt k l (middleIncl p.1) p.2,
    (continuous_cylPt k l).comp ((by unfold middleIncl; fun_prop :
      Continuous fun p : Ioo (1 / 3 : ℝ) (2 / 3) × Z₀ ↦ (middleIncl p.1, p.2)))⟩
  map_smul g p := cylPt_smul k l (middleIncl p.1) g p.2

theorem isOpenEmbedding_cylMiddle : IsOpenEmbedding (cylMiddle k l).toFun := by
  have h := AdjunctionSpace.isOpenEmbedding_inl_compl (f := cylAttach k l)
    (isClosed_cylEnds (Z₀ := Z₀))
  have h1 : IsOpenEmbedding middleIncl := by
    have h2 : IsEmbedding middleIncl := .of_comp (by unfold middleIncl; fun_prop)
      continuous_subtype_val (IsEmbedding.subtypeVal (p := (· ∈ Ioo (1 / 3 : ℝ) (2 / 3))))
    refine ⟨h2, ?_⟩
    have : range middleIncl = {t : I | (t : ℝ) ∈ Ioo (1 / 3 : ℝ) (2 / 3)} := by
      ext t
      exact ⟨by rintro ⟨s, rfl⟩; exact s.2, fun ht ↦ ⟨⟨t, ht⟩, rfl⟩⟩
    rw [this]
    exact isOpen_Ioo.preimage continuous_subtype_val
  have hmem : ∀ p : Ioo (1 / 3 : ℝ) (2 / 3) × Z₀,
      (show intervalProd Z₀ from (middleIncl p.1, p.2)) ∈ (cylEnds Z₀)ᶜ := by
    rintro ⟨t, a⟩ (h | h)
    · have h3 : (t : ℝ) = 0 := congrArg Subtype.val h
      linarith [t.2.1]
    · have h3 : (t : ℝ) = 1 := congrArg Subtype.val h
      linarith [t.2.2]
  have h3 : IsOpenEmbedding fun p : Ioo (1 / 3 : ℝ) (2 / 3) × Z₀ ↦
      (⟨(middleIncl p.1, p.2), hmem p⟩ : ((cylEnds Z₀)ᶜ : Set (intervalProd Z₀))) := by
    refine .of_comp _ (isClosed_cylEnds.isOpen_compl.isOpenEmbedding_subtypeVal) ?_
    exact h1.prodMap (IsOpenEmbedding.id (X := Z₀))
  exact h.comp h3

theorem range_cylMiddle : range (cylMiddle k l).toFun =
    {m | cylLevel k l m ∈ Iio (2 / 3 : ℝ) ∩ Ioi (1 / 3)} := by
  ext m
  constructor
  · rintro ⟨⟨t, a⟩, rfl⟩
    change cylLevel k l (cylPt k l (middleIncl t) a) ∈ Iio (2 / 3 : ℝ) ∩ Ioi (1 / 3)
    rw [cylLevel_mid]
    exact ⟨t.2.2, t.2.1⟩
  · intro hm
    induction m using doubleCylinder_cases with
    | h₁ z =>
      have := hm.2
      rw [cylLevel_left, mem_Ioi] at this
      norm_num at this
    | h₂ z =>
      have := hm.1
      rw [cylLevel_right, mem_Iio] at this
      norm_num at this
    | h₀ t a =>
      rw [mem_ofPred_eq, cylLevel_mid] at hm
      exact ⟨(⟨t, hm.2, hm.1⟩, a), rfl⟩

omit [LocallyCompactSpace G] in
/-- The inclusion `Z₀ → (1/3, 2/3) × Z₀` of level `1/2`. -/
def middleSection (Z₀ : GSpaceCat.{u} G) : Z₀ ⟶ middleProd Z₀ where
  toFun := ⟨fun a ↦ (⟨1 / 2, by norm_num, by norm_num⟩, a), by fun_prop⟩
  map_smul _ _ := rfl

omit [LocallyCompactSpace G] in
theorem isGHomotopyEquiv_middleSection : IsGHomotopyEquiv (middleSection Z₀) := by
  let r : middleProd Z₀ ⟶ Z₀ := ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ ↦ rfl⟩
  refine ⟨r, gHomotopic_refl _, ?_⟩
  have hc : ∀ (s : I) (t : Ioo (1 / 3 : ℝ) (2 / 3)),
      (1 - (s : ℝ)) * (1 / 2) + s * t ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by
    intro s t
    have h1 := s.2.1
    have h2 := s.2.2
    have h3 := t.2.1
    have h4 := t.2.2
    constructor <;> nlinarith
  let K : C(I × (Ioo (1 / 3 : ℝ) (2 / 3) × Z₀), Ioo (1 / 3 : ℝ) (2 / 3) × Z₀) :=
    ⟨fun p ↦ (⟨_, hc p.1 p.2.1⟩, p.2.2), by fun_prop⟩
  refine ⟨⟨K, fun p ↦ Prod.ext (Subtype.ext ?_) rfl, fun p ↦ Prod.ext (Subtype.ext ?_) rfl⟩,
    fun _ _ _ ↦ rfl⟩
  · change (1 - ((0 : I) : ℝ)) * (1 / 2) + ((0 : I) : ℝ) * _ = 1 / 2
    simp
  · change (1 - ((1 : I) : ℝ)) * (1 / 2) + ((1 : I) : ℝ) * _ = _
    simp

/-! ### Comparison with the pushout -/

/-- If `k` is a `G`-cofibration and `P` is a pushout of `k` and `l`, then the projection `M → P` of
the double mapping cylinder is a `G`-homotopy equivalence. -/
theorem exists_isGHomotopyEquiv_doubleCylinder {k : Z₀ ⟶ Z₁} {l : Z₀ ⟶ Z₂} {j₁ : Z₁ ⟶ P}
    {j₂ : Z₂ ⟶ P} (hk : IsGCofibration k) (hP : IsPushout k l j₁ j₂) :
    ∃ q : doubleCylinder k l ⟶ P, IsGHomotopyEquiv q ∧
      (∀ z, q.toFun ((cylLeft k l).toFun z) = j₁.toFun z) ∧
      (∀ z, q.toFun ((cylRight k l).toFun z) = j₂.toFun z) ∧
      ∀ t a, q.toFun (cylPt k l t a) = j₁.toFun (k.toFun a) := by
  have hw : ∀ a, j₁.toFun (k.toFun a) = j₂.toFun (l.toFun a) := fun a ↦
    congrArg (fun f : Z₀ ⟶ P ↦ f.toFun a) hP.w
  obtain ⟨q₀, hq₁, hq₂, hq₀⟩ := exists_cylDesc (k := k) (l := l) j₁.toFun j₂.toFun
    (j₁.toFun.comp (k.toFun.comp ContinuousMap.snd)) (fun _ ↦ rfl) hw
  let q : doubleCylinder k l ⟶ P := ⟨q₀, fun g m ↦ by
    induction m using doubleCylinder_cases with
    | h₁ z => rw [← (cylLeft k l).map_smul, hq₁, hq₁, j₁.map_smul]
    | h₂ z => rw [← (cylRight k l).map_smul, hq₂, hq₂, j₂.map_smul]
    | h₀ t a =>
      rw [← cylPt_smul, hq₀, hq₀]
      change j₁.toFun (k.toFun (g • a)) = g • j₁.toFun (k.toFun a)
      rw [k.map_smul, j₁.map_smul]⟩
  -- extend the homotopy across the cylinder to `Z₁`
  obtain ⟨H, hH0, hHG, hHk⟩ := hk (doubleCylinder k l) (cylLeft k l) ⟨_, continuous_cylPt k l⟩
    (fun a ↦ cylMid_zero k l a) (fun t g a ↦ cylPt_smul k l t g a)
  replace hHk : ∀ t a, H (t, k.toFun a) = cylPt k l t a := hHk
  let r : Z₁ ⟶ doubleCylinder k l := ⟨⟨fun z ↦ H (1, z), by fun_prop⟩, fun g z ↦ hHG 1 g z⟩
  have hr : k ≫ r = l ≫ cylRight k l := hom_ext_apply fun a ↦
    (hHk 1 a).trans (cylMid_one k l a)
  let s : P ⟶ doubleCylinder k l := hP.desc r (cylRight k l) hr
  have hs₁ : ∀ z, s.toFun (j₁.toFun z) = H (1, z) := fun z ↦
    congrArg (fun f : Z₁ ⟶ doubleCylinder k l ↦ f.toFun z) (hP.inl_desc r (cylRight k l) hr)
  have hs₂ : ∀ z, s.toFun (j₂.toFun z) = (cylRight k l).toFun z := fun z ↦
    congrArg (fun f : Z₂ ⟶ doubleCylinder k l ↦ f.toFun z) (hP.inr_desc r (cylRight k l) hr)
  refine ⟨q, ⟨s, GHomotopic.symm ?_, GHomotopic.symm ?_⟩, hq₁, hq₂, hq₀⟩
  · -- `s q` is homotopic to the identity of the cylinder
    obtain ⟨K, hK₁, hK₂, hK₀⟩ := exists_cylDesc_homotopy (k := k) (l := l)
      (Y := doubleCylinder k l) H ((cylRight k l).toFun.comp ContinuousMap.snd)
      ⟨fun p ↦ cylPt k l (max p.2.1 p.1) p.2.2, (continuous_cylPt k l).comp
        (by fun_prop : Continuous fun p : I × (I × Z₀) ↦ (max p.2.1 p.1, p.2.2))⟩
      (fun t a ↦ by
        change cylPt k l (max 0 t) a = _
        rw [max_eq_right unitInterval.nonneg', hHk])
      (fun t a ↦ by
        change cylPt k l (max 1 t) a = _
        rw [max_eq_left unitInterval.le_one']
        exact cylMid_one k l a)
    replace hK₂ : ∀ t z, K (t, (cylRight k l).toFun z) = (cylRight k l).toFun z := hK₂
    replace hK₀ : ∀ t s a, K (t, cylPt k l s a) = cylPt k l (max s t) a := hK₀
    have hKG : ∀ t (g : G) m, K (t, g • m) = g • K (t, m) := fun t g m ↦ by
      induction m using doubleCylinder_cases with
      | h₁ z => rw [← (cylLeft k l).map_smul, hK₁, hK₁, hHG]
      | h₂ z => rw [← (cylRight k l).map_smul, hK₂, hK₂, (cylRight k l).map_smul]
      | h₀ s a => rw [← cylPt_smul, hK₀, hK₀, cylPt_smul]
    refine ⟨⟨K, fun m ↦ ?_, fun m ↦ ?_⟩, hKG⟩
    · change K (0, m) = m
      induction m using doubleCylinder_cases with
      | h₁ z => rw [hK₁, hH0]
      | h₂ z => rw [hK₂]
      | h₀ s a => rw [hK₀, max_eq_left unitInterval.nonneg']
    · change K (1, m) = s.toFun (q₀ m)
      induction m using doubleCylinder_cases with
      | h₁ z => rw [hK₁, hq₁, hs₁]
      | h₂ z => rw [hK₂, hq₂, hs₂]
      | h₀ t a =>
        rw [hK₀, hq₀, max_eq_right unitInterval.le_one']
        change _ = s.toFun (j₁.toFun (k.toFun a))
        rw [hs₁, hHk]
  · -- `q s` is homotopic to the identity of `P`
    refine gHomotopic_of_isPushout hP (q.toFun.comp H) (j₂.toFun.comp ContinuousMap.snd)
      (fun t g z ↦ ?_) (fun t g z ↦ j₂.map_smul g z) (fun t a ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_)
      (fun z ↦ rfl) fun z ↦ ?_
    · change q.toFun (H (t, g • z)) = g • q.toFun (H (t, z))
      rw [hHG, q.map_smul]
    · change q.toFun (H (t, k.toFun a)) = j₂.toFun (l.toFun a)
      rw [hHk, ← hw]
      exact hq₀ t a
    · change q.toFun (H (0, z)) = _
      rw [hH0]
      exact hq₁ z
    · change q.toFun (H (1, z)) = q.toFun (s.toFun (j₁.toFun z))
      rw [hs₁]
    · change j₂.toFun z = q.toFun (s.toFun (j₂.toFun z))
      rw [hs₂]
      exact (hq₂ z).symm

end Cylinder

end GSpaceCat

end TopComb
