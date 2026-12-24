module

public import TopComb.CechBorel.FixedPointModules.ScalarQuotient

/-!
# Extension of scalars for the relative cohomology of Borel pairs

Let `G` be a discrete group, `K` a field, `X` a `G`-space and `A` an invariant subset. The total
relative cohomology `H*_G(X, A; K)` is a module over `H*(BG; K)`. For a linear functional
`η : H*(BG; K) → K` this file studies the quotient of `H*_G(X, A; K)` by the relations
`b x = η(b) x`, which for a homomorphism of algebras `η` is `H*_G(X, A; K) ⊗_{H*(BG; K)} K_η`.

* `TopComb.FixedPointModules.PairSpecialized`: the quotient;
* `TopComb.FixedPointModules.PairSpecialized.map`: its functoriality for equivariant maps of pairs;
* `TopComb.FixedPointModules.PairSpecialized.bijective_map_of_local`: if the restrictions to an
  invariant subspace `F` are isomorphisms for `X` and for `A` after inverting a class `u` of even
  degree with `η(u) = 1`, the restriction
  `H*_G(X, A; K) ⊗ K_η → H*_G(F, F ∩ A; K) ⊗ K_η` is an isomorphism;
* `TopComb.FixedPointModules.PairSpecialized.isInternal`: the grading by residue classes modulo
  `m`, if `η` vanishes in the degrees that are not divisible by `m`.

This is used for T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.33), (4.34).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set
open scoped DirectSum

namespace TopComb.FixedPointModules

variable (K : Type) [Field K] {G : Type} [Group G]

/-! ### Maps of Borel pairs -/

section Maps

variable {X Y Z : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] [TopologicalSpace Z]
  [MulAction G Z] [ContinuousConstSMul G Z] {A : SubMulAction G X} {B : SubMulAction G Y}
  {C : SubMulAction G Z}

omit [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
/-- The restriction `B → A` of an equivariant map `(Y, B) → (X, A)`. -/
def subsetMap (f : EquivariantMap G Y X) (h : ∀ y ∈ B, f y ∈ A) : EquivariantMap G B A where
  toFun y := ⟨f y.1, h y.1 y.2⟩
  continuous_toFun := by fun_prop
  map_smul' g y := Subtype.ext (f.map_smul' g y.1)

/-- The map of pairs `(Y_G, B_G) → (X_G, A_G)` of an equivariant map `(Y, B) → (X, A)`. -/
def inducedPairMap (f : EquivariantMap G Y X) (h : ∀ y ∈ B, f y ∈ A) :
    borelPair B ⟶ borelPair A :=
  TopPair.ofHom (X := borelPair B) (Y := borelPair A) (TopCat.ofHom (borelMap f))
    (TopCat.ofHom (borelMap (subsetMap f h)))
    (TopCat.ext fun z ↦ by
      obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
      have h₁ : borelMap f (borelMap (Volovikov.subMulActionIncl B) (borelMk G e w)) =
          borelMk G e (f w.1) := by rw [borelMap_mk, borelMap_mk]; rfl
      have h₂ : borelMap (Volovikov.subMulActionIncl A)
          (borelMap (subsetMap f h) (borelMk G e w)) = borelMk G e (f w.1) := by
        rw [borelMap_mk, borelMap_mk]; rfl
      exact h₂.trans h₁.symm)

/-- The maps of Borel pairs compose. -/
theorem inducedPairMap_comp (f : EquivariantMap G Y X) (h : ∀ y ∈ B, f y ∈ A)
    (g : EquivariantMap G Z Y) (h' : ∀ z ∈ C, g z ∈ B) (k : EquivariantMap G Z X)
    (hk : ∀ z, k z = f (g z)) :
    inducedPairMap g h' ≫ inducedPairMap f h =
      inducedPairMap k fun z hz ↦ (hk z).symm ▸ h _ (h' z hz) := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ ?_)
  obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
  refine (congrArg (borelMap f) (borelMap_mk g e w)).trans ((borelMap_mk f e (g w)).trans ?_)
  exact (congrArg (borelMk G e) (hk w)).symm.trans (borelMap_mk k e w).symm

/-- The total relative Borel cohomology `H*_G(X, A; K)`. -/
abbrev PairTotal (A : SubMulAction G X) : Type := PairCohomology.Total K (borelPair A)

/-- The map `H*_G(X, A; K) → H*_G(Y, B; K)` of an equivariant map `(Y, B) → (X, A)`. -/
abbrev pairPullback (f : EquivariantMap G Y X) (h : ∀ y ∈ B, f y ∈ A) :
    PairTotal K A →ₗ[K] PairTotal K B :=
  PairCohomology.map (inducedPairMap f h)

/-- Functoriality of the maps of equivariant maps of pairs. -/
theorem pairPullback_comp (f : EquivariantMap G Y X) (h : ∀ y ∈ B, f y ∈ A)
    (g : EquivariantMap G Z Y) (h' : ∀ z ∈ C, g z ∈ B) (k : EquivariantMap G Z X)
    (hk : ∀ z, k z = f (g z)) (x : PairTotal K A) :
    pairPullback K g h' (pairPullback K f h x) =
      pairPullback K k (fun z hz ↦ (hk z).symm ▸ h _ (h' z hz)) x :=
  (PairCohomology.map_comp _ _ x).symm.trans
    (congrArg (fun φ ↦ PairCohomology.map (K := K) φ x) (inducedPairMap_comp f h g h' k hk))

end Maps

/-! ### The module structure over the cohomology of the classifying space -/

section Module

/-- The cohomology ring `H*(BG; K)`. -/
abbrev BaseRing (G : Type) [Group G] : Type :=
  CohomologyRing K (TopCat.of (classifyingSpace G))

variable {X Y : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] (A : SubMulAction G X)
  {B : SubMulAction G Y}

/-- The homomorphism `H*(BG; K) → H*_G(X; K)`, for the ambient space of the pair. -/
def ambientBase : BaseRing K G →ₐ[K] CohomologyRing K (borelPair A).fst :=
  cohomologyRingMap (TopCat.ofHom (borelBaseProj G X))

/-- The product with a class of `BG` on `H*_G(X, A; K)`. -/
def pairAction (b : BaseRing K G) : Module.End K (PairTotal K A) :=
  Algebra.lsmul K K (PairTotal K A) (ambientBase K A b)

/-- The product with a class of `BG`, as a scalar multiplication. -/
theorem pairAction_apply (b : BaseRing K G) (x : PairTotal K A) :
    pairAction K A b x = ambientBase K A b • x := rfl

/-- The product with a sum of classes. -/
theorem pairAction_add (b b' : BaseRing K G) (x : PairTotal K A) :
    pairAction K A (b + b') x = pairAction K A b x + pairAction K A b' x := by
  rw [pairAction_apply, map_add, add_smul]
  rfl

/-- The product with a homogeneous class on a homogeneous class is the relative cup product. -/
theorem pairAction_of_eq {a n m : ℕ} (h : a + n = m)
    (b : CohomologyGroup K (TopCat.of (classifyingSpace G)) a)
    (x : PairCohomology.Group K (borelPair A) n) :
    pairAction K A (cohomologyOf a b) (PairCohomology.of n x) = PairCohomology.of m
      (PairCohomology.cup (P := borelPair A) h
        (cohomologyMap (TopCat.ofHom (borelBaseProj G X)) a b) x) := by
  have h₁ : ambientBase K A (cohomologyOf a b) =
      cohomologyOf a (cohomologyMap (TopCat.ofHom (borelBaseProj G X)) a b) :=
    cohomologyRingMap_of _ a b
  rw [pairAction_apply, h₁]
  exact PairCohomology.cohomologyOf_smul_of h _ x

/-- The product with a homogeneous class on a homogeneous class. -/
theorem pairAction_of {a n : ℕ} (b : CohomologyGroup K (TopCat.of (classifyingSpace G)) a)
    (x : PairCohomology.Group K (borelPair A) n) :
    ∃ y : PairCohomology.Group K (borelPair A) (a + n),
      pairAction K A (cohomologyOf a b) (PairCohomology.of n x) = PairCohomology.of (a + n) y :=
  ⟨_, pairAction_of_eq K A rfl b x⟩

/-- Classes of even degree commute with all classes. -/
theorem commute_pairAction {n : ℕ} (hn : Even n)
    (u : CohomologyGroup K (TopCat.of (classifyingSpace G)) n) (b : BaseRing K G) :
    Commute (pairAction K A (cohomologyOf n u)) (pairAction K A b) := by
  have h₁ : Commute (cohomologyOf n u : BaseRing K G) b := (commute_of_even hn u b).symm
  exact (h₁.map (ambientBase K A)).map (Algebra.lsmul K K (PairTotal K A))

variable {A}

/-- The map of an equivariant map is the identity on the classes of `BG`. -/
theorem ambientBase_naturality (f : EquivariantMap G Y X) (h : ∀ y ∈ B, f y ∈ A)
    (b : BaseRing K G) :
    cohomologyRingMap (TopPair.Hom.fst (inducedPairMap f h)) (ambientBase K A b) =
      ambientBase K B b := by
  refine (cohomologyRingMap_comp _ _ b).symm.trans ?_
  exact congrArg (fun g ↦ cohomologyRingMap g b) (TopCat.ext (borelBaseProj_borelMap f))

/-- The maps of equivariant maps of pairs are linear over `H*(BG; K)`. -/
theorem pairPullback_pairAction (f : EquivariantMap G Y X) (h : ∀ y ∈ B, f y ∈ A)
    (b : BaseRing K G) (x : PairTotal K A) :
    pairPullback K f h (pairAction K A b x) = pairAction K B b (pairPullback K f h x) :=
  (PairCohomology.map_smul_along (inducedPairMap f h) (ambientBase K A b) x).trans
    (congrArg (fun c : CohomologyRing K (borelPair B).fst ↦ c • pairPullback K f h x)
      (ambientBase_naturality K f h b))

variable (η : BaseRing K G →ₗ[K] K) (A)

/-- **The extension of scalars** `H*_G(X, A; K) ⊗_{H*(BG; K)} K_η`: the quotient of
`H*_G(X, A; K)` by the span of the elements `b x - η(b) x`, `b ∈ H*(BG; K)`. -/
abbrev PairSpecialized : Type := ScalarQuotient (pairAction K A) η

variable {η A}

namespace PairSpecialized

/-- The map of the extensions of scalars induced by an equivariant map `(Y, B) → (X, A)`. -/
def map (f : EquivariantMap G Y X) (h : ∀ y ∈ B, f y ∈ A) :
    PairSpecialized K A η →ₗ[K] PairSpecialized K B η :=
  ScalarQuotient.map (pairPullback K f h) (pairPullback_pairAction K f h)

/-- The induced map on the class of `x`. -/
theorem map_mk (f : EquivariantMap G Y X) (h : ∀ y ∈ B, f y ∈ A) (x : PairTotal K A) :
    map K (η := η) f h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (pairPullback K f h x) := rfl

/-- The part of the extension of scalars in the residue class `d` modulo `m`. -/
abbrev part (m : ℕ) (d : ZMod m) : Submodule K (PairSpecialized K A η) :=
  residuePart (m := m) (V := PairCohomology.Group K (borelPair A)) (pairAction K A) η d

/-- The induced maps preserve the parts. -/
theorem map_mem_part (m : ℕ) (f : EquivariantMap G Y X) (h : ∀ y ∈ B, f y ∈ A) (d : ZMod m)
    {q : PairSpecialized K A η} (hq : q ∈ part K m d) : map K f h q ∈ part K (A := B) m d := by
  obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hq
  refine ⟨pairPullback K f h (residueProjection m _ d x), ⟨pairPullback K f h x, ?_⟩, rfl⟩
  refine (residueProjection_comm (pairPullback K f h) (fun n i z hi ↦ ?_) d x).symm
  refine (congrArg (fun w : PairTotal K B ↦ w i)
    (PairCohomology.map_of (inducedPairMap f h) n z)).trans ?_
  refine DirectSum.of_eq_of_ne _ _ _ ?_
  rintro rfl
  exact hi rfl

/-- **The grading**: if `η` vanishes in the degrees that are not divisible by `m`, the extension of
scalars is graded by the residue classes modulo `m`. -/
theorem isInternal {m : ℕ} [NeZero m]
    (hη : ∀ a, ¬ m ∣ a → ∀ b, η (cohomologyOf a b) = 0) :
    DirectSum.IsInternal (part K (A := A) (η := η) m) := by
  refine isInternal_residuePart fun d x hx ↦ ?_
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, x, rfl⟩ := hx
    induction b using DirectSum.induction_on with
    | zero =>
      have h₀ : pairAction K A 0 x = 0 := by rw [pairAction_apply, map_zero, zero_smul]
      rw [h₀, map_zero, zero_smul, sub_zero, map_zero]
      exact Submodule.zero_mem _
    | add b b' hb hb' =>
      have h₀ : pairAction K A (b + b') x - η (b + b') • x =
          (pairAction K A b x - η b • x) + (pairAction K A b' x - η b' • x) := by
        rw [pairAction_add, map_add, add_smul]
        abel
      rw [h₀, map_add]
      exact Submodule.add_mem _ hb hb'
    | of a b =>
      induction x using DirectSum.induction_on with
      | zero => rw [map_zero, smul_zero, sub_zero, map_zero]; exact Submodule.zero_mem _
      | add x y hx hy =>
        rw [map_add, smul_add, add_sub_add_comm, map_add]
        exact Submodule.add_mem _ hx hy
      | of n x =>
        change residueProjection m _ d (pairAction K A (cohomologyOf a b) (PairCohomology.of n x) -
          η (cohomologyOf a b) • PairCohomology.of n x) ∈ _
        have hrel := sub_mem_scalarRelations (pairAction K A) η (cohomologyOf a b)
          (PairCohomology.of n x)
        obtain ⟨y, hy⟩ := pairAction_of K A b x
        by_cases ha : m ∣ a
        · have hc : ((a + n : ℕ) : ZMod m) = n := by
            rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 ha, zero_add]
          by_cases hn : (n : ZMod m) = d
          · subst hn
            rw [map_sub, map_smul, residueProjection_lof_self, hy]
            have h₁ := residueProjection_lof_self (K := K) (m := m) (a + n) y
            rw [hc] at h₁
            rw [h₁, ← hy]
            exact hrel
          · rw [map_sub, map_smul, residueProjection_lof_of_ne hn, smul_zero, hy,
              residueProjection_lof_of_ne (by rwa [hc]), sub_zero]
            exact Submodule.zero_mem _
        · rw [hη a ha b, zero_smul, sub_zero] at hrel ⊢
          rw [hy] at hrel ⊢
          by_cases hn : ((a + n : ℕ) : ZMod m) = d
          · subst hn
            rw [residueProjection_lof_self]
            exact hrel
          · rw [residueProjection_lof_of_ne hn]
            exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

end PairSpecialized

end Module

/-! ### Localization -/

section Localization

variable {K} {n : ℕ} {u : CohomologyGroup K (TopCat.of (classifyingSpace G)) n}

/-- The classes of the multiplicative set `{1, u, u², …}` are the powers of `u`. -/
theorem exists_eq_pow_of_powers {v : BorelClass G K} (hv : BorelClass.Powers ⟨n, u⟩ v) :
    ∃ r : ℕ, (cohomologyOf v.1 v.2 : BaseRing K G) = cohomologyOf n u ^ r := by
  induction hv with
  | one => exact ⟨0, cohomologyOf_one.trans (pow_zero _).symm⟩
  | self => exact ⟨1, (pow_one _).symm⟩
  | mul a b n h _ _ iha ihb =>
    obtain ⟨r, hr⟩ := iha
    obtain ⟨s, hs⟩ := ihb
    exact ⟨r + s, by rw [pow_add, ← hr, ← hs]; exact (cohomologyOf_mul h a.2 b.2).symm⟩

variable {X Y : Type} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]

/-- The product with a class of `BG` on `H*_G(X; K)`. -/
def spaceAction (X : Type) [TopologicalSpace X] [MulAction G X] (b : BaseRing K G) :
    Module.End K (CohomologyRing K (TopCat.of (borelSpace G X))) :=
  LinearMap.mulLeft K (cohomologyRingMap (TopCat.ofHom (borelBaseProj G X)) b)

/-- The maps of equivariant maps are linear over `H*(BG; K)`. -/
theorem borelMap_spaceAction (f : EquivariantMap G Y X) (b : BaseRing K G)
    (x : CohomologyRing K (TopCat.of (borelSpace G X))) :
    cohomologyRingMap (TopCat.ofHom (borelMap f)) (spaceAction X b x) =
      spaceAction Y b (cohomologyRingMap (TopCat.ofHom (borelMap f)) x) := by
  refine (map_mul (cohomologyRingMap (TopCat.ofHom (borelMap f))) _ x).trans
    (congrArg (· * _) ?_)
  refine (cohomologyRingMap_comp _ _ b).symm.trans ?_
  exact congrArg (fun g ↦ cohomologyRingMap g b) (TopCat.ext (borelBaseProj_borelMap f))

/-- The localized isomorphisms of Borel cohomology in terms of total cohomology. -/
theorem endLocalIso_of_powers {f : EquivariantMap G Y X}
    (hf : IsBorelLocalIso (ModuleCat.of K K) {a | BorelClass.Powers ⟨n, u⟩ a} f) :
    EndLocalIso (spaceAction X (cohomologyOf n u)) (spaceAction Y (cohomologyOf n u))
      (cohomologyRingMap (K := K) (TopCat.ofHom (borelMap f))).toLinearMap := by
  classical
  have key {Z : Type} [TopologicalSpace Z] [MulAction G Z] {v : BorelClass G K} {r j : ℕ}
      (hr : (cohomologyOf v.1 v.2 : BaseRing K G) = cohomologyOf n u ^ r)
      (z : CohomologyGroup K (TopCat.of (borelSpace G Z)) j) :
      (spaceAction Z (cohomologyOf n u) ^ r) (cohomologyOf j z) =
        cohomologyOf (v.1 + j)
          (borelCupAction K (ModuleCat.of K K) v.1 j (v.1 + j) rfl v.2 z) := by
    rw [spaceAction, LinearMap.pow_mulLeft, ← map_pow, ← hr, cohomologyRingMap_of,
      LinearMap.mulLeft_apply, cohomologyOf_mul rfl]
    rfl
  constructor
  · intro x hx
    change x ∈ powerTorsion (spaceAction X (cohomologyOf n u))
    rw [← DirectSum.sum_support_of x]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    obtain ⟨v, hv, hz⟩ := hf.1 j (x j)
      ((cohomologyRingMap_apply (TopCat.ofHom (borelMap f)) x j).symm.trans
        (congrArg (fun y : CohomologyRing K (TopCat.of (borelSpace G Y)) ↦ y j) hx))
    obtain ⟨r, hr⟩ := exists_eq_pow_of_powers hv
    exact ⟨r, (key hr (x j)).trans ((congrArg (cohomologyOf (v.1 + j)) hz).trans (map_zero _))⟩
  · intro y
    have hy : y ∈ powerPreimage (spaceAction Y (cohomologyOf n u))
        (LinearMap.range (cohomologyRingMap (K := K) (TopCat.ofHom (borelMap f))).toLinearMap) (by
          rintro _ ⟨x, rfl⟩
          exact ⟨_, borelMap_spaceAction f _ x⟩) := by
      rw [← DirectSum.sum_support_of y]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      obtain ⟨v, hv, x, hx⟩ := hf.2 j (y j)
      obtain ⟨r, hr⟩ := exists_eq_pow_of_powers hv
      refine ⟨r, cohomologyOf (v.1 + j) x, ?_⟩
      exact (cohomologyRingMap_of (TopCat.ofHom (borelMap f)) _ x).trans
        ((congrArg (cohomologyOf (v.1 + j)) hx).trans (key hr (y j)).symm)
    obtain ⟨r, x, hx⟩ := hy
    exact ⟨r, x, hx⟩

variable [ContinuousConstSMul G X] (A : SubMulAction G X) (F : SubMulAction G X)

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
/-- The part of an invariant subset `A` in an invariant subspace `F`, as a subset of `F`. -/
def partIn : SubMulAction G F where
  carrier := {x | x.1 ∈ A}
  smul_mem' g _ hx := A.smul_mem g hx

variable {A F}

/-- **The localization theorem for pairs**: let `u` be a class of even degree. If the restrictions
from `X` to `F` and from `A` to `F' = F ∩ A` are isomorphisms after inverting `u`, then so is the
restriction `H*_G(X, A; K) → H*_G(F, F ∩ A; K)`. -/
theorem endLocalIso_partIn (hn : Even n) {F' : SubMulAction G A}
    (hF' : ∀ a : A, a ∈ F' ↔ a.1 ∈ F)
    (hX : IsBorelLocalIso (ModuleCat.of K K) {a | BorelClass.Powers ⟨n, u⟩ a}
      (Volovikov.subMulActionIncl F))
    (hA : IsBorelLocalIso (ModuleCat.of K K) {a | BorelClass.Powers ⟨n, u⟩ a}
      (Volovikov.subMulActionIncl F')) :
    EndLocalIso (pairAction K A (cohomologyOf n u)) (pairAction K (partIn A F) (cohomologyOf n u))
      (pairPullback K (A := A) (B := partIn A F) (Volovikov.subMulActionIncl F)
        fun _ h ↦ h) := by
  let c : BaseRing K G := cohomologyOf n u
  let ι := Volovikov.subMulActionIncl F
  let φ : EquivariantMap G (partIn A F) A := subsetMap ι fun _ h ↦ h
  let α : EquivariantMap G (partIn A F) F' :=
    { toFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, (hF' _).2 x.1.2⟩
      continuous_toFun := by fun_prop
      map_smul' := fun _ _ ↦ rfl }
  let β : EquivariantMap G F' (partIn A F) :=
    { toFun := fun x ↦ ⟨⟨x.1.1, (hF' _).1 x.2⟩, x.1.2⟩
      continuous_toFun := by fun_prop
      map_smul' := fun _ _ ↦ rfl }
  have hcomp {W W' W'' : Type} [TopologicalSpace W] [MulAction G W] [TopologicalSpace W']
      [MulAction G W'] [TopologicalSpace W''] [MulAction G W''] (a : EquivariantMap G W W')
      (b : EquivariantMap G W' W'') (d : EquivariantMap G W W'') (hd : ∀ w, d w = b (a w))
      (x : CohomologyRing K (TopCat.of (borelSpace G W''))) :
      cohomologyRingMap (TopCat.ofHom (borelMap a))
        (cohomologyRingMap (TopCat.ofHom (borelMap b)) x) =
          cohomologyRingMap (TopCat.ofHom (borelMap d)) x := by
    rw [← cohomologyRingMap_comp]
    refine congrArg (fun φ ↦ cohomologyRingMap φ x) (TopCat.ext fun z ↦ ?_)
    obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
    refine (congrArg (borelMap b) (borelMap_mk a e w)).trans ((borelMap_mk b e (a w)).trans ?_)
    exact (congrArg (borelMk G e) (hd w)).symm.trans (borelMap_mk d e w).symm
  have hid {W : Type} [TopologicalSpace W] [MulAction G W] (a : EquivariantMap G W W)
      (ha : ∀ w, a w = w) (x : CohomologyRing K (TopCat.of (borelSpace G W))) :
      cohomologyRingMap (TopCat.ofHom (borelMap a)) x = x := by
    refine (congrArg (fun φ ↦ cohomologyRingMap (K := K) φ x) (TopCat.ext fun w ↦ ?_)).trans
      (cohomologyRingMap_id x)
    obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective w
    exact (borelMap_mk a e w).trans (congrArg (borelMk G e) (ha w))
  have HA : EndLocalIso (spaceAction A c) (spaceAction (partIn A F) c)
      (cohomologyRingMap (K := K) (TopCat.ofHom (borelMap φ))).toLinearMap := by
    have hb : Function.Bijective (cohomologyRingMap (K := K) (TopCat.ofHom (borelMap α))) :=
      Function.bijective_iff_has_inverse.2 ⟨cohomologyRingMap (TopCat.ofHom (borelMap β)),
        fun x ↦ (hcomp β α (EquivariantMap.id G _) (fun _ ↦ rfl) x).trans (hid _ (fun _ ↦ rfl) x),
        fun x ↦ (hcomp α β (EquivariantMap.id G _) (fun _ ↦ rfl) x).trans (hid _ (fun _ ↦ rfl) x)⟩
    have h := (endLocalIso_of_powers hA).comp_bijective (S := spaceAction (partIn A F) c)
      (e := (cohomologyRingMap (K := K) (TopCat.ofHom (borelMap α))).toLinearMap)
      (borelMap_spaceAction α _) hb
    have e : (cohomologyRingMap (K := K) (TopCat.ofHom (borelMap α))).toLinearMap ∘ₗ
        (cohomologyRingMap (K := K) (TopCat.ofHom (borelMap
          (Volovikov.subMulActionIncl F')))).toLinearMap =
            (cohomologyRingMap (K := K) (TopCat.ofHom (borelMap φ))).toLinearMap :=
      LinearMap.ext fun x ↦ hcomp α _ φ (fun _ ↦ rfl) x
    rwa [e] at h
  have HX := endLocalIso_of_powers hX
  let f : borelPair (partIn A F) ⟶ borelPair A := inducedPairMap ι fun _ h ↦ h
  have hbase {W W' : Type} [TopologicalSpace W] [MulAction G W] [TopologicalSpace W']
      [MulAction G W'] (a : EquivariantMap G W W') :
      cohomologyRingMap (TopCat.ofHom (borelMap a))
        (cohomologyRingMap (TopCat.ofHom (borelBaseProj G W')) c) =
          cohomologyRingMap (TopCat.ofHom (borelBaseProj G W)) c := by
    refine (cohomologyRingMap_comp _ _ c).symm.trans ?_
    exact congrArg (fun g ↦ cohomologyRingMap g c) (TopCat.ext (borelBaseProj_borelMap a))
  have e₀ : ambientBase K A c =
      cohomologyOf n (cohomologyMap (TopCat.ofHom (borelBaseProj G X)) n u) :=
    cohomologyRingMap_of _ n u
  have e₁ : cohomologyRingMap (TopPair.Hom.fst f) (ambientBase K A c) =
      ambientBase K (partIn A F) c := hbase ι
  have e₂ : cohomologyRingMap (borelPair A).map (ambientBase K A c) =
      cohomologyRingMap (TopCat.ofHom (borelBaseProj G A)) c :=
    hbase (Volovikov.subMulActionIncl A)
  have e₃ : cohomologyRingMap (borelPair (partIn A F)).map (ambientBase K (partIn A F) c) =
      cohomologyRingMap (TopCat.ofHom (borelBaseProj G (partIn A F))) c :=
    hbase (Volovikov.subMulActionIncl (partIn A F))
  have h := endLocalIso_map f hn (cohomologyMap (TopCat.ofHom (borelBaseProj G X)) n u)
    (by erw [← e₀, e₁]; exact HX) (by erw [← e₀, e₁, e₂, e₃]; exact HA)
  erw [← e₀, e₁] at h
  exact h

/-- **Restriction to a subspace after extension of scalars**: let `u` be a class of even degree
with `η(u) = 1`. If the restrictions from `X` to `F` and from `A` to `F ∩ A` are isomorphisms after
inverting `u`, then `H*_G(X, A; K) ⊗ K_η → H*_G(F, F ∩ A; K) ⊗ K_η` is an isomorphism. -/
theorem PairSpecialized.bijective_map_of_local {η : BaseRing K G →ₗ[K] K}
    (hη : η (cohomologyOf n u) = 1) (hn : Even n) {F' : SubMulAction G A}
    (hF' : ∀ a : A, a ∈ F' ↔ a.1 ∈ F)
    (hX : IsBorelLocalIso (ModuleCat.of K K) {a | BorelClass.Powers ⟨n, u⟩ a}
      (Volovikov.subMulActionIncl F))
    (hA : IsBorelLocalIso (ModuleCat.of K K) {a | BorelClass.Powers ⟨n, u⟩ a}
      (Volovikov.subMulActionIncl F')) :
    Function.Bijective (PairSpecialized.map K (η := η) (A := A) (B := partIn A F)
      (Volovikov.subMulActionIncl F) fun _ h ↦ h) :=
  ScalarQuotient.bijective_map hη (commute_pairAction K (partIn A F) hn u) _ _
    (endLocalIso_partIn hn hF' hX hA)

end Localization

end TopComb.FixedPointModules
