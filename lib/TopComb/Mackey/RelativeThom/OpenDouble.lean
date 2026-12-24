module

public import TopComb.Mackey.RelativeThom.TripleSequence

/-!
# Doubles along open subsets

Let `U` be an open subset of a space `Y` and let `D ⊆ Y × [0, 1]` be the double of `Y` along `U`:
two copies of `Y` at the heights `0` and `1`, joined by the cylinder `U × [0, 1]`. Let `S ⊆ Y` be a
second open subset. The points of `D` which are at the height `0` or lie over `U` form an open set
`L`, and the inclusion of the upper copy induces an isomorphism `Hⁿ(D, L ∪ S_D) ≅ Hⁿ(Y, U ∪ S)`,
where `S_D ⊆ D` is the preimage of `S`. Moreover `Hⁿ(D, L ∪ S_D)` is the kernel of the restriction
`Hⁿ(D, S_D) → Hⁿ(Y, S)` to the lower copy. So the cohomology of `(Y, U ∪ S)` is determined, in a
natural way, by the cohomology of pairs with the subspaces `S` and `S_D`.

* `OpenDouble.Space`, `OpenDouble.fold`, `OpenDouble.bottom`, `OpenDouble.top`, `OpenDouble.lower`;
* `OpenDouble.bijective_top`: the upper copy;
* `OpenDouble.injective_restrict`, `OpenDouble.exact_restrict_bottom`: the kernel.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology Set TopPair unitInterval

universe w

namespace TopComb.OpenDouble

variable {Y : Type w} (U : Set Y)

/-- The double of `Y` along `U`. -/
def Space : Type w :=
  {p : Y × I // p.2 = 0 ∨ p.2 = 1 ∨ p.1 ∈ U}

variable [TopologicalSpace Y]

instance : TopologicalSpace (Space U) :=
  instTopologicalSpaceSubtype

theorem continuous_val : Continuous (Subtype.val : Space U → Y × I) :=
  continuous_subtype_val

/-- The projection of the double onto `Y`. -/
def fold : TopCat.of (Space U) ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨fun p => p.1.1, (continuous_val U).fst⟩

/-- The lower copy of `Y`. -/
def bottom : TopCat.of Y ⟶ TopCat.of (Space U) :=
  TopCat.ofHom ⟨fun y => ⟨(y, 0), .inl rfl⟩, Continuous.subtype_mk (by fun_prop) _⟩

/-- The upper copy of `Y`. -/
def top : TopCat.of Y ⟶ TopCat.of (Space U) :=
  TopCat.ofHom ⟨fun y => ⟨(y, 1), .inr (.inl rfl)⟩, Continuous.subtype_mk (by fun_prop) _⟩

/-- The points of the double at the height `0` or over `U`. -/
def lower : Set (TopCat.of (Space U)) :=
  {p : Space U | p.1.2 = 0 ∨ p.1.1 ∈ U}

/-- The points of the double at the height `0`. -/
def floor : Set (TopCat.of (Space U)) :=
  {p : Space U | p.1.2 = 0}

theorem isClosed_floor : IsClosed (floor U) :=
  isClosed_singleton.preimage (continuous_val U).snd

variable {U}

theorem isOpen_lower (hU : IsOpen U) : IsOpen (lower U) := by
  have h : lower U = {p : Space U | p.1.2 = 1 ∧ p.1.1 ∉ U}ᶜ := by
    ext p
    refine ⟨fun h h' => h.elim (fun h0 => ?_) h'.2, fun h => ?_⟩
    · exact zero_ne_one (h0.symm.trans h'.1)
    · rcases p.2 with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (not_not.1 fun h2 => h ⟨h1, h2⟩)
      · exact .inr h1
  rw [h]
  exact ((isClosed_singleton.preimage (continuous_val U).snd).inter
    (hU.isClosed_compl.preimage (continuous_val U).fst)).isOpen_compl

variable {S : Set Y}

variable (U S) in
/-- The preimage of `S` in the double. -/
def over : Set (TopCat.of (Space U)) :=
  {p : Space U | p.1.1 ∈ S}

theorem isOpen_over (hS : IsOpen S) : IsOpen (over U S) :=
  hS.preimage (continuous_val U).fst

theorem mapsTo_top : MapsTo (top U) (U ∪ S : Set (TopCat.of Y)) (lower U ∪ over U S) :=
  fun _ hy => hy.imp .inr id

theorem mapsTo_bottom : MapsTo (bottom U) (S : Set (TopCat.of Y)) (over U S) :=
  fun _ hy => hy

variable {K : Type w} [CommRing K] (M : ModuleCat.{w} K)

/-- **The upper copy**: `Hⁿ(D, L ∪ S_D) → Hⁿ(Y, U ∪ S)` is an isomorphism. -/
theorem bijective_top (hU : IsOpen U) (hS : IsOpen S) (n : ℕ) :
    Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
      (ofSubsetMap (top U) (mapsTo_top (S := S))) n) := by
  let B : Set (TopCat.of (Space U)) := lower U ∪ over U S
  have hB : IsOpen B := (isOpen_lower hU).union (isOpen_over hS)
  let Z : Set (TopCat.of (Space U)) := (floor U)ᶜ
  have hex : Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) (excisionMap Z B) n) := by
    have := isIso_singularCohomologyMap_excisionMap_compl (ModuleCat.of K K) K M (floor U)
      (B := B) (by
        rw [(isClosed_floor U).closure_eq, hB.interior_eq]
        exact fun p hp => .inl (.inl hp)) n
    exact (ConcreteCategory.isIso_iff_bijective _).1 this
  let t : TopCat.of Y ⟶ TopCat.of Z :=
    TopCat.ofHom ⟨fun y => ⟨top U y, fun h => one_ne_zero (show (1 : I) = 0 from h)⟩,
      (top U).hom.continuous.subtype_mk _⟩
  let f : TopCat.of Z ⟶ TopCat.of Y :=
    TopCat.ofHom ⟨fun p => fold U p.1, (fold U).hom.continuous.comp (continuous_subtype_val
      (X := TopCat.of (Space U)) (p := (· ∈ Z)))⟩
  have hZ (p : Z) (r : I) : (p.1.1.1, max p.1.1.2 r).2 = 0 ∨ (p.1.1.1, max p.1.1.2 r).2 = 1 ∨
      (p.1.1.1, max p.1.1.2 r).1 ∈ U := by
    rcases p.1.2 with h | h | h
    · exact absurd h p.2
    · exact .inr (.inl ((congrArg (max · r) h).trans (max_eq_left le_one')))
    · exact .inr (.inr h)
  have ht : Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) (ofSubsetMap (B := (U ∪ S : Set (TopCat.of Y))) (B' := (Subtype.val ⁻¹' B : Set Z)) t
        mapsTo_top) n) := by
    refine bijective_ofSubsetMap M t f _ (fun p hp => ?_) (.refl _) (fun _ _ h => h)
      { toFun := fun x : I × TopCat.of Z =>
          (⟨⟨(x.2.1.1.1, max x.2.1.1.2 (σ x.1)), hZ x.2 _⟩, fun h =>
          x.2.2 (le_antisymm ((le_max_left _ _).trans (le_of_eq h)) nonneg')⟩ : TopCat.of Z)
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          have h1 : Continuous fun x : I × TopCat.of Z => x.2.1.1 :=
            (continuous_val U).comp ((continuous_subtype_val (X := TopCat.of (Space U))
              (p := (· ∈ Z))).comp continuous_snd)
          exact h1.fst.prodMk (h1.snd.max (continuous_symm.comp continuous_fst))
        map_zero_left := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl
          ((congrArg (max _) unitInterval.symm_zero).trans (max_eq_right le_one'))))
        map_one_left := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl
          ((congrArg (max _) unitInterval.symm_one).trans (max_eq_left nonneg')))) }
      (fun r p hp => ?_) n
    · exact hp.imp (fun h => h.resolve_left p.2) id
    · exact hp.imp (fun h => .inr (h.resolve_left p.2)) id
  have h1 : ofSubsetMap (top U) (mapsTo_top (S := S)) =
      ofSubsetMap (B := (U ∪ S : Set (TopCat.of Y)))
      (B' := (Subtype.val ⁻¹' B : Set Z)) t mapsTo_top ≫ excisionMap Z B :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun y => by
      refine (ofSubsetMap_fst_apply _ _ y).trans (Eq.trans ?_ (excisionMap_fst_apply _ _ _).symm)
      exact congrArg Subtype.val (ofSubsetMap_fst_apply t _ y).symm)
  rw [h1, singularCohomologyMap_comp]
  exact ht.comp hex

/-- The restriction to `(L ∪ S_D, S_D)` is, up to an isomorphism, the restriction to the lower
copy. -/
theorem exists_bottom_factorization (hU : IsOpen U) (hS : IsOpen S) (n : ℕ) :
    ∃ e : (interPair (lower U ∪ over U S) (over U S)).singularCohomology (ModuleCat.of K K) K M n →
      (ofSubset (X := TopCat.of Y) S).singularCohomology (ModuleCat.of K K) K M n,
      Function.Bijective e ∧ e 0 = 0 ∧ ∀ x, e (excisionRestrict M _ _ n x) =
        TopPair.singularCohomologyMap (ofSubsetMap (bottom U) (mapsTo_bottom (S := S))) n x := by
  let A : Set (TopCat.of (Space U)) := lower U ∪ over U S
  let V₁ : Set (TopCat.of A) := Subtype.val ⁻¹' lower U
  let V₂ : Set (TopCat.of A) := Subtype.val ⁻¹' over U S
  have hV₁ : IsOpen V₁ := (isOpen_lower hU).preimage continuous_subtype_val
  have hV₂ : IsOpen V₂ := (isOpen_over hS).preimage continuous_subtype_val
  have hex : Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) (excisionMap V₁ V₂) n) := by
    have := isIso_singularCohomologyMap_excisionMap (ModuleCat.of K K) K M V₁ V₂ (by
      rw [hV₁.interior_eq, hV₂.interior_eq]
      exact eq_univ_of_forall fun x => x.2) n
    exact (ConcreteCategory.isIso_iff_bijective _).1 this
  let b : TopCat.of Y ⟶ TopCat.of V₁ :=
    TopCat.ofHom ⟨fun y => ⟨⟨bottom U y, .inl (.inl rfl)⟩, .inl rfl⟩,
      ((bottom U).hom.continuous.subtype_mk _).subtype_mk _⟩
  have hval : Continuous fun p : TopCat.of V₁ => (p.1.1 : Space U) :=
    (continuous_subtype_val (X := TopCat.of (Space U)) (p := (· ∈ A))).comp
      (continuous_subtype_val (X := TopCat.of A) (p := (· ∈ V₁)))
  let f : TopCat.of V₁ ⟶ TopCat.of Y :=
    TopCat.ofHom ⟨fun p => fold U p.1.1, (fold U).hom.continuous.comp hval⟩
  have hZ (p : V₁) (r : I) : (p.1.1.1.1, min p.1.1.1.2 r).2 = 0 ∨
      (p.1.1.1.1, min p.1.1.1.2 r).2 = 1 ∨
      (p.1.1.1.1, min p.1.1.1.2 r).1 ∈ U :=
    p.2.elim (fun h => .inl ((congrArg (min · r) h).trans (min_eq_left nonneg')))
      fun h => .inr (.inr h)
  have hL (p : V₁) (r : I) : (⟨_, hZ p r⟩ : Space U) ∈ lower U :=
    p.2.elim (fun h => .inl ((congrArg (min · r) h).trans (min_eq_left nonneg'))) .inr
  let g₀ : I × TopCat.of V₁ → TopCat.of (Space U) := fun x =>
    (⟨(x.2.1.1.1.1, min x.2.1.1.1.2 x.1), hZ x.2 _⟩ : Space U)
  have hg₀ : Continuous g₀ := by
    have h1 : Continuous fun x : I × TopCat.of V₁ => x.2.1.1.1 :=
      (continuous_val U).comp (hval.comp continuous_snd)
    exact Continuous.subtype_mk (h1.fst.prodMk (h1.snd.min continuous_fst)) _
  let g : I × TopCat.of V₁ → TopCat.of A := fun x => (⟨g₀ x, .inl (hL x.2 _)⟩ : A)
  have hg : Continuous g := hg₀.subtype_mk _
  have ht : Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) (ofSubsetMap (B := (S : Set (TopCat.of Y))) (B' := (Subtype.val ⁻¹' V₂ : Set V₁)) b
        fun _ hy => hy) n) :=
    bijective_ofSubsetMap M b f _ (fun p hp => hp) (.refl _) (fun _ _ h => h)
      { toFun := fun x : I × TopCat.of V₁ =>
          (⟨g x, hL x.2 _⟩ : TopCat.of V₁)
        continuous_toFun := by
          exact hg.subtype_mk _
        map_zero_left := fun p => Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl
          (min_eq_right nonneg'))))
        map_one_left := fun p => Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl
          (min_eq_left le_one')))) }
      (fun r p hp => hp) n
  refine ⟨_, ht.comp hex, ?_, fun x => ?_⟩
  · exact (congrArg _ (map_zero (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) (excisionMap V₁ V₂) n).hom)).trans (map_zero (TopPair.singularCohomologyMap
        (R := ModuleCat.of K K) (k := K) (M := M) (ofSubsetMap (B := (S : Set (TopCat.of Y)))
          (B' := (Subtype.val ⁻¹' V₂ : Set V₁)) b fun _ hy => hy) n).hom)
  · let m := ofSubsetMap (B := (S : Set (TopCat.of Y))) (B' := (Subtype.val ⁻¹' V₂ : Set V₁)) b
      fun _ hy => hy
    have h2 (y : TopCat.of Y) : TopPair.Hom.fst (m ≫ excisionMap V₁ V₂) y =
        (⟨bottom U y, .inl (.inl rfl)⟩ : A) := by
      refine (ConcreteCategory.congr_hom (Hom.fst_comp m (excisionMap V₁ V₂)) y).trans ?_
      refine (excisionMap_fst_apply V₁ V₂ (TopPair.Hom.fst m y)).trans ?_
      exact congrArg Subtype.val (ofSubsetMap_fst_apply b _ y)
    have h1 : ofSubsetMap (bottom U) (mapsTo_bottom (S := S)) =
        (m ≫ excisionMap V₁ V₂) ≫ excisionMap A (over U S) :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun y => by
        refine (ofSubsetMap_fst_apply _ _ y).trans (Eq.symm ?_)
        refine (ConcreteCategory.congr_hom
          (Hom.fst_comp (m ≫ excisionMap V₁ V₂) (excisionMap A (over U S))) y).trans ?_
        exact (excisionMap_fst_apply A (over U S) _).trans (congrArg Subtype.val (h2 y)))
    rw [h1, singularCohomologyMap_comp, singularCohomologyMap_comp]
    rfl

/-- The restrictions `Hⁿ(D, S_D) → Hⁿ(L ∪ S_D, S_D)` are onto. -/
theorem surjective_excisionRestrict (hU : IsOpen U) (hS : IsOpen S) (n : ℕ) :
    Function.Surjective (excisionRestrict M (lower U ∪ over U S) (over U S) n) := by
  obtain ⟨e, he, -, hx⟩ := exists_bottom_factorization (U := U) (S := S) M hU hS n
  intro y
  refine ⟨TopPair.singularCohomologyMap (ofSubsetMap (B := over U S) (B' := (S : Set (TopCat.of Y)))
    (fold U) fun _ hp => hp) n (e y), he.1 ?_⟩
  rw [hx]
  have h1 : ofSubsetMap (bottom U) (mapsTo_bottom (S := S)) ≫
      ofSubsetMap (B := over U S) (B' := (S : Set (TopCat.of Y))) (fold U) (fun _ hp => hp) =
        𝟙 _ :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun y => (ofSubsetMap_fst_apply (fold U) _ _).trans
      (congrArg (fold U) (ofSubsetMap_fst_apply (bottom U) _ y)))
  have h2 := ConcreteCategory.congr_hom ((singularCohomologyMap_comp (R := ModuleCat.of K K)
    (k := K) (M := M) _ _ n).symm.trans ((congrArg (fun f => TopPair.singularCohomologyMap
      (R := ModuleCat.of K K) (k := K) (M := M) f n) h1).trans
        (singularCohomologyMap_id _ n))) (e y)
  exact h2

/-- `Hⁿ(D, L ∪ S_D) → Hⁿ(D, S_D)` is injective. -/
theorem injective_restrict (hU : IsOpen U) (hS : IsOpen S) (n : ℕ) : Function.Injective
    (tripleRestrict M (subset_union_right : over U S ⊆ lower U ∪ over U S) n) :=
  injective_tripleRestrict M _ n (surjective_excisionRestrict M hU hS)

/-- The image of `Hⁿ(D, L ∪ S_D) → Hⁿ(D, S_D)` is the kernel of the restriction to the lower
copy. -/
theorem exact_restrict_bottom (hU : IsOpen U) (hS : IsOpen S) (n : ℕ) : Function.Exact
    (tripleRestrict M (subset_union_right : over U S ⊆ lower U ∪ over U S) n)
    (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
      (ofSubsetMap (bottom U) (mapsTo_bottom (S := S))) n) := by
  obtain ⟨e, he, he0, hx⟩ := exists_bottom_factorization (U := U) (S := S) M hU hS n
  intro y
  rw [← hx]
  refine Iff.trans ⟨fun h => he.1 (h.trans he0.symm), fun h => (congrArg e h).trans he0⟩
    (exact_tripleRestrict_excisionRestrict M subset_union_right n y)

end TopComb.OpenDouble
