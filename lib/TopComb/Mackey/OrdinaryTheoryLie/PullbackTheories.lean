module

public import TopComb.EquivariantHomotopy.FamilyHomology.FixedPointHomology
public import TopComb.Mackey.OrdinaryTheory.HomologyMaps

/-!
# Homology theories pulled back along functors of pairs

Let `G` be a topological group and `G'` a discrete group. A functor `F` from pairs of `G`-spaces to
pairs of `G'`-spaces which is compatible with subspaces, homotopies and excision
(`PairPullback G G'`) pulls an equivariant homology theory for `G'` back to one for `G`
(`EquivariantHomologyTheory.pullback`).

* `PairPullback.fixedPoints H`: the functor `(X, A) ↦ (X^H, A^H)` for a subgroup `H` of `G`, with
  values in pairs of spaces, that is, `G' = 1`;
* `PairPullback.underlying G`: the functor which forgets that the action map `G × X → X` is
  continuous. So an equivariant homology theory for the group `G` without its topology gives one for
  the topological group `G` (`EquivariantHomologyTheory.toGHomologyTheory`);
* `EquivariantHomologyTheory.Transformation.pullback`: transformations are pulled back as well.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set MulAction unitInterval

namespace TopComb

universe u w w'

variable (G : Type u) [Group G] [TopologicalSpace G] (G' : Type u) [Group G']

/-- A functor from pairs of `G`-spaces to pairs of `G'`-spaces which is compatible with the passage
to the subspace and to the total space, with homotopies and with excision. -/
structure PairPullback where
  /-- The functor. -/
  F : GTopPair G ⥤ GSpacePair G'
  /-- The compatibility with the subspace of a pair. -/
  subIso : ∀ P, F.obj ((GTopPair.absSub G).obj P) ≅ (GSpacePair.absSub G').obj (F.obj P)
  /-- The compatibility with the total space of a pair. -/
  spaceIso : ∀ P, F.obj ((GTopPair.absSpace G).obj P) ≅ (GSpacePair.absSpace G').obj (F.obj P)
  sub_naturality : ∀ {P Q : GTopPair G} (f : P ⟶ Q),
    (GSpacePair.absSub G').map (F.map f) ≫ (subIso Q).inv =
      (subIso P).inv ≫ F.map ((GTopPair.absSub G).map f)
  incl_comp : ∀ P, (subIso P).inv ≫ F.map ((GTopPair.subToSpace G).app P) =
    (GSpacePair.subToSpace G').app (F.obj P) ≫ (spaceIso P).inv
  proj_comp : ∀ P, (spaceIso P).inv ≫ F.map ((GTopPair.spaceToPair G).app P) =
    (GSpacePair.spaceToPair G').app (F.obj P)
  homotopy : ∀ {P Q : GTopPair G} {f₀ f₁ : P ⟶ Q}, GTopPair.GHomotopic f₀ f₁ →
    GSpacePair.GHomotopic (F.map f₀) (F.map f₁)
  excision : ∀ (P : GTopPair G) (S : SubMulAction G P.carrier),
    closure (S : Set P.carrier)ᶜ ⊆ interior P.sub →
      ∃ (A : Set (F.obj P).carrier) (hA : ∀ (g : G'), ∀ x ∈ A, g • x ∈ A)
        (e : F.obj (GTopPair.within S P.sub) ≅ (F.obj P).excise A hA),
        closure A ⊆ interior (F.obj P).sub ∧
          F.map (GTopPair.withinToPair S P.sub) = e.hom ≫ (F.obj P).exciseIncl A hA

variable {G G'}

namespace EquivariantHomologyTheory

variable (E : EquivariantHomologyTheory.{u, w} G')

theorem bijective_push_iso (q : ℤ) {P Q : GSpacePair G'} (e : P ≅ Q) :
    Function.Bijective (E.push q e.hom) :=
  Function.bijective_iff_has_inverse.2 ⟨E.push q e.inv, E.push_inv_hom q e, E.push_hom_inv q e⟩

/-- **The homology theory for `G` which is pulled back** from a homology theory for `G'` along a
functor of pairs. -/
def pullback (Φ : PairPullback G G') : GHomologyTheory.{w} G where
  h q := Φ.F ⋙ E.h q ⋙ forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}
  δ q :=
    { app := fun P => (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).map
        ((E.δ q).app (Φ.F.obj P) ≫ (E.h q).map (Φ.subIso P).inv)
      naturality := fun P Q f => by
        change (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).map _ ≫
          (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).map _ =
          (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).map _ ≫
          (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).map ((E.h q).map _)
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        rw [← Category.assoc, (E.δ q).naturality, Category.assoc, Category.assoc,
          Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp, Φ.sub_naturality] }
  exact_sub q P := by
    refine exact_of_ladder_of_bijective (f := E.bd q (Φ.F.obj P))
      (g := E.push q ((GSpacePair.subToSpace G').app (Φ.F.obj P))) id
      (E.push q (Φ.subIso P).inv) (E.push q (Φ.spaceIso P).inv) (fun _ => rfl) (fun y => ?_)
      Function.surjective_id (E.bijective_push_iso q (Φ.subIso P).symm)
      (E.bijective_push_iso q (Φ.spaceIso P).symm).1 (E.ex_sub q _)
    exact (E.push_push q _ _ y).trans ((congrArg (fun f => E.push q f y) (Φ.incl_comp P)).trans
      (E.push_push q _ _ y).symm)
  exact_space q P := by
    refine exact_of_ladder_of_bijective
      (f := E.push q ((GSpacePair.subToSpace G').app (Φ.F.obj P))) (g := E.toPair q (Φ.F.obj P))
      (E.push q (Φ.subIso P).inv) (E.push q (Φ.spaceIso P).inv) (AddMonoidHom.id _)
      (fun y => ?_) (fun y => ?_) (E.bijective_push_iso q (Φ.subIso P).symm).2
      (E.bijective_push_iso q (Φ.spaceIso P).symm) Function.injective_id (E.ex_space q _)
    · exact (E.push_push q _ _ y).trans ((congrArg (fun f => E.push q f y) (Φ.incl_comp P)).trans
        (E.push_push q _ _ y).symm)
    · exact (E.push_push q _ _ y).trans (congrArg (fun f => E.push q f y) (Φ.proj_comp P))
  exact_pair q P := by
    refine exact_of_ladder_of_bijective (f := E.toPair (q + 1) (Φ.F.obj P))
      (g := E.bd q (Φ.F.obj P)) (E.push (q + 1) (Φ.spaceIso P).inv) id (E.push q (Φ.subIso P).inv)
      (fun y => ?_) (fun _ => rfl) (E.bijective_push_iso (q + 1) (Φ.spaceIso P).symm).2
      Function.bijective_id (E.bijective_push_iso q (Φ.subIso P).symm).1 (E.ex_pair q _)
    exact (E.push_push _ _ _ y).trans (congrArg (fun f => E.push _ f y) (Φ.proj_comp P))
  homotopy q _ _ _ _ H :=
    congrArg (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).map (E.homotopy q (Φ.homotopy H))
  excision q P S hS := by
    obtain ⟨A, hA, e, hcl, he⟩ := Φ.excision P S hS
    change Function.Bijective (E.push q (Φ.F.map (GTopPair.withinToPair S P.sub)))
    have h1 : ⇑(E.push q (Φ.F.map (GTopPair.withinToPair S P.sub))) =
        E.push q ((Φ.F.obj P).exciseIncl A hA) ∘ E.push q e.hom := by
      rw [he]
      exact funext fun x => (E.push_push q _ _ x).symm
    rw [h1]
    exact Function.Bijective.comp (E.excision q _ A hA hcl) (E.bijective_push_iso q e)

variable {E}

/-- The values of the pulled back theory. -/
theorem pullback_map (Φ : PairPullback G G') (q : ℤ) {P Q : GTopPair G} (f : P ⟶ Q)
    (x : (E.h q).obj (Φ.F.obj P)) : (E.pullback Φ).map q f x = E.push q (Φ.F.map f) x :=
  rfl

theorem pullback_d (Φ : PairPullback G G') (q : ℤ) (P : GTopPair G)
    (x : (E.h (q + 1)).obj (Φ.F.obj P)) :
    (E.pullback Φ).d q P x = E.push q (Φ.subIso P).inv (E.bd q (Φ.F.obj P) x) :=
  rfl

end EquivariantHomologyTheory

/-! ### Transformations -/

/-- A **natural transformation of equivariant homology theories** for the topological group `G`:
natural homomorphisms `h_q(X, A) → k_q(X, A)` which commute with the connecting homomorphisms. The
values of the two theories may lie in different universes. -/
structure GHomologyTheory.Transformation (h : GHomologyTheory.{w} G) (k : GHomologyTheory.{w'} G)
    where
  /-- The homomorphisms `h_q(X, A) → k_q(X, A)`. -/
  app : ∀ (q : ℤ) (P : GTopPair G), (h.h q).obj P →+ (k.h q).obj P
  naturality : ∀ (q : ℤ) {P Q : GTopPair G} (f : P ⟶ Q) (x : (h.h q).obj P),
    app q Q (h.map q f x) = k.map q f (app q P x)
  app_d : ∀ (q : ℤ) (P : GTopPair G) (x : (h.h (q + 1)).obj P),
    app q (GTopPair.ofSpace P.sub) (h.d q P x) = k.d q P (app (q + 1) P x)

/-- A transformation of homology theories for `G'` is pulled back to one for `G`. -/
def EquivariantHomologyTheory.Transformation.pullback {E : EquivariantHomologyTheory.{u, w} G'}
    {E' : EquivariantHomologyTheory.{u, w'} G'} (t : EquivariantHomologyTheory.Transformation E E')
    (Φ : PairPullback G G') : (E.pullback Φ).Transformation (E'.pullback Φ) where
  app q P := t.app q (Φ.F.obj P)
  naturality q _ _ f x := t.naturality q (Φ.F.map f) x
  app_d q P x := (t.naturality q (Φ.subIso P).inv (E.bd q _ x)).trans
    (congrArg (E'.push q (Φ.subIso P).inv) (t.app_δ q (Φ.F.obj P) x))

/-! ### Fixed point sets and underlying pairs -/

namespace PairPullback

/-- The fixed point pair `(X^H, A^H)`, as a pair of spaces. -/
abbrev fixedObj (H : Subgroup G) (P : GTopPair G) : GSpacePair PUnit.{u + 1} where
  carrier := fixedPoints H P.carrier
  continuousAction := ⟨fun _ => continuous_id⟩
  sub := {x | x.1 ∈ P.sub}
  smul_mem _ _ hx := hx

/-- The map of fixed point pairs induced by a `G`-map of pairs. -/
abbrev fixedPairMap (H : Subgroup G) {P Q : GTopPair G} (f : P ⟶ Q) :
    fixedObj H P ⟶ fixedObj H Q where
  toMap := ⟨fun x => ⟨f.toMap x.1, fun h =>
    (f.toMap.map_smul (h : G) x.1).symm.trans (congrArg f.toMap (x.2 h))⟩,
    (f.toMap.continuous.comp continuous_subtype_val).subtype_mk _⟩
  map_smul _ _ := rfl
  mapsTo hx := f.mapsTo _ hx

/-- **The fixed point pairs** `(X, A) ↦ (X^H, A^H)`. -/
def fixedPoints (H : Subgroup G) : PairPullback G PUnit.{u + 1} where
  F :=
    { obj := fixedObj H
      map := fixedPairMap H }
  subIso P :=
    { hom := ⟨⟨fun x => ⟨⟨x.1.1, fun h => congrArg Subtype.val (x.2 h)⟩, x.1.2⟩, by fun_prop⟩,
        fun _ _ => rfl, fun h => h.elim⟩
      inv := ⟨⟨fun x => ⟨⟨x.1.1, x.2⟩, fun h => Subtype.ext (x.1.2 h)⟩, by fun_prop⟩,
        fun _ _ => rfl, fun h => h.elim⟩ }
  spaceIso P :=
    { hom := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩
      inv := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩ }
  sub_naturality _ := rfl
  incl_comp _ := rfl
  proj_comp _ := rfl
  homotopy {P Q f₀ f₁} := by
    rintro ⟨F, h0, h1, hG, hs⟩
    refine ⟨⟨⟨fun p => ⟨F (p.2, p.1.1), fun h => ?_⟩, ?_⟩, fun _ _ => rfl, fun hx => hs _ _ hx⟩,
      GSpacePair.hom_ext fun x => Subtype.ext (h0 x.1),
      GSpacePair.hom_ext fun x => Subtype.ext (h1 x.1)⟩
    · exact (hG p.2 (h : G) p.1.1).symm.trans (congrArg (fun y => F (p.2, y)) (p.1.2 h))
    · exact (F.continuous.comp (continuous_snd.prodMk
        (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  excision P S hS := by
    refine ⟨{x | x.1 ∉ S}, fun _ _ hx => hx,
      { hom := ⟨⟨fun x => ⟨⟨x.1.1, fun h => congrArg Subtype.val (x.2 h)⟩, not_not.2 x.1.2⟩,
          by fun_prop⟩, fun _ _ => rfl, fun h => h⟩
        inv := ⟨⟨fun x => ⟨⟨x.1.1, not_not.1 x.2⟩, fun h => Subtype.ext (x.1.2 h)⟩, by fun_prop⟩,
          fun _ _ => rfl, fun h => h⟩ }, ?_, rfl⟩
    have hc : Continuous (Subtype.val : MulAction.fixedPoints H P.carrier → P.carrier) :=
      continuous_subtype_val
    refine (hc.closure_preimage_subset (S : Set P.carrier)ᶜ).trans ?_
    exact (preimage_mono hS).trans (preimage_interior_subset_interior_preimage hc)

variable (G) in
/-- **The underlying pairs** with the action of the group `G` without its topology. -/
def underlying : PairPullback G G where
  F :=
    { obj := fun P =>
        { carrier := P.carrier
          sub := P.sub
          smul_mem := fun g _ hx => P.sub.smul_mem g hx }
      map := fun f => ⟨⟨f.toMap, f.toMap.continuous⟩, fun g x => f.toMap.map_smul g x,
        fun hx => f.mapsTo _ hx⟩ }
  subIso P :=
    { hom := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩
      inv := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩ }
  spaceIso P :=
    { hom := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩
      inv := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩ }
  sub_naturality _ := rfl
  incl_comp _ := rfl
  proj_comp _ := rfl
  homotopy {P Q f₀ f₁} := by
    rintro ⟨F, h0, h1, hG, hs⟩
    exact ⟨⟨⟨fun p => F (p.2, p.1), F.continuous.comp continuous_swap⟩, fun g x => hG x.2 g x.1,
      fun hx => hs _ _ hx⟩, GSpacePair.hom_ext h0, GSpacePair.hom_ext h1⟩
  excision P S hS := by
    refine ⟨(S : Set P.carrier)ᶜ, fun g x hx h => hx (by simpa using S.smul_mem g⁻¹ h),
      { hom := ⟨⟨fun x => ⟨x.1, not_not.2 x.2⟩, continuous_subtype_val.subtype_mk _⟩,
          fun _ _ => rfl, fun h => h⟩
        inv := ⟨⟨fun x => ⟨x.1, not_not.1 x.2⟩, continuous_subtype_val.subtype_mk _⟩,
          fun _ _ => rfl, fun h => h⟩ }, hS, rfl⟩

end PairPullback

/-- **An equivariant homology theory for the group `G` without topology gives one for the
topological group `G`**: it is evaluated on the underlying pairs. -/
def EquivariantHomologyTheory.toGHomologyTheory (E : EquivariantHomologyTheory.{u, w} G) :
    GHomologyTheory.{w} G :=
  E.pullback (PairPullback.underlying G)

end TopComb
