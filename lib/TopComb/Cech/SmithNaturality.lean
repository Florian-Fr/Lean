module

public import TopComb.Cech.Acyclic

@[expose] public section

/-!
# Naturality of the Čech Smith sequences and the action on the nerves

Bredon, *Introduction to Compact Transformation Groups*, Section III.7, (7.5) and (7.6)
(p. 143): the Smith sequences are natural with respect to equivariant maps (p. 142). Let `G`
act on `X` and `Y`, and let `f : (X, A) → (Y, B)` be an equivariant map of invariant pairs.

* **The action on the nerves** (`Cech.cohomologySmul`): `g ∈ G` acts on
  `Ȟⁿ(X, A; M) = lim→ Hⁿ(K(𝒰), K(𝒰|A); M)` (the colimit over the `G`-coverings) by the colimit of
  its simplicial action on the nerves; this is an action (`Cech.cohomologySmul_mul`), and an
  element of order dividing `p` acts trivially on a group of rank one over `𝔽_p`
  (`Cech.cohomologySmul_eq_id_of_rank_eq_one`).
* **`ρ̄^* ∘ i^*` for a trivial action** (`Cech.smithCohomologyProjection_inclusion_eq_zero`): the
  composite `Ȟⁿ(X, A) → Ȟⁿ_ρ̄(X, A) → Ȟⁿ(X, A)` of the maps of (7.5) is induced by `ρ̄ = τ^j`, so
  it vanishes if `g` acts trivially, `j ≥ 1`.
* **Naturality of (7.5)**: `ρ^*` (`Cech.smithCohomologyProjection_naturality`), the Smith
  component of `i^*` (`Cech.smithCohomologyInclusion_fst_naturality`) and the connecting map on
  the Smith component (`Cech.smithCohomologyConnecting_naturality`) commute with `f^*`
  (`Cech.cohomologyMap`, `Cech.smithCohomologyMap`).
* **Comparison with open coverings** (`Cech.cohomologyIsoCovering_naturality`): the isomorphism
  `Ȟⁿ(X, A)` over `G`-coverings `≅` over open coverings (Theorem III.6.1) commutes with `f^*`.
-/

noncomputable section

open Set CategoryTheory Limits MulAction
open scoped Pointwise

namespace TopComb.Cech

universe u v

open GCovering

section Representatives

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {A : Set X}
  {k : NerveKind} {p : ℕ} {M : ModuleCat.{u} (ZMod p)} {n : ℕ}

/-- **Every class of `Ȟⁿ(X, A; M)` comes from a nerve.** -/
theorem exists_toCohomology_eq (x : cohomology G X A M n k) :
    ∃ (𝒰 : GCovering G X) (y : _), (toCohomology k A M n 𝒰).hom y = x := by
  have : PreservesColimit (cohomologyDiagram G X k A M n)
      (forget₂ (ModuleCat.{u} (ZMod p)) AddCommGrpCat.{u} ⋙ forget AddCommGrpCat.{u}) :=
    inferInstance
  have : PreservesColimit (cohomologyDiagram G X k A M n) (forget (ModuleCat.{u} (ZMod p))) :=
    preservesColimit_of_natIso _ (eqToIso (HasForget₂.forget_comp
      (C := ModuleCat.{u} (ZMod p)) (D := AddCommGrpCat.{u})))
  obtain ⟨𝒰, y, rfl⟩ := Concrete.colimit_exists_rep _ x
  exact ⟨𝒰, y, rfl⟩

/-- **Every class of `Ȟⁿ_ρ(X, A; M)` comes from a nerve.** -/
theorem exists_toSmithCohomology_eq (hA : ∀ g : G, g • A ⊆ A) (g : G) (i : ℕ)
    (x : smithCohomology G X hA k p g i M n) :
    ∃ (𝒰 : GCovering G X) (y : _), (toSmithCohomology hA k p g i M n 𝒰).hom y = x := by
  have : PreservesColimit (smithCohomologyDiagram G X hA k p g i M n)
      (forget₂ (ModuleCat.{u} (ZMod p)) AddCommGrpCat.{u} ⋙ forget AddCommGrpCat.{u}) :=
    inferInstance
  have : PreservesColimit (smithCohomologyDiagram G X hA k p g i M n)
      (forget (ModuleCat.{u} (ZMod p))) :=
    preservesColimit_of_natIso _ (eqToIso (HasForget₂.forget_comp
      (C := ModuleCat.{u} (ZMod p)) (D := AddCommGrpCat.{u})))
  obtain ⟨𝒰, y, rfl⟩ := Concrete.colimit_exists_rep _ x
  exact ⟨𝒰, y, rfl⟩

end Representatives

section Action

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {A : Set X}
  (hA : ∀ g : G, g • A ⊆ A) (k : NerveKind) {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The action of `g` on the cohomology of the nerves**, natural in the `G`-covering:
`g^* : Hⁿ(K(𝒰), K(𝒰|A); M) → Hⁿ(K(𝒰), K(𝒰|A); M)`, induced by the simplicial map `g` of the
nerve. -/
def smulNatTrans (g : G) : cohomologyDiagram G X k A M n ⟶ cohomologyDiagram G X k A M n where
  app 𝒰 :=
    haveI := 𝒰.isInvariant_subnerve k hA
    Smith.cohomologyMap (Smith.relChainComplexSmul (K := 𝒰.nerve) (L := 𝒰.subnerve k A) R g)
      M n
  naturality 𝒰 𝒱 h := by
    have := 𝒰.isInvariant_subnerve k hA
    have := 𝒱.isInvariant_subnerve k hA
    have hr : 𝒱.Refines 𝒰 := leOfHom h
    have hp := hr.isProjection_projection
    let q := IsProjectionAlong.simplicialMap (f := id) hp
    have hh : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ 𝒱.subnerve k A →
        s.image (q.comp (𝒱.nerve.smulSimplicialMap g)) ∈ 𝒰.subnerve k A :=
      fun s hs => by
        rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, ← Finset.image_image]
        exact IsProjectionAlong.image_mem_subnerve (f := id) (k := k) hp subset_rfl
          (Smith.smulSimplicialMap_mapsTo (K := 𝒱.nerve) (L := 𝒱.subnerve k A) g hs)
    exact (cohomologyMap_relChainComplexMap_comp _ _ _ _ _ hh
      (fun _ => PreAbstractSimplicialComplex.SimplicialMap.comp_apply _ _ _) M n).trans
      (cohomologyMap_relChainComplexMap_comp (f := q)
        (hf := fun _ hs => IsProjectionAlong.image_mem_subnerve (f := id) (k := k) hp subset_rfl hs)
        (g := 𝒰.nerve.smulSimplicialMap g)
        (hg := Smith.smulSimplicialMap_mapsTo (K := 𝒰.nerve) (L := 𝒰.subnerve k A) g) _ hh
        (fun V => (PreAbstractSimplicialComplex.SimplicialMap.comp_apply _ _ _).trans
          (hr.projection_smul g V)) M n).symm

/-- **The action of `g` on `Ȟⁿ(X, A; M)` through the nerves**: the colimit of the maps `g^*` of
the nerves of the `G`-coverings. -/
def cohomologySmul (g : G) : cohomology G X A M n k ⟶ cohomology G X A M n k :=
  colimMap (smulNatTrans hA k M n g)

/-- `g^*` on the image of the cohomology of a nerve. -/
@[reassoc]
theorem toCohomology_cohomologySmul (g : G) (𝒰 : GCovering G X) :
    toCohomology k A M n 𝒰 ≫ cohomologySmul hA k M n g =
      (smulNatTrans hA k M n g).app 𝒰 ≫ toCohomology k A M n 𝒰 :=
  ι_colimMap _ _

/-- **The action through the nerves: the unit** acts trivially. -/
theorem cohomologySmul_one : cohomologySmul hA k M n (1 : G) = 𝟙 _ := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  have := 𝒰.isInvariant_subnerve k hA
  rw [toCohomology_cohomologySmul, Category.comp_id]
  change Smith.cohomologyMap (Smith.relChainComplexSmul (K := 𝒰.nerve) (L := 𝒰.subnerve k A) R
    (1 : G)) M n ≫ _ = _
  rw [Smith.relChainComplexSmul_one, Smith.cohomologyMap_id, Category.id_comp]

/-- **The action through the nerves: products**, `(g h)^* = g^* ≫ h^*`. -/
theorem cohomologySmul_mul (g h : G) :
    cohomologySmul hA k M n (g * h) = cohomologySmul hA k M n g ≫ cohomologySmul hA k M n h := by
  refine Eq.trans ?_ (colimMap_comp_colimMap (smulNatTrans hA k M n g)
    (smulNatTrans hA k M n h)).symm
  refine congrArg colimMap (NatTrans.ext (funext fun 𝒰 => ?_))
  have := 𝒰.isInvariant_subnerve k hA
  change Smith.cohomologyMap (Smith.relChainComplexSmul (K := 𝒰.nerve) (L := 𝒰.subnerve k A) R
    (g * h)) M n = _
  rw [Smith.relChainComplexSmul_mul, Smith.cohomologyMap_comp]
  rfl

/-- **The action through the nerves: powers**, as endomorphisms. -/
theorem cohomologySmul_pow (g : G) (m : ℕ) :
    (cohomologySmul hA k M n (g ^ m)).hom = (cohomologySmul hA k M n g).hom ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, cohomologySmul_one]; rfl
  | succ m ih =>
    rw [pow_succ, cohomologySmul_mul, ModuleCat.hom_comp, ih, pow_succ']
    rfl

/-- **An element of order dividing `p` acts trivially on a group of rank one** over `𝔽_p`
(as on p. 129 of Bredon for spheres). -/
theorem cohomologySmul_eq_id_of_rank_eq_one {p : ℕ} [Fact p.Prime] (M : ModuleCat.{u} (ZMod p))
    {g : G} (hg : g ^ p = 1) (h1 : Module.rank (ZMod p) (cohomology G X A M n k) = 1) :
    cohomologySmul hA k M n g = 𝟙 _ := by
  refine ModuleCat.hom_ext (Smith.eq_one_of_pow_eq_one_of_rank_eq_one h1 ?_)
  rw [← cohomologySmul_pow, hg, cohomologySmul_one]
  rfl

end Action

section Composite

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {A : Set X}
  (hA : ∀ g : G, g • A ⊆ A) (k : NerveKind) {p : ℕ} (g : G) (M : ModuleCat.{u} (ZMod p))
  (n : ℕ)

omit [TopologicalSpace X] in
/-- `(1 − φ)^* = 1 − φ^*` on the cohomology of cochains. -/
theorem _root_.TopComb.Smith.cohomologyMap_id_sub_apply {R : Type v} [CommRing R]
    {C : ChainComplex (ModuleCat.{u} R) ℕ} (N : ModuleCat.{u} R) (φ : C ⟶ C) (m : ℕ)
    (x : (C.linearYonedaObj R N).homology m) :
    (Smith.cohomologyMap (𝟙 C - φ) N m).hom x = x - (Smith.cohomologyMap φ N m).hom x := by
  have h : Smith.cochainMap (𝟙 C - φ) N + Smith.cochainMap φ N = 𝟙 _ := by
    rw [← Smith.cochainMap_add, sub_add_cancel, Smith.cochainMap_id]
  have h' : Smith.cohomologyMap (𝟙 C - φ) N m + Smith.cohomologyMap φ N m = 𝟙 _ := by
    rw [Smith.cohomologyMap, Smith.cohomologyMap, ← HomologicalComplex.homologyMap_add, h,
      HomologicalComplex.homologyMap_id]
  rw [eq_sub_iff_add_eq, ← LinearMap.add_apply, ← ModuleCat.hom_add, h']
  rfl

/-- **`ρ̄^* ∘ i^* = 0` when `g` acts trivially** (Bredon, p. 125: the composite
`Ȟⁿ(X, A) → Ȟⁿ_ρ̄(X, A) → Ȟⁿ(X, A)` of the maps of (7.5) is induced by `ρ̄ = τ^i = (1 − g)^i`):
if `g^*` is the identity on `Ȟⁿ(X, A; M)` and `i ≥ 1`, the composite vanishes. -/
theorem smithCohomologyProjection_inclusion_eq_zero
    (htriv : cohomologySmul hA k M n g = 𝟙 _) {i : ℕ} (hi : 1 ≤ i)
    (x : cohomology G X A M n k) :
    (smithCohomologyProjection G X hA k p g M i n).hom
      ((smithCohomologyInclusion G X hA k p g M i n).hom x).1 = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨𝒰, y, rfl⟩ := exists_toCohomology_eq x
  have := 𝒰.isInvariant_subnerve k hA
  rw [smithCohomologyInclusion_toCohomology, smithCohomologyProjection_toSmithCohomology]
  change (toCohomology k A M n 𝒰).hom ((Smith.cohomologyMap (Smith.smithProjection
    (K := 𝒰.nerve) (L := 𝒰.subnerve k A) g (j + 1)) M n).hom ((Smith.cohomologyMap
      (Smith.smithInclusion g (j + 1)) M n).hom y)) = 0
  rw [Smith.cohomologyMap_comp_apply, Smith.smithProjection_comp_smithInclusion_succ,
    ← Smith.cohomologyMap_comp_apply, Smith.tauChainComplexMap,
    Smith.cohomologyMap_id_sub_apply, map_sub, sub_eq_zero]
  set w := (Smith.cohomologyMap (Smith.smithProjection (K := 𝒰.nerve) (L := 𝒰.subnerve k A)
    (p := p) g j ≫ Smith.smithInclusion g j) M n).hom y
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomology_cohomologySmul hA k M n g 𝒰)) w
  rw [htriv, Category.comp_id] at e
  exact e

end Composite

section Naturality

variable {G : Type*} [Group G] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] {A : Set X} {B : Set Y} (hA : ∀ c : G, c • A ⊆ A)
  (hB : ∀ c : G, c • B ⊆ B) (k : NerveKind) {p : ℕ} (g : G) (M : ModuleCat.{u} (ZMod p))
  {f : X → Y} (hf : Continuous f) (hfe : ∀ (c : G) x, f (c • x) = c • f x)
  (hAB : A ⊆ f ⁻¹' B)

/-- **`ρ^*` of (7.5) is natural** (Bredon, p. 142): `ρ^* ∘ f^* = f^* ∘ ρ^*` from
`Ȟⁿ_ρ(Y, B; M)` to `Ȟⁿ(X, A; M)`, `ρ = τ^i`. -/
theorem smithCohomologyProjection_naturality (i n : ℕ) :
    smithCohomologyMap k p g i M n hf hfe hAB hA hB ≫
        smithCohomologyProjection G X hA k p g M i n =
      smithCohomologyProjection G Y hB k p g M i n ≫ cohomologyMap k M n hf hfe hAB := by
  refine colimit.hom_ext fun 𝒰 => ?_
  have hp := isProjectionAlong_comapProjection hf hfe 𝒰
  have hpe := comapProjection_smul hf hfe 𝒰
  have key : hp.smithCohomologyMap k p g i M n hpe hAB hA hB ≫
      (smithProjectionDiagram G X hA k p g M i n).app (𝒰.comap f hf hfe) =
        (smithProjectionDiagram G Y hB k p g M i n).app 𝒰 ≫ hp.cohomologyMap k hAB M n := by
    have := 𝒰.isInvariant_subnerve k hB
    have := (𝒰.comap f hf hfe).isInvariant_subnerve k hA
    exact ModuleCat.hom_ext (Smith.smithCohomologyProjection_naturality (φ := MonoidHom.id G)
      (f := hp.simplicialMap) (fun _ hs => hp.image_mem_subnerve hAB hs) hpe M g i n)
  have e₁ := toSmithCohomology_comp_smithCohomologyMap (k := k) p g i M n hf hfe hp hpe hAB hA hB
  have e₂ : toSmithCohomology hA k p g i M n (𝒰.comap f hf hfe) ≫
      smithCohomologyProjection G X hA k p g M i n =
        (smithProjectionDiagram G X hA k p g M i n).app (𝒰.comap f hf hfe) ≫
          toCohomology k A M n (𝒰.comap f hf hfe) := ι_colimMap _ _
  have e₃ : toSmithCohomology hB k p g i M n 𝒰 ≫ smithCohomologyProjection G Y hB k p g M i n =
      (smithProjectionDiagram G Y hB k p g M i n).app 𝒰 ≫ toCohomology k B M n 𝒰 :=
    ι_colimMap _ _
  have e₄ := toCohomology_comp_cohomologyMap (k := k) (M := M) (n := n) hf hfe hp hAB
  change toSmithCohomology hB k p g i M n 𝒰 ≫ _ = toSmithCohomology hB k p g i M n 𝒰 ≫ _
  rw [← Category.assoc, e₁, Category.assoc, e₂, ← Category.assoc, e₃]
  exact ((reassoc_of% key) (toCohomology k A M n (𝒰.comap f hf hfe))).trans
    ((congrArg (_ ≫ ·) e₄.symm).trans (Category.assoc _ _ _).symm)

/-- **The Smith component of `i^*` of (7.5) is natural** (Bredon, p. 142): the first component of
`i^* : Ȟⁿ(X, A; M) → Ȟⁿ_ρ̄(X, A; M) × lim→ Hⁿ(K(𝒰)^G, K(𝒰|A)^G; M)`, `ρ̄ = τ^j`, commutes with
`f^*`. -/
theorem smithCohomologyInclusion_fst_naturality (j n : ℕ) (x : cohomology G Y B M n k) :
    ((smithCohomologyInclusion G X hA k p g M j n).hom
        ((cohomologyMap k M n hf hfe hAB).hom x)).1 =
      (smithCohomologyMap k p g j M n hf hfe hAB hA hB).hom
        ((smithCohomologyInclusion G Y hB k p g M j n).hom x).1 := by
  obtain ⟨𝒰, y, rfl⟩ := exists_toCohomology_eq x
  have hp := isProjectionAlong_comapProjection hf hfe 𝒰
  have hpe := comapProjection_smul hf hfe 𝒰
  have := 𝒰.isInvariant_subnerve k hB
  have := (𝒰.comap f hf hfe).isInvariant_subnerve k hA
  have e₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomology_comp_cohomologyMap (k := k) (M := M) (n := n) hf hfe hp hAB)) y
  have e₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toSmithCohomology_comp_smithCohomologyMap (k := k) p g j M n hf hfe hp hpe hAB hA hB))
      (Smith.smithCohomologyInclusion M g j n y).1
  change ((smithCohomologyInclusion G X hA k p g M j n).hom
    ((toCohomology k B M n 𝒰 ≫ cohomologyMap k M n hf hfe hAB).hom y)).1 = _
  rw [e₁]
  change ((smithCohomologyInclusion G X hA k p g M j n).hom ((toCohomology k A M n
    (𝒰.comap f hf hfe)).hom ((hp.cohomologyMap k hAB M n).hom y))).1 = _
  rw [smithCohomologyInclusion_toCohomology, smithCohomologyInclusion_toCohomology]
  change _ = (toSmithCohomology hB k p g j M n 𝒰 ≫ smithCohomologyMap k p g j M n hf hfe hAB hA
    hB).hom _
  rw [e₂]
  change (toSmithCohomology hA k p g j M n (𝒰.comap f hf hfe)).hom _ =
    (toSmithCohomology hA k p g j M n (𝒰.comap f hf hfe)).hom _
  congr 1
  exact congrArg Prod.fst (LinearMap.congr_fun (Smith.smithCohomologyInclusion_naturality
    (φ := MonoidHom.id G) (f := hp.simplicialMap) (fun _ hs => hp.image_mem_subnerve hAB hs)
    hpe M (fun v hv c => (hpe c v).symm.trans (congrArg _ (hv c))) g j n) y)

/-- **The connecting map of (7.5) is natural on the Smith component** (Bredon, p. 142):
`δ^*(f^* x, 0) = f^* δ^*(x, 0)` for `x ∈ Ȟⁿ_ρ̄(Y, B; M)`, `ρ = τ^i`, `ρ̄ = τ^{p−i}`. -/
theorem smithCohomologyConnecting_naturality [Fact p.Prime] (hG : Nat.card G = p)
    (hg : ∀ h : G, h ∈ Subgroup.zpowers g) {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) (n : ℕ)
    (x : smithCohomology G Y hB k p g (p - i) M n) :
    (smithCohomologyConnecting G X hA k p g M hG hg hi hip n).hom
        ((smithCohomologyMap k p g (p - i) M n hf hfe hAB hA hB).hom x, 0) =
      (smithCohomologyMap k p g i M (n + 1) hf hfe hAB hA hB).hom
        ((smithCohomologyConnecting G Y hB k p g M hG hg hi hip n).hom (x, 0)) := by
  obtain ⟨𝒰, y, rfl⟩ := exists_toSmithCohomology_eq hB g (p - i) x
  have hp := isProjectionAlong_comapProjection hf hfe 𝒰
  have hpe := comapProjection_smul hf hfe 𝒰
  have := 𝒰.isInvariant_subnerve k hB
  have := (𝒰.comap f hf hfe).isInvariant_subnerve k hA
  have e₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toSmithCohomology_comp_smithCohomologyMap (k := k) p g (p - i) M n hf hfe hp hpe hAB hA
      hB)) y
  have e₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toSmithCohomology_comp_smithCohomologyMap (k := k) p g i M (n + 1) hf hfe hp hpe hAB hA
      hB)) (Smith.smithCohomologyConnecting M (𝒰.smithHypotheses_nerve hG hg) hi hip n (y, 0))
  have L₁ := smithCohomologyConnecting_toSmithCohomology hA k p M hG hg hi hip n
    (𝒰.comap f hf hfe) ((hp.smithCohomologyMap k p g (p - i) M n hpe hAB hA hB).hom y) 0
  have L₂ := smithCohomologyConnecting_toSmithCohomology hB k p M hG hg hi hip n 𝒰 y 0
  have N := Smith.smithCohomologyConnecting_naturality (φ := MonoidHom.id G)
    (f := hp.simplicialMap) (fun _ hs => hp.image_mem_subnerve hAB hs) hpe M
    (fun v hv c => (hpe c v).symm.trans (congrArg _ (hv c)))
    ((𝒰.comap f hf hfe).smithHypotheses_nerve hG hg)
    (𝒰.smithHypotheses_nerve hG hg) hi hip n (y, 0)
  have z₁ := congrArg (fun z => (smithCohomologyConnecting G X hA k p g M hG hg hi hip n).hom
    ((toSmithCohomology hA k p g (p - i) M n (𝒰.comap f hf hfe)).hom
      ((hp.smithCohomologyMap k p g (p - i) M n hpe hAB hA hB).hom y), z))
    (map_zero (colimit.ι (fixedCohomologyDiagram G X k A M n) (𝒰.comap f hf hfe)).hom)
  have z₂ := congrArg (fun z => (smithCohomologyConnecting G Y hB k p g M hG hg hi hip n).hom
    ((toSmithCohomology hB k p g (p - i) M n 𝒰).hom y, z))
    (map_zero (colimit.ι (fixedCohomologyDiagram G Y k B M n) 𝒰).hom)
  simp only [map_zero] at N
  exact (congrArg (fun z => (smithCohomologyConnecting G X hA k p g M hG hg hi hip n).hom
    (z, 0)) e₁).trans (z₁.symm.trans (L₁.trans ((congrArg _ N).trans (e₂.symm.trans
      (congrArg (smithCohomologyMap k p g i M (n + 1) hf hfe hAB hA hB).hom
        (z₂.symm.trans L₂)).symm))))

end Naturality

section Comparison

variable {H : Type*} [Group H] [Finite H] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction H X] [MulAction H Y] [ContinuousConstSMul H X]
  [ContinuousConstSMul H Y] [ParacompactSpace X] [T2Space X] [ParacompactSpace Y] [T2Space Y]
  {A : Set X} {B : Set Y} (k : NerveKind) {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ) {f : X → Y} (hf : Continuous f)
  (hfe : ∀ (c : H) x, f (c • x) = c • f x) (hAB : A ⊆ f ⁻¹' B)

/-- **The comparison with open coverings is natural** (Bredon, pp. 136–142): for an
equivariant map `f : (X, A) → (Y, B)` of paracompact Hausdorff `H`-spaces, `H` finite, the map
`f^*` over `H`-coverings corresponds to the map `f^*` over open coverings under
`Cech.cohomologyIsoCovering`. -/
theorem cohomologyIsoCovering_naturality :
    cohomologyMap k M n hf hfe hAB ≫ (cohomologyIsoCovering (G := H) k A M n).hom =
      (cohomologyIsoCovering (G := H) k B M n).hom ≫
        cohomologyMap (G := PUnit.{1}) k M n hf (fun _ _ => rfl) hAB := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  have hp := isProjectionAlong_comapProjection hf hfe 𝒰
  have hq : IsProjectionAlong f (𝒰.comap f hf hfe).toCovering 𝒰.toCovering
      fun V => 𝒰.toCoveringVertex (comapProjection hf hfe 𝒰
        ((𝒰.comap f hf hfe).ofToCoveringVertex V)) :=
    fun V => hp ((𝒰.comap f hf hfe).ofToCoveringVertex V)
  have ho₁ := (𝒰.comap f hf hfe).isProjection_ofToCoveringVertex
  have ho₂ := 𝒰.isProjection_ofToCoveringVertex
  rw [toCohomology_comp_cohomologyMap_assoc hf hfe hp hAB, toCohomology_cohomologyIsoCovering_hom,
    toCohomology_cohomologyIsoCovering_hom_assoc,
    toCohomology_comp_cohomologyMap (G := PUnit.{1}) hf (fun _ _ => rfl) hq hAB,
    ← Category.assoc, ← Category.assoc]
  congr 1
  have ho₁' : IsProjectionAlong id (𝒰.comap f hf hfe).toCovering (𝒰.comap f hf hfe)
      (𝒰.comap f hf hfe).ofToCoveringVertex := ho₁
  have ho₂' : IsProjectionAlong id 𝒰.toCovering 𝒰 𝒰.ofToCoveringVertex := ho₂
  have h₀ := hp.comp ho₁'
  exact (cohomologyMap_relChainComplexMap_comp (R := R)
    (f := ho₁'.simplicialMap)
    (fun _ hs => ho₁'.image_mem_subnerve (k := k) subset_rfl hs)
    hp.simplicialMap (fun _ hs => hp.image_mem_subnerve hAB hs) h₀.simplicialMap
    (fun _ hs => h₀.image_mem_subnerve hAB hs) (fun _ => rfl) M n).trans
    (cohomologyMap_relChainComplexMap_comp (R := R) hq.simplicialMap
      (fun _ hs => hq.image_mem_subnerve hAB hs)
      ho₂'.simplicialMap
      (fun _ hs => ho₂'.image_mem_subnerve (k := k) subset_rfl hs)
      h₀.simplicialMap (fun _ hs => h₀.image_mem_subnerve hAB hs) (fun _ => rfl) M n).symm

end Comparison

end TopComb.Cech
