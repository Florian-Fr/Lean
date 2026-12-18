module

public import TopComb.Cech.OrbitCylinder
public import TopComb.Cech.Excision
public import TopComb.Cech.Tautness

/-!
# The replacements of Section III.10 in Čech cohomology

Bredon, *Introduction to Compact Transformation Groups*, Section III.10 (p. 160): in the braid
diagram of the triple `(M_π, X', F)` the pair `(X', F)` may be replaced by `(X, X^G)`, the pair
`(M_π, F)` by `(X*, X^G)`, and the absolute groups of `M_π`, `X'`, `F` by those of `X*`, `X`,
`X^G`. Here these replacements are isomorphisms induced by maps, with relative parts for an
invariant set `A ⊆ X` (the part `M_A` of `M_π` over `A`), for every coefficient module:

* `Cech.orbitCylOverIso`: `Ȟⁿ(M_π, M_S) ≅ Ȟⁿ(X*, π(S))` by the base inclusion `X* → M_π`, for any
  `S ⊆ X` (the deformation of `M_π` onto its base carries `M_S` into itself); in particular
  `Ȟⁿ(M_π, F) ≅ Ȟⁿ(X*, X^G)`, `Ȟⁿ(M_π, F ∪ M_A) ≅ Ȟⁿ(X*, X^G ∪ A*)` and `Ȟⁿ(M_π) ≅ Ȟⁿ(X*)`
  (`Cech.orbitCylIso`); the general form `Cech.cohomologyIsoMappingCylinder` holds for every
  mapping cylinder.
* `Cech.isIso_cohomologyMap_orbitCylAugIncl`: `Ȟⁿ(X', X' ∩ M_A) ≅ Ȟⁿ(X, A)` by the inclusion of
  the face `X` (the deformation of `X'` onto `X`); for `A = X^G` this is `Ȟⁿ(X', F) ≅ Ȟⁿ(X, X^G)`,
  for `A = ∅` it is `Ȟⁿ(X') ≅ Ȟⁿ(X)`.
* `Cech.isIso_cohomologyMap_orbitCylFixedIncl`: `Ȟⁿ(F, F ∩ M_A) ≅ Ȟⁿ(X^G, A^G)`, through
  `F ≅ [0, 1] × X^G`.
* In the groups `Ȟⁿ_{M_π}(S, B)` of the exact sequences of triples: for `A` closed and invariant,
  `Ȟⁿ_{M_π}(X' ∪ M_A, M_A) ≅ Ȟⁿ(X, A)` (`Cech.isIso_cohomologyInMap_orbitCylAug`) and
  `Ȟⁿ_{M_π}(F ∪ M_A, M_A) ≅ Ȟⁿ(X^G, A^G)` (`Cech.isIso_cohomologyInMap_orbitCylFixed`), by
  closed excision (`Cech.isIso_cohomologyInMap_of_piece`).

Under these isomorphisms the maps of the braid diagram are the maps of `π`, of restrictions and of
inclusions (`Cech.orbitCylOverIso_inv_comp_eq`, `Cech.cohomologyInMap_orbitCylAug_restrict`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction unitInterval CategoryTheory TauCeti TauCeti.MappingCylinder Pointwise

universe u v

namespace TopComb.Cech

open TopComb.MappingCylinder

section General

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Restrictions are the maps of the identity**: for `B ⊆ A`, the map of `id : (X, B) → (X, A)`
is the restriction `Ȟⁿ(X, A) → Ȟⁿ(X, B)`. -/
theorem cohomologyMap_id_eq_restrict {A B : Set X} (h : B ⊆ A) :
    cohomologyMap (G := PUnit.{1}) .rel M n continuous_id (fun _ _ => rfl)
        (h : B ⊆ id ⁻¹' A) =
      cohomologyMapOfSubset PUnit.{1} .rel h M n := by
  have e := cohomologyMap_comp_cohomologyMapOfSubset (G := PUnit.{1}) (k := .rel) (M := M)
    (n := n) continuous_id (fun _ _ => rfl) (A := B) (B := B) (A' := A) (B' := B)
    (hBA := subset_rfl) (hBA' := h) h subset_rfl
  have h₁ : cohomologyMapOfSubset PUnit.{1} .rel (subset_rfl : B ⊆ B) M n = 𝟙 _ :=
    restrictMap_id M n B
  rwa [h₁, cohomologyMap_eq_id .rel M n _ _ rfl, Category.comp_id, Category.comp_id] at e

/-- **The map of a map is unchanged under equal maps**. -/
theorem cohomologyInMap_congr {f f' : X → Y} (hff' : f = f') {A B : Set X} {A' B' : Set Y}
    (hBA : B ⊆ A) (hBA' : B' ⊆ A') (hf : Continuous f) (hf' : Continuous f')
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (hA' : A ⊆ f' ⁻¹' A') (hB' : B ⊆ f' ⁻¹' B') :
    cohomologyInMap (G := PUnit.{1}) .rel M n hf (fun _ _ => rfl) hBA hBA' hA hB =
      cohomologyInMap .rel M n hf' (fun _ _ => rfl) hBA hBA' hA' hB' := by
  subst hff'
  rfl

/-- **The map of a map is unchanged under equal maps**, for pairs. -/
theorem cohomologyMap_congr_fun {f f' : X → Y} (hff' : f = f') {A : Set X} {B : Set Y}
    (hf : Continuous f) (hf' : Continuous f') (hA : A ⊆ f ⁻¹' B) (hA' : A ⊆ f' ⁻¹' B) :
    cohomologyMap (G := PUnit.{1}) .rel M n hf (fun _ _ => rfl) hA =
      cohomologyMap .rel M n hf' (fun _ _ => rfl) hA' := by
  subst hff'
  rfl

/-- **Composites of isomorphisms**: if `g^*` and `h^*` are isomorphisms, so is `(g ∘ h)^*`. -/
theorem isIso_cohomologyMap_comp {g : Y → Z} {h : X → Y} (hg : Continuous g) (hh : Continuous h)
    {A : Set X} {B : Set Y} {C : Set Z} (hAB : A ⊆ h ⁻¹' B) (hBC : B ⊆ g ⁻¹' C)
    (hAC : A ⊆ (g ∘ h) ⁻¹' C)
    (h₁ : IsIso (cohomologyMap (G := PUnit.{1}) .rel M n hg (fun _ _ => rfl) hBC))
    (h₂ : IsIso (cohomologyMap (G := PUnit.{1}) .rel M n hh (fun _ _ => rfl) hAB)) :
    IsIso (cohomologyMap (G := PUnit.{1}) .rel M n (hg.comp hh) (fun _ _ => rfl) hAC) := by
  rw [cohomologyMap_comp hh (fun _ _ => rfl) hg (fun _ _ => rfl) (hg.comp hh) (fun _ _ => rfl)
    hAB hBC hAC]
  exact IsIso.comp_isIso

/-- **Homeomorphisms induce isomorphisms**, in the form of an `IsIso` statement. -/
theorem isIso_cohomologyMap_homeomorph (e : X ≃ₜ Y) {A : Set X} {B : Set Y} (hAB : A ⊆ e ⁻¹' B)
    (hBA : e ⁻¹' B ⊆ A) :
    IsIso (cohomologyMap (G := PUnit.{1}) .rel M n e.continuous (fun _ _ => rfl) hAB) :=
  (cohomologyIsoOfHomeomorph .rel M n e (Subset.antisymm hBA hAB)).isIso_hom

end General

section Piece

variable {Y Z : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [TopologicalSpace Z]
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- `↥P ≅ ↥(val⁻¹ P)` inside `↥(P ∪ Q)`. -/
def pieceHomeomorph (P Q : Set Y) : P ≃ₜ (Subtype.val ⁻¹' P : Set ↥(P ∪ Q)) where
  toFun p := ⟨⟨p.1, Or.inl p.2⟩, p.2⟩
  invFun c := ⟨c.1.1, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Closed pieces of a union** (closed excision for the groups of triples): let `P`, `Q` be
closed in a paracompact Hausdorff space `Y`, `S = P ∪ Q`, `B = Q`, and `ι : Z → P` a map with
`A = ι⁻¹(Q)` such that `ι^* : Ȟⁿ(P, P ∩ Q) → Ȟⁿ(Z, A)` is an isomorphism. Then
`ι^* : Ȟⁿ_Y(S, B) → Ȟⁿ_Z(Z, A)` is an isomorphism. -/
theorem isIso_cohomologyInMap_of_piece {P Q S B : Set Y} (hP : IsClosed P) (hQ : IsClosed Q)
    (hS : S = P ∪ Q) (hB : B = Q) (ι : C(Z, P)) {A : Set Z}
    (hA : A = ι ⁻¹' (Subtype.val ⁻¹' Q)) (hBS : B ⊆ S) (hι : Continuous fun z => (ι z : Y))
    (hιS : univ ⊆ (fun z => (ι z : Y)) ⁻¹' S) (hιB : A ⊆ (fun z => (ι z : Y)) ⁻¹' B)
    (h : IsIso (cohomologyMap (G := PUnit.{1}) .rel M n ι.continuous (fun _ _ => rfl) hA.le)) :
    IsIso (cohomologyInMap (G := PUnit.{1}) .rel M n hι (fun _ _ => rfl) (subset_univ A) hBS hιS
      hιB) := by
  subst S B A
  have hSc : IsClosed (P ∪ Q) := hP.union hQ
  have : ParacompactSpace ↥(P ∪ Q) := hSc.isClosedEmbedding_subtypeVal.paracompactSpace
  let ιS : C(Z, ↥(P ∪ Q)) := ⟨fun z => ⟨ι z, Or.inl (ι z).2⟩, by fun_prop⟩
  have e₁ := cohomologyInMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    ιS.continuous (fun _ _ => rfl) continuous_subtype_val (fun _ _ => rfl) hι (fun _ _ => rfl)
    hBS (hBA := subset_univ (ι ⁻¹' (Subtype.val ⁻¹' Q)))
    (hBA' := subset_univ (Subtype.val ⁻¹' Q : Set ↥(P ∪ Q)))
    (fun _ _ => mem_univ _) (fun _ hz => hz) (fun x _ => x.2) (fun _ hx => hx) hιS hιB
  rw [e₁]
  have i₁ := isIso_cohomologyInMap_subtypeVal_pair (S := P ∪ Q) (B := Q) hBS M n hSc
  -- The map `ιS^*` on the groups of `(↥S, val⁻¹ Q)`.
  have i₂ : IsIso (cohomologyMap (G := PUnit.{1}) .rel M n ιS.continuous (fun _ _ => rfl)
      (A := ι ⁻¹' (Subtype.val ⁻¹' Q)) (B := Subtype.val ⁻¹' Q) fun _ hz => hz) := by
    have hC₁ : IsClosed (Subtype.val ⁻¹' P : Set ↥(P ∪ Q)) := hP.preimage continuous_subtype_val
    have hC₂ : IsClosed (Subtype.val ⁻¹' Q : Set ↥(P ∪ Q)) := hQ.preimage continuous_subtype_val
    have hcov : (Subtype.val ⁻¹' P : Set ↥(P ∪ Q)) ∪ Subtype.val ⁻¹' Q = univ :=
      eq_univ_of_forall fun x => x.2
    have ex := isIso_cohomologyMap_excision hC₂ hC₁ hC₂ hcov subset_rfl M n
    let e := pieceHomeomorph P Q
    have ih := isIso_cohomologyMap_homeomorph M n e
      (A := Subtype.val ⁻¹' Q) (B := Subtype.val ⁻¹' (Subtype.val ⁻¹' Q)) (fun _ hx => hx)
      fun _ hx => hx
    have i₃ := isIso_cohomologyMap_comp M n e.continuous ι.continuous (fun _ hz => hz)
      (fun _ hx => hx) (fun _ hz => hz) ih h
    exact isIso_cohomologyMap_comp M n continuous_subtype_val (e.continuous.comp ι.continuous)
      (fun _ hz => hz) (fun _ hx => hx) (fun _ hz => hz) ex i₃
  have hc := cohomologyMap_comp_cohomologyToIn (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    ιS.continuous (fun _ _ => rfl) (hBA := subset_univ (ι ⁻¹' (Subtype.val ⁻¹' Q)))
    (hBA' := subset_univ (Subtype.val ⁻¹' Q : Set ↥(P ∪ Q))) (fun _ _ => mem_univ _)
    (fun _ hz => hz)
  have t₁ := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (ι ⁻¹' (Subtype.val ⁻¹' Q))
  have t₂ := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (Subtype.val ⁻¹' Q : Set ↥(P ∪ Q))
  have i₄ : IsIso (cohomologyToIn PUnit.{1} .rel
      (subset_univ (Subtype.val ⁻¹' Q : Set ↥(P ∪ Q))) M n ≫
        cohomologyInMap (G := PUnit.{1}) .rel M n ιS.continuous (fun _ _ => rfl)
          (subset_univ (ι ⁻¹' (Subtype.val ⁻¹' Q)))
          (subset_univ (Subtype.val ⁻¹' Q : Set ↥(P ∪ Q))) (fun _ _ => mem_univ _)
          (fun _ hz => hz)) := by
    rw [← hc]
    exact IsIso.comp_isIso
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ i₁ (IsIso.of_isIso_comp_left (cohomologyToIn PUnit.{1}
    .rel (subset_univ (Subtype.val ⁻¹' Q : Set ↥(P ∪ Q))) M n) _)

end Piece

section Base

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [ParacompactSpace X]
  [T2Space Y] [ParacompactSpace Y] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Pairs in a mapping cylinder and in its base** (Bredon, p. 160): for a map `f : X → Y` of
paracompact Hausdorff spaces, `B ⊆ M_f` and `K ⊆ Y` with `K ⊆ B` on the base, `proj(B) ⊆ K`, and
`B` invariant under the deformation of `M_f` onto its base, the base inclusion induces
`Ȟⁿ(M_f, B; M) ≅ Ȟⁿ(Y, K; M)`, with inverse the map of the projection. -/
def cohomologyIsoMappingCylinder (f : C(X, Y)) {B : Set (MappingCylinder f)} {K : Set Y}
    (hK : K ⊆ mkBase f ⁻¹' B) (hB : B ⊆ proj f ⁻¹' K)
    (hsl : ∀ t : I, ∀ m ∈ B, slide f (t, m) ∈ B) :
    cohomology PUnit.{1} (MappingCylinder f) B M n ≅ cohomology PUnit.{1} Y K M n :=
  cohomologyIsoOfHomotopyEquivPair .rel M n (mkBase f) (proj f) hK hB
    ((ContinuousMap.Homotopy.refl (ContinuousMap.id Y)).cast proj_comp_mkBase.symm rfl)
    (fun _ _ hy => hy) (slide f).symm fun _ m hm => hsl _ m hm

@[simp]
theorem cohomologyIsoMappingCylinder_hom (f : C(X, Y)) {B : Set (MappingCylinder f)} {K : Set Y}
    (hK : K ⊆ mkBase f ⁻¹' B) (hB : B ⊆ proj f ⁻¹' K)
    (hsl : ∀ t : I, ∀ m ∈ B, slide f (t, m) ∈ B) :
    (cohomologyIsoMappingCylinder M n f hK hB hsl).hom =
      cohomologyMap .rel M n (mkBase f).continuous (fun _ _ => rfl) hK :=
  rfl

@[simp]
theorem cohomologyIsoMappingCylinder_inv (f : C(X, Y)) {B : Set (MappingCylinder f)} {K : Set Y}
    (hK : K ⊆ mkBase f ⁻¹' B) (hB : B ⊆ proj f ⁻¹' K)
    (hsl : ∀ t : I, ∀ m ∈ B, slide f (t, m) ∈ B) :
    (cohomologyIsoMappingCylinder M n f hK hB hsl).inv =
      cohomologyMap .rel M n (proj f).continuous (fun _ _ => rfl) hB :=
  rfl

end Base

section Orbit

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- The deformation of `M_π` onto its base carries the part over `S` into itself. -/
theorem slide_mem_orbitCylOver (S : Set X) (t : I) {m : OrbitCyl G X}
    (hm : m ∈ orbitCylOver G X S) : slide (orbitMk G X) (t, m) ∈ orbitCylOver G X S := by
  obtain ⟨⟨s, x⟩, hx, rfl⟩ := hm
  rw [slide_apply, slideMap_mkCyl]
  exact ⟨(max s t, x), ⟨mem_univ _, hx.2⟩, rfl⟩

theorem orbitMk_image_subset_mkBase_preimage (S : Set X) :
    orbitMk G X '' S ⊆ mkBase (orbitMk G X) ⁻¹' orbitCylOver G X S := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, ⟨mem_univ _, hx⟩, mkCyl_one x⟩

theorem orbitCylOver_subset_proj_preimage (S : Set X) :
    orbitCylOver G X S ⊆ proj (orbitMk G X) ⁻¹' (orbitMk G X '' S) := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q.2, hq.2, (proj_mkCyl q).symm⟩

/-- **The maps of `M_π` become the maps of `π`**: for `T ⊆ M_π` with `proj(T) ⊆ K` and a map of
pairs `h : (Z, C) → (M_π, T)` with `proj ∘ h = g`, the map `h^*` after the projection is `g^*`;
for `h` the inclusion of the face `X` this says that `Ȟⁿ(M_π, M_S) → Ȟⁿ(X, A)` is
`π^* : Ȟⁿ(X*, π(S)) → Ȟⁿ(X, A)` after `Ȟⁿ(M_π, M_S) ≅ Ȟⁿ(X*, π(S))`. -/
theorem cohomologyMap_proj_comp {Z : Type u} [TopologicalSpace Z] {T : Set (OrbitCyl G X)}
    {K : Set (orbitRel.Quotient G X)} (hT : T ⊆ proj (orbitMk G X) ⁻¹' K) {h : Z → OrbitCyl G X}
    (hh : Continuous h) {C : Set Z} (hC : C ⊆ h ⁻¹' T) {g : Z → orbitRel.Quotient G X}
    (hg : Continuous g) (hgh : ⇑(proj (orbitMk G X)) ∘ h = g) (hCK : C ⊆ g ⁻¹' K) :
    cohomologyMap (G := PUnit.{1}) .rel M n (proj (orbitMk G X)).continuous (fun _ _ => rfl) hT ≫
        cohomologyMap .rel M n hh (fun _ _ => rfl) hC =
      cohomologyMap .rel M n hg (fun _ _ => rfl) hCK := by
  subst hgh
  exact (cohomologyMap_comp hh (fun _ _ => rfl) (proj _).continuous (fun _ _ => rfl)
    hg (fun _ _ => rfl) hC hT hCK).symm

variable [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)]

/-- **`Ȟⁿ(M_π, M_S) ≅ Ȟⁿ(X*, π(S))`** (Bredon, p. 160, "we may replace the pair `(M_π, F)` by
`(X*, X^T)`"): for any `S ⊆ X`, by the base inclusion `X* → M_π`, with inverse the map of the
projection. -/
def orbitCylOverIso (S : Set X) :
    cohomology PUnit.{1} (OrbitCyl G X) (orbitCylOver G X S) M n ≅
      cohomology PUnit.{1} (orbitRel.Quotient G X) (orbitMk G X '' S) M n :=
  cohomologyIsoMappingCylinder M n (orbitMk G X) (orbitMk_image_subset_mkBase_preimage S)
    (orbitCylOver_subset_proj_preimage S) fun t _ hm => slide_mem_orbitCylOver S t hm

/-- **`Ȟⁿ(M_π) ≅ Ȟⁿ(X*)`** (Bredon, p. 160), by the base inclusion. -/
def orbitCylIso :
    cohomology PUnit.{1} (OrbitCyl G X) ∅ M n ≅
      cohomology PUnit.{1} (orbitRel.Quotient G X) ∅ M n :=
  cohomologyIsoMappingCylinder M n (orbitMk G X) (empty_subset _) (empty_subset _)
    fun _ _ hm => hm.elim

theorem orbitCylOverIso_inv (S : Set X) :
    (orbitCylOverIso M n S).inv = cohomologyMap (G := PUnit.{1}) .rel M n
      (proj (orbitMk G X)).continuous (fun _ _ => rfl) (orbitCylOver_subset_proj_preimage S) :=
  rfl

/-- **`π^*` through the mapping cylinder** (Bredon, p. 161, `q^* = j^* π₁^*`): the map
`Ȟⁿ(X*, π(S)) → Ȟⁿ(M_π, M_S) → Ȟⁿ(M_π, M_A) → Ȟⁿ(X, A)`, for `A ⊆ S`, is `π^*`. -/
theorem orbitCylOverIso_inv_comp_eq {A S : Set X} (hAS : A ⊆ S) (hA : ∀ g : G, g • A ⊆ A) :
    (orbitCylOverIso M n S).inv ≫
        cohomologyMapOfSubset PUnit.{1} .rel (orbitCylOver_mono hAS) M n ≫
          cohomologyMap .rel M n (incl (orbitMk G X)).continuous (fun _ _ => rfl)
            (fun _ hx => (incl_mem_orbitCylOver hA).2 hx) =
      cohomologyMap .rel M n (orbitMk G X).continuous (fun _ _ => rfl)
        (show A ⊆ orbitMk G X ⁻¹' (orbitMk G X '' S) from fun x hx => ⟨x, hAS hx, rfl⟩) := by
  have hAB : A ⊆ incl (orbitMk G X) ⁻¹' orbitCylOver G X A := fun _ hx =>
    (incl_mem_orbitCylOver hA).2 hx
  have hBC : orbitCylOver G X A ⊆ id ⁻¹' orbitCylOver G X S := orbitCylOver_mono hAS
  have hAC : A ⊆ (id ∘ incl (orbitMk G X)) ⁻¹' orbitCylOver G X S := fun _ hx => hBC (hAB hx)
  have hCD := orbitCylOver_subset_proj_preimage (G := G) S
  rw [orbitCylOverIso_inv, ← cohomologyMap_id_eq_restrict,
    ← cohomologyMap_comp (G := PUnit.{1}) (f := ⇑(incl (orbitMk G X))) (g := id) (incl _).continuous
      (fun _ _ => rfl) continuous_id (fun _ _ => rfl) (incl _).continuous (fun _ _ => rfl)
      hAB hBC hAC,
    ← cohomologyMap_comp (G := PUnit.{1}) (f := id ∘ ⇑(incl (orbitMk G X)))
      (g := ⇑(proj (orbitMk G X)))
      (incl _).continuous (fun _ _ => rfl) (proj _).continuous (fun _ _ => rfl)
      ((proj _).continuous.comp (incl _).continuous) (fun _ _ => rfl) hAC hCD
      fun _ hx => hCD (hAC hx)]
  exact cohomologyMap_congr_fun M n proj_comp_incl_orbitMk _ _ _ _

end Orbit

section Bottom

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- The face `x ↦ (0, x)` of `{0} × X ∪ [0, 1] × X^G`. -/
def augCylBottom : C(X, augCyl G X) :=
  ⟨fun x => ⟨((0 : I), x), Or.inl rfl⟩, by fun_prop⟩

/-- The projection `(t, x) ↦ x` of `{0} × X ∪ [0, 1] × X^G`. -/
def augCylProj : C(augCyl G X, X) :=
  ⟨fun p => p.1.2, by fun_prop⟩

/-- **The deformation of `{0} × X ∪ [0, 1] × X^G` onto `{0} × X`**, `(s, (t, x)) ↦ (s t, x)`. -/
def augCylHomotopy :
    ((augCylBottom (G := G) (X := X)).comp augCylProj).Homotopy (ContinuousMap.id _) where
  toFun q := ⟨(⟨q.1.1 * q.2.1.1.1, mul_mem q.1.2 q.2.1.1.2⟩, q.2.1.2), mem_augCyl_mul q.2.2 q.1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
    · exact (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  map_zero_left _ := Subtype.ext (Prod.ext (Subtype.ext (zero_mul _)) rfl)
  map_one_left _ := Subtype.ext (Prod.ext (Subtype.ext (one_mul _)) rfl)

variable [ContinuousConstSMul G X] [T2Space X]

/-- The inclusion of the face `X` into `X'`. -/
def orbitCylAugIncl : C(X, orbitCylAug G X) :=
  (orbitCylAugHomeomorph (G := G) (X := X) : C(augCyl G X, orbitCylAug G X)).comp augCylBottom

@[simp]
theorem coe_orbitCylAugIncl (x : X) :
    (orbitCylAugIncl (G := G) x : OrbitCyl G X) = incl (orbitMk G X) x := by
  rw [incl_apply]
  rfl

theorem orbitCylAugIncl_eq :
    (fun x => (orbitCylAugIncl (G := G) (X := X) x : OrbitCyl G X)) =
    ⇑(incl (orbitMk G X)) :=
  funext coe_orbitCylAugIncl

variable [ParacompactSpace X]

/-- **`Ȟⁿ({0} × X ∪ [0, 1] × X^G, ([0, 1] × A) ∩ ·) ≅ Ȟⁿ(X, A)`** by the face `X`, for any
`A ⊆ X`. -/
def augCylIso (A : Set X) :
    cohomology PUnit.{1} (augCyl G X) {p | p.1.2 ∈ A} M n ≅ cohomology PUnit.{1} X A M n :=
  haveI : ParacompactSpace (augCyl G X) :=
    isClosed_augCyl.isClosedEmbedding_subtypeVal.paracompactSpace
  cohomologyIsoOfHomotopyEquivPair .rel M n augCylBottom augCylProj (fun _ hx => hx)
    (fun _ hp => hp)
    ((ContinuousMap.Homotopy.refl (ContinuousMap.id X)).cast (ContinuousMap.ext fun _ => rfl) rfl)
    (fun _ _ hx => hx) augCylHomotopy fun _ _ hp => hp

/-- **`Ȟⁿ(X', X' ∩ M_A) ≅ Ȟⁿ(X, A)`** (Bredon, p. 160, "`X'` has `X` as a deformation retract";
"we may replace the pair `(X', F)` by `(X, X^T)`"): for an invariant `A ⊆ X`, the inclusion of
the face `X` induces an isomorphism. For `A = X^G` the relative part is `F`, for `A = ∅` it is
empty. -/
theorem isIso_cohomologyMap_orbitCylAugIncl {A : Set X}
    (hA : ∀ g : G, g • A ⊆ A) {B : Set (orbitCylAug G X)}
    (hB : Subtype.val ⁻¹' orbitCylOver G X A = B) (hAB : A ⊆ orbitCylAugIncl ⁻¹' B) :
    IsIso (cohomologyMap (G := PUnit.{1}) .rel M n orbitCylAugIncl.continuous (fun _ _ => rfl)
      hAB) := by
  subst hB
  have hpre : (orbitCylAugHomeomorph (G := G) (X := X)) ⁻¹'
      (Subtype.val ⁻¹' orbitCylOver G X A) = {p | p.1.2 ∈ A} := by
    ext ⟨⟨t, x⟩, hp⟩
    exact mkCyl_mem_orbitCylOver hA
  refine isIso_cohomologyMap_comp M n (A := A) (B := {p | p.1.2 ∈ A})
    (orbitCylAugHomeomorph (G := G) (X := X)).continuous
    augCylBottom.continuous (fun _ hx => hx) hpre.ge hAB
    (isIso_cohomologyMap_homeomorph M n _ hpre.ge hpre.le) ?_
  exact (augCylIso M n A).isIso_hom

end Bottom

section Fixed

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **`Ȟⁿ([0, 1] × Z, [0, 1] × A) ≅ Ȟⁿ(Z, A)`** by the face `z ↦ (0, z)`, for a paracompact
Hausdorff space `Z`. -/
def prodIntervalIso {Z : Type u} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z]
    (A : Set Z) :
    cohomology PUnit.{1} (I × Z) {p | p.2 ∈ A} M n ≅ cohomology PUnit.{1} Z A M n :=
  cohomologyIsoOfHomotopyEquivPair .rel M n ⟨fun z => ((0 : I), z), by fun_prop⟩
    ⟨Prod.snd, continuous_snd⟩ (fun _ hz => hz) (fun _ hp => hp)
    ((ContinuousMap.Homotopy.refl (ContinuousMap.id Z)).cast (ContinuousMap.ext fun _ => rfl) rfl)
    (fun _ _ hz => hz)
    { toFun := fun q => (⟨q.1.1 * q.2.1.1, mul_mem q.1.2 q.2.1.2⟩, q.2.2)
      continuous_toFun := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_snd.comp continuous_snd)
        exact (continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
      map_zero_left := fun _ => Prod.ext (Subtype.ext (zero_mul _)) rfl
      map_one_left := fun _ => Prod.ext (Subtype.ext (one_mul _)) rfl }
    fun _ _ hp => hp

variable [T2Space X] [ContinuousConstSMul G X]

/-- The inclusion `x ↦ [0, x]` of `X^G` into `F`. -/
def orbitCylFixedIncl : C(fixedPoints G X, orbitCylFixed G X) :=
  (orbitCylFixedHomeomorph (G := G) (X := X) : C(I × fixedPoints G X, orbitCylFixed G X)).comp
    ⟨fun x => ((0 : I), x), by fun_prop⟩

@[simp]
theorem coe_orbitCylFixedIncl (x : fixedPoints G X) :
    (orbitCylFixedIncl (G := G) x : OrbitCyl G X) = incl (orbitMk G X) x := by
  rw [incl_apply]
  rfl

theorem orbitCylFixedIncl_eq : (fun x => (orbitCylFixedIncl (G := G) (X := X) x : OrbitCyl G X)) =
    ⇑(incl (orbitMk G X)) ∘ Subtype.val :=
  funext coe_orbitCylFixedIncl

variable [ParacompactSpace X]

/-- **`Ȟⁿ(F, F ∩ M_A) ≅ Ȟⁿ(X^G, A^G)`** (Bredon, p. 160, "we may replace the absolute groups of
`F` by those of `X^T`"): for an invariant `A ⊆ X`, the inclusion `X^G → F`, `x ↦ [0, x]`, induces
an isomorphism, through `F ≅ [0, 1] × X^G`. -/
theorem isIso_cohomologyMap_orbitCylFixedIncl {A : Set X} (hA : ∀ g : G, g • A ⊆ A)
    {B : Set (orbitCylFixed G X)} (hB : Subtype.val ⁻¹' orbitCylOver G X A = B)
    (hAB : Subtype.val ⁻¹' A ⊆ orbitCylFixedIncl ⁻¹' B) :
    IsIso (cohomologyMap (G := PUnit.{1}) .rel M n orbitCylFixedIncl.continuous (fun _ _ => rfl)
      hAB) := by
  subst hB
  have hpre : (orbitCylFixedHomeomorph (G := G) (X := X)) ⁻¹'
      (Subtype.val ⁻¹' orbitCylOver G X A) = {p | p.2 ∈ Subtype.val ⁻¹' A} := by
    ext ⟨t, x⟩
    exact mkCyl_mem_orbitCylOver hA
  refine isIso_cohomologyMap_comp M n (A := Subtype.val ⁻¹' A)
    (B := {p | p.2 ∈ Subtype.val ⁻¹' A})
    (orbitCylFixedHomeomorph (G := G) (X := X)).continuous
    (by fun_prop : Continuous fun x : fixedPoints G X => ((0 : I), x)) (fun _ hx => hx)
    hpre.ge hAB (isIso_cohomologyMap_homeomorph M n _ hpre.ge hpre.le) ?_
  exact (prodIntervalIso M n (Subtype.val ⁻¹' A)).isIso_hom

end Fixed

section In

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **`Ȟⁿ_{M_π}(X' ∪ M_A, M_A) ≅ Ȟⁿ(X, A)`** (Bredon, pp. 160–162): for a closed invariant
`A ⊆ X`, `S = X' ∪ M_A` and `B = M_A`, the inclusion of the face `X` induces an isomorphism
`Ȟⁿ_{M_π}(S, B) → Ȟⁿ_X(X, A)`. The cases `A = ∅` (`Ȟⁿ(X') ≅ Ȟⁿ(X)`) and `A = X^G`
(`Ȟⁿ(X', F) ≅ Ȟⁿ(X, X^G)`) are included through the equations for `S` and `B`. -/
theorem isIso_cohomologyInMap_orbitCylAug {A : Set X} (hA : ∀ g : G, g • A ⊆ A)
    (hAc : IsClosed A) {S B : Set (OrbitCyl G X)}
    (hS : S = orbitCylAug G X ∪ orbitCylOver G X A) (hB : B = orbitCylOver G X A)
    (hBS : B ⊆ S) (hSi : univ ⊆ incl (orbitMk G X) ⁻¹' S)
    (hBi : A ⊆ incl (orbitMk G X) ⁻¹' B) :
    IsIso (cohomologyInMap (G := PUnit.{1}) .rel M n (incl (orbitMk G X)).continuous
      (fun _ _ => rfl) (subset_univ A) hBS hSi hBi) := by
  have hpre : A = orbitCylAugIncl ⁻¹' (Subtype.val ⁻¹' orbitCylOver G X A) := by
    ext x
    rw [mem_preimage, mem_preimage, coe_orbitCylAugIncl, incl_mem_orbitCylOver hA]
  have hι : Continuous fun x => (orbitCylAugIncl (G := G) (X := X) x : OrbitCyl G X) := by
    fun_prop
  rw [cohomologyInMap_congr M n orbitCylAugIncl_eq.symm _ _ _ hι _ _
    (fun x _ => by rw [mem_preimage, coe_orbitCylAugIncl]; exact hSi (mem_univ x))
    fun x hx => by rw [mem_preimage, coe_orbitCylAugIncl]; exact hBi hx]
  exact isIso_cohomologyInMap_of_piece M n isClosed_orbitCylAug (isClosed_orbitCylOver hA hAc) hS
    hB orbitCylAugIncl hpre hBS hι _ _
    (isIso_cohomologyMap_orbitCylAugIncl M n hA rfl hpre.le)

/-- **`Ȟⁿ_{M_π}(F ∪ M_A, M_A) ≅ Ȟⁿ(X^G, A^G)`** (Bredon, pp. 160–162): for a closed invariant
`A ⊆ X`, `S = F ∪ M_A` and `B = M_A`, the inclusion `X^G → M_π`, `x ↦ [0, x]`, induces an
isomorphism `Ȟⁿ_{M_π}(S, B) → Ȟⁿ_{X^G}(X^G, A^G)`; for `A = ∅` this is `Ȟⁿ(F) ≅ Ȟⁿ(X^G)`. -/
theorem isIso_cohomologyInMap_orbitCylFixed {A : Set X} (hA : ∀ g : G, g • A ⊆ A)
    (hAc : IsClosed A) {S B : Set (OrbitCyl G X)}
    (hS : S = orbitCylFixed G X ∪ orbitCylOver G X A) (hB : B = orbitCylOver G X A)
    (hBS : B ⊆ S) (hc : Continuous fun x : fixedPoints G X => incl (orbitMk G X) x)
    (hSi : univ ⊆ (fun x : fixedPoints G X => incl (orbitMk G X) x) ⁻¹' S)
    (hBi : Subtype.val ⁻¹' A ⊆ (fun x : fixedPoints G X => incl (orbitMk G X) x) ⁻¹' B) :
    IsIso (cohomologyInMap (G := PUnit.{1}) .rel M n hc (fun _ _ => rfl)
      (subset_univ (Subtype.val ⁻¹' A)) hBS hSi hBi) := by
  have hpre : Subtype.val ⁻¹' A = orbitCylFixedIncl ⁻¹' (Subtype.val ⁻¹' orbitCylOver G X A) := by
    ext x
    rw [mem_preimage, mem_preimage, mem_preimage, coe_orbitCylFixedIncl,
      incl_mem_orbitCylOver hA]
  have hι : Continuous fun x => (orbitCylFixedIncl (G := G) (X := X) x : OrbitCyl G X) := by
    fun_prop
  rw [cohomologyInMap_congr M n orbitCylFixedIncl_eq.symm _ _ _ hι _ _
    (fun x _ => by rw [mem_preimage, coe_orbitCylFixedIncl]; exact hSi (mem_univ x))
    fun x hx => by rw [mem_preimage, coe_orbitCylFixedIncl]; exact hBi hx]
  exact isIso_cohomologyInMap_of_piece M n isClosed_orbitCylFixed
    (isClosed_orbitCylOver hA hAc) hS hB orbitCylFixedIncl hpre hBS hι _ _
    (isIso_cohomologyMap_orbitCylFixedIncl M n hA rfl hpre.le)

end In

section Restrict

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The restriction `Ȟⁿ(X, A) → Ȟⁿ(X^G, A^G)` in the braid diagram**: the map
`Ȟⁿ_{M_π}(S, B) → Ȟⁿ_{M_π}(S', B)` of the inclusion `S' ⊆ S`, followed by the map of
`X^G → M_π`, is the map of `X → M_π` followed by the restriction to `X^G`. -/
theorem cohomologyInMap_orbitCylAug_restrict {A : Set X} {S S' B : Set (OrbitCyl G X)}
    (hBS : B ⊆ S) (hBS' : B ⊆ S') (hSS' : S' ⊆ S) (hSi : univ ⊆ incl (orbitMk G X) ⁻¹' S)
    (hBi : A ⊆ incl (orbitMk G X) ⁻¹' B)
    (hc : Continuous fun x : fixedPoints G X => incl (orbitMk G X) x)
    (hSi' : univ ⊆ (fun x : fixedPoints G X => incl (orbitMk G X) x) ⁻¹' S')
    (hBi' : Subtype.val ⁻¹' A ⊆ (fun x : fixedPoints G X => incl (orbitMk G X) x) ⁻¹' B) :
    cohomologyInMap (G := PUnit.{1}) .rel M n continuous_id (fun _ _ => rfl) hBS' hBS hSS'
        (subset_rfl : B ⊆ id ⁻¹' B) ≫
      cohomologyInMap .rel M n hc (fun _ _ => rfl) (subset_univ _) hBS' hSi' hBi' =
    cohomologyInMap (G := PUnit.{1}) .rel M n (incl (orbitMk G X)).continuous
        (fun _ _ => rfl) (subset_univ A) hBS hSi hBi ≫
      cohomologyInMap .rel M n continuous_subtype_val (fun _ _ => rfl) (subset_univ _)
        (subset_univ A) (fun _ _ => mem_univ _) fun _ hx => hx := by
  have e₁ := cohomologyInMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n) hc
    (fun _ _ => rfl) continuous_id (fun _ _ => rfl) hc (fun _ _ => rfl) hBS
    (hBA := subset_univ (Subtype.val ⁻¹' A)) (hBA' := hBS') hSi' hBi' hSS' subset_rfl
    (fun x _ => hSi (mem_univ x.1)) fun _ hx => hBi hx
  have e₂ := cohomologyInMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    continuous_subtype_val (fun _ _ => rfl) (incl _).continuous (fun _ _ => rfl) hc
    (fun _ _ => rfl) hBS (hBA := subset_univ (Subtype.val ⁻¹' A)) (hBA' := subset_univ A)
    (fun _ _ => mem_univ _) (fun _ hx => hx) hSi hBi (fun x _ => hSi (mem_univ x.1))
    fun _ hx => hBi hx
  exact e₁.symm.trans e₂

end Restrict

end TopComb.Cech
