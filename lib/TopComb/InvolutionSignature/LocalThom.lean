module

public import TopComb.Cohomology.ThomArbitraryBase
public import TopComb.InvolutionSignature.LocalFunctional

@[expose] public section

/-!
# The Thom isomorphism for families of vector spaces with local product charts

Let `q : T → Y` be a map and `Z ⊆ T`. A local product chart over `W ⊆ Y`
(`TopComb.InvolutionSignature.IsLocalProduct`) is a homeomorphism of `W × F` with `q⁻¹(W)` over `W`,
for a vector space `F`, that carries `F ∖ {0}` to `Z`. If every point of `Y` has an open
neighbourhood with a local product chart whose fibre `F` has dimension `r ≥ 2`, and if
`u ∈ Hʳ(T, Z; k)` restricts to a generator on every fibre, then `x ↦ q^*x ⌣ u` is an isomorphism
`Hᵖ(Y; k) → Hᵖ⁺ʳ(T, Z; k)` (`TopComb.InvolutionSignature.bijective_cupPull_of_isThomOver`).
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti Module
open TopComb.FramedManifolds

namespace TopComb.InvolutionSignature

variable {k : Type} [Field k] {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
  {F : Type} [NormedAddCommGroup F]

/-- **A local product chart** over `W ⊆ Y` of the map `q : T → Y` and the subset `Z ⊆ T`: a
homeomorphism of `W × F` with the preimage of `W`, with inverse `t ↦ (q(t), b(t))`, that carries the
pairs with nonzero second entry to `Z`. -/
structure IsLocalProduct (q : C(T, Y)) (Z : Set T) (W : Set Y) (a : C(W × F, T))
    (b : C(q ⁻¹' W, F)) : Prop where
  proj : ∀ p, q (a p) = p.1
  apply_inv : ∀ p (h : a p ∈ q ⁻¹' W), b ⟨a p, h⟩ = p.2
  inv_apply : ∀ t : q ⁻¹' W, a (⟨q t, t.2⟩, b t) = t
  mem_iff : ∀ p, a p ∈ Z ↔ p.2 ≠ 0

variable {q : C(T, Y)} {Z : Set T} {W S : Set Y} {a : C(W × F, T)} {b : C(q ⁻¹' W, F)}

/-- The pair `(q⁻¹(S), q⁻¹(S) ∩ Z)`. -/
abbrev overPair (q : C(T, Y)) (Z : Set T) (S : Set Y) : TopPair.{0} :=
  TopPair.ofInclusion (inter_subset_left : TopCat.ofHom q ⁻¹' S ∩ Z ⊆ TopCat.ofHom q ⁻¹' S)

namespace IsLocalProduct

/-- The map of pairs `(q⁻¹(S), q⁻¹(S) ∩ Z) → (S × F, S × (F ∖ {0}))` of a local product chart. -/
def overHom (h : IsLocalProduct q Z W a b) (hS : S ⊆ W) : overPair q Z S ⟶ prodThomPair S F :=
  TopPair.ofHom (TopCat.ofHom ⟨fun t ↦ (⟨q t.1, t.2⟩, b ⟨t.1, hS t.2⟩), by fun_prop⟩)
    (TopCat.ofHom ⟨fun t ↦ ⟨(⟨q t.1, t.2.1⟩, b ⟨t.1, hS t.2.1⟩), by
      refine (h.mem_iff (⟨q t.1, hS t.2.1⟩, b ⟨t.1, hS t.2.1⟩)).1 ?_
      rw [h.inv_apply ⟨t.1, hS t.2.1⟩]
      exact t.2.2⟩, by fun_prop⟩) (by ext; rfl)

theorem isIso_overHom (h : IsLocalProduct q Z W a b) (hS : S ⊆ W) : IsIso (h.overHom hS) := by
  have hmem (p : S × F) : a (⟨p.1, hS p.1.2⟩, p.2) ∈ q ⁻¹' S := by
    rw [mem_preimage, h.proj]
    exact p.1.2
  let e : (q ⁻¹' S) ≃ₜ S × F :=
    { toFun t := (⟨q t.1, t.2⟩, b ⟨t.1, hS t.2⟩)
      invFun p := ⟨a (⟨p.1, hS p.1.2⟩, p.2), hmem p⟩
      left_inv t := Subtype.ext (h.inv_apply ⟨t.1, hS t.2⟩)
      right_inv p := Prod.ext (Subtype.ext (h.proj _)) (h.apply_inv _ _) }
  have : IsIso (TopPair.Hom.fst (h.overHom hS)) := 
    (TopCat.isoOfHomeo (X := TopCat.of (q ⁻¹' S)) (Y := TopCat.of (S × F)) e).isIso_hom
  refine TopPair.isIso_of_isIso_fst_of_surjective_snd _ fun p ↦ ?_
  refine ⟨⟨a (⟨p.1.1, hS p.1.1.2⟩, p.1.2), hmem p.1, (h.mem_iff _).2 p.2⟩, Subtype.ext ?_⟩
  exact e.apply_symm_apply p.1

/-- The restriction to the fibre over a point of a local product chart. -/
def fiberMap (_ : IsLocalProduct q Z W a b) (y : W) : C(F, T) := ⟨fun v ↦ a (y, v), by fun_prop⟩

theorem mapsTo_fiberMap (h : IsLocalProduct q Z W a b) (y : W) :
    MapsTo (h.fiberMap y) {0}ᶜ Z := fun _ hv ↦ (h.mem_iff _).2 hv

variable [NormedSpace ℝ F]

/-- **The Thom isomorphism over the subsets of a chart.** -/
theorem bijective_pullbackCupRestrict (h : IsLocalProduct q Z W a b) (hS : S ⊆ W)
    (hF : 2 ≤ finrank ℝ F) (u : PairH k T Z (finrank ℝ F))
    (hu : ∀ y : W, Submodule.span k {pairPull (h.fiberMap y) (h.mapsTo_fiberMap y) _ u} = ⊤)
    {p m : ℕ} (hp : p + finrank ℝ F = m) :
    Function.Bijective (TopCat.pullbackCupRestrict (K := k) (X := TopCat.of T) (Y := TopCat.of Y)
      (TopCat.ofHom q) Z (ModuleCat.of k k) S (finrank ℝ F) p m hp u) := by
  have := h.isIso_overHom hS
  let φ := asIso (h.overHom hS)
  have hg : TopPair.Hom.fst φ.hom ≫ prodThomPairProj S F =
      TopCat.ofHom (q.restrictPreimage S) ≫ 𝟙 _ :=
    TopCat.ext fun v ↦ prodThomPairProj_apply F _
  let uS := TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
    (TopCat.restrictPreimagePairMap (X := TopCat.of T) (Y := TopCat.of Y) (TopCat.ofHom q) Z S)
      (finrank ℝ F) u
  have hφ : TopPair.singularCohomologyMap φ.hom _ (TopPair.singularCohomologyMap φ.inv _ uS) =
      uS := by
    rw [← TopPair.singularCohomologyMap_comp_apply, φ.hom_inv_id,
      TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply]
  have key := (TopPair.bijective_pullbackCup_iff_of_isIso φ.hom (𝟙 _) hg hp
    (TopPair.singularCohomologyMap φ.inv _ uS)).2
    (bijective_pullbackCup_prodThomPair (ModuleCat.of k k) hF _ (fun y ↦ ?_) hp)
  · rw [hφ] at key
    rw [TopCat.pullbackCupRestrict_apply]
    exact key
  · have hy (v : F) : a (⟨y, hS y.2⟩, v) ∈ q ⁻¹' S := by
      rw [mem_preimage, h.proj]
      exact y.2
    have h₁ : prodThomPairFiberMap F y ≫ φ.inv ≫ TopCat.restrictPreimagePairMap
        (X := TopCat.of T) (Y := TopCat.of Y) (TopCat.ofHom q) Z S =
          TopPair.ofSubsetMap (TopCat.ofHom (h.fiberMap ⟨y, hS y.2⟩))
            (h.mapsTo_fiberMap ⟨y, hS y.2⟩) := by
      let g : TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F) ⟶ overPair q Z S :=
        TopPair.ofHom
          (TopCat.ofHom ⟨fun v ↦ ⟨a (⟨y, hS y.2⟩, v), hy v⟩, by fun_prop⟩)
          (TopCat.ofHom ⟨fun v ↦ ⟨a (⟨y, hS y.2⟩, v.1), hy v.1, (h.mem_iff _).2 v.2⟩,
            by fun_prop⟩) (by ext; rfl)
      have hg₁ : g ≫ φ.hom = prodThomPairFiberMap F y := by
        refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ ?_)
        refine Eq.trans ?_ (prodThomPairFiberMap_fst_apply F y v).symm
        exact Prod.ext (Subtype.ext (h.proj _)) (h.apply_inv _ _)
      rw [← hg₁, Category.assoc, φ.hom_inv_id_assoc]
      refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ ?_)
      refine Eq.trans ?_ (TopPair.ofSubsetMap_fst_apply _ _ _).symm
      exact TopCat.restrictPreimagePairMap_fst_apply (X := TopCat.of T) (Y := TopCat.of Y)
        (TopCat.ofHom q) Z S _
    have h₂ := hu ⟨y, hS y.2⟩
    rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply,
      Category.assoc, h₁]
    exact h₂

/-- The cohomology of the pair over a subset of a chart vanishes below the dimension of the
fibre. -/
theorem isZero_overPair (h : IsLocalProduct q Z W a b) (hS : S ⊆ W) {j : ℕ}
    (hj : j < finrank ℝ F) : IsZero ((overPair q Z S).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) j) := by
  have := h.isIso_overHom hS
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  exact (isZero_singularCohomology_prodThomPair (ModuleCat.of k k) (ModuleCat.of k k) S F hj).of_iso
    ((TopPair.singularCohomologyFunctor (ModuleCat.of k k) k (ModuleCat.of k k) j).mapIso
      (asIso (h.overHom hS)).op).symm

end IsLocalProduct

theorem isZero_overPair_empty (n : ℕ) : IsZero ((overPair q Z ∅).singularCohomology
    (ModuleCat.of k k) k (ModuleCat.of k k) n) := by
  refine TopPair.isZero_singularCohomology_of_isZero_singularHomology _ _ _ n fun j _ ↦ ?_
  rw [IsZero.iff_id_eq_zero, ← TopPair.singularHomologyMap_id]
  exact TopPair.singularHomologyMap_eq_zero_of_fac _ _
    (TopCat.ofHom (X := q ⁻¹' (∅ : Set Y)) (Y := ↥(q ⁻¹' (∅ : Set Y) ∩ Z))
      ⟨fun v ↦ v.2.elim, continuous_of_const fun v ↦ v.2.elim⟩) (by ext v; exact v.2.elim) j

/-- A class of `(T, Z)` that generates the cohomology of the fibres of a chart over `W`. -/
def IsThomOver (q : C(T, Y)) (Z : Set T) {r : ℕ} (u : PairH k T Z r) (W : Set Y) : Prop :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : finrank ℝ F = r)
    (a : C(W × F, T)) (b : C(q ⁻¹' W, F)) (h : IsLocalProduct q Z W a b),
    ∀ y : W, Submodule.span k {pairPull (h.fiberMap y) (h.mapsTo_fiberMap y) r u} = ⊤

/-- **The Thom isomorphism**: let every point of `Y` have an open neighbourhood with a local product
chart on whose fibres `u ∈ Hʳ(T, Z; k)`, `r ≥ 2`, is a generator. Then `x ↦ q^*x ⌣ u` is an
isomorphism `Hᵖ(Y; k) → Hᵖ⁺ʳ(T, Z; k)`. -/
theorem bijective_cupPull_of_isThomOver {r p m : ℕ} (hr : 2 ≤ r) (u : PairH k T Z r)
    (hu : ∀ y, ∃ W, IsOpen W ∧ y ∈ W ∧ IsThomOver q Z u W) (h : p + r = m) :
    Function.Bijective (cupPull Z q h u) := by
  choose W hWo hW hWu using hu
  refine bijective_pullbackCup_of_iUnion_field (X := TopCat.of T) (Y := TopCat.of Y)
    (ModuleCat.of k k) (TopCat.ofHom q) Z W hWo
    (eq_univ_of_forall fun y ↦ mem_iUnion.2 ⟨y, hW y⟩) h u fun s ↦ ?_
  subst h
  have loc (y : Y) (S : Set Y) (hS : S ⊆ W y) (p : ℕ) :
      Function.Bijective (TopCat.pullbackCupRestrict (K := k) (X := TopCat.of T)
        (Y := TopCat.of Y) (TopCat.ofHom q) Z (ModuleCat.of k k) S r p (p + r) rfl u) := by
    obtain ⟨F, _, _, rfl, a, b, h, hu⟩ := hWu y
    exact h.bijective_pullbackCupRestrict hS hr u hu rfl
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset Y), W i) = ∅ by simp]
    have h₁ := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_of_isEmpty (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) (TopCat.of (∅ : Set Y)) p)
    have h₂ := ModuleCat.subsingleton_of_isZero (isZero_overPair_empty (k := k) (q := q) (Z := Z)
      (p + r))
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | insert y s _ ih =>
    rw [Finset.set_biUnion_insert]
    refine TopCat.bijective_pullbackCupRestrict_union _ _ _ (hWo y)
      (isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hWo i) u (fun p' _ ↦ loc y _ subset_rfl p')
      (fun p' _ ↦ ih) (fun p' _ ↦ loc y _ inter_subset_left p') (fun j hj ↦ ?_) rfl
    obtain ⟨F, _, _, rfl, a, b, h, hu⟩ := hWu y
    exact h.isZero_overPair inter_subset_left (by omega)

end TopComb.InvolutionSignature
