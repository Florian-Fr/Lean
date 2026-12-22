module

public import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Triple
import TauCeti.AlgebraicTopology.Cohomology.Excision
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# Singular cohomology with supports in a zero section

Let `X = B × E`, with `E` finite-dimensional, and let `S` be a closed subset
of the zero section `N`. In positive degrees at most the rank, extension of
supports from `S` to `N` is injective. Indeed the inner pair of the triple
`X ∖ N ⊆ X ∖ S ⊆ X` reduces by excision to the Thom pair over `N ∖ S`.

Consequently cohomology with support in `S` vanishes below the rank, and in
degree equal to the rank one can detect classes on normal fibres.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology TopPair Set Module TauCeti

namespace TopComb.EquivHopf

universe u

variable {k : Type*} [CommRing k] (R M : ModuleCat.{u} k) [Module.Projective k R]
  {B E : Type u} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set (TopCat.of (B × E))} (hu : IsOpen U)
  (hs : {x : TopCat.of (B × E) | x.2 ≠ 0} ⊆ U)

include hu

/-- Excision reduces the inner pair to a product Thom pair. -/
theorem isZero_singularCohomology_inner_normalSupport {n : ℕ} (hn : n < finrank ℝ E) :
    IsZero ((TopTriple.innerPair.obj (TopTriple.ofSubset hs)).singularCohomology R k M n) := by
  let V : Set B := {b | (b, 0) ∈ U}
  have hv : IsOpen V := hu.preimage (continuous_id.prodMk continuous_const)
  let j : C(V × E, U) := ⟨fun p => ⟨(p.1.val, p.2), by
    by_cases h : p.2 = 0
    · rw [h]
      exact p.1.property
    exact hs h⟩, by fun_prop⟩
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp _ hu.isOpenEmbedding_subtypeVal
      (hv.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
  let T := TopTriple.ofSubset hs
  let f : prodThomPair V E ⟶ TopTriple.innerPair.obj T :=
    TopPair.ofHom (TopCat.ofHom j) (TopCat.ofHom
      ⟨fun x => ⟨(x.val.1.val, x.val.2), x.property⟩, by fun_prop⟩) rfl
  let W : Set U := {x | x.val.2 ≠ 0}
  have hw : IsOpen W :=
    isClosed_singleton.isOpen_compl.preimage (continuous_snd.comp continuous_subtype_val)
  have hi : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) f n) := by
    refine TopPair.isIso_singularCohomologyMap_of_open_cover f hj.isEmbedding ?_
      ![W, range j] ?_ ?_ ?_ n
    · rintro x ⟨z, hz⟩
      have hz' : z.val.2 = x.2 := congrArg (fun p : U => p.val.2) hz
      exact ⟨⟨x, fun e => z.property (hz'.trans e)⟩, rfl⟩
    · intro i
      fin_cases i
      exacts [hw, hj.isOpen_range]
    · refine eq_univ_of_forall fun x => ?_
      by_cases hx : x.val.2 = 0
      · have hx' : x.val.1 ∈ V := by
          change (x.val.1, 0) ∈ U
          rw [← hx]
          exact x.property
        exact mem_iUnion.mpr ⟨1, (show x ∈ range j from ⟨(⟨x.val.1, hx'⟩, x.val.2), rfl⟩)⟩
      exact mem_iUnion.mpr ⟨0, hx⟩
    · intro i
      fin_cases i
      · exact Or.inl fun x hx => ⟨⟨x.val, hx⟩, rfl⟩
      exact Or.inr (Subset.rfl)
  exact (isZero_singularCohomology_prodThomPair R M V E hn).of_iso
    (asIso (TopPair.singularCohomologyMap f n))

/-- Extension of supports to the zero section is injective up to the rank. -/
theorem mono_singularCohomologyMap_normalSupport {n : ℕ}
    (hp : 0 < n) (hn : n ≤ finrank ℝ E) :
    Mono (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (ofSubsetMap (𝟙 _) hs) n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hz := isZero_singularCohomology_inner_normalSupport R M hu hs (Nat.lt_of_succ_le hn)
  have he := (TopTriple.ofSubset hs).singularCohomology_exact_outer R k M m (m + 1) rfl
  have hm : Mono (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopTriple.totalToOuter.app (TopTriple.ofSubset hs)) (m + 1)) :=
    he.mono_g_iff.mpr (hz.eq_of_src _ _)
  rwa [TopTriple.totalToOuter_app_ofSubset] at hm

include hs in
/-- A relative group supported in an arbitrary closed subset of the zero
section vanishes in positive degrees below the rank. -/
theorem subsingleton_singularCohomology_normalSupport {n : ℕ}
    (hp : 0 < n) (hn : n < finrank ℝ E) :
    Subsingleton ((ofSubset U).singularCohomology R k M n) := by
  have hm := mono_singularCohomologyMap_normalSupport R M hu hs hp hn.le
  have hz := ModuleCat.isZero_iff_subsingleton.mp
    (isZero_singularCohomology_prodThomPair R M B E hn)
  exact ⟨fun _ _ => (ModuleCat.mono_iff_injective _).mp hm (hz.elim _ _)⟩

omit hu [Module.Projective k R] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Normal fibres over the same path component induce identical maps on
cohomology of the product Thom pair. -/
theorem singularCohomologyMap_prodThomPairFiberMap_eq {b c : B} (h : Joined b c) (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (prodThomPairFiberMap E b) n =
      TopPair.singularCohomologyMap (prodThomPairFiberMap E c) n := by
  obtain ⟨γ⟩ := h
  let H : (⟨fun x : E => (b, x), by fun_prop⟩ : C(E, B × E)).Homotopy
      ⟨fun x : E => (c, x), by fun_prop⟩ :=
    { toFun := fun z => (γ z.1, z.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Prod.ext γ.source rfl
      map_one_left := fun x => Prod.ext γ.target rfl }
  have he (z : B) : prodThomPairFiberMap E z =
      ofSubsetMap (TopCat.ofHom ⟨fun x : E => (z, x), by fun_prop⟩) (fun _ hx => hx) := by
    apply TopPair.hom_ext_of_fst
    erw [ofSubsetMap_fst]
    ext x
    exact prodThomPairFiberMap_fst_apply E z x
  rw [he b, he c]
  apply TopPair.Homotopy.congr_singularCohomologyMap _ R k M n
  exact ofSubsetHomotopy (X := TopCat.of E) (Y := TopCat.of (B × E))
    (g₀ := TopCat.ofHom ⟨fun x => (b, x), by fun_prop⟩)
    (g₁ := TopCat.ofHom ⟨fun x => (c, x), by fun_prop⟩)
    (B := {0}ᶜ) (B' := {x | x.2 ≠ 0}) H fun _ _ hx => hx

/-- At the rank, restriction to the normal fibres detects the class. -/
theorem singularCohomology_normalSupport_ext
    (hp : 0 < finrank ℝ E) {a b : (ofSubset U).singularCohomology R k M (finrank ℝ E)}
    (h : ∀ x : B, TopPair.singularCohomologyMap
        (prodThomPairFiberMap E x ≫ ofSubsetMap (𝟙 _) hs) (finrank ℝ E) a =
          TopPair.singularCohomologyMap
            (prodThomPairFiberMap E x ≫ ofSubsetMap (𝟙 _) hs) (finrank ℝ E) b) :
    a = b := by
  have hm := mono_singularCohomologyMap_normalSupport R M hu hs hp le_rfl
  apply (ModuleCat.mono_iff_injective _).mp hm
  apply singularCohomology_prodThomPair_ext
  intro x
  simpa only [TopPair.singularCohomologyMap_comp_apply] using h x

/-- One normal fibre suffices on a path-connected base. -/
theorem singularCohomology_normalSupport_eq_zero [PathConnectedSpace B]
    (hp : 0 < finrank ℝ E) (x : B)
    {a : (ofSubset U).singularCohomology R k M (finrank ℝ E)}
    (h : TopPair.singularCohomologyMap
        (prodThomPairFiberMap E x ≫ ofSubsetMap (𝟙 _) hs) (finrank ℝ E) a = 0) :
    a = 0 := by
  apply singularCohomology_normalSupport_ext R M hu hs hp
  intro y
  rw [TopPair.singularCohomologyMap_comp_apply] at h
  rw [TopPair.singularCohomologyMap_comp_apply, TopPair.singularCohomologyMap_comp_apply,
    singularCohomologyMap_prodThomPairFiberMap_eq R M (PathConnectedSpace.joined y x), h]
  simp

end TopComb.EquivHopf
