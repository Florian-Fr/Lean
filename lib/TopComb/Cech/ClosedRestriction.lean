module

public import TopComb.Cech.ClosedInduction
public import TopComb.Cech.ClosedMapLocal
public import TopComb.Cech.EmbeddingConnecting

/-!
# Restrictions of Čech classes to closed subsets

Let `X` be a paracompact Hausdorff space and `C ⊆ X` closed.

* `Cech.exists_isOpen_subsetRestrict_eq_zero`: a class of `Ȟⁿ(C; M)` whose restriction to a closed
  subset `F` vanishes has restriction zero to all subsets of `U ∩ C` for an open neighbourhood `U`
  of `F`. This is a form of tautness: the class comes from `Ȟⁿ(C, F; M)`, the direct limit of the
  groups `Ȟⁿ(C, N; M)` for the closed neighbourhoods `N` of `F`.
* `Cech.eq_zero_of_locallyFinite`, `Cech.exists_subsetRestrict_eq_of_locallyFinite`: the cohomology
  of the union of a locally finite family of pairwise disjoint closed sets is the product of the
  cohomology groups of the members.
* `Cech.subsingleton_cohomology_singleton_succ`: the cohomology of a subset with one point vanishes
  in positive degrees.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology

universe u v

namespace TopComb.Cech

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}
  {n : ℕ}

/-- **Tautness for the restriction to closed subsets**: let `F ⊆ C` be closed subsets of a
paracompact Hausdorff space. If the restriction of `z ∈ Ȟⁿ(C; M)` to `F` vanishes, there is an open
neighbourhood `U` of `F` such that the restriction of `z` to every subset of `U ∩ C` vanishes. -/
theorem exists_isOpen_subsetRestrict_eq_zero [T2Space X] [ParacompactSpace X] {A C F : Set X}
    (hA : A = ∅) (hC : IsClosed C) (hF : IsClosed F) (hFC : F ⊆ C)
    (z : cohomology PUnit.{1} ↥C (Subtype.val ⁻¹' A) M n)
    (hz : (subsetRestrict A M n hFC).hom z = 0) :
    ∃ U, IsOpen U ∧ F ⊆ U ∧ ∀ D, D ⊆ U → ∀ hD : D ⊆ C, (subsetRestrict A M n hD).hom z = 0 := by
  have : ParacompactSpace C := hC.isClosedEmbedding_subtypeVal.paracompactSpace
  have hA' : (Subtype.val ⁻¹' A : Set C) = ∅ := by rw [hA, preimage_empty]
  have hA'' : (Subtype.val ⁻¹' A : Set F) = ∅ := by rw [hA, preimage_empty]
  let i : C(F, C) := ⟨inclusion hFC, continuous_inclusion hFC⟩
  let F' : Set C := Subtype.val ⁻¹' F
  have hr : range i = F' := range_inclusion hFC
  have hi : IsClosedEmbedding i :=
    ⟨.inclusion hFC, by rw [hr]; exact hF.preimage continuous_subtype_val⟩
  obtain ⟨y, hy⟩ := (exact_pairMap₁ (M := M) (n := n) hi hr hA' hA'' (hA'.trans_subset
    (empty_subset _)) (fun _ h => h) z).1 hz
  obtain ⟨N, ⟨_, hN⟩, y', hy'⟩ := (tautSystem_id F').exists_restrictMap_eq M n y
  obtain ⟨V, hVo, hFV, hVN⟩ := mem_nhdsSet_iff_exists.1 hN
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hVo
  refine ⟨U, hU, fun x hx => hFV (show (⟨x, hFC hx⟩ : C) ∈ F' from hx), fun D hDU hD => ?_⟩
  have hDN : MapsTo (inclusion hD) univ N := fun x _ => hVN (hDU x.2)
  have h0 : Subsingleton (cohomology PUnit.{1} D univ M n) :=
    ModuleCat.subsingleton_of_isZero (isZero_cohomology_univ .rel M n)
  have hc := continuous_inclusion hD
  have hN0 : (Subtype.val ⁻¹' A : Set C) ⊆ N := hA'.trans_subset (empty_subset _)
  have hz' : z = (cohomologyMap .rel M n continuous_id (punit_equivariant _)
      (show (Subtype.val ⁻¹' A : Set C) ⊆ id ⁻¹' N from hN0)).hom y' := by
    rw [← hy, ← hy', restrictMap, ← cohomologyMap_id_eq_restrict M n]
    exact cohomologyMap_apply_comp continuous_id continuous_id continuous_id (fun _ => rfl)
      _ _ _ y'
  have hD0 : (Subtype.val ⁻¹' A : Set D) ⊆ inclusion hD ⁻¹' N := fun x _ => hDN (mem_univ x)
  rw [hz']
  refine (cohomologyMap_apply_comp hc continuous_id hc (fun _ => rfl) _ _ hD0 y').trans ?_
  refine (cohomologyMap_apply_comp (B₁ := univ) continuous_id hc hc (fun _ => rfl) hDN
    (subset_univ _) hD0 y').symm.trans ?_
  rw [Subsingleton.elim ((cohomologyMap .rel M n hc (fun _ _ => rfl) hDN).hom y') 0, map_zero]

section LocallyFinite

variable {S : Type*} {D : S → Set X} {E : Set X} (hD : ∀ s, IsClosed (D s)) (hlf : LocallyFinite D)
  (hd : Pairwise fun s t => Disjoint (D s) (D t)) (hE : E = ⋃ s, D s) (A : Set X)

include hD hlf hd hE in
/-- The members of a locally finite family of pairwise disjoint closed sets are open in the union.
-/
theorem isOpen_preimage_of_locallyFinite (s : S) : IsOpen (Subtype.val ⁻¹' D s : Set E) := by
  have h : (Subtype.val ⁻¹' D s : Set E) =
      (Subtype.val ⁻¹' ⋃ t : {t // t ≠ s}, D t.1)ᶜ := by
    ext x
    refine ⟨fun hx hx' => ?_, fun hx => ?_⟩
    · obtain ⟨t, ht⟩ := mem_iUnion.1 hx'
      exact disjoint_left.1 (hd t.2) ht hx
    · obtain ⟨t, ht⟩ := mem_iUnion.1 (hE.subset x.2)
      by_cases hts : t = s
      · exact hts ▸ ht
      · exact absurd (mem_iUnion.2 ⟨⟨t, hts⟩, ht⟩) hx
  rw [h]
  exact (((hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun t => hD t.1).preimage
    continuous_subtype_val).isOpen_compl

/-- The subset `D ⊆ E` as a subset of the subspace `E`. -/
def preimageSubtypeHomeomorph {D E : Set X} (h : D ⊆ E) : D ≃ₜ ↥(Subtype.val ⁻¹' D : Set E) where
  toFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

include hD hlf hd hE

/-- **Additivity, uniqueness**: a class on the union of a locally finite family of pairwise disjoint
closed sets vanishes if its restrictions to the members vanish. -/
theorem eq_zero_of_locallyFinite (hDE : ∀ s, D s ⊆ E)
    (x : cohomology PUnit.{1} ↥E (Subtype.val ⁻¹' A) M n)
    (hx : ∀ s, (subsetRestrict A M n (hDE s)).hom x = 0) : x = 0 := by
  refine eq_zero_of_forall_restrict_open (U := fun s => (Subtype.val ⁻¹' D s : Set E))
    (isOpen_preimage_of_locallyFinite hD hlf hd hE) ?_ (fun s t h => (hd h).preimage _) x
    fun s => ?_
  · rw [← preimage_iUnion, ← hE, Subtype.coe_preimage_self]
  · refine (bijective_cohomologyMap_homeomorph M n (preimageSubtypeHomeomorph (hDE s))
      (A := Subtype.val ⁻¹' A) (B := Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) rfl).1 ?_
    rw [map_zero]
    exact (cohomologyMap_apply_comp (preimageSubtypeHomeomorph (hDE s)).continuous
      continuous_subtype_val (continuous_inclusion (hDE s)) (fun _ => rfl) _ _ _ x).trans (hx s)

/-- **Additivity, existence**: classes on the members of a locally finite family of pairwise
disjoint closed sets are the restrictions of a class on the union. -/
theorem exists_subsetRestrict_eq_of_locallyFinite (hDE : ∀ s, D s ⊆ E)
    (y : ∀ s, cohomology PUnit.{1} ↥(D s) (Subtype.val ⁻¹' A) M n) :
    ∃ x : cohomology PUnit.{1} ↥E (Subtype.val ⁻¹' A) M n,
      ∀ s, (subsetRestrict A M n (hDE s)).hom x = y s := by
  choose y' hy' using fun s => (bijective_cohomologyMap_homeomorph M n
    (preimageSubtypeHomeomorph (hDE s)) (A := Subtype.val ⁻¹' A)
      (B := Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) rfl).2 (y s)
  obtain ⟨x, hx⟩ := exists_forall_restrict_open_eq
    (U := fun s => (Subtype.val ⁻¹' D s : Set E)) (isOpen_preimage_of_locallyFinite hD hlf hd hE)
    (by rw [← preimage_iUnion, ← hE, Subtype.coe_preimage_self])
    (fun s t h => (hd h).preimage _) y'
  refine ⟨x, fun s => ?_⟩
  rw [← hy' s, ← hx s]
  exact (cohomologyMap_apply_comp (preimageSubtypeHomeomorph (hDE s)).continuous
    continuous_subtype_val (continuous_inclusion (hDE s)) (fun _ => rfl) _ _ _ x).symm

end LocallyFinite

/-- **The cohomology of a one-point subset vanishes in positive degrees.** -/
theorem subsingleton_cohomology_singleton_succ {A : Set X} (hA : A = ∅) (b : X)
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    Subsingleton (cohomology PUnit.{1} ↥({b} : Set X) (Subtype.val ⁻¹' A) M (n + 1)) := by
  have h : Subsingleton (cohomology PUnit.{1} PUnit.{u + 1} ∅ M (n + 1)) :=
    ModuleCat.subsingleton_of_isZero (isZero_cohomology_point M n)
  subst hA
  exact (bijective_cohomologyMap_homeomorph M (n + 1)
    (Homeomorph.homeomorphOfUnique ↥({b} : Set X) PUnit.{u + 1}) (A := Subtype.val ⁻¹' ∅) (B := ∅)
    rfl).2.subsingleton

end TopComb.Cech
