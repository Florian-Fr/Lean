module

public import TopComb.Cech.OrbitCylinderTaut
public import TopComb.Cech.SemifreeThom

/-!
# Closed maps that induce isomorphisms outside a closed subspace

Let `q : Y → B` be a closed continuous map of paracompact Hausdorff spaces, `K ⊆ L ⊆ B` closed and
`n` a degree. If for every closed `C ⊆ B` disjoint from `K` the map `q⁻¹(C) → C` induces bijections
`Ȟⁿ(C, D; M) → Ȟⁿ(q⁻¹(C), q⁻¹(D); M)` for all closed `D ⊆ C`, then `q` induces a bijection
`Ȟⁿ(B, L; M) → Ȟⁿ(Y, q⁻¹(L); M)`: this holds for `L ∪ N` in place of `L`, `N` a closed neighbourhood
of `K`, by excision of the interior of `N`, and the direct limit over `N` gives the statement by
tautness. With an acyclicity condition on the fibres in place of the hypothesis this is the use of
the Vietoris–Begle theorem in Bredon, *Introduction to Compact Transformation Groups*, p. 371.

* `Cech.bijective_cohomologyMap_of_closedNbhds`: the passage to the limit.
* `Cech.bijective_cohomologyMap_of_restrict`: excision.
* `Cech.bijective_cohomologyMap_of_closedMap`: the statement above.
-/

@[expose] public section

noncomputable section

open Set Topology Filter CategoryTheory

universe u v

namespace TopComb.Cech

/-- **Closed neighbourhoods and closed maps**: for a closed map `q : Y → B` into a normal space and
`K ⊆ B` closed, every neighbourhood of `q⁻¹(K)` contains `q⁻¹(N)` for a closed neighbourhood `N` of
`K`. -/
theorem exists_closed_nhdsSet_preimage_subset {Y B : Type*} [TopologicalSpace Y]
    [TopologicalSpace B] [NormalSpace B] {q : Y → B} (hcl : IsClosedMap q) {K : Set B}
    (hK : IsClosed K) {V : Set Y} (hV : V ∈ 𝓝ˢ (q ⁻¹' K)) :
    ∃ N : Set B, IsClosed N ∧ N ∈ 𝓝ˢ K ∧ q ⁻¹' N ⊆ V := by
  obtain ⟨U, hUo, hKU, hUV⟩ := mem_nhdsSet_iff_exists.1 hV
  have hKW : K ⊆ (q '' Uᶜ)ᶜ := by
    rintro _ hy ⟨m, hm, rfl⟩
    exact hm (hKU hy)
  obtain ⟨W, hWo, hKW', hWV⟩ :=
    normal_exists_closure_subset hK (hcl _ hUo.isClosed_compl).isOpen_compl hKW
  refine ⟨closure W, isClosed_closure,
    mem_of_superset (hWo.mem_nhdsSet.2 hKW') subset_closure, fun m hm => ?_⟩
  by_contra hmV
  exact hWV hm ⟨m, fun hmU => hmV (hUV hmU), rfl⟩

variable {Y B : Type u} [TopologicalSpace Y] [TopologicalSpace B] [ParacompactSpace Y] [T2Space Y]
  [ParacompactSpace B] [T2Space B] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)
  {q : Y → B} (hq : Continuous q) {K L : Set B}

/-- **Closed maps and closed neighbourhoods**: let `q : Y → B` be closed and `K ⊆ L` with `K`
closed. If `q` induces bijections `Ȟⁿ(B, L ∪ N; M) → Ȟⁿ(Y, q⁻¹(L ∪ N); M)` for all closed
neighbourhoods `N` of `K`, it induces a bijection `Ȟⁿ(B, L; M) → Ȟⁿ(Y, q⁻¹(L); M)`. -/
theorem bijective_cohomologyMap_of_closedNbhds (hcl : IsClosedMap q) (hK : IsClosed K)
    (hKL : K ⊆ L) (H : ∀ N : Set B, IsClosed N → N ∈ 𝓝ˢ K →
      Function.Bijective (cohomologyMap .rel M n hq (punit_equivariant q)
        (subset_rfl : q ⁻¹' (L ∪ N) ⊆ _)).hom) :
    Function.Bijective (cohomologyMap .rel M n hq (punit_equivariant q)
      (subset_rfl : q ⁻¹' L ⊆ _)).hom := by
  have hB := tautSystem_union_of_subset hKL
  have hY := tautSystem_union_of_subset (preimage_mono hKL : q ⁻¹' K ⊆ q ⁻¹' L)
  have key : ∀ {N N₁ : Set B} (hN : N₁ ⊆ N) (y : cohomology PUnit.{1} B (L ∪ N) M n),
      (restrictMap M n (preimage_mono (union_subset_union_right L hN))).hom
        ((cohomologyMap .rel M n hq (punit_equivariant q)
          (subset_rfl : q ⁻¹' (L ∪ N) ⊆ _)).hom y) =
      (cohomologyMap .rel M n hq (punit_equivariant q) (subset_rfl : q ⁻¹' (L ∪ N₁) ⊆ _)).hom
        ((restrictMap M n (union_subset_union_right L hN)).hom y) := fun hN y => by
    rw [restrictMap_cohomologyMap_apply M n hq _ _ (preimage_mono (union_subset_union_right L hN)),
      cohomologyMap_restrictMap_apply]
  have key' : ∀ {N : Set B} (y : cohomology PUnit.{1} B (L ∪ N) M n),
      (restrictMap M n (preimage_mono (subset_union_left : L ⊆ L ∪ N))).hom
        ((cohomologyMap .rel M n hq (punit_equivariant q)
          (subset_rfl : q ⁻¹' (L ∪ N) ⊆ _)).hom y) =
      (cohomologyMap .rel M n hq (punit_equivariant q) (subset_rfl : q ⁻¹' L ⊆ _)).hom
        ((restrictMap M n (subset_union_left : L ⊆ L ∪ N)).hom y) := fun {N} y => by
    rw [restrictMap_cohomologyMap_apply M n hq _ _
      (preimage_mono (subset_union_left : L ⊆ L ∪ N)), cohomologyMap_restrictMap_apply]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨N, hN, y, rfl⟩ := hB.exists_restrictMap_eq M n x
    have hqN : q ⁻¹' N ∈ 𝓝ˢ (q ⁻¹' K) := hq.tendsto_nhdsSet (mapsTo_preimage q K) hN.2
    obtain ⟨V, hV, hVN, hy⟩ := hY.exists_restrictMap_eq_zero M n (hN.1.preimage hq) hqN
      ((cohomologyMap .rel M n hq (punit_equivariant q) (subset_rfl : q ⁻¹' (L ∪ N) ⊆ _)).hom y)
      ((key' y).trans hx)
    obtain ⟨N₁, hN₁, hN₁K, hN₁V⟩ := exists_closed_nhdsSet_preimage_subset hcl hK hV.2
    have hz : (restrictMap M n (union_subset_union_right L
        (inter_subset_left : N ∩ N₁ ⊆ N))).hom y = 0 := by
      apply (H (N ∩ N₁) (hN.1.inter hN₁) (inter_mem hN.2 hN₁K)).1
      rw [← key inter_subset_left, map_zero]
      have hs : q ⁻¹' (L ∪ N ∩ N₁) ⊆ q ⁻¹' L ∪ V :=
        preimage_union.subset.trans (union_subset_union_right _
          ((preimage_mono inter_subset_right).trans hN₁V))
      have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (restrictMap_comp M n hs
        (hY.mono hVN) (preimage_mono (union_subset_union_right L inter_subset_left))))
        ((cohomologyMap .rel M n hq (punit_equivariant q)
          (subset_rfl : q ⁻¹' (L ∪ N) ⊆ _)).hom y)
      refine e.symm.trans ?_
      exact (congrArg (restrictMap M n hs).hom hy).trans (map_zero _)
    have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (restrictMap_comp M n
      (subset_union_left : L ⊆ L ∪ N ∩ N₁) (union_subset_union_right L
        (inter_subset_left : N ∩ N₁ ⊆ N)) subset_union_left)) y
    refine e.symm.trans ?_
    exact (congrArg (restrictMap M n (subset_union_left : L ⊆ L ∪ N ∩ N₁)).hom hz).trans
      (map_zero _)
  · intro x
    obtain ⟨V, hV, y, rfl⟩ := hY.exists_restrictMap_eq M n x
    obtain ⟨N, hN, hNK, hNV⟩ := exists_closed_nhdsSet_preimage_subset hcl hK hV.2
    have hs : q ⁻¹' (L ∪ N) ⊆ q ⁻¹' L ∪ V :=
      preimage_union.subset.trans (union_subset_union_right _ hNV)
    obtain ⟨z, hz⟩ := (H N hN hNK).2 ((restrictMap M n hs).hom y)
    refine ⟨(restrictMap M n (subset_union_left : L ⊆ L ∪ N)).hom z, ?_⟩
    rw [← key', hz]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (restrictMap_comp M n
      (preimage_mono subset_union_left) hs subset_union_left)) y

/-- **Excision for a map**: let `B = C ∪ N` with `C`, `N` and `L ⊇ N` closed. If `q⁻¹(C) → C`
induces a bijection `Ȟⁿ(C, L ∩ C; M) → Ȟⁿ(q⁻¹(C), q⁻¹(L) ∩ q⁻¹(C); M)`, then `q` induces a bijection
`Ȟⁿ(B, L; M) → Ȟⁿ(Y, q⁻¹(L); M)`. -/
theorem bijective_cohomologyMap_of_restrict {C N : Set B} (hC : IsClosed C) (hN : IsClosed N)
    (hL : IsClosed L) (hCN : C ∪ N = univ) (hNL : N ⊆ L)
    (H : Function.Bijective (cohomologyMap .rel M n (hq.restrictPreimage (s := C))
      (punit_equivariant _)
      (subset_rfl : C.restrictPreimage q ⁻¹' (Subtype.val ⁻¹' L) ⊆ _)).hom) :
    Function.Bijective (cohomologyMap .rel M n hq (punit_equivariant q)
      (subset_rfl : q ⁻¹' L ⊆ _)).hom := by
  have hY : q ⁻¹' C ∪ q ⁻¹' N = univ := by rw [← preimage_union, hCN, preimage_univ]
  have h₁ : Function.Bijective (cohomologyMap .rel M n continuous_subtype_val
      (punit_equivariant _) (fun _ h => h : Subtype.val ⁻¹' L ⊆ (Subtype.val : C → B) ⁻¹' L)).hom :=
    ⟨injective_cohomologyMap_excision hL hC hN hCN hNL M n,
      surjective_cohomologyMap_excision hL hC hN hCN hNL M n⟩
  have h₂ : Function.Bijective (cohomologyMap .rel M n continuous_subtype_val
      (punit_equivariant _) (fun _ h => h : Subtype.val ⁻¹' (q ⁻¹' L) ⊆
        (Subtype.val : ↥(q ⁻¹' C) → Y) ⁻¹' (q ⁻¹' L))).hom :=
    ⟨injective_cohomologyMap_excision (hL.preimage hq) (hC.preimage hq) (hN.preimage hq) hY
      (preimage_mono hNL) M n,
      surjective_cohomologyMap_excision (hL.preimage hq) (hC.preimage hq) (hN.preimage hq) hY
        (preimage_mono hNL) M n⟩
  refine (Function.Bijective.of_comp_iff' h₂ _).1 ?_
  refine (congrArg Function.Bijective (funext fun x => ?_)).mpr (H.comp h₁)
  have hc : Continuous fun y : ↥(q ⁻¹' C) => q y.1 := hq.comp continuous_subtype_val
  exact (cohomologyMap_cohomologyMap_apply M n continuous_subtype_val hq hc (fun _ => rfl)
    _ _ (fun _ h => h) x).trans (cohomologyMap_cohomologyMap_apply M n hq.restrictPreimage
      continuous_subtype_val hc (fun _ => rfl) _ _ (fun _ h => h) x).symm

/-- **Closed maps that induce isomorphisms outside a closed subspace**: let `q : Y → B` be a closed
map of paracompact Hausdorff spaces and `K ⊆ L` closed in `B`. If for every closed `C ⊆ B` disjoint
from `K` the map `q⁻¹(C) → C` induces bijections `Ȟⁿ(C, D; M) → Ȟⁿ(q⁻¹(C), q⁻¹(D); M)`, `D ⊆ C`
closed, then `q` induces a bijection `Ȟⁿ(B, L; M) → Ȟⁿ(Y, q⁻¹(L); M)`. -/
theorem bijective_cohomologyMap_of_closedMap (hcl : IsClosedMap q) (hK : IsClosed K)
    (hL : IsClosed L) (hKL : K ⊆ L) (H : ∀ C : Set B, IsClosed C → Disjoint C K →
      ∀ D : Set C, IsClosed D → Function.Bijective (cohomologyMap .rel M n
        (hq.restrictPreimage (s := C)) (punit_equivariant _)
        (subset_rfl : C.restrictPreimage q ⁻¹' D ⊆ _)).hom) :
    Function.Bijective (cohomologyMap .rel M n hq (punit_equivariant q)
      (subset_rfl : q ⁻¹' L ⊆ _)).hom := by
  refine bijective_cohomologyMap_of_closedNbhds M n hq hcl hK hKL fun N hN hNK => ?_
  refine bijective_cohomologyMap_of_restrict M n hq (C := (interior N)ᶜ) (N := N)
    isOpen_interior.isClosed_compl hN (hL.union hN) ?_ subset_union_right
    (H _ isOpen_interior.isClosed_compl ?_ _
      ((hL.union hN).preimage continuous_subtype_val))
  · exact eq_univ_of_forall fun x => (em (x ∈ interior N)).elim
      (fun h => Or.inr (interior_subset h)) Or.inl
  · exact disjoint_compl_left_iff_subset.2 (subset_interior_iff_mem_nhdsSet.2 hNK)

end TopComb.Cech
