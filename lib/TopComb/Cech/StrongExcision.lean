module

public import TopComb.Cech.ManifoldCells

@[expose] public section

/-!
# Relative homeomorphisms of compact pairs

A map `q : (X, A) → (Y, B)` of compact Hausdorff spaces that is onto, with `q⁻¹(B) = A` and
injective on `X − A`, induces bijections `Ȟⁱ(Y, B; M) → Ȟⁱ(X, A; M)` in every degree
(`Cech.bijective_cohomologyMap_of_relHomeomorph`). For a closed neighbourhood `N` of `A` the map
`(X, N) → (Y, q(N))` is a closed excision (`X = N ∪ (X − int N)` and `q` embeds `X − int N`), and
by tautness the groups of `(X, A)` and `(Y, B)` are the direct limits over these neighbourhoods.
-/

noncomputable section

open Set Topology CategoryTheory

namespace TopComb.Cech

universe u v

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space X]
  [CompactSpace Y] [T2Space Y] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (i : ℕ)
  {q : X → Y} (hq : Continuous q) (hsurj : Function.Surjective q) {A : Set X} {B : Set Y}
  (hAB : q ⁻¹' B = A) (hinj : InjOn q Aᶜ)

include hAB hinj in
omit [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space X] [CompactSpace Y]
  [T2Space Y] in
/-- A set containing `A` is saturated for a map that is injective off `A` with `q⁻¹(B) = A`. -/
theorem preimage_image_eq_of_relHomeomorph {N : Set X} (hAN : A ⊆ N) : q ⁻¹' (q '' N) = N := by
  refine (subset_preimage_image q N).antisymm' fun x ⟨y, hy, hxy⟩ => ?_
  by_cases hx : x ∈ A
  · exact hAN hx
  by_cases hyA : y ∈ A
  · exact absurd (hAB ▸ (show q x ∈ B from hxy ▸ (hAB.ge hyA : q y ∈ B))) hx
  · exact hinj hyA hx hxy ▸ hy

include hq hsurj hAB in
omit [T2Space X] [CompactSpace Y] in
/-- **Images of neighbourhoods**: for a closed neighbourhood `N` of `A`, `q(N)` is a closed
neighbourhood of `B`. -/
theorem image_mem_nhdsSet_of_relHomeomorph {N : Set X} (hN : IsClosed N) (hNA : N ∈ 𝓝ˢ A) :
    IsClosed (q '' N) ∧ q '' N ∈ 𝓝ˢ B := by
  refine ⟨(hN.isCompact.image hq).isClosed, ?_⟩
  have hc : IsClosed (q '' (interior N)ᶜ) :=
    (isOpen_interior.isClosed_compl.isCompact.image hq).isClosed
  refine Filter.mem_of_superset (hc.isOpen_compl.mem_nhdsSet.2 fun b hb ⟨x, hx, hxb⟩ => ?_)
    fun y hy => ?_
  · have hxA : x ∈ A := hAB ▸ (show q x ∈ B from hxb ▸ hb)
    exact hx (subset_interior_iff_mem_nhdsSet.2 hNA hxA)
  · obtain ⟨x, rfl⟩ := hsurj y
    by_cases hx : x ∈ interior N
    · exact ⟨x, interior_subset hx, rfl⟩
    · exact absurd ⟨x, hx, rfl⟩ hy

include hq hsurj hAB hinj in
/-- **The excision step**: for a closed neighbourhood `N` of `A`, the map
`Ȟⁱ(Y, q(N); M) → Ȟⁱ(X, N; M)` is bijective (`X − int N` is a compact set on which `q` is an
embedding, and `X = N ∪ (X − int N)`). -/
theorem bijective_cohomologyMap_image_of_relHomeomorph {N : Set X} (hN : IsClosed N)
    (hNA : N ∈ 𝓝ˢ A) :
    Function.Bijective (cohomologyMap .rel M i hq (punit_equivariant q)
      (subset_preimage_image q N)).hom := by
  have hAN : A ⊆ interior N := subset_interior_iff_mem_nhdsSet.2 hNA
  have hNim := image_mem_nhdsSet_of_relHomeomorph hq hsurj hAB hN hNA
  set T : Set X := (interior N)ᶜ
  have hT : IsClosed T := isOpen_interior.isClosed_compl
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT.isCompact
  have hTA : T ⊆ Aᶜ := fun x hx hxA => hx (hAN hxA)
  have hι : IsClosedEmbedding (Subtype.val : T → X) := hT.isClosedEmbedding_subtypeVal
  have hι' : IsClosedEmbedding (fun t : T => q t) :=
    (hq.comp continuous_subtype_val).isClosedEmbedding fun s t h =>
      Subtype.ext (hinj (hTA s.2) (hTA t.2) h)
  refine bijective_cohomologyMap_of_isClosedEmbedding_comp M i hq hN hNim.1 _ hι hι'
    (fun _ => rfl) ?_ ?_ (S := {t : T | (t : X) ∈ N}) rfl ?_
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ interior N
    · exact Or.inr (interior_subset hx)
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨x, rfl⟩ := hsurj y
    by_cases hx : x ∈ interior N
    · exact Or.inr ⟨x, interior_subset hx, rfl⟩
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
  · ext t
    change q t ∈ q '' N ↔ (t : X) ∈ N
    rw [← mem_preimage, preimage_image_eq_of_relHomeomorph hAB hinj
      (hAN.trans interior_subset)]

include hq hsurj hAB hinj in
/-- **Relative homeomorphisms of compact pairs induce isomorphisms**: let `X`, `Y` be compact
Hausdorff spaces, `A ⊆ X`, `B ⊆ Y` and `q : X → Y` a map onto `Y` with `q⁻¹(B) = A` that
is injective on `X − A`. Then `q^* : Ȟⁱ(Y, B; M) → Ȟⁱ(X, A; M)` is bijective. -/
theorem bijective_cohomologyMap_of_relHomeomorph :
    Function.Bijective (cohomologyMap .rel M i hq (punit_equivariant q) hAB.ge).hom := by
  have hexc := fun {N : Set X} (hN : IsClosed N) (hNA : N ∈ 𝓝ˢ A) =>
    bijective_cohomologyMap_image_of_relHomeomorph M i hq hsurj hAB hinj hN hNA
  have hnb := fun {N : Set X} (hN : IsClosed N) (hNA : N ∈ 𝓝ˢ A) =>
    image_mem_nhdsSet_of_relHomeomorph hq hsurj hAB hN hNA
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨N', ⟨hN', hN'B⟩, z', rfl⟩ := (tautSystem_id B).exists_restrictMap_eq M i z
    have hBN' : B ⊆ N' := subset_of_mem_nhdsSet hN'B
    set N := q ⁻¹' N'
    have hN : IsClosed N := hN'.preimage hq
    have hNA : N ∈ 𝓝ˢ A := by
      rw [← hAB]
      exact Filter.mem_of_superset ((isOpen_interior.preimage hq).mem_nhdsSet.2
        (preimage_mono (subset_interior_iff_mem_nhdsSet.2 hN'B))) (preimage_mono interior_subset)
    have hAN : A ⊆ N := hAB ▸ preimage_mono hBN'
    have hy : (restrictMap M i hAN).hom ((cohomologyMap .rel M i hq (punit_equivariant q)
        (subset_refl N)).hom z') = 0 := by
      rw [restrictMap_cohomologyMap_apply M i hq hAN _ (hAB.ge.trans (preimage_mono hBN')),
        ← cohomologyMap_restrictMap_apply M i hq hBN' hAB.ge]
      exact hz
    obtain ⟨N₁, ⟨hN₁, hN₁A⟩, hN₁N, hy₁⟩ :=
      (tautSystem_id A).exists_restrictMap_eq_zero M i hN hNA _ hy
    have hN₁' : q '' N₁ ⊆ N' := (image_mono hN₁N).trans (image_preimage_subset q N')
    have hw : (restrictMap M i hN₁').hom z' = 0 := by
      refine (hexc hN₁ hN₁A).1 ?_
      rw [map_zero, cohomologyMap_restrictMap_apply M i hq hN₁' _
          ((subset_preimage_image q N₁).trans (preimage_mono hN₁')),
        ← restrictMap_cohomologyMap_apply M i hq hN₁N (subset_refl N)]
      exact hy₁
    have hBN₁ : B ⊆ q '' N₁ := subset_of_mem_nhdsSet (hnb hN₁ hN₁A).2
    rw [← restrictMap_restrictMap_apply M i hBN₁ hN₁' hBN', hw, map_zero]
  · intro x
    obtain ⟨N, ⟨hN, hNA⟩, y, rfl⟩ := (tautSystem_id A).exists_restrictMap_eq M i x
    obtain ⟨w, rfl⟩ := (hexc hN hNA).2 y
    have hBN : B ⊆ q '' N := subset_of_mem_nhdsSet (hnb hN hNA).2
    refine ⟨(restrictMap M i hBN).hom w, ?_⟩
    rw [cohomologyMap_restrictMap_apply M i hq hBN hAB.ge
        (hAB.ge.trans (preimage_mono hBN)),
      ← restrictMap_cohomologyMap_apply M i hq (subset_of_mem_nhdsSet hNA)
        (subset_preimage_image q N)]

end TopComb.Cech
