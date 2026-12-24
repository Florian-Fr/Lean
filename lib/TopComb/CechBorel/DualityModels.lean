module

public import TopComb.CechBorel.DualityLerayHirsch
public import TopComb.Cech.SemifreeThom

/-!
# Local models of the Leray–Hirsch map

* `TopComb.Cech.bijective_cohomologyMap_of_isClosedMap`: **strong excision**. A continuous closed
  map `q : X → Y` of paracompact Hausdorff spaces that is onto, with `q⁻¹(B) = A` and injective on
  `X − A`, induces bijections `Ȟⁱ(Y, B; M) → Ȟⁱ(X, A; M)`.
* `TopComb.Cech.bijective_cohomologyInMap_of_isClosedMap`: the same for a closed map `f : X → Y`
  with `f(X) ⊆ A ⊆ f(X) ∪ B` and the group `Ȟⁱ_Y(A, B; M)` of a pair in `Y`.
* `TopComb.Cech.IsLerayHirschIn.of_model`: let `f : E' → E` over `g : Z' → Z` be closed maps that
  are injective away from the parts over `K₂`, with `g(Z') ⊆ K₁ ⊆ g(Z') ∪ K₂`. If the Leray–Hirsch
  map of `(p' : E' → Z', f^*θ)` is bijective for `g⁻¹K₂`, then the Leray–Hirsch map of `(p, θ)` is
  bijective for the pair `(K₁, K₂)`. In the proof of Bredon, *Introduction to Compact
  Transformation Groups*, Theorem VII.1.4 (p. 372), this replaces a space with a cell attached by
  the cell.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set DirectSum TensorProduct Topology

universe u v w

namespace TopComb.Cech

section StrongExcision

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (i : ℕ) {q : X → Y} (hq : Continuous q) (hqc : IsClosedMap q)
  (hsurj : Function.Surjective q) {A : Set X} {B : Set Y} (hAB : q ⁻¹' B = A) (hinj : InjOn q Aᶜ)

include hqc hsurj hAB in
/-- **Images of neighbourhoods** under a closed map: for a closed neighbourhood `N` of
`A = q⁻¹(B)`, `q(N)` is a closed neighbourhood of `B`. -/
theorem image_mem_nhdsSet_of_isClosedMap {N : Set X} (hN : IsClosed N) (hNA : N ∈ 𝓝ˢ A) :
    IsClosed (q '' N) ∧ q '' N ∈ 𝓝ˢ B := by
  refine ⟨hqc N hN, ?_⟩
  have hc : IsClosed (q '' (interior N)ᶜ) := hqc _ isOpen_interior.isClosed_compl
  refine Filter.mem_of_superset (hc.isOpen_compl.mem_nhdsSet.2 fun b hb ⟨x, hx, hxb⟩ => ?_)
    fun y hy => ?_
  · have hxA : x ∈ A := hAB ▸ (show q x ∈ B from hxb ▸ hb)
    exact hx (subset_interior_iff_mem_nhdsSet.2 hNA hxA)
  · obtain ⟨x, rfl⟩ := hsurj y
    by_cases hx : x ∈ interior N
    · exact ⟨x, interior_subset hx, rfl⟩
    · exact absurd ⟨x, hx, rfl⟩ hy

variable [ParacompactSpace X] [T2Space X] [ParacompactSpace Y] [T2Space Y]

include hq hqc hsurj hAB hinj in
/-- **The excision step**: for a closed neighbourhood `N` of `A`, the map
`Ȟⁱ(Y, q(N); M) → Ȟⁱ(X, N; M)` is bijective: `q` embeds the closed set `X − int N`. -/
theorem bijective_cohomologyMap_image_of_isClosedMap {N : Set X} (hN : IsClosed N)
    (hNA : N ∈ 𝓝ˢ A) :
    Function.Bijective (cohomologyMap .rel M i hq (punit_equivariant q)
      (subset_preimage_image q N)).hom := by
  have hAN : A ⊆ interior N := subset_interior_iff_mem_nhdsSet.2 hNA
  have hNim := image_mem_nhdsSet_of_isClosedMap hqc hsurj hAB hN hNA
  set T : Set X := (interior N)ᶜ
  have hT : IsClosed T := isOpen_interior.isClosed_compl
  have hTA : T ⊆ Aᶜ := fun x hx hxA => hx (hAN hxA)
  have hι : IsClosedEmbedding (Subtype.val : T → X) := hT.isClosedEmbedding_subtypeVal
  have hι' : IsClosedEmbedding (fun t : T => q t) :=
    .of_continuous_injective_isClosedMap (hq.comp continuous_subtype_val)
      (fun s t h => Subtype.ext (hinj (hTA s.2) (hTA t.2) h)) (hqc.comp hι.isClosedMap)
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

include hq hqc hsurj hAB hinj in
/-- **Strong excision** (relative homeomorphisms of paracompact pairs): let `X`, `Y` be paracompact
Hausdorff spaces and `q : X → Y` a continuous closed map onto `Y` with `q⁻¹(B) = A` that is
injective on `X − A`. Then `q^* : Ȟⁱ(Y, B; M) → Ȟⁱ(X, A; M)` is bijective. -/
theorem bijective_cohomologyMap_of_isClosedMap :
    Function.Bijective (cohomologyMap .rel M i hq (punit_equivariant q) hAB.ge).hom := by
  have hexc := fun {N : Set X} (hN : IsClosed N) (hNA : N ∈ 𝓝ˢ A) =>
    bijective_cohomologyMap_image_of_isClosedMap M i hq hqc hsurj hAB hinj hN hNA
  have hnb := fun {N : Set X} (hN : IsClosed N) (hNA : N ∈ 𝓝ˢ A) =>
    image_mem_nhdsSet_of_isClosedMap hqc hsurj hAB hN hNA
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

end StrongExcision

section InSpace

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [ParacompactSpace X] [T2Space X]
  [ParacompactSpace Y] [T2Space Y] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (i : ℕ)

/-- **Strong excision for the groups of a pair in a space**: a continuous closed map `f : X → Y` of
paracompact Hausdorff spaces with `f(X) ⊆ A ⊆ f(X) ∪ B` for a closed set `B ⊆ A`, injective off
`f⁻¹B`, induces a bijection `Ȟⁱ_Y(A, B; M) → Ȟⁱ_X(X, f⁻¹B; M)`. -/
theorem bijective_cohomologyInMap_of_isClosedMap {f : X → Y} (hf : Continuous f)
    (hfc : IsClosedMap f) {A B : Set Y} (hB : IsClosed B) (hBA : B ⊆ A) (hfA : range f ⊆ A)
    (hAf : A ⊆ range f ∪ B) {B' : Set X} (hB' : f ⁻¹' B = B') (hinj : InjOn f B'ᶜ) :
    Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M i hf (punit_equivariant _)
      (subset_univ B') hBA (fun y _ => hfA (mem_range_self y)) hB'.ge).hom := by
  have hr : IsClosedEmbedding (Subtype.val : range f → Y) :=
    hfc.isClosed_range.isClosedEmbedding_subtypeVal
  have := hr.paracompactSpace
  let q : X → range f := rangeFactorization f
  have hq : Continuous q := hf.subtype_mk _
  have hqc : IsClosedMap q := fun C hC => by
    rw [hr.isClosed_iff_image_isClosed, ← image_comp]
    exact hfc C hC
  have hqB : q ⁻¹' (Subtype.val ⁻¹' B) = B' := hB'
  have e := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := i)
    (f := q) (g := Subtype.val) (h := f) hq (punit_equivariant _) continuous_subtype_val
    (punit_equivariant _) hf (punit_equivariant _) (fun _ => rfl)
    (subset_univ B') (subset_univ (Subtype.val ⁻¹' B)) hBA (fun _ _ => trivial) hqB.ge
    (fun y _ => hfA y.2) subset_rfl (fun y _ => hfA (mem_range_self y)) hB'.ge
  rw [e, ModuleCat.hom_comp, LinearMap.coe_comp]
  refine Function.Bijective.comp ?_ (bijective_cohomologyInMap_of_isClosedEmbedding_of_subset M i
    hr hB hBA (by rwa [Subtype.range_coe]) (by rwa [Subtype.range_coe]) rfl)
  have h₁ := bijective_cohomologyMap_of_isClosedMap M i hq hqc rangeFactorization_surjective hqB
    fun x hx y hy h => hinj hx hy (congrArg Subtype.val h)
  have h₂ := cohomologyMap_comp_cohomologyToIn (k := .rel) (M := M) (n := i) hq
    (punit_equivariant _) (hBA := subset_univ B') (hBA' := subset_univ (Subtype.val ⁻¹' B))
    (fun _ _ => trivial) hqB.ge
  have t₁ := (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_cohomologyToIn_univ PUnit.{1} .rel M i B')
  have t₂ := (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_cohomologyToIn_univ PUnit.{1} .rel M i (Subtype.val ⁻¹' B : Set (range f)))
  refine (Function.Bijective.of_comp_iff _ t₂).1 ?_
  have h₃ := congrArg (fun φ => ⇑(ModuleCat.Hom.hom φ)) h₂
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp] at h₃
  exact h₃ ▸ t₁.comp h₁

end InSpace

section Model

variable {R : Type v} [CommRing R] {E Z E' Z' : Type u} [TopologicalSpace E] [TopologicalSpace Z]
  [TopologicalSpace E'] [TopologicalSpace Z'] [ParacompactSpace E] [T2Space E]
  {p : E → Z} (hp : Continuous p) {S : Set E} (hS : IsClosed S) {H : ℕ → Type w}
  [∀ j, AddCommGroup (H j)] [∀ j, Module R (H j)] (θ : ∀ j, H j →ₗ[R] RelCohomology R E S j)
  {K₁ K₂ : Set Z} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (hK : K₂ ⊆ K₁)
  {p' : E' → Z'} {hp' : Continuous p'} {S' : Set E'} {θ' : ∀ j, H j →ₗ[R] RelCohomology R E' S' j}

/-- **The products and the maps to a local model**: `f^*(p^*x ∪ θ(h)) = p'^*y ∪ θ'(h)` if `y` is
the restriction of `x`, in the groups of the pairs `(E', S' ∪ p'⁻¹K')` and `(Z', K')`. -/
theorem cohomologyInMap_lhCupIn {K' : Set Z'} {g : Z' → Z}
    (hg : Continuous g) {f : E' → E} (hf : Continuous f)
    (hpf : ∀ x, p (f x) = g (p' x)) (hgK₁ : range g ⊆ K₁) (hgK₂ : g ⁻¹' K₂ = K')
    (hfK₁ : ∀ x, f x ∈ S ∪ p ⁻¹' K₁) (hfK₂ : f ⁻¹' (S ∪ p ⁻¹' K₂) = S' ∪ p' ⁻¹' K')
    (hfS : f ⁻¹' S = S')
    (hθ : ∀ j h, (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) j hf (punit_equivariant _)
      hfS.ge).hom (θ j h) = θ' j h) (i j : ℕ) (h : H j) (x : RelCohomologyIn R Z hK i)
    (y : RelCohomology R Z' K' i)
    (hxy : (cohomologyToIn PUnit.{1} .rel (subset_univ K') (Smith.fieldCoeff.{v, u} R) i).hom y =
      (cohomologyInMap .rel (Smith.fieldCoeff.{v, u} R) i hg (punit_equivariant _)
        (subset_univ K') hK (fun z _ => hgK₁ (mem_range_self z)) hgK₂.ge).hom x) :
    (cohomologyInMap .rel (Smith.fieldCoeff.{v, u} R) (i + j) hf (punit_equivariant _)
        (subset_univ (S' ∪ p' ⁻¹' K')) (union_subset_union_right S (preimage_mono hK))
        (fun x _ => hfK₁ x) hfK₂.ge).hom (lhCupIn hp hS θ hK₁ hK₂ hK i j x h) =
      (cohomologyToIn PUnit.{1} .rel (subset_univ (S' ∪ p' ⁻¹' K')) (Smith.fieldCoeff.{v, u} R)
        (i + j)).hom (lhCup hp' θ' K' i j y h) := by
  have hpK : ∀ x', f x' ∈ p ⁻¹' K₁ := fun x' => by
    rw [mem_preimage, hpf]
    exact hgK₁ (mem_range_self _)
  have hB₂ : p' ⁻¹' K' ⊆ f ⁻¹' (p ⁻¹' K₂) := fun x' hx => by
    rw [← hgK₂] at hx
    show p (f x') ∈ K₂
    rw [hpf]
    exact hx
  have hB₃ : S' ∪ p' ⁻¹' K' ⊆ f ⁻¹' unionTrace S (p ⁻¹' K₁) (p ⁻¹' K₂) := by
    rintro x' (hx | hx)
    · exact Or.inl ⟨hfS.ge hx, hpK x'⟩
    · exact Or.inr (hB₂ hx)
  have e₁ := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel)
    (M := Smith.fieldCoeff.{v, u} R) (n := i + j)
    (f := f) (g := id) (h := f) hf (punit_equivariant _) continuous_id
    (punit_equivariant _) hf (punit_equivariant _) (fun _ => rfl)
    (subset_univ (S' ∪ p' ⁻¹' K')) (unionTrace_subset (preimage_mono (f := p) hK))
    (union_subset_union_right S (preimage_mono (f := p) hK))
    (fun x' _ => hpK x') hB₃ subset_union_right unionTrace_subset_union
    (fun x' _ => hfK₁ x') hfK₂.ge
  have e₂ := unionExcision_cupInUnion (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R)) hS
    (hK₁.preimage hp) (hK₂.preimage hp) (preimage_mono (f := p) hK) (Nat.add_comm j i) (θ j h)
    ((cohomologyInMap .rel (Smith.fieldCoeff.{v, u} R) i hp (punit_equivariant _)
      (preimage_mono (f := p) hK) hK subset_rfl subset_rfl).hom x)
  rw [unionExcision] at e₂
  have e₃ := cohomologyInMap_cupInLeft (G := PUnit.{1}) (f := f)
    (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R))
    hf (punit_equivariant _) (unionTrace_subset_union)
    (subset_rfl : S' ∪ p' ⁻¹' K' ⊆ _) (preimage_mono (f := p) hK)
    (unionTrace_subset (preimage_mono (f := p) hK)) subset_rfl (subset_univ (p' ⁻¹' K'))
    (subset_univ (S' ∪ p' ⁻¹' K')) subset_rfl hfS.ge (fun x' _ => hpK x') hB₂
    (fun x' _ => hpK x') hB₃ (Nat.add_comm j i) (θ j h)
    ((cohomologyInMap .rel (Smith.fieldCoeff.{v, u} R) i hp (punit_equivariant _)
      (preimage_mono (f := p) hK) hK subset_rfl subset_rfl).hom x)
  have e₄ := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel)
    (M := Smith.fieldCoeff.{v, u} R) (n := i)
    (f := f) (g := p) (h := p ∘ f) hf (punit_equivariant _) hp
    (punit_equivariant _) (hp.comp hf) (punit_equivariant _) (fun _ => rfl)
    (subset_univ (p' ⁻¹' K')) (preimage_mono (f := p) hK) hK (fun x' _ => hpK x') hB₂
    subset_rfl subset_rfl (fun x' _ => hpK x') hB₂
  have e₅ := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel)
    (M := Smith.fieldCoeff.{v, u} R) (n := i)
    (f := p') (g := g) (h := p ∘ f) hp' (punit_equivariant _) hg
    (punit_equivariant _) (hp.comp hf) (punit_equivariant _) (fun x' => (hpf x').symm)
    (subset_univ (p' ⁻¹' K')) (subset_univ K') hK (fun _ _ => trivial) (fun _ h => h)
    (fun z _ => hgK₁ (mem_range_self z)) hgK₂.ge (fun x' _ => hpK x') hB₂
  have e₆ := cohomologyMap_comp_cohomologyToIn (k := .rel) (M := Smith.fieldCoeff.{v, u} R)
    (n := i) hp' (punit_equivariant _) (hBA := subset_univ (p' ⁻¹' K')) (hBA' := subset_univ K')
    (fun _ _ => trivial) (subset_rfl : p' ⁻¹' K' ⊆ _)
  have e₇ := cohomologyToIn_cup' (G := PUnit.{1})
    (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R))
    (subset_rfl : S' ∪ p' ⁻¹' K' ⊆ _) (subset_univ (p' ⁻¹' K'))
    (subset_univ (S' ∪ p' ⁻¹' K')) subset_rfl (Nat.add_comm j i) (θ' j h)
    ((cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) i hp' (punit_equivariant _)
      (subset_rfl : p' ⁻¹' K' ⊆ _)).hom y)
  have e₄₅ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e₄.symm.trans e₅)) x
  have e₆' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e₆) y
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₄₅ e₆'
  rw [lhCupIn_apply, map_smul, e₁, ModuleCat.hom_comp, LinearMap.comp_apply, e₂, e₃, hθ, e₄₅,
    ← hxy, ← e₆', lhCup_apply, map_smul, e₇]

theorem bijective_rTensor {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P] {f : M →ₗ[R] N} (hf : Function.Bijective f) :
    Function.Bijective (f.rTensor P) :=
  (LinearEquiv.rTensor P (LinearEquiv.ofBijective f hf)).bijective

theorem bijective_lmap {A B : ℕ → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] {f : ∀ i, A i →ₗ[R] B i}
    (hf : ∀ i, Function.Bijective (f i)) : Function.Bijective (DirectSum.lmap f) :=
  ⟨(DirectSum.lmap_injective f).2 fun i => (hf i).1,
    (DirectSum.lmap_surjective f).2 fun i => (hf i).2⟩

variable [ParacompactSpace Z] [T2Space Z] [ParacompactSpace E'] [T2Space E'] [ParacompactSpace Z']
  [T2Space Z']

/-- **Local models of the Leray–Hirsch map**: let `g : Z' → Z` and `f : E' → E` be continuous
closed maps with `p ∘ f = g ∘ p'`, `f(E') = p⁻¹(g(Z'))`, `f⁻¹S = S'`, `f^*θ = θ'`, both injective
off the parts over `K₂`, and `g(Z') ⊆ K₁ ⊆ g(Z') ∪ K₂`. If the Leray–Hirsch map of `(p', S', θ')`
is bijective for `K' = g⁻¹K₂`, then that of `(p, S, θ)` is bijective for `(K₁, K₂)`. -/
theorem IsLerayHirschIn.of_model {K' : Set Z'} (h' : IsLerayHirsch hp' θ' K') {g : Z' → Z}
    (hg : Continuous g) (hgc : IsClosedMap g) {f : E' → E} (hf : Continuous f)
    (hfc : IsClosedMap f) (hpf : ∀ x, p (f x) = g (p' x)) (hgK₁ : range g ⊆ K₁)
    (hK₁g : K₁ ⊆ range g ∪ K₂) (hgK₂ : g ⁻¹' K₂ = K') (hfr : p ⁻¹' range g ⊆ range f)
    (hfS : f ⁻¹' S = S') (hgi : InjOn g K'ᶜ) (hfi : InjOn f (p' ⁻¹' K')ᶜ)
    (hθ : ∀ j h, (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) j hf (punit_equivariant _)
      hfS.ge).hom (θ j h) = θ' j h) :
    IsLerayHirschIn hp hS θ hK₁ hK₂ hK := by
  have hKE : S ∪ p ⁻¹' K₂ ⊆ S ∪ p ⁻¹' K₁ := union_subset_union_right S (preimage_mono hK)
  have hfK₂ : f ⁻¹' (S ∪ p ⁻¹' K₂) = S' ∪ p' ⁻¹' K' := by
    ext x
    simp only [mem_preimage, mem_union, hpf, ← hgK₂, ← hfS]
  have hfK₁ : ∀ x, f x ∈ S ∪ p ⁻¹' K₁ := fun x => Or.inr (by
    rw [mem_preimage, hpf]
    exact hgK₁ (mem_range_self _))
  have hβZ := fun i => bijective_cohomologyInMap_of_isClosedMap (Smith.fieldCoeff.{v, u} R) i hg
    hgc hK₂ hK hgK₁ hK₁g hgK₂ hgi
  have hβE := fun i => bijective_cohomologyInMap_of_isClosedMap (Smith.fieldCoeff.{v, u} R) i hf
    hfc (hS.union (hK₂.preimage hp)) hKE (by rintro _ ⟨x, rfl⟩; exact hfK₁ x) (by
      rintro x (hx | hx)
      · exact Or.inr (Or.inl hx)
      · rcases hK₁g hx with hx' | hx'
        · exact Or.inl (hfr hx')
        · exact Or.inr (Or.inr hx')) hfK₂
        (hfi.mono (compl_subset_compl.2 subset_union_right))
  have tZ := fun i => (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_cohomologyToIn_univ PUnit.{1} .rel (Smith.fieldCoeff.{v, u} R) i K')
  have tE := fun i => (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_cohomologyToIn_univ PUnit.{1} .rel (Smith.fieldCoeff.{v, u} R) i (S' ∪ p' ⁻¹' K'))
  -- the isomorphism of the groups of the base
  let e : ∀ i, RelCohomology R Z' K' i ≃ₗ[R] RelCohomologyIn R Z hK i := fun i =>
    (LinearEquiv.ofBijective _ (tZ i)).trans (LinearEquiv.ofBijective _ (hβZ i)).symm
  have he : ∀ i y, (cohomologyToIn PUnit.{1} .rel (subset_univ K') (Smith.fieldCoeff.{v, u} R)
      i).hom y = (cohomologyInMap .rel (Smith.fieldCoeff.{v, u} R) i hg (punit_equivariant _)
        (subset_univ K') hK (fun z _ => hgK₁ (mem_range_self z)) hgK₂.ge).hom (e i y) :=
    fun i y => ((LinearEquiv.ofBijective _ (hβZ i)).apply_symm_apply _).symm
  have key : DirectSum.lmap (fun i => (cohomologyInMap .rel (Smith.fieldCoeff.{v, u} R) i hf
        (punit_equivariant _) (subset_univ (S' ∪ p' ⁻¹' K')) hKE (fun x _ => hfK₁ x)
        hfK₂.ge).hom) ∘ₗ lhMapIn hp hS θ hK₁ hK₂ hK ∘ₗ
        (DirectSum.lmap fun i => (e i).toLinearMap).rTensor (⨁ j, H j) =
      totalToIn (subset_univ (S' ∪ p' ⁻¹' K')) ∘ₗ lhMap hp' θ' K' := by
    refine tensor_total_ext fun i j y h => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      DirectSum.lmap_lof, lhMapIn, totalPairing_lof, lhMap, totalPairing_lof, DirectSum.lmap_lof,
      DirectSum.lmap_lof]
    exact congrArg _ (cohomologyInMap_lhCupIn hp hS θ hK₁ hK₂ hK hg hf hpf hgK₁ hgK₂ hfK₁ hfK₂ hfS
      hθ i j h _ y (he i y))
  have h₁ : Function.Bijective (totalToIn (R := R) (subset_univ (S' ∪ p' ⁻¹' K')) ∘ₗ
      lhMap hp' θ' K') := by
    rw [LinearMap.coe_comp]
    exact (bijective_lmap tE).comp h'
  rw [← key, LinearMap.coe_comp, LinearMap.coe_comp,
    Function.Bijective.of_comp_iff' (bijective_lmap hβE),
    Function.Bijective.of_comp_iff _ (bijective_rTensor (bijective_lmap fun i => (e i).bijective))]
    at h₁
  exact h₁

end Model

end TopComb.Cech
