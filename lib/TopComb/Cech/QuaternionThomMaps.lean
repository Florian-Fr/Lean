module

public import TopComb.Cech.ThomIsomorphism

/-!
# Thom maps of even degree and the sequences of triples

Let `p : E → Z` be a map of paracompact Hausdorff spaces, `S ⊆ E` closed and
`u ∈ Ȟᵈ(E, S; R)` a class of even degree `d > 0` with coefficients in a commutative ring `R`. For
a closed set `K ⊆ Z` and an `R`-module `M` the **Thom map** is

`Φ_K : Ȟⁱ(Z, K; M) → Ȟᵈ⁺ⁱ(E, S ∪ p⁻¹K; M)`, `a ↦ u ∪ p^*a` (`Cech.EvenThom.thomMap`).

This is the version for all even degrees of `Cech/ThomMaps.lean`, which treats `d = 2` (the
connecting maps commute with the Thom maps up to the sign `(−1)ᵈ = 1`). The degree `d = 4` is used
for the `4`-disk bundles of the actions of the unit quaternions (Bredon, *Introduction to Compact
Transformation Groups*, Exercise III.12 (p. 169)).

* `Cech.EvenThom.IsThom`: the **Thom property** of a closed `K ⊆ Z`: every `Φ_K` is bijective and
  `Ȟʲ(E, S ∪ p⁻¹K) = 0` for `j < d`; `Cech.EvenThom.IsThomIn`: the same for a pair `K₂ ⊆ K₁`.
* `Cech.EvenThom.IsThom.of_isThomIn_left`, `Cech.EvenThom.IsThom.of_isThomIn_right`: the five
  lemma along the sequences of the triples.
* `Cech.EvenThom.IsThomIn.of_isThom`: the Thom property is local over the base, by excision.
* `Cech.EvenThom.isThom_univ`: the Thom property holds for `K = Z`.
* `Cech.EvenThom.isThom_iff_two`: for `d = 2` it is the property of `Cech/ThomMaps.lean`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits Topology

namespace TopComb.Cech.EvenThom

universe u v

variable {E Z : Type u} [TopologicalSpace E] [TopologicalSpace Z] {p : E → Z} (hp : Continuous p)
  {S : Set E} (hS : IsClosed S) {R : Type v} [CommRing R] {d : ℕ} (hd : Even d) (hd0 : 0 < d)
  (u : cohomology PUnit.{1} E S (Smith.fieldCoeff.{v, u} R) d) (M : ModuleCat.{max u v} R)

section Maps

/-- **The Thom map** `Φ_K : Ȟⁱ(Z, K; M) → Ȟᵈ⁺ⁱ(E, S ∪ p⁻¹K; M)`, `a ↦ u ∪ p^*a`. -/
def thomMap (K : Set Z) (i : ℕ) :
    cohomology PUnit.{1} Z K M i →ₗ[R] cohomology PUnit.{1} E (S ∪ p ⁻¹' K) M (d + i) :=
  (cup (Smith.smulPairing R M) (subset_rfl : S ∪ p ⁻¹' K ⊆ S ∪ p ⁻¹' K) (Eq.refl (d + i))
    u).comp (cohomologyMap .rel M i hp (punit_equivariant _) (subset_rfl : p ⁻¹' K ⊆ _)).hom

theorem thomMap_apply (K : Set Z) (i : ℕ) (a : cohomology PUnit.{1} Z K M i) :
    thomMap hp u M K i a = cup (Smith.smulPairing R M)
      (subset_rfl : S ∪ p ⁻¹' K ⊆ S ∪ p ⁻¹' K) (Eq.refl (d + i)) u
      ((cohomologyMap .rel M i hp (punit_equivariant _) (subset_rfl : p ⁻¹' K ⊆ _)).hom a) :=
  rfl

variable {K₁ K₂ : Set Z} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (hK : K₂ ⊆ K₁)
  [ParacompactSpace E] [T2Space E]

/-- **The Thom map of a pair in the base**:
`Ψ : Ȟⁱ_Z(K₁, K₂; M) → Ȟᵈ⁺ⁱ_E(S ∪ p⁻¹K₁, S ∪ p⁻¹K₂; M)`, `x ↦ u ∪ p^*x`. -/
def thomMapIn (i : ℕ) :
    cohomologyIn PUnit.{1} Z hK M i →ₗ[R]
      cohomologyIn PUnit.{1} E (union_subset_union_right S (preimage_mono (f := p) hK)) M (d + i) :=
  (cupInUnion (Smith.smulPairing R M) hS (hK₁.preimage hp) (hK₂.preimage hp)
    (preimage_mono (f := p) hK) (Eq.refl (d + i)) u).comp
    (cohomologyInMap .rel M i hp (punit_equivariant _) (preimage_mono (f := p) hK) hK subset_rfl
      subset_rfl).hom

theorem thomMapIn_apply (i : ℕ) (x : cohomologyIn PUnit.{1} Z hK M i) :
    thomMapIn hp hS u M hK₁ hK₂ hK i x = cupInUnion (Smith.smulPairing R M) hS (hK₁.preimage hp)
      (hK₂.preimage hp) (preimage_mono (f := p) hK) (Eq.refl (d + i)) u
      ((cohomologyInMap .rel M i hp (punit_equivariant _) (preimage_mono (f := p) hK) hK subset_rfl
        subset_rfl).hom x) :=
  rfl

omit [ParacompactSpace E] [T2Space E] in
/-- **The Thom maps commute with the restrictions** `j^* : Ȟ(Z, K₁) → Ȟ(Z, K₂)`. -/
theorem thomMap_cohomologyMapOfSubset (i : ℕ) (a : cohomology PUnit.{1} Z K₁ M i) :
    (cohomologyMapOfSubset PUnit.{1} .rel (union_subset_union_right S (preimage_mono (f := p) hK)) M
        (d + i)).hom (thomMap hp u M K₁ i a) =
      thomMap hp u M K₂ i ((cohomologyMapOfSubset PUnit.{1} .rel hK M i).hom a) := by
  rw [thomMap_apply, thomMap_apply, cohomologyMapOfSubset_cup _ _
    (subset_rfl : S ∪ p ⁻¹' K₂ ⊆ _) (subset_refl S) (preimage_mono (f := p) hK),
    cohomologyMapOfSubset_refl]
  congr 1
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_comp_cohomologyMapOfSubset (k := .rel) (M := M) (n := i)
      (hBA := preimage_mono (f := p) hK) (hBA' := hK) hp (punit_equivariant _)
      (subset_rfl : p ⁻¹' K₁ ⊆ _) (subset_rfl : p ⁻¹' K₂ ⊆ _))) a

/-- **The Thom maps commute with `i^* : Ȟ(Z, K₂) → Ȟ_Z(K₁, K₂)`.** -/
theorem cohomologyToIn_thomMap (i : ℕ) (a : cohomology PUnit.{1} Z K₂ M i) :
    (cohomologyToIn PUnit.{1} .rel (union_subset_union_right S (preimage_mono (f := p) hK)) M
        (d + i)).hom (thomMap hp u M K₂ i a) =
      thomMapIn hp hS u M hK₁ hK₂ hK i ((cohomologyToIn PUnit.{1} .rel hK M i).hom a) := by
  rw [thomMap_apply, thomMapIn_apply,
    cohomologyToIn_cupInUnion _ hS (hK₁.preimage hp) (hK₂.preimage hp)]
  congr 1
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_comp_cohomologyToIn (k := .rel) (M := M) (n := i)
      (hBA := preimage_mono (f := p) hK) (hBA' := hK) hp (punit_equivariant _)
      (subset_rfl : p ⁻¹' K₁ ⊆ _) (subset_rfl : p ⁻¹' K₂ ⊆ _))) a

include hd in
/-- **The Thom maps commute with the connecting maps** of the triples. -/
theorem cohomologyInConnecting_thomMapIn (i : ℕ) (x : cohomologyIn PUnit.{1} Z hK M i) :
    (cohomologyInConnecting PUnit.{1} .rel
        (union_subset_union_right S (preimage_mono (f := p) hK)) M (d + i)).hom
        (thomMapIn hp hS u M hK₁ hK₂ hK i x) =
      thomMap hp u M K₁ (i + 1) ((cohomologyInConnecting PUnit.{1} .rel hK M i).hom x) := by
  rw [thomMapIn_apply, cohomologyInConnecting_cupInUnion _ hS (hK₁.preimage hp)
    (hK₂.preimage hp) _ (Eq.refl (d + i)) (by omega : d + (i + 1) = d + i + 1), thomMap_apply]
  rw [hd.neg_one_pow, one_smul]
  congr 1
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyInMap_comp_cohomologyInConnecting (k := .rel) (M := M) (n := i)
      (hBA := preimage_mono (f := p) hK) (hBA' := hK) hp (punit_equivariant _)
      (subset_rfl : p ⁻¹' K₁ ⊆ _) (subset_rfl : p ⁻¹' K₂ ⊆ _))) x

end Maps

section Steps

/-- **The Thom property of a closed set `K` of the base**: for every `R`-module `M` the Thom maps
`Ȟⁱ(Z, K; M) → Ȟᵈ⁺ⁱ(E, S ∪ p⁻¹K; M)` are bijective and `Ȟʲ(E, S ∪ p⁻¹K)` vanishes for
`j < d`. -/
def IsThom (K : Set Z) : Prop :=
  ∀ M : ModuleCat.{max u v} R, (∀ i, Function.Bijective (thomMap hp u M K i)) ∧
    ∀ j < d, Subsingleton (cohomology PUnit.{1} E (S ∪ p ⁻¹' K) M j)

variable [ParacompactSpace E] [T2Space E] {K₁ K₂ : Set Z} (hK₁ : IsClosed K₁)
  (hK₂ : IsClosed K₂) (hK : K₂ ⊆ K₁)

/-- **The Thom property of a pair `(K₁, K₂)` in the base**: the Thom maps
`Ȟⁱ_Z(K₁, K₂; M) → Ȟᵈ⁺ⁱ_E(S ∪ p⁻¹K₁, S ∪ p⁻¹K₂; M)` are bijective and the groups of degrees
`j < d` of the pair `(S ∪ p⁻¹K₁, S ∪ p⁻¹K₂)` vanish. -/
def IsThomIn : Prop :=
  ∀ M : ModuleCat.{max u v} R, (∀ i, Function.Bijective (thomMapIn hp hS u M hK₁ hK₂ hK i)) ∧
    ∀ j < d, Subsingleton (cohomologyIn PUnit.{1} E
      (union_subset_union_right S (preimage_mono (f := p) hK)) M j)

include hd hd0 in
/-- **The Thom property passes from `K₁` to `K₂`** along the exact sequences of the triples
`(Z, K₁, K₂)` and `(E, S ∪ p⁻¹K₁, S ∪ p⁻¹K₂)`, by the five lemma. -/
theorem IsThom.of_isThomIn_left (h₁ : IsThom hp u K₁) (h : IsThomIn hp hS u hK₁ hK₂ hK) :
    IsThom hp u K₂ := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  intro M
  obtain ⟨hΦ, h0⟩ := h₁ M
  obtain ⟨hΨ, k0⟩ := h M
  have hKE := union_subset_union_right S (preimage_mono (f := p) hK)
  have ejt := fun i => exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel hK M i
  have etd := fun i => exact_cohomologyToIn_connecting PUnit.{1} .rel hK M i
  have edj := fun i => exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel hK M i
  have ejtE := fun i => exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel
    (union_subset_union_right S (preimage_mono (f := p) hK)) M i
  have etdE := fun i => exact_cohomologyToIn_connecting PUnit.{1} .rel
    (union_subset_union_right S (preimage_mono (f := p) hK)) M i
  have edjE := fun i => exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel
    (union_subset_union_right S (preimage_mono (f := p) hK)) M i
  have hsurj : ∀ i, Function.Surjective (thomMap hp u M K₂ i) := fun i =>
    LinearMap.surjective_of_surjective_of_surjective_of_injective _ _ _ _ _ _ _ _ _ _
      (LinearMap.ext fun a => thomMap_cohomologyMapOfSubset hp u M hK i a)
      (LinearMap.ext fun a => cohomologyToIn_thomMap hp hS u M hK₁ hK₂ hK i a)
      (LinearMap.ext fun a => cohomologyInConnecting_thomMapIn hp hS hd u M hK₁ hK₂ hK i a)
      (etd i) (ejtE (e + 1 + i)) (etdE (e + 1 + i)) (hΦ i).2 (hΨ i).2
      (hΦ (i + 1)).1
  refine ⟨fun i => ⟨?_, hsurj i⟩, fun j hj => ?_⟩
  · cases i with
    | succ m =>
      exact LinearMap.injective_of_surjective_of_injective_of_injective _ _ _ _ _ _ _ _ _ _
        (LinearMap.ext fun a => cohomologyInConnecting_thomMapIn hp hS hd u M hK₁ hK₂ hK m a)
        (LinearMap.ext fun a => thomMap_cohomologyMapOfSubset hp u M hK (m + 1) a)
        (LinearMap.ext fun a => cohomologyToIn_thomMap hp hS u M hK₁ hK₂ hK (m + 1) a)
        (edj m) (ejt (m + 1)) (edjE (e + 1 + m)) (hΨ m).2
        (hΦ (m + 1)).1 (hΨ (m + 1)).1
    | zero =>
      refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      have hta : (cohomologyToIn PUnit.{1} .rel hK M 0).hom a = 0 := by
        apply (hΨ 0).1
        rw [← cohomologyToIn_thomMap, ha, map_zero, map_zero]
      obtain ⟨b, rfl⟩ := (ejt 0 a).1 hta
      have hb : thomMap hp u M K₁ 0 b = 0 := by
        obtain ⟨w, hw⟩ := (edjE e (thomMap hp u M K₁ 0 b)).1
          ((thomMap_cohomologyMapOfSubset hp u M hK 0 b).trans ha)
        have := k0 e e.lt_succ_self
        rw [← hw, eq_zero_of_subsingleton w, map_zero]
      rw [(injective_iff_map_eq_zero _).1 (hΦ 0).1 b hb, map_zero]
  · have := h0 j hj
    have := k0 j hj
    have key : ∀ y : cohomology PUnit.{1} E (S ∪ p ⁻¹' K₂) M j, y = 0 := fun y => by
      obtain ⟨x, rfl⟩ := (ejtE j y).1 (eq_zero_of_subsingleton _)
      rw [eq_zero_of_subsingleton x, map_zero]
    exact ⟨fun y y' => (key y).trans (key y').symm⟩

include hd hd0 in
/-- **The Thom property passes from `K₂` to `K₁`** along the exact sequences of the triples
`(Z, K₁, K₂)` and `(E, S ∪ p⁻¹K₁, S ∪ p⁻¹K₂)`, by the five lemma. -/
theorem IsThom.of_isThomIn_right (h₂ : IsThom hp u K₂) (h : IsThomIn hp hS u hK₁ hK₂ hK) :
    IsThom hp u K₁ := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  intro M
  obtain ⟨hΦ, h0⟩ := h₂ M
  obtain ⟨hΨ, k0⟩ := h M
  have ejt := fun i => exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel hK M i
  have etd := fun i => exact_cohomologyToIn_connecting PUnit.{1} .rel hK M i
  have edj := fun i => exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel hK M i
  have ejtE := fun i => exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel
    (union_subset_union_right S (preimage_mono (f := p) hK)) M i
  have etdE := fun i => exact_cohomologyToIn_connecting PUnit.{1} .rel
    (union_subset_union_right S (preimage_mono (f := p) hK)) M i
  have edjE := fun i => exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel
    (union_subset_union_right S (preimage_mono (f := p) hK)) M i
  refine ⟨fun i => ⟨?_, ?_⟩, fun j hj => ?_⟩
  · cases i with
    | succ m =>
      exact LinearMap.injective_of_surjective_of_injective_of_injective _ _ _ _ _ _ _ _ _ _
        (LinearMap.ext fun a => cohomologyToIn_thomMap hp hS u M hK₁ hK₂ hK m a)
        (LinearMap.ext fun a => cohomologyInConnecting_thomMapIn hp hS hd u M hK₁ hK₂ hK m a)
        (LinearMap.ext fun a => thomMap_cohomologyMapOfSubset hp u M hK (m + 1) a)
        (etd m) (edj m) (etdE (e + 1 + m)) (hΦ m).2 (hΨ m).1
        (hΦ (m + 1)).1
    | zero =>
      refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      apply injective_cohomologyMapOfSubset_zero .rel hK M
      rw [map_zero]
      apply (hΦ 0).1
      rw [← thomMap_cohomologyMapOfSubset, ha, map_zero, map_zero]
  · cases i with
    | succ m =>
      have hKE : S ∪ p ⁻¹' K₂ ⊆ S ∪ p ⁻¹' K₁ :=
        union_subset_union_right S (preimage_mono (f := p) hK)
      exact LinearMap.surjective_of_surjective_of_surjective_of_injective
        (cohomologyInConnecting PUnit.{1} .rel hK M m).hom
        (cohomologyMapOfSubset PUnit.{1} .rel hK M (m + 1)).hom
        (cohomologyToIn PUnit.{1} .rel hK M (m + 1)).hom
        (cohomologyInConnecting PUnit.{1} .rel hKE M (e + 1 + m)).hom
        (cohomologyMapOfSubset PUnit.{1} .rel hKE M (e + 1 + (m + 1))).hom
        (cohomologyToIn PUnit.{1} .rel hKE M (e + 1 + (m + 1))).hom
        (thomMapIn hp hS u M hK₁ hK₂ hK m) (thomMap hp u M K₁ (m + 1))
        (thomMap hp u M K₂ (m + 1)) (thomMapIn hp hS u M hK₁ hK₂ hK (m + 1))
        (LinearMap.ext fun a => cohomologyInConnecting_thomMapIn hp hS hd u M hK₁ hK₂ hK m a)
        (LinearMap.ext fun a => thomMap_cohomologyMapOfSubset hp u M hK (m + 1) a)
        (LinearMap.ext fun a => cohomologyToIn_thomMap hp hS u M hK₁ hK₂ hK (m + 1) a)
        (ejt (m + 1)) (edjE (e + 1 + m)) (ejtE (e + 1 + (m + 1)))
        (hΨ m).2 (hΦ (m + 1)).2 (hΨ (m + 1)).1
    | zero =>
      intro y
      obtain ⟨b, hb⟩ := (hΦ 0).2 ((cohomologyMapOfSubset PUnit.{1} .rel
        (union_subset_union_right S (preimage_mono (f := p) hK)) M (e + 1)).hom y)
      have htb : (cohomologyToIn PUnit.{1} .rel hK M 0).hom b = 0 := by
        apply (hΨ 0).1
        rw [← cohomologyToIn_thomMap, hb, map_zero]
        exact (ejtE (e + 1) _).2 ⟨y, rfl⟩
      obtain ⟨a, rfl⟩ := (ejt 0 b).1 htb
      refine ⟨a, ?_⟩
      have hz : (cohomologyMapOfSubset PUnit.{1} .rel
          (union_subset_union_right S (preimage_mono (f := p) hK)) M (e + 1)).hom
          (y - thomMap hp u M K₁ 0 a) = 0 := by
        rw [map_sub, thomMap_cohomologyMapOfSubset hp u M hK 0 a, hb, sub_self]
      obtain ⟨w, hw⟩ := (edjE e _).1 hz
      have := k0 e e.lt_succ_self
      rw [eq_zero_of_subsingleton w, map_zero] at hw
      exact (sub_eq_zero.1 hw.symm).symm
  · have := h0 j hj
    have key : ∀ y : cohomology PUnit.{1} E (S ∪ p ⁻¹' K₁) M j, y = 0 := fun y => by
      cases j with
      | zero =>
        apply injective_cohomologyMapOfSubset_zero .rel
          (union_subset_union_right S (preimage_mono (f := p) hK)) M
        rw [map_zero]
        exact eq_zero_of_subsingleton _
      | succ j =>
        have := k0 j (by omega)
        obtain ⟨x, rfl⟩ := (edjE j y).1 (eq_zero_of_subsingleton _)
        rw [eq_zero_of_subsingleton x, map_zero]
    exact ⟨fun y y' => (key y).trans (key y').symm⟩

end Steps

section Model

variable [ParacompactSpace E] [T2Space E] [ParacompactSpace Z] [T2Space Z] {K₁ K₂ : Set Z}
  (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (hK : K₂ ⊆ K₁) {E' Z' : Type u} [TopologicalSpace E']
  [TopologicalSpace Z'] {p' : E' → Z'} {hp' : Continuous p'}
  {S' : Set E'} {u' : cohomology PUnit.{1} E' S' (Smith.fieldCoeff.{v, u} R) d}

/-- **Local models of the Thom property**: let `g : Z' → Z` and `f : E' → E` be closed
embeddings with `p ∘ f = g ∘ p'`, `f(E') = p⁻¹(g(Z'))`, `f⁻¹S = S'` and `f^*u = u'`. If
`g(Z') ⊆ K₁ ⊆ g(Z') ∪ K₂` and `K' = g⁻¹K₂` has the Thom property for `(p', S', u')`, then the
pair `(K₁, K₂)` has the Thom property for `(p, S, u)`: by excision both sides of the Thom map of
the pair are those of the model. -/
theorem IsThomIn.of_isThom {K' : Set Z'} (h' : IsThom hp' u' K') {g : Z' → Z}
    (hg : IsClosedEmbedding g) {f : E' → E} (hf : IsClosedEmbedding f)
    (hpf : ∀ x, p (f x) = g (p' x)) (hgK₁ : range g ⊆ K₁) (hK₁g : K₁ ⊆ range g ∪ K₂)
    (hgK₂ : g ⁻¹' K₂ = K') (hfr : range f = p ⁻¹' range g) (hfS : f ⁻¹' S = S')
    (hu : (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) d hf.continuous (punit_equivariant _)
      hfS.ge).hom u = u') :
    IsThomIn hp hS u hK₁ hK₂ hK := by
  intro M
  obtain ⟨hΦ, h0⟩ := h' M
  have hKE : S ∪ p ⁻¹' K₂ ⊆ S ∪ p ⁻¹' K₁ := union_subset_union_right S (preimage_mono hK)
  have hfK₂ : f ⁻¹' (S ∪ p ⁻¹' K₂) = S' ∪ p' ⁻¹' K' := by
    ext x
    simp only [mem_preimage, mem_union, hpf, ← hgK₂, ← hfS]
  have hfK₁ : ∀ x, f x ∈ S ∪ p ⁻¹' K₁ := fun x => Or.inr (by
    rw [mem_preimage, hpf]
    exact hgK₁ (mem_range_self _))
  -- the restriction to the model in the base
  have hβZ := fun i => bijective_cohomologyInMap_of_isClosedEmbedding_of_subset M i hg hK₂ hK
    hgK₁ hK₁g hgK₂
  -- the restriction to the model in the total space
  have hβE := fun i => bijective_cohomologyInMap_of_isClosedEmbedding_of_subset M i hf
    (hS.union (hK₂.preimage hp)) hKE (by rintro _ ⟨x, rfl⟩; exact hfK₁ x) (by
      rintro x (hx | hx)
      · exact Or.inr (Or.inl hx)
      · rcases hK₁g hx with hx' | hx'
        · exact Or.inl (hfr ▸ hx')
        · exact Or.inr (Or.inr hx')) hfK₂
  have tZ := fun i => (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_cohomologyToIn_univ PUnit.{1} .rel M i K')
  have tE := fun i => (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_cohomologyToIn_univ PUnit.{1} .rel M i (S' ∪ p' ⁻¹' K'))
  -- the square
  have sq : ∀ i (x : cohomologyIn PUnit.{1} Z hK M i) (y : cohomology PUnit.{1} Z' K' M i),
      (cohomologyToIn PUnit.{1} .rel (subset_univ K') M i).hom y =
        (cohomologyInMap .rel M i hg.continuous (punit_equivariant _) (subset_univ K') hK
          (fun z _ => hgK₁ (mem_range_self z)) hgK₂.ge).hom x →
      (cohomologyInMap .rel M (d + i) hf.continuous (punit_equivariant _)
          (subset_univ (S' ∪ p' ⁻¹' K')) hKE (fun x _ => hfK₁ x) hfK₂.ge).hom
          (thomMapIn hp hS u M hK₁ hK₂ hK i x) =
        (cohomologyToIn PUnit.{1} .rel (subset_univ (S' ∪ p' ⁻¹' K')) M (d + i)).hom
          (thomMap hp' u' M K' i y) := by
    intro i x y hxy
    have hpK : ∀ x', f x' ∈ p ⁻¹' K₁ := fun x' => by
      rw [mem_preimage, hpf]
      exact hgK₁ (mem_range_self _)
    have hB₃ : S' ∪ p' ⁻¹' K' ⊆ f ⁻¹' unionTrace S (p ⁻¹' K₁) (p ⁻¹' K₂) := by
      rintro x' (hx | hx)
      · exact Or.inl ⟨hfS.ge hx, hpK x'⟩
      · refine Or.inr ?_
        rw [← hgK₂] at hx
        show p (f x') ∈ K₂
        rw [hpf]
        exact hx
    have e₁ := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := d + i)
      (f := f) (g := id) (h := f) hf.continuous (punit_equivariant _) continuous_id
      (punit_equivariant _) hf.continuous (punit_equivariant _) (fun _ => rfl)
      (subset_univ (S' ∪ p' ⁻¹' K')) (unionTrace_subset (preimage_mono (f := p) hK)) hKE
      (fun x' _ => hpK x') hB₃ subset_union_right unionTrace_subset_union
      (fun x' _ => hfK₁ x') hfK₂.ge
    have e₂ := unionExcision_cupInUnion (Smith.smulPairing R M) hS (hK₁.preimage hp)
      (hK₂.preimage hp) (preimage_mono (f := p) hK) (Eq.refl (d + i)) u
      ((cohomologyInMap .rel M i hp (punit_equivariant _) (preimage_mono (f := p) hK) hK
        subset_rfl subset_rfl).hom x)
    rw [unionExcision] at e₂
    have hB₂ : p' ⁻¹' K' ⊆ f ⁻¹' (p ⁻¹' K₂) := fun x' hx => by
      rw [← hgK₂] at hx
      show p (f x') ∈ K₂
      rw [hpf]
      exact hx
    have e₃ := cohomologyInMap_cupInLeft (G := PUnit.{1}) (f := f) (Smith.smulPairing R M)
      hf.continuous (punit_equivariant _) (unionTrace_subset_union)
      (subset_rfl : S' ∪ p' ⁻¹' K' ⊆ _) (preimage_mono (f := p) hK)
      (unionTrace_subset (preimage_mono (f := p) hK)) subset_rfl (subset_univ (p' ⁻¹' K'))
      (subset_univ (S' ∪ p' ⁻¹' K')) subset_rfl hfS.ge (fun x' _ => hpK x') hB₂
      (fun x' _ => hpK x') hB₃ (Eq.refl (d + i)) u
      ((cohomologyInMap .rel M i hp (punit_equivariant _) (preimage_mono (f := p) hK) hK
        subset_rfl subset_rfl).hom x)
    have e₄ := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := i)
      (f := f) (g := p) (h := p ∘ f) hf.continuous (punit_equivariant _) hp
      (punit_equivariant _) (hp.comp hf.continuous) (punit_equivariant _) (fun _ => rfl)
      (subset_univ (p' ⁻¹' K')) (preimage_mono (f := p) hK) hK (fun x' _ => hpK x') hB₂
      subset_rfl subset_rfl (fun x' _ => hpK x') hB₂
    have e₅ := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := i)
      (f := p') (g := g) (h := p ∘ f) hp' (punit_equivariant _) hg.continuous
      (punit_equivariant _) (hp.comp hf.continuous) (punit_equivariant _) (fun x' => (hpf x').symm)
      (subset_univ (p' ⁻¹' K')) (subset_univ K') hK (fun _ _ => trivial) (fun _ h => h)
      (fun z _ => hgK₁ (mem_range_self z)) hgK₂.ge (fun x' _ => hpK x') hB₂
    have e₆ := cohomologyMap_comp_cohomologyToIn (k := .rel) (M := M) (n := i) hp'
      (punit_equivariant _) (hBA := subset_univ (p' ⁻¹' K')) (hBA' := subset_univ K')
      (fun _ _ => trivial) (subset_rfl : p' ⁻¹' K' ⊆ _)
    have e₇ := cohomologyToIn_cup' (G := PUnit.{1}) (Smith.smulPairing R M)
      (subset_rfl : S' ∪ p' ⁻¹' K' ⊆ _) (subset_univ (p' ⁻¹' K'))
      (subset_univ (S' ∪ p' ⁻¹' K')) subset_rfl (Eq.refl (d + i)) u'
      ((cohomologyMap .rel M i hp' (punit_equivariant _) (subset_rfl : p' ⁻¹' K' ⊆ _)).hom y)
    have e₄₅ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e₄.symm.trans e₅)) x
    have e₆' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e₆) y
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₄₅ e₆'
    rw [thomMapIn_apply, e₁, ModuleCat.hom_comp, LinearMap.comp_apply, e₂, e₃, hu, e₄₅, ← hxy,
      ← e₆', thomMap_apply, e₇]
  have hsub : ∀ j, Subsingleton (cohomology PUnit.{1} E' (S' ∪ p' ⁻¹' K') M j) →
      Subsingleton (cohomologyIn PUnit.{1} E hKE M j) := fun j hj =>
    have := (tE j).2.subsingleton
    (hβE j).1.subsingleton
  refine ⟨fun i => ?_, fun j hj => hsub j (h0 j hj)⟩
  let eZ := LinearEquiv.ofBijective _ (tZ i)
  have hc : (cohomologyInMap .rel M (d + i) hf.continuous (punit_equivariant _)
      (subset_univ (S' ∪ p' ⁻¹' K')) hKE (fun x _ => hfK₁ x) hfK₂.ge).hom ∘
        thomMapIn hp hS u M hK₁ hK₂ hK i =
      (cohomologyToIn PUnit.{1} .rel (subset_univ (S' ∪ p' ⁻¹' K')) M (d + i)).hom ∘
        thomMap hp' u' M K' i ∘ eZ.symm ∘
        (cohomologyInMap .rel M i hg.continuous (punit_equivariant _) (subset_univ K') hK
          (fun z _ => hgK₁ (mem_range_self z)) hgK₂.ge).hom :=
    funext fun x => sq i x _ (eZ.apply_symm_apply _)
  refine (Function.Bijective.of_comp_iff' (hβE (d + i)) _).1 ?_
  rw [hc]
  exact (tE (d + i)).comp ((hΦ i).comp (eZ.symm.bijective.comp (hβZ i)))

end Model

section Univ

/-- The Thom property of the whole base. -/
theorem isThom_univ : IsThom hp u univ := by
  intro M
  have h : S ∪ p ⁻¹' univ = univ := by rw [preimage_univ, union_univ]
  refine ⟨fun i => ?_, fun j _ => subsingleton_cohomology_of_eq_univ h .rel M j⟩
  have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) (X := Z) rfl .rel M i
  have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) h .rel M (d + i)
  exact ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

end Univ

section Two

/-- The product with a class `u ∈ Ȟᵈ(E, S; R)` after the pullback from the base, with values in
degree `n = d + i`. -/
theorem bijective_cup_iff {K : Set Z} {i n : ℕ} (h : d + i = n) :
    Function.Bijective ((cup (Smith.smulPairing R M) (subset_rfl : S ∪ p ⁻¹' K ⊆ S ∪ p ⁻¹' K) h
      u).comp (cohomologyMap .rel M i hp (punit_equivariant _)
        (subset_rfl : p ⁻¹' K ⊆ _)).hom) ↔
      Function.Bijective (thomMap hp u M K i) := by
  subst h
  rfl

/-- **For `d = 2`** the Thom property is the one of `Cech/ThomMaps.lean`. -/
theorem isThom_iff_two (w : cohomology PUnit.{1} E S (Smith.fieldCoeff.{v, u} R) 2) {K : Set Z} :
    IsThom hp w K ↔ Cech.IsThom hp w K := by
  refine forall_congr' fun M => and_congr (forall_congr' fun i => ?_) ?_
  · exact (bijective_cup_iff hp w M (Nat.add_comm 2 i)).symm
  · refine ⟨fun h => ⟨h 0 (by norm_num), h 1 (by norm_num)⟩, fun h j hj => ?_⟩
    interval_cases j
    exacts [h.1, h.2]

end Two

end TopComb.Cech.EvenThom
