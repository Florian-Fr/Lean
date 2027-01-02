module

public import SqueezedShellings.Links

/-!
# The isomorphisms `φ_k`

Notation 4.4, Proposition 4.5 and Corollary 4.6 of arXiv:2607.20717.

* `SqueezedShellings.phi k I`: the set `φ_k(I)`.
* `SqueezedShellings.proposition_4_5`: **`φ_k` is an isomorphism from `B(I, k + 1)` to the squeezed
  ball `B(φ_k(I))`.**
* `SqueezedShellings.corollary_4_6`: **`φ_k` is an isomorphism from `B(I, k + 1) ∖ B(J, k + 1)` to
  the relative squeezed ball `B(φ_k(I)) ∖ B(φ_k(J))`.**
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb TopComb.Squeezed

namespace SqueezedShellings

variable {t k : ℕ} {I J : Finset (Fin t → ℕ)}

/-! ### The maps `φ_k` -/

/-- The set `φ_k(I)`: the tuples `x - k` for the `x ∈ I` with minimum at least `k + 1`. -/
def phi (k : ℕ) (I : Finset (Fin t → ℕ)) : Finset (Fin t → ℕ) :=
  (I.filter fun x => ∀ i, k + 1 ≤ x i).image fun x i => x i - k

theorem isAntichain_phi (hI : IsAntichain (· ≤ ·) (I : Set (Fin t → ℕ))) (k : ℕ) :
    IsAntichain (· ≤ ·) (phi k I : Set (Fin t → ℕ)) := by
  intro a ha b hb hab hle
  obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 ha)
  obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hb)
  obtain ⟨hx, hx1⟩ := mem_filter.1 hx
  obtain ⟨hy, hy1⟩ := mem_filter.1 hy
  refine hI hx hy (fun h => hab (by rw [h])) fun i => ?_
  have h1 : x i - k ≤ y i - k := hle i
  have := hx1 i
  have := hy1 i
  change x i ≤ y i
  omega

theorem isAdmissible_add {c : Fin t → ℕ} (hc : IsAdmissible c) (k : ℕ) :
    IsAdmissible fun i => c i + k :=
  ⟨fun i j hij => by have := hc.isSpaced i j hij; omega, fun i => by have := hc.one_le i; omega⟩

theorem mem_ideal_phi {c : Fin t → ℕ} :
    c ∈ ideal (phi k I) ↔ IsAdmissible c ∧ (fun i => c i + k) ∈ ideal I := by
  rw [mem_ideal, mem_ideal]
  refine and_congr_right fun hc => ?_
  constructor
  · rintro ⟨b, hb, hle⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    obtain ⟨hx, hx1⟩ := mem_filter.1 hx
    refine ⟨isAdmissible_add hc k, x, hx, fun i => ?_⟩
    have h1 : c i ≤ x i - k := hle i
    have := hx1 i
    change c i + k ≤ x i
    omega
  · rintro ⟨-, x, hx, hle⟩
    have h1 : ∀ i, c i + k ≤ x i := hle
    refine ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨hx, fun i => ?_⟩), fun i => ?_⟩
    · have := h1 i
      have := hc.one_le i
      omega
    · have := h1 i
      change c i ≤ x i - k
      omega

/-- The facets of `B(φ_k(I))` are the translated facets of `B(I, k + 1)`. -/
theorem image_idealFrom (k : ℕ) (I : Finset (Fin t → ℕ)) :
    (idealFrom I (k + 1)).image (fun x i => x i - k) = ideal (phi k I) := by
  ext c
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    obtain ⟨hx, hx1⟩ := mem_idealFrom.1 hx
    have hadm := (isInitialSet_ideal I).isAdmissible x hx
    refine mem_ideal_phi.2 ⟨⟨fun i j hij => ?_, fun i => ?_⟩, ?_⟩
    · have := hadm.isSpaced i j hij
      have := hx1 i
      omega
    · have := hx1 i
      omega
    · rwa [show (fun i => x i - k + k) = x from funext fun i =>
        Nat.sub_add_cancel ((Nat.le_succ k).trans (hx1 i))]
  · intro h
    obtain ⟨h1, h2⟩ := mem_ideal_phi.1 h
    exact mem_image.2 ⟨_, mem_idealFrom.2 ⟨h2, fun i => by have := h1.one_le i; omega⟩,
      funext fun i => Nat.add_sub_cancel (c i) k⟩

theorem image_facet_sub {x : Fin t → ℕ} (hx : ∀ i, k + 1 ≤ x i) :
    (facet x).image (· - k) = facet fun i => x i - k := by
  ext v
  rw [mem_image, mem_facet]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, h⟩ := mem_facet.1 hw
    have := hx i
    exact ⟨i, by omega⟩
  · rintro ⟨i, h⟩
    have := hx i
    rcases h with h | h
    · exact ⟨x i, left_mem_facet x i, h.symm⟩
    · exact ⟨x i + 1, right_mem_facet x i, by omega⟩

/-- A complex with the facets of tuples, translated by `-k`. -/
private theorem map_sub_ofFacetFinset {A B : Finset (Fin t → ℕ)} (hA : ∀ a ∈ A, ∀ i, k + 1 ≤ a i)
    (hB : A.image (fun x i => x i - k) = B) :
    (ofFacetFinset (A.image facet)).map (· - k) = ofFacetFinset (B.image facet) := by
  subst hB
  ext σ
  change σ ∈ (ofFacetFinset (A.image facet)).map _ ↔ σ ∈ ofFacetFinset _
  rw [mem_map_iff, mem_ofFacetFinset_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨hne, φ, hφ, hle⟩ := mem_ofFacetFinset_iff.1 hτ
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hφ
    exact ⟨hne.image _, _, mem_image_of_mem facet (mem_image_of_mem _ ha),
      image_facet_sub (hA a ha) ▸ image_subset_image hle⟩
  · rintro ⟨hne, φ, hφ, hle⟩
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hφ
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    rw [← image_facet_sub (hA a ha)] at hle
    obtain ⟨τ, hτ, rfl⟩ := subset_image_iff.1 hle
    exact ⟨τ, mem_ofFacetFinset_iff.2 ⟨image_nonempty.1 hne, _, mem_image_of_mem facet ha, hτ⟩, rfl⟩

private theorem injOn_sub {A : Finset (Fin t → ℕ)} (hA : ∀ a ∈ A, ∀ i, k + 1 ≤ a i) :
    Set.InjOn (· - k) {v | {v} ∈ ofFacetFinset (A.image facet)} := by
  have key : ∀ v, {v} ∈ ofFacetFinset (A.image facet) → k ≤ v := by
    intro v hv
    obtain ⟨-, φ, hφ, hle⟩ := mem_ofFacetFinset_iff.1 hv
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hφ
    obtain ⟨i, hi⟩ := mem_facet.1 (singleton_subset_iff.1 hle)
    have := hA a ha i
    omega
  intro v hv w hw h
  have h1 := key v hv
  have h2 := key w hw
  have h : v - k = w - k := h
  omega

/-- **Proposition 4.5.** The map `φ_k(x) = x - k` is an isomorphism from the complex `B(I, k + 1)`
to the squeezed ball `B(φ_k(I))`: it is injective on the vertices, and the faces of `B(φ_k(I))` are
the images of the faces of `B(I, k + 1)`. -/
theorem proposition_4_5 (k : ℕ) (I : Finset (Fin t → ℕ)) :
    Set.InjOn (· - k) {v | {v} ∈ ballFrom I (k + 1)} ∧
      (ballFrom I (k + 1)).map (· - k) = ball (phi k I) :=
  ⟨injOn_sub fun _ ha => (mem_idealFrom.1 ha).2,
    map_sub_ofFacetFinset (fun _ ha => (mem_idealFrom.1 ha).2) (image_idealFrom k I)⟩

/-- The complex `B(I, k) ∖ B(J, k)`. -/
noncomputable def relBallFrom (I J : Finset (Fin t → ℕ)) (k : ℕ) : PreAbstractSimplicialComplex ℕ :=
  ofFacetFinset ((idealFrom I k \ idealFrom J k).image facet)

theorem image_idealFrom_sdiff (k : ℕ) (I J : Finset (Fin t → ℕ)) :
    (idealFrom I (k + 1) \ idealFrom J (k + 1)).image (fun x i => x i - k) =
      ideal (phi k I) \ ideal (phi k J) := by
  rw [← image_idealFrom, ← image_idealFrom]
  ext c
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    obtain ⟨hx, hxJ⟩ := mem_sdiff.1 hx
    refine mem_sdiff.2 ⟨mem_image_of_mem _ hx, fun h' => hxJ ?_⟩
    obtain ⟨y, hy, h'⟩ := mem_image.1 h'
    have h1 := (mem_idealFrom.1 hx).2
    have h2 := (mem_idealFrom.1 hy).2
    rwa [show x = y from funext fun i => by
      have h3 := congrFun h' i
      have := h1 i
      have := h2 i
      omega]
  · intro h
    obtain ⟨h, h'⟩ := mem_sdiff.1 h
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    exact mem_image_of_mem _ (mem_sdiff.2 ⟨hx, fun hJ => h' (mem_image_of_mem _ hJ)⟩)

/-- The relation `J ≺_p I` is preserved by the maps `φ_k`. -/
theorem Prec.phi (h : Prec J I) (k : ℕ) : Prec (phi k J) (phi k I) := by
  intro c hc
  obtain ⟨h1, h2⟩ := mem_ideal_phi.1 hc
  have h3 := ((isInitialSet_ideal I).mem_lowered_iff (isAdmissible_add h1 k)).1
    (h.subset_lowered h2)
  rw [ideal_sub, (isInitialSet_ideal _).mem_lowered_iff h1, mem_ideal_phi]
  refine ⟨h1.raiseFrom 0, ?_⟩
  rw [raiseFrom_zero] at h3 ⊢
  rwa [show (fun i => c i + 1 + k) = fun i => c i + k + 1 from funext fun i => by omega]

/-- **Corollary 4.6.** Let `J ≺_p I`. The map `φ_k` is an isomorphism from the complex
`B(I, k + 1) ∖ B(J, k + 1)` to the relative squeezed ball `B(φ_k(I)) ∖ B(φ_k(J))`. -/
theorem corollary_4_6 (hJI : Prec J I) (k : ℕ) :
    Prec (phi k J) (phi k I) ∧ Set.InjOn (· - k) {v | {v} ∈ relBallFrom I J (k + 1)} ∧
      (relBallFrom I J (k + 1)).map (· - k) = relBall (phi k I) (phi k J) :=
  have h : ∀ a ∈ idealFrom I (k + 1) \ idealFrom J (k + 1), ∀ i, k + 1 ≤ a i := fun _ ha =>
    (mem_idealFrom.1 (mem_sdiff.1 ha).1).2
  ⟨hJI.phi k, injOn_sub h, map_sub_ofFacetFinset h (image_idealFrom_sdiff k I J)⟩

end SqueezedShellings
