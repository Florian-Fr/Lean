module

public import TopComb.CohenMacaulay.Shellable
public import TopComb.ManifoldFaceNumbers.UpperBound
public import TopComb.MonomialIdeals.ProjectivePlaneSix

/-!
# Triangulations that meet Kühnel's bound

* `TopComb.ManifoldFaceNumbers.isHomologyManifold_of_shellings`: a criterion for closed homology
  manifolds that is a finite calculation: shellings of the links of the vertices, in which each
  ridge is in two facets.
* `TopComb.ManifoldFaceNumbers.finrank_homology_projectivePlaneSix`: the real projective plane with
  6 vertices has `β_1 = 1` over a field of characteristic two and meets the bound
  `3 β_1 ≤ binom (n - 3) 2`.
* `TopComb.ManifoldFaceNumbers.finrank_homology_torusSeven`: the torus with 7 vertices has `β_1 = 2`
  over a field of characteristic two and meets the same bound.
* `TopComb.ManifoldFaceNumbers.finrank_homology_complexProjectivePlaneNine`: the complex projective
  plane with 9 vertices has `β_2 = 1` over a field of characteristic two and meets the bound
  `10 β_2 ≤ binom (n - 4) 3`.

The three middle Betti numbers follow from the Euler characteristic and from the bound itself: the
bound forces the lower Betti numbers to vanish. The complexes are named after the manifolds that
they triangulate. For 6 and 7 vertices the homeomorphisms are proved in the folder
`TopComb.TriangulatedSurfaces`: `nonempty_projectivePlaneSix_homeomorph`,
`nonempty_torusSeven_homeomorph_torus`. That the polyhedron with 9 vertices is homeomorphic to `ℂP²`
is a theorem of W. Kühnel and T. F. Banchoff; it is not proved here.

## References

* W. Kühnel, T. F. Banchoff, *The 9-vertex complex projective plane*, Math. Intelligencer 5 (1983).
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.FaceRing
  TopComb.Embedding TopComb.MonomialIdeals

namespace TopComb.ManifoldFaceNumbers

/-! ### A criterion -/

section Criterion

variable {n m d : ℕ} {𝓕 : Finset (Finset (Fin n))} {K : PreAbstractSimplicialComplex (Fin n)}

theorem toFinset_faces (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧ facetFace 𝓕 s) (h : K.faces.Finite) :
    h.toFinset = univ.filter fun s => s.Nonempty ∧ facetFace 𝓕 s := by
  ext s
  rw [Set.Finite.mem_toFinset, mem_filter_univ]
  exact hK s

theorem faceCount_eq (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧ facetFace 𝓕 s) {i : ℕ} :
    K.faceCount i = facetFaceCount 𝓕 (i + 1) := by
  rw [faceCount_eq_card_filter (Set.toFinite _), toFinset_faces hK, filter_filter, facetFaceCount]
  refine congrArg card (filter_congr fun s _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩)
  exact card_pos.mp (by rw [h.1]; exact Nat.succ_pos i)

/-- **Homology manifolds from the links of the vertices**: if the link of each vertex is Gorenstein*
of dimension `d`, then the complex is a closed homology manifold of dimension `d + 1`. -/
theorem isHomologyManifold_of_link {ι : Type*} [Finite ι] [DecidableEq ι] {k : Type*} [Field k]
    {K : PreAbstractSimplicialComplex ι}
    (h : ∀ v, {v} ∈ K → IsGorensteinStar k (link K {v}) d) : IsHomologyManifold k K (d + 1) := by
  have key : ∀ σ ∈ K, ∃ v ∈ σ, IsGorensteinStar k (link K {v}) d ∧
      σ.erase v ∈ augFaces (link K {v}) ∧ link (link K {v}) (σ.erase v) = link K σ := by
    intro σ hσ
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
    have hvK : {v} ∈ K := (K.isRelLowerSet_faces hσ).2 (singleton_subset_iff.mpr hv)
      (singleton_nonempty v)
    have hσv : {v} ∪ σ.erase v = σ := by rw [← insert_eq, insert_erase hv]
    have hdis : Disjoint {v} (σ.erase v) := by simp
    refine ⟨v, hv, h v hvK, (mem_augFaces_link (.inr hvK)).mpr ⟨hdis.symm, ?_⟩, ?_⟩
    · rw [union_comm, hσv]
      exact .inr hσ
    · rw [link_link hdis, hσv]
  have hcard : ∀ σ ∈ K, σ.card ≤ d + 1 + 1 := fun σ hσ => by
    obtain ⟨v, hv, hG, hmem, -⟩ := key σ hσ
    have := card_erase_add_one hv
    rcases hmem with h0 | hmem
    · rw [Set.mem_singleton_iff.mp h0, card_empty] at this
      omega
    · have := hG.1 _ hmem
      omega
  refine ⟨hcard, fun σ hσ => ?_⟩
  obtain ⟨v, hv, hG, hmem, hl⟩ := key σ hσ
  have h1 := (isGorensteinStar_iff_eulerChar.mp hG).2 _ hmem
  have := card_erase_add_one hv
  rwa [hl, show d + 1 - (σ.erase v).card = d + 1 + 1 - σ.card by omega] at h1

/-- A shelling of dimension `d ≥ 1` in which each set with `d` vertices is in exactly two facets
gives a Gorenstein* complex over every field, by the theorem of G. Danaraj and V. Klee. -/
theorem isGorensteinStar_ofFacets (k : Type*) [Field k] (hd : 1 ≤ d) {F : Fin m → Finset (Fin n)}
    (hm : 0 < m) (hF : IsShellingOrder d F)
    (hr : ∀ j, ∀ x ∈ F j, (univ.filter fun i => (F j).erase x ⊆ F i).card = 2) :
    IsGorensteinStar k (ofFacets F) d := by
  have hF' := isShellingOrder_iff_finset.mp hF
  have hmem : ∀ i, F i ∈ ofFacets F := fun i =>
    mem_ofFacets_iff.mpr ⟨card_pos.mp (by rw [hF'.1]; omega), i, Subset.rfl⟩
  have hinj : Function.Injective F := by
    have key : ∀ i j, i < j → F i ≠ F j := fun i j hij heq => ?_
    · exact fun i j h => by_contra fun hne =>
        (lt_or_gt_of_ne hne).elim (fun h' => key i j h' h) fun h' => key j i h' h.symm
    obtain ⟨l, x, -, hx, h1, h2⟩ := hF'.2 i j hij
    rw [heq, inter_self, h2] at h1
    exact notMem_erase x _ (h1 hx)
  have hshell : (ofFacets F).IsShellable d := isShellable_iff.mpr ⟨m, F, hF, rfl⟩
  have h2 : ∀ ρ, (ofFacets F).IsRidge d ρ → ((ofFacets F).incidentFacets d ρ).encard = 2 := by
    intro ρ hρ
    obtain ⟨hρ, hc⟩ := isRidge_iff.mp hρ
    obtain ⟨-, j, hj⟩ := mem_ofFacets_iff.mp hρ
    obtain ⟨x, hx⟩ : (F j \ ρ).Nonempty := card_pos.mp (by
      rw [card_sdiff_of_subset hj, hF'.1]
      omega)
    obtain ⟨hxj, hxρ⟩ := mem_sdiff.mp hx
    have hρx : (F j).erase x = ρ := (eq_of_subset_of_card_le (subset_erase.mpr ⟨hj, hxρ⟩) (by
      rw [card_erase_of_mem hxj, hF'.1, hc]
      omega)).symm
    have h3 : (ofFacets F).incidentFacets d ρ =
        ((univ.filter fun i => (F j).erase x ⊆ F i).image F : Finset (Finset (Fin n))) := by
      ext τ
      rw [mem_incidentFacets_iff, mem_coe, mem_image, hρx]
      constructor
      · rintro ⟨hτ, hsub, hcτ⟩
        obtain ⟨-, i, hi⟩ := mem_ofFacets_iff.mp hτ
        have hτi := eq_of_subset_of_card_le hi (by rw [hF'.1, hcτ])
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, hτi ▸ hsub⟩, hτi.symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hmem i, (mem_filter.mp hi).2, hF'.1 i⟩
    rw [h3, Set.encard_coe_eq_coe_finsetCard, card_image_of_injective _ hinj, hr j x hxj]
    rfl
  have hne : ofFacets F ≠ ⊥ := fun h => notMem_bot (h ▸ hmem ⟨0, hm⟩)
  have hS := hshell.isCombinatorialSphere_of_isClosedWeakPseudomanifold hd hne
    (isClosedWeakPseudomanifold_iff.mpr ⟨isWeakPseudomanifold_iff.mpr ⟨hshell.isPure,
      fun ρ hρ => (h2 ρ hρ).le⟩, pseudomanifoldBoundary_eq_bot_iff.mpr fun ρ hρ => by
      have h4 := (isBoundaryRidge_iff.mp hρ).2
      rw [h2 ρ (isBoundaryRidge_iff.mp hρ).1] at h4
      exact absurd h4 (by decide)⟩)
  exact isGorensteinStar_iff.mpr ⟨⟨_, hmem ⟨0, hm⟩, hF'.1 _⟩, isCohenMacaulay_of_isShellable hshell,
    FaceNumbers.isEulerianSphere_of_isCombinatorialSphere hS⟩

/-- The finite set of the positions `i < n` with digit `1` in the binary expansion of `a`. -/
def bits (n a : ℕ) : Finset (Fin n) := univ.filter fun i => a.testBit i

theorem mem_bits {a : ℕ} {x : Fin n} : x ∈ bits n a ↔ a.testBit x = true := mem_filter_univ x

theorem bits_and (a b : ℕ) : bits n (a &&& b) = bits n a ∩ bits n b := by
  ext x
  rw [mem_inter, mem_bits, mem_bits, mem_bits, Nat.testBit_and, Bool.and_eq_true]

theorem bits_subset {a b : ℕ} (h : a &&& b = a) : bits n a ⊆ bits n b := by
  rw [← inter_eq_left, ← bits_and, h]

theorem bits_subset_iff {a b : ℕ} (ha : a < 2 ^ n) : bits n a ⊆ bits n b ↔ a &&& b = a := by
  refine ⟨fun h => Nat.eq_of_testBit_eq fun i => ?_, bits_subset⟩
  rw [Nat.testBit_and]
  rcases lt_or_ge i n with hi | hi
  · by_cases h1 : a.testBit i = true
    · rw [h1, mem_bits.mp (h (mem_bits.mpr h1 : (⟨i, hi⟩ : Fin n) ∈ bits n a)), Bool.and_self]
    · rw [Bool.eq_false_of_not_eq_true h1, Bool.false_and]
  · rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right two_pos hi)), Bool.false_and]

theorem bits_xor_of_mem {a : ℕ} {x : Fin n} (h : x ∈ bits n a) :
    bits n (a ^^^ 2 ^ (x : ℕ)) = (bits n a).erase x := by
  ext y
  rw [mem_erase, mem_bits, mem_bits, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hy : x = y
  · subst hy
    simp [mem_bits.mp h]
  · simp [Ne.symm hy, Fin.val_ne_of_ne hy]

theorem bits_xor_of_notMem {a : ℕ} {x : Fin n} (h : x ∉ bits n a) :
    bits n (a ^^^ 2 ^ (x : ℕ)) = insert x (bits n a) := by
  ext y
  rw [mem_insert, mem_bits, mem_bits, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hy : x = y
  · subst hy
    simpa using mem_bits.not.mp h
  · simp [Ne.symm hy, Fin.val_ne_of_ne hy]

theorem facetFace_iff {M : ℕ} {T : Fin M → ℕ} (h1 : ∀ t ∈ 𝓕, ∃ i, t ⊆ bits n (T i))
    (h2 : ∀ i, bits n (T i) ∈ 𝓕) {s : Finset (Fin n)} :
    facetFace 𝓕 s ↔ ∃ i, s ⊆ bits n (T i) :=
  ⟨fun ⟨t, ht, hs⟩ => (h1 t ht).imp fun _ => hs.trans, fun ⟨i, hs⟩ => ⟨_, h2 i, hs⟩⟩

/-- **A criterion for closed homology manifolds.** Let `K` be the complex with the facets
`bits n (T i)`. Suppose that for each vertex `v` the sets `bits n (g v 0), bits n (g v 1), …` with
`d + 1` elements are a shelling of the link of `v`, and that in this link each set with `d` elements
is in exactly two facets. Then `K` is a closed homology manifold of dimension `d + 1` over every
field. The conditions are stated for the numbers that encode the sets. -/
theorem isHomologyManifold_of_shellings (k : Type*) [Field k] (hd : 1 ≤ d) (hm : 0 < m)
    {M : ℕ} {T : Fin M → ℕ} (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧ ∃ i, s ⊆ bits n (T i))
    {g : Fin n → Fin m → ℕ} (hb : ∀ v j, g v j < 2 ^ n) (hc : ∀ v j, (bits n (g v j)).card = d + 1)
    (hG : ∀ v j, ∀ i < j, ∃ l < j, (g v i &&& g v j) &&& (g v l &&& g v j) = g v i &&& g v j ∧
      ∃ x : Fin n, (g v j).testBit x = true ∧ g v l &&& g v j = g v j ^^^ 2 ^ (x : ℕ))
    (hr : ∀ v j, ∀ x : Fin n, (g v j).testBit x = true → (univ.filter fun i =>
      (g v j ^^^ 2 ^ (x : ℕ)) &&& g v i = g v j ^^^ 2 ^ (x : ℕ)).card = 2)
    (h1 : ∀ (v : Fin n) i, (T i).testBit v = true → ∃ j, g v j = T i ^^^ 2 ^ (v : ℕ))
    (h2 : ∀ (v : Fin n) j, (g v j).testBit v = false ∧ ∃ i, T i = g v j ^^^ 2 ^ (v : ℕ)) :
    IsHomologyManifold k K (d + 1) := by
  refine isHomologyManifold_of_link fun v _ => ?_
  have hlink : link K {v} = ofFacets fun j => bits n (g v j) := by
    refine SetLike.ext fun τ => ?_
    rw [mem_link_nonempty, mem_ofFacets_iff, hK]
    refine and_congr_right fun hτ => ⟨?_, ?_⟩
    · rintro ⟨hdis, -, i, hsub⟩
      have hv := hsub (mem_union_right _ (mem_singleton_self v))
      obtain ⟨j, hj⟩ := h1 v i (mem_bits.mp hv)
      refine ⟨j, fun x hx => ?_⟩
      rw [hj, bits_xor_of_mem hv]
      exact mem_erase.mpr ⟨fun h => disjoint_singleton_right.mp hdis (h ▸ hx),
        hsub (mem_union_left _ hx)⟩
    · rintro ⟨j, hj⟩
      obtain ⟨hv, i, hi⟩ := h2 v j
      have hv' : v ∉ bits n (g v j) := fun h => by
        rw [mem_bits, hv] at h
        exact Bool.false_ne_true h
      refine ⟨disjoint_singleton_right.mpr fun h => hv' (hj h), hτ.mono subset_union_left, i, ?_⟩
      rw [hi, bits_xor_of_notMem hv']
      exact union_subset (hj.trans (subset_insert _ _))
        (singleton_subset_iff.mpr (mem_insert_self _ _))
  rw [hlink]
  have hsub : ∀ j (x : Fin n) i, (g v j).testBit x = true →
      ((bits n (g v j)).erase x ⊆ bits n (g v i) ↔
        (g v j ^^^ 2 ^ (x : ℕ)) &&& g v i = g v j ^^^ 2 ^ (x : ℕ)) := fun j x i hx => by
    rw [← bits_xor_of_mem (mem_bits.mpr hx), bits_subset_iff
      (Nat.xor_lt_two_pow (hb v j) (Nat.pow_lt_pow_right one_lt_two x.2))]
  refine isGorensteinStar_ofFacets k hd hm (isShellingOrder_iff_finset.mpr ⟨hc v, ?_⟩) ?_
  · intro i j hij
    obtain ⟨l, hl, h3, x, hx, h4⟩ := hG v j i hij
    refine ⟨l, x, hl, mem_bits.mpr hx, ?_, ?_⟩
    · rw [← bits_and, ← bits_and]
      exact bits_subset h3
    · rw [← bits_and, h4, bits_xor_of_mem (mem_bits.mpr hx)]
  · intro j x hx
    rw [← hr v j x (mem_bits.mp hx)]
    exact congrArg card (filter_congr fun i _ => hsub j x i (mem_bits.mp hx))

end Criterion

/-! ### The middle Betti number -/

section Betti

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : Type*} [Field k]
  {K : PreAbstractSimplicialComplex ι}

/-- For a surface that satisfies Poincaré duality and meets Kühnel's bound the first Betti number is
`2 - χ`. More precisely, `β_1 ≥ 2 - χ`, and equality holds if `3 (2 - χ) = binom (n - 3) 2`. -/
theorem IsHomologyManifold.finrank_homology_two (h : IsHomologyManifold k K 2)
    (hb : HasBettiSymmetry k K 3) (hne : K ≠ ⊥)
    (hchi : 3 * (2 - K.eulerChar) = ((K.faceCount 0 - 3).choose 2 : ℕ)) :
    (Module.finrank k (homologyOfCard k (augFaces K) 2) : ℤ) = 2 - K.eulerChar := by
  have h1 := h.isSemiEulerian.neg_one_pow_mul_eulerChar_sub (m := 1) one_ne_zero hb hne
  have h2 := h.choose_mul_middle_le (m := 1) one_ne_zero hb hne
  rw [alternatingBetti, sum_range_one, finrank_homologyOfCard_zero hne] at h1
  have h3 : (2 * 1 + 1).choose (1 + 1) = 3 := by decide
  rw [h3] at h2
  norm_num at h1 h2
  zify at h2
  have h4 : ((K.faceCount 0 - 1 - 2).choose 2 : ℤ) = (K.faceCount 0 - 3).choose 2 := by
    rw [Nat.sub_sub]
  rw [h4] at h2
  rw [show 1 + 1 = 2 from rfl] at h1 h2
  omega

end Betti

/-! ### The projective plane with six vertices -/

/-- The facets of the projective plane with six vertices, encoded by numbers. -/
def projectivePlaneSixCodes : Fin 10 → ℕ :=
  ![7, 13, 35, 49, 25, 22, 26, 42, 44, 52]

/-- Shellings of the links of the vertices of the projective plane with six vertices. -/
def projectivePlaneSixLinks : Fin 6 → Fin 5 → ℕ :=
  ![![6, 34, 12, 24, 48],
    ![5, 33, 20, 24, 40],
    ![3, 9, 18, 40, 48],
    ![5, 17, 18, 34, 36],
    ![9, 33, 10, 6, 36],
    ![3, 17, 10, 12, 20]]

theorem isHomologyManifold_projectivePlaneSix (k : Type*) [Field k] :
    IsHomologyManifold k projectivePlaneSix 2 := by
  have h1 : ∀ t ∈ rp2SixFacets, ∃ i, t ⊆ bits 6 (projectivePlaneSixCodes i) := by decide +kernel
  have h2 : ∀ i, bits 6 (projectivePlaneSixCodes i) ∈ rp2SixFacets := by decide +kernel
  exact isHomologyManifold_of_shellings k le_rfl (by decide)
    (fun _ => mem_projectivePlaneSix.trans (and_congr_right fun _ => facetFace_iff h1 h2))
    (g := projectivePlaneSixLinks) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem projectivePlaneSix_ne_bot : projectivePlaneSix ≠ ⊥ := fun h =>
  notMem_bot (h ▸ mem_projectivePlaneSix.mpr (by decide) : ({0} : Finset (Fin 6)) ∈ _)

theorem faceCount_projectivePlaneSix : projectivePlaneSix.faceCount 0 = 6 :=
  (faceCount_eq fun _ => mem_projectivePlaneSix).trans rp2Six_face_counts.1

theorem eulerChar_projectivePlaneSix : projectivePlaneSix.eulerChar = 1 := by
  have h := fun i => faceCount_eq (i := i) fun _ => mem_projectivePlaneSix
  rw [eulerChar_eq_sum_faceCount (Set.toFinite _)
    (isHomologyManifold_projectivePlaneSix ℚ).1, sum_range_succ, sum_range_succ, sum_range_one,
    h, h, h, rp2Six_face_counts.1, rp2Six_face_counts.2.1, rp2Six_face_counts.2.2]
  rfl

/-- The first Betti number of the real projective plane over a field of characteristic two is `1`.
The triangulation with 6 vertices meets Kühnel's bound: `3 β_1 = binom (6 - 3) 2`. -/
theorem finrank_homology_projectivePlaneSix (k : Type*) [Field k] [CharP k 2] :
    Module.finrank k (homologyOfCard k (augFaces projectivePlaneSix) 2) = 1 ∧
      3 * Module.finrank k (homologyOfCard k (augFaces projectivePlaneSix) 2) =
        (projectivePlaneSix.faceCount 0 - 3).choose 2 := by
  have h := isHomologyManifold_projectivePlaneSix k
  have h1 := h.finrank_homology_two (hasBettiSymmetry_of_charTwo h projectivePlaneSix_ne_bot)
    projectivePlaneSix_ne_bot (by
      rw [eulerChar_projectivePlaneSix, faceCount_projectivePlaneSix]
      decide)
  rw [eulerChar_projectivePlaneSix] at h1
  have h2 : Module.finrank k (homologyOfCard k (augFaces projectivePlaneSix) 2) = 1 := by omega
  rw [h2, faceCount_projectivePlaneSix]
  exact ⟨rfl, by decide⟩

/-! ### The torus with seven vertices -/

/-- The 14 triangles `{i, i + 1, i + 3}` and `{i, i + 2, i + 3}` modulo 7. -/
def torusSevenFacets : Finset (Finset (Fin 7)) :=
  univ.image (fun i => {i, i + 1, i + 3}) ∪ univ.image fun i => {i, i + 2, i + 3}

/-- The triangulation of the torus with seven vertices. -/
def torusSeven : PreAbstractSimplicialComplex (Fin 7) where
  faces := {s | s.Nonempty ∧ facetFace torusSevenFacets s}
  isRelLowerSet_faces := fun {_} ⟨h, t, ht, hs⟩ =>
    ⟨h, fun _ hτ hτ0 => ⟨hτ0, t, ht, hτ.trans hs⟩⟩

theorem mem_torusSeven {s : Finset (Fin 7)} :
    s ∈ torusSeven ↔ s.Nonempty ∧ facetFace torusSevenFacets s := Iff.rfl

/-- The facets of the torus with seven vertices, encoded by numbers. -/
def torusSevenCodes : Fin 14 → ℕ :=
  ![11, 22, 44, 88, 49, 98, 69, 13, 26, 52, 104, 81, 35, 70]

/-- Shellings of the links of the vertices of the torus with seven vertices. -/
def torusSevenLinks : Fin 7 → Fin 6 → ℕ :=
  ![![10, 34, 12, 68, 48, 80],
    ![9, 33, 24, 20, 68, 96],
    ![9, 65, 66, 18, 40, 48],
    ![3, 5, 18, 36, 80, 96],
    ![33, 65, 36, 6, 10, 72],
    ![3, 17, 66, 20, 12, 72],
    ![5, 17, 6, 34, 24, 40]]

theorem isHomologyManifold_torusSeven (k : Type*) [Field k] :
    IsHomologyManifold k torusSeven 2 := by
  have h1 : ∀ t ∈ torusSevenFacets, ∃ i, t ⊆ bits 7 (torusSevenCodes i) := by decide +kernel
  have h2 : ∀ i, bits 7 (torusSevenCodes i) ∈ torusSevenFacets := by decide +kernel
  exact isHomologyManifold_of_shellings k le_rfl (by decide)
    (fun _ => mem_torusSeven.trans (and_congr_right fun _ => facetFace_iff h1 h2))
    (g := torusSevenLinks) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem torusSeven_ne_bot : torusSeven ≠ ⊥ := fun h =>
  notMem_bot (h ▸ mem_torusSeven.mpr (by decide +kernel) : ({0} : Finset (Fin 7)) ∈ _)

/-- The torus with seven vertices has the face numbers `(7, 21, 14)`. -/
theorem torusSeven_face_counts : facetFaceCount torusSevenFacets 1 = 7 ∧
    facetFaceCount torusSevenFacets 2 = 21 ∧ facetFaceCount torusSevenFacets 3 = 14 := by
  decide +kernel

theorem faceCount_torusSeven : torusSeven.faceCount 0 = 7 :=
  (faceCount_eq fun _ => mem_torusSeven).trans torusSeven_face_counts.1

theorem eulerChar_torusSeven : torusSeven.eulerChar = 0 := by
  have h := fun i => faceCount_eq (i := i) fun _ => mem_torusSeven
  rw [eulerChar_eq_sum_faceCount (Set.toFinite _) (isHomologyManifold_torusSeven ℚ).1,
    sum_range_succ, sum_range_succ, sum_range_one, h, h, h, torusSeven_face_counts.1,
    torusSeven_face_counts.2.1, torusSeven_face_counts.2.2]
  rfl

/-- The first Betti number of the torus over a field of characteristic two is `2`. The triangulation
with 7 vertices meets Kühnel's bound: `3 β_1 = binom (7 - 3) 2`. -/
theorem finrank_homology_torusSeven (k : Type*) [Field k] [CharP k 2] :
    Module.finrank k (homologyOfCard k (augFaces torusSeven) 2) = 2 ∧
      3 * Module.finrank k (homologyOfCard k (augFaces torusSeven) 2) =
        (torusSeven.faceCount 0 - 3).choose 2 := by
  have h := isHomologyManifold_torusSeven k
  have h1 := h.finrank_homology_two (hasBettiSymmetry_of_charTwo h torusSeven_ne_bot)
    torusSeven_ne_bot (by
      rw [eulerChar_torusSeven, faceCount_torusSeven]
      decide)
  rw [eulerChar_torusSeven] at h1
  have h2 : Module.finrank k (homologyOfCard k (augFaces torusSeven) 2) = 2 := by omega
  rw [h2, faceCount_torusSeven]
  exact ⟨rfl, by decide⟩

/-! ### The complex projective plane with nine vertices -/

/-- The triangulation of the complex projective plane with nine vertices of W. Kühnel. That the
polyhedron is homeomorphic to `ℂP²` is a theorem of W. Kühnel and T. F. Banchoff, which is not
proved here. -/
def complexProjectivePlaneNine : PreAbstractSimplicialComplex (Fin 9) where
  faces := cp2Nine.faces
  isRelLowerSet_faces := fun {_} ⟨h, t, ht, hs⟩ =>
    ⟨h, fun _ hτ hτ0 => ⟨hτ0, t, ht, hτ.trans hs⟩⟩

theorem mem_complexProjectivePlaneNine {s : Finset (Fin 9)} :
    s ∈ complexProjectivePlaneNine ↔ s.Nonempty ∧ facetFace cp2NineFacets s := Iff.rfl

/-- The facets of the complex projective plane with nine vertices, encoded by numbers. -/
def complexProjectivePlaneNineCodes : Fin 36 → ℕ :=
  ![59, 62, 61, 283, 118, 173, 302, 93, 179, 309, 107, 158, 472, 496, 488, 220, 433, 362, 372,
    233, 410, 428, 345, 242, 199, 391, 327, 227, 398, 341, 421, 331, 214, 358, 205, 403]

/-- Shellings of the links of the vertices of the complex projective plane with nine vertices. The
links are spheres of dimension 3 with 8 vertices and 20 facets. -/
def complexProjectivePlaneNineLinks : Fin 9 → Fin 20 → ℕ :=
  ![![198, 326, 390, 330, 282, 58, 106, 402, 178, 226, 344, 340, 92, 60, 204, 308, 232, 172,
      420, 432],
    ![197, 325, 389, 329, 281, 57, 105, 401, 177, 225, 408, 396, 156, 60, 300, 212, 360, 356,
      116, 240],
    ![195, 323, 387, 201, 89, 57, 169, 337, 305, 417, 216, 210, 154, 58, 394, 114, 424, 298,
      354, 368],
    ![51, 275, 99, 323, 53, 165, 337, 85, 197, 225, 54, 354, 294, 212, 150, 390, 402, 420, 464,
      480],
    ![43, 267, 163, 387, 45, 77, 329, 325, 293, 417, 46, 394, 142, 204, 198, 102, 226, 356, 456,
      480],
    ![27, 75, 147, 195, 29, 277, 201, 141, 389, 401, 30, 210, 86, 396, 270, 326, 330, 340, 456,
      464],
    ![135, 263, 267, 43, 163, 277, 281, 29, 141, 169, 298, 294, 156, 150, 54, 178, 308, 408,
      424, 432],
    ![71, 263, 275, 51, 99, 77, 105, 45, 293, 305, 114, 86, 92, 30, 270, 282, 300, 344, 360,
      368],
    ![71, 135, 75, 27, 147, 165, 89, 85, 53, 177, 154, 142, 172, 46, 102, 106, 116, 216, 232,
      240]]

theorem facetFace_cp2NineFacets_iff {s : Finset (Fin 9)} : facetFace cp2NineFacets s ↔
    ∃ i, s ⊆ bits 9 (complexProjectivePlaneNineCodes i) :=
  facetFace_iff (by decide +kernel) (by decide +kernel)

theorem isHomologyManifold_complexProjectivePlaneNine (k : Type*) [Field k] :
    IsHomologyManifold k complexProjectivePlaneNine 4 :=
  isHomologyManifold_of_shellings k (by decide) (by decide)
    (fun _ => mem_complexProjectivePlaneNine.trans
      (and_congr_right fun _ => facetFace_cp2NineFacets_iff))
    (g := complexProjectivePlaneNineLinks) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem complexProjectivePlaneNine_ne_bot : complexProjectivePlaneNine ≠ ⊥ := fun h =>
  notMem_bot (h ▸ mem_complexProjectivePlaneNine.mpr (by decide +kernel) :
    ({0} : Finset (Fin 9)) ∈ _)

theorem faceCount_complexProjectivePlaneNine : complexProjectivePlaneNine.faceCount 0 = 9 :=
  (faceCount_eq fun _ => mem_complexProjectivePlaneNine).trans cp2Nine_face_counts.1

theorem eulerChar_complexProjectivePlaneNine : complexProjectivePlaneNine.eulerChar = 3 := by
  have h := fun i => faceCount_eq (i := i) fun _ => mem_complexProjectivePlaneNine
  obtain ⟨h1, h2, h3, h4, h5⟩ := cp2Nine_face_counts
  rw [eulerChar_eq_sum_faceCount (Set.toFinite _)
    (isHomologyManifold_complexProjectivePlaneNine ℚ).1, sum_range_succ, sum_range_succ,
    sum_range_succ, sum_range_succ, sum_range_one, h, h, h, h, h, h1, h2, h3, h4, h5]
  rfl

/-- The second Betti number of the complex projective plane over a field of characteristic two is
`1`, computed for the complex `complexProjectivePlaneNine`. This triangulation with 9 vertices meets
Kühnel's bound: `10 β_2 = binom (9 - 4) 3`. -/
theorem finrank_homology_complexProjectivePlaneNine (k : Type*) [Field k] [CharP k 2] :
    Module.finrank k (homologyOfCard k (augFaces complexProjectivePlaneNine) 3) = 1 ∧
      10 * Module.finrank k (homologyOfCard k (augFaces complexProjectivePlaneNine) 3) =
        (complexProjectivePlaneNine.faceCount 0 - 4).choose 3 := by
  have h := isHomologyManifold_complexProjectivePlaneNine k
  have hne := complexProjectivePlaneNine_ne_bot
  have h1 := h.isSemiEulerian.neg_one_pow_mul_eulerChar_sub (m := 2) two_ne_zero
    (hasBettiSymmetry_of_charTwo h hne) hne
  have h2 := h.choose_mul_middle_le_of_charTwo (m := 2) two_ne_zero hne
  have h4 : (2 * 2 + 1).choose (2 + 1) = 10 := by decide
  rw [faceCount_complexProjectivePlaneNine, h4] at h2
  rw [eulerChar_complexProjectivePlaneNine] at h1
  rw [show 2 + 1 = 3 from rfl] at h1 h2
  have h3 : Module.finrank k (homologyOfCard k (augFaces complexProjectivePlaneNine) 3) = 1 := by
    omega
  rw [h3, faceCount_complexProjectivePlaneNine]
  exact ⟨rfl, by decide⟩

end TopComb.ManifoldFaceNumbers
