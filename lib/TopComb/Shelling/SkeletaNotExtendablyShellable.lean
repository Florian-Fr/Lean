module

public import TopComb.Connectivity.Polyhedron
public import TopComb.FaceNumbers.CohenMacaulay
public import TopComb.CohenMacaulay.Shellable
public import TopComb.Nerve.FiniteSubcomplexes
public import TopComb.Shelling.EchoComplexes

/-!
# Skeleta of simplices that are not extendably shellable

R. S. Simon asked in 1994 whether the skeleta of simplices are extendably shellable. This module
contains the counterexamples of D. Bolognini and P. Sentinelli: for every `d ≥ 3` the `d`-skeleton
of the simplex with `d + 13` vertices is not extendably shellable.

* `TopComb.isShellable_echo`: **the echo of a contractible shellable two-dimensional complex is
  shellable**.
* `TopComb.exists_contractible_not_isShellingCompletable`: an austere shellable complex contains a
  contractible shellable complex with the same faces of smaller dimension that is not shelling
  completable.
* `TopComb.quietTriangles`: the 21 triangles of a quiet contractible shellable complex with 8
  vertices.
* `TopComb.isShellable_echo_quietTriangles`, `TopComb.isAustere_echo_quietTriangles`,
  `TopComb.not_isShellingCompletable_echo_quietTriangles`: its echo.
* `TopComb.exists_not_isShellingCompletable`: **for `d ≥ 3` there is a contractible shellable
  complex of dimension `d` with `d + 13` vertices and 175 facets that is not shelling completable**.
* `TopComb.not_isExtendablyShellable_skeleton`: **for `d ≥ 3` the `d`-skeleton of the simplex with
  `d + 13` vertices is not extendably shellable**.

## References

* D. Bolognini, P. Sentinelli, *Non-extendably shellable skeleta of simplices*, arXiv:2605.24732.
* R. S. Simon, *Combinatorial properties of "cleanness"*, J. Algebra 167 (1994), 361-388.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex

namespace TopComb

variable {V : Type*}

/-! ### Contractible shellable complexes -/

/-- In a shelling order of a contractible complex no facet is attached along its whole boundary. -/
theorem not_isSpanningFacet_of_contractibleSpace {d m : ℕ} (hd : 1 ≤ d) {F : Fin m → Finset V}
    (hF : IsShellingOrder d F) (hc : ContractibleSpace (Nerve.Poly (ofFacets F))) (j : Fin m) :
    ¬ IsSpanningFacet F j := by
  classical
  set K := ofFacets F with hK
  have hm : 0 < m := j.pos
  obtain ⟨v, hv⟩ := card_pos.1 (by rw [IsShellingOrder.card_eq hF j]; omega : 0 < #(F j))
  have hvK : ({v} : Finset V) ∈ K :=
    mem_ofFacets_iff.2 ⟨singleton_nonempty v, j, singleton_subset_iff.2 hv⟩
  have : Nonempty {a : V // ({a} : Finset V) ∈ K} := ⟨⟨v, hvK⟩⟩
  have hsh : (PreCx.toCx K).IsShellable d := by
    rw [AbstractSimplicialComplex.isShellable_def]
    refine (isShellable_map_iff (Function.Embedding.subtype
      fun a : V => ({a} : Finset V) ∈ K).injective).1 ?_
    rw [PreCx.toCx_map]
    exact isShellable_iff.2 ⟨m, F, hF, rfl⟩
  obtain ⟨k, hk, ⟨e⟩⟩ :=
    PaperLib.AbstractSimplicialComplex.IsShellable.exists_realizationHomotopyEquivSphereBouquet hsh
  have hk0 : k = 0 := by
    by_contra hne
    refine TopCat.not_contractibleSpace_sphereBouquet_of_pos (Nat.one_le_iff_ne_zero.2 hne) hd ?_
    exact ((PreCx.polyHomeomorph (⊤ : AbstractSimplicialComplex V)
      (PreAbstractSimplicialComplex.le_top K)).symm.toHomotopyEquiv.trans e).symm.contractibleSpace
  have hh : K.hNumber (d + 1) (d + 1) = 0 := by
    rw [← PreCx.toCx_map (P := K), FaceNumbers.hNumber_map, hk, hk0, Nat.cast_zero]
  rw [hK] at hh
  exact fun h => (hF.forall_restrictionSet_ne_iff hm).2 hh j (isSpanningFacet_iff.1 h)

/-- **The echo of a contractible shellable complex** (Theorem 3.12 of arXiv:2605.24732). Let `K` be
a pure shellable complex of dimension two. If `K` is contractible, then its echo is shellable. -/
theorem isShellable_echo [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    (hK : K.IsShellable 2) (hc : ContractibleSpace (Nerve.Poly K)) : (echo K).IsShellable 3 := by
  obtain ⟨m, T, hT, rfl⟩ := isShellable_iff.1 hK
  obtain ⟨n, F, hF, h, -⟩ := exists_isShellingOrder_echo hT
    (not_isSpanningFacet_of_contractibleSpace one_le_two hT hc)
  exact isShellable_iff.2 ⟨n, F, hF, h.symm⟩

/-- **Contractible complexes that are not shelling completable** (Proposition 4.1 of
arXiv:2605.24732). Let `F` be a shelling order of an austere complex of dimension `d`. Without
the facets that are attached along their whole boundary it is a shelling order of a contractible
complex with the same faces of dimension less than `d`, and this complex is not shelling
completable. -/
theorem contractible_not_isShellingCompletable_nonSpanningComplex [Finite V] {d m : ℕ}
    (hm : 0 < m) {F : Fin m → Finset V} (hF : IsShellingOrder d F)
    (hA : IsAustere (ofFacets F) d) :
    (nonSpanningComplex F).IsShellable d ∧ ContractibleSpace (Nerve.Poly (nonSpanningComplex F)) ∧
      (∀ s, #s ≤ d → (s ∈ nonSpanningComplex F ↔ s ∈ ofFacets F)) ∧
      ¬ IsShellingCompletable (nonSpanningComplex F) d := by
  classical
  have hm' := IsShellingOrder.nonSpanningCount_pos hm hF
  have hsk : ∀ s, #s ≤ d → (s ∈ nonSpanningComplex F ↔ s ∈ ofFacets F) := by
    refine fun s hs => ⟨fun h => nonSpanningComplex_le_ofFacets F h, fun h => ?_⟩
    obtain ⟨hne, j, hj⟩ := mem_ofFacets_iff.1 h
    by_cases hsp : IsSpanningFacet F j
    · refine IsShellingOrder.mem_nonSpanningComplex_of_ssubset hF hsp hne ⟨hj, fun h => ?_⟩
      have := card_le_card h
      rw [IsShellingOrder.card_eq hF] at this
      omega
    · exact mem_nonSpanningComplex_iff.2 ⟨hne, j, hsp, hj⟩
  exact ⟨isShellable_iff.2 ⟨_, _, IsShellingOrder.isShellingOrder_nonSpanningFacets hF,
      nonSpanningComplex_def F⟩,
    Nerve.contractibleSpace_poly_of_collapsible
      (IsShellingOrder.collapsible_nonSpanningComplex hm hF), hsk,
    not_isShellingCompletable_of_isAustere hA (nonSpanningComplex_le_ofFacets F)
      (fun s hs hsd => (hsk s hsd).2 hs)
      ⟨_, nonSpanningComplex_def F ▸ CellShelling.isShelling_ofFn hm'
        (IsShellingOrder.isShellingOrder_nonSpanningFacets hF)⟩⟩

/-- An austere shellable complex contains a contractible shellable complex with the same faces of
smaller dimension that is not shelling completable. -/
theorem exists_contractible_not_isShellingCompletable [Finite V] {d : ℕ}
    {K : PreAbstractSimplicialComplex V} (hK : K.IsShellable d) (hK' : K ≠ ⊥) (hA : IsAustere K d) :
    ∃ L ≤ K, L.IsShellable d ∧ ContractibleSpace (Nerve.Poly L) ∧
      (∀ s, #s ≤ d → (s ∈ L ↔ s ∈ K)) ∧ ¬ IsShellingCompletable L d := by
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.1 hK
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => hK' (by subst h; exact ofFacets_zero F)
  exact ⟨nonSpanningComplex F, nonSpanningComplex_le_ofFacets F,
    contractible_not_isShellingCompletable_nonSpanningComplex hm hF hA⟩

/-! ### A quiet complex with eight vertices -/

/-- The 21 triangles of a quiet contractible shellable complex with 8 vertices (Section 4 of
arXiv:2605.24732), in the order of a shelling. The vertices are `0, …, 7`. -/
def quietTriangles : Fin 21 → Finset (Fin 8) :=
  ![{0, 3, 7}, {2, 3, 7}, {1, 2, 3}, {2, 3, 6}, {2, 5, 7}, {2, 4, 5}, {0, 5, 7}, {2, 4, 6},
    {1, 2, 5}, {0, 3, 6}, {0, 5, 6}, {0, 4, 5}, {1, 5, 6}, {1, 4, 6}, {1, 3, 4}, {0, 1, 4},
    {3, 4, 7}, {0, 1, 7}, {1, 6, 7}, {0, 1, 2}, {3, 4, 5}]

theorem isShellingOrder_quietTriangles : IsShellingOrder 2 quietTriangles := by
  rw [isShellingOrder_iff_diff_singleton]
  decide +kernel

theorem not_isSpanningFacet_quietTriangles (j : Fin 21) : ¬ IsSpanningFacet quietTriangles j := by
  have h : ∀ j, ∃ x ∈ quietTriangles j,
      ¬ ∃ i < j, (quietTriangles j).erase x ⊆ quietTriangles i := by
    decide +kernel
  obtain ⟨x, hx, hxj⟩ := h j
  exact fun hj => hxj (mem_restrictionSet_iff_erase_subset.1 (isSpanningFacet_iff.1 hj ▸ hx)).2

theorem isShellable_quietTriangles : (ofFacets quietTriangles).IsShellable 2 :=
  isShellable_iff.2 ⟨21, quietTriangles, isShellingOrder_quietTriangles, rfl⟩

theorem isQuiet_quietTriangles : IsQuiet (ofFacets quietTriangles) := by
  refine ⟨isShellable_quietTriangles.isPure, ⟨{0, 1, 3}, rfl, ?_⟩, ?_, fun S hS => ?_⟩
  · rw [mem_ofFacets_iff]
    decide +kernel
  · have h : ∀ s : Finset (Fin 8), #s ≤ 2 → ∃ j, s ⊆ quietTriangles j := by decide +kernel
    exact fun s hs hs2 => mem_ofFacets_iff.2 ⟨hs, h s hs2⟩
  · have h : ∀ S : Finset (Fin 8), #S = 4 → #{j | quietTriangles j ⊆ S} ≤ 2 := by decide +kernel
    refine le_trans ?_ (h S hS)
    rw [← card_image_of_injective _ isShellingOrder_quietTriangles.injective,
      ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun T hT => ?_) (finite_toSet _)
    obtain ⟨h1, h2, h3⟩ := hT
    obtain ⟨-, j, hj⟩ := mem_ofFacets_iff.1 h1
    have h4 : T = quietTriangles j := eq_of_subset_of_card_le hj (by
      rw [IsShellingOrder.card_eq isShellingOrder_quietTriangles, h2])
    exact mem_coe.2 (mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, h4 ▸ h3⟩, h4.symm⟩)

theorem contractibleSpace_quietTriangles :
    ContractibleSpace (Nerve.Poly (ofFacets quietTriangles)) :=
  Nerve.contractibleSpace_poly_of_collapsible
    (isShellingOrder_quietTriangles.collapsible_ofFacets (by omega) fun j h =>
      not_isSpanningFacet_quietTriangles j (isSpanningFacet_iff.2 h))

/-- The echo of the complex with the facets `quietTriangles` is austere. -/
theorem isAustere_echo_quietTriangles : IsAustere (echo (ofFacets quietTriangles)) 3 :=
  isAustere_echo isQuiet_quietTriangles

/-- The echo of the complex with the facets `quietTriangles` is shellable. -/
theorem isShellable_echo_quietTriangles : (echo (ofFacets quietTriangles)).IsShellable 3 :=
  isShellable_echo isShellable_quietTriangles contractibleSpace_quietTriangles

/-- The echo of the complex with the facets `quietTriangles` is not shelling completable. -/
theorem not_isShellingCompletable_echo_quietTriangles :
    ¬ IsShellingCompletable (echo (ofFacets quietTriangles)) 3 := by
  classical
  obtain ⟨m, F, hF, h⟩ := isShellable_iff.1 isShellable_echo_quietTriangles
  refine not_isShellingCompletable_of_isAustere isAustere_echo_quietTriangles le_rfl
    (fun s hs _ => hs) ⟨List.ofFn F, ?_⟩
  rw [h]
  refine CellShelling.isShelling_ofFn (Nat.pos_of_ne_zero fun h0 => ?_) hF
  subst h0
  have h1 : {(0, true)} ∈ echo (ofFacets quietTriangles) := by
    refine (mem_echo_iff isShellable_quietTriangles.isPure).2 ⟨by simp, ?_⟩
    exact mem_ofFacets_iff.2 ⟨by simp, 0, by decide⟩
  rw [h, mem_ofFacets_iff] at h1
  exact h1.2.elim fun i _ => i.elim0

theorem mem_echo_quietTriangles_iff {s : Finset (Fin 8 × Bool)} :
    s ∈ echo (ofFacets quietTriangles) ↔
      s.Nonempty ∧ #s ≤ 4 ∧ ∃ j, s.image Prod.fst ⊆ quietTriangles j := by
  rw [mem_echo_iff isShellable_quietTriangles.isPure, mem_ofFacets_iff, image_nonempty]
  tauto

theorem faceCount_quietTriangles (k : ℕ) : (ofFacets quietTriangles).faceCount k =
    #{s ∈ (univ : Finset (Fin 8)).powersetCard (k + 1) | ∃ j, s ⊆ quietTriangles j} := by
  rw [faceCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext s
  rw [Set.mem_ofPred_eq, mem_coe, mem_filter, mem_powersetCard_univ, mem_ofFacets_iff]
  constructor
  · rintro ⟨⟨-, h⟩, hs⟩
    exact ⟨hs, h⟩
  · rintro ⟨hs, h⟩
    exact ⟨⟨card_pos.1 (by omega), h⟩, hs⟩

/-- **The numbers of faces of the echo** with 1, 2, 3 and 4 vertices are 16, 120, 280 and 280
(Section 4 of arXiv:2605.24732). -/
theorem faceCount_echo_quietTriangles :
    (echo (ofFacets quietTriangles)).faceCount 0 = 16 ∧
    (echo (ofFacets quietTriangles)).faceCount 1 = 120 ∧
    (echo (ofFacets quietTriangles)).faceCount 2 = 280 ∧
    (echo (ofFacets quietTriangles)).faceCount 3 = 280 := by
  have h := faceCount_echo isShellable_quietTriangles.isPure
  have h0 : (ofFacets quietTriangles).faceCount 0 = 8 := by
    rw [faceCount_quietTriangles 0]
    decide +kernel
  have h1 : (ofFacets quietTriangles).faceCount 1 = 28 := by
    rw [faceCount_quietTriangles 1]
    decide +kernel
  have h2 : (ofFacets quietTriangles).faceCount 2 = 21 := by
    rw [faceCount_quietTriangles 2]
    decide +kernel
  omega

/-- **A contractible shellable complex of dimension three with 175 facets that is not shelling
completable.** -/
theorem exists_shellingOrder_not_isShellingCompletable :
    ∃ F : Fin 175 → Finset (Fin 8 × Bool), IsShellingOrder 3 F ∧ (∀ j, ¬ IsSpanningFacet F j) ∧
      (∀ v, ∃ j, v ∈ F j) ∧ ¬ IsShellingCompletable (ofFacets F) 3 := by
  classical
  obtain ⟨m, F, hF, h⟩ := isShellable_iff.1 isShellable_echo_quietTriangles
  obtain ⟨h0, h1, h2, h3⟩ := faceCount_echo_quietTriangles
  have hrange : ∀ G, G ∈ ofFacets F ∧ #G = 4 ↔ G ∈ univ.image F := fun G => by
    rw [mem_ofFacets_iff, mem_image]
    constructor
    · rintro ⟨⟨-, j, hj⟩, hG⟩
      exact ⟨j, mem_univ _, (eq_of_subset_of_card_le hj (by
        rw [IsShellingOrder.card_eq hF, hG])).symm⟩
    · rintro ⟨j, -, rfl⟩
      have := IsShellingOrder.card_eq hF j
      exact ⟨⟨card_pos.1 (by omega), j, Subset.rfl⟩, this⟩
  have hm : m = 280 := by
    rw [← h3, h, faceCount_def, show {G | G ∈ ofFacets F ∧ #G = 3 + 1} =
      ((univ.image F : Finset _) : Set (Finset (Fin 8 × Bool))) from Set.ext hrange,
      Set.ncard_coe_finset, card_image_of_injective _ hF.injective, card_univ, Fintype.card_fin]
  have hsp : spanningFacetCount F = 105 := by
    have h4 := IsShellingOrder.hNumber_top_eq_spanningFacetCount (by omega) hF
    rw [← h, hNumber_eq_sum le_rfl] at h4
    simp only [sum_range_succ, range_zero, sum_empty, augFaceCount_succ, augFaceCount_zero, h0, h1,
      h2, h3] at h4
    norm_num at h4
    exact_mod_cast h4.symm
  have hns : nonSpanningCount F = 175 := by
    have := nonSpanningCount_add_spanningFacetCount F
    omega
  obtain ⟨-, -, hsk, hcon⟩ := contractible_not_isShellingCompletable_nonSpanningComplex
    (by omega) hF (h ▸ isAustere_echo_quietTriangles)
  have hsh := IsShellingOrder.isShellingOrder_nonSpanningFacets hF
  have hnsp := not_isSpanningFacet_nonSpanningFacets F
  have hv : ∀ v, ∃ j, v ∈ nonSpanningFacets F j := by
    intro v
    have hvK : {v} ∈ ofFacets F := by
      rw [← h, mem_echo_quietTriangles_iff]
      refine ⟨singleton_nonempty v, by simp, ?_⟩
      rw [image_singleton]
      generalize v.1 = w
      revert w
      decide
    obtain ⟨-, j, hj⟩ := mem_ofFacets_iff.1
      (nonSpanningComplex_def F ▸ (hsk {v} (by simp)).2 hvK)
    exact ⟨j, singleton_subset_iff.1 hj⟩
  rw [nonSpanningComplex_def] at hcon
  revert hsh hnsp hv hcon
  generalize nonSpanningFacets F = F'
  revert F'
  rw [hns]
  exact fun F' hcon hsh hnsp hv => ⟨F', hsh, hnsp, hv, hcon⟩

/-! ### All dimensions -/

/-- **Complexes that are not shelling completable** (Theorem 4.2 of arXiv:2605.24732). Let `d ≥ 3`
and let `W` be a set of `d + 13` vertices. Then there is a complex with vertex set `W` that is
shellable of dimension `d`, contractible, has exactly 175 facets and is not shelling completable:
no shelling of the complex is an initial part of a shelling of the `d`-skeleton of the simplex on
`W`. -/
theorem exists_not_isShellingCompletable {W : Type*} [Fintype W] {d : ℕ} (hd : 3 ≤ d)
    (hW : Fintype.card W = d + 13) : ∃ K : PreAbstractSimplicialComplex W,
      K.IsShellable d ∧ ContractibleSpace (Nerve.Poly K) ∧ (∀ w, {w} ∈ K) ∧
      {F | Maximal (· ∈ K) F}.ncard = 175 ∧
      ∀ u v, CellShelling.IsShelling (augFaces K) u →
        ¬ CellShelling.IsShelling {s : Finset W | #s ≤ d + 1} (u ++ v) := by
  classical
  obtain ⟨F, hF, hsp, hv, hcon⟩ := exists_shellingOrder_not_isShellingCompletable
  obtain ⟨f⟩ : Nonempty (Fin 8 × Bool ↪ W) := Function.Embedding.nonempty_of_card_le (by
    rw [hW]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega)
  set σ : Finset W := (univ.map f)ᶜ with hσ'
  have hσ : ∀ w, w ∈ σ ↔ w ∉ Set.range f := fun w => by simp [hσ']
  have hd' : d = 3 + #σ := by
    rw [hσ', card_compl, card_map, hW, card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have hsh := isShellingOrder_joinFacets hσ hF
  have hjoin := ofFacets_joinFacets (F := F) hσ (by omega)
  have hnot := not_isShellingCompletable_simplexJoin hσ (by omega) hF hcon
  rw [← hjoin, ← hd'] at hnot
  rw [← hd'] at hsh
  refine ⟨ofFacets (joinFacets f σ F), isShellable_iff.2 ⟨_, _, hsh, rfl⟩, ?_, fun w => ?_, ?_,
    fun u v hu huv => hnot ?_⟩
  · exact Nerve.contractibleSpace_poly_of_collapsible (hsh.collapsible_ofFacets (by omega)
      fun j h => not_isSpanningFacet_joinFacets hσ hsp j (isSpanningFacet_iff.2 h))
  · rw [mem_ofFacets_iff]
    refine ⟨singleton_nonempty w, ?_⟩
    by_cases hw : w ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hw
      obtain ⟨j, hj⟩ := hv x
      exact ⟨j, singleton_subset_iff.2 (mem_union_left _ (mem_map_of_mem f hj))⟩
    · exact ⟨0, singleton_subset_iff.2 (mem_union_right _ ((hσ w).2 hw))⟩
  · rw [show {G | Maximal (· ∈ ofFacets (joinFacets f σ F)) G} =
      ((univ.image (joinFacets f σ F) : Finset _) : Set (Finset W)) from Set.ext fun G => by
        rw [Set.mem_ofPred_eq, Shelling.maximal_mem_ofFacets_iff (IsShellingOrder.card_eq hsh)]
        simp, Set.ncard_coe_finset, card_image_of_injective _ hsh.injective, card_univ,
      Fintype.card_fin]
  · exact (isShellingCompletable_iff_exists ⟨u, hu⟩).2 ⟨u, v, hu, huv⟩

/-- **Skeleta of simplices that are not extendably shellable** (Theorem 4.2 of arXiv:2605.24732).
For `d ≥ 3` the `d`-skeleton of the simplex with `d + 13` vertices, the complex of all sets with at
most `d + 1` vertices, is not extendably shellable. This gives a negative answer to a conjecture of
R. S. Simon. -/
theorem not_isExtendablyShellable_skeleton {d : ℕ} (hd : 3 ≤ d) :
    ¬ CellShelling.IsExtendablyShellable {s : Finset (Fin (d + 13)) | #s ≤ d + 1} := by
  obtain ⟨K, hK, -, hv, -, h⟩ := exists_not_isShellingCompletable (W := Fin (d + 13)) hd (by simp)
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.1 hK
  have hm : 0 < m := (mem_ofFacets_iff.1 (hv 0)).2.elim fun j _ => j.pos
  refine not_isExtendablyShellable_of_not_isShellingCompletable (K := ofFacets F)
    (fun a ha => ?_) fun hcon => ?_
  · have hu := CellShelling.isShelling_ofFn hm hF
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ((hu.mem_iff a).2 ha)
    exact IsShellingOrder.card_eq hF j
  · obtain ⟨v, hv⟩ := hcon _ (CellShelling.isShelling_ofFn hm hF)
    exact h _ v (CellShelling.isShelling_ofFn hm hF) hv

end TopComb
