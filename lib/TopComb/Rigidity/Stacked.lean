module

public import TopComb.Combinatorics.Pseudomanifold.Stacking
public import TopComb.Rigidity.LowerBound

/-!
# The face numbers of stacked spheres

A stacked `n`-sphere arises from the boundary of an `(n + 1)`-simplex by subdivisions of facets
(`TopComb.Pseudomanifold.IsStacked n B`). Each such step adds one vertex, `C(n + 1, j)` faces of
each dimension `j < n`, and `n` facets. Hence the stacked spheres have equality in the lower bound
theorem.

* `TopComb.Rigidity.faceCount_stellarSubdivision_facet`,
  `TopComb.Rigidity.faceCount_stellarSubdivision_facet_self`: the face numbers of a complex stacked
  at a facet.
* `TopComb.Rigidity.faceCount_of_isStacked`: `f_j + j C(n + 2, j + 1) = C(n + 1, j) f_0` for
  `j < n`.
* `TopComb.Rigidity.faceCount_facets_of_isStacked`: `f_n + (n + 2) (n - 1) = n f_0` for `n ≥ 1`.
* `TopComb.Rigidity.faceCount_le_of_isStacked`: **the stacked spheres have the smallest face
  numbers** among all finite normal pseudomanifolds with the same dimension and number of vertices.

## References

* D. Barnette, *A proof of the lower bound conjecture for convex polytopes*, Pacific J. Math. 46
  (1973), 349–354.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopComb.Pseudomanifold

namespace TopComb.Rigidity

variable {ι : Type*} [DecidableEq ι] {K B : PreAbstractSimplicialComplex ι} {n : ℕ}

/-- The faces with `j + 1` elements of a complex that is stacked at the facet `W` with the vertex
`v`. -/
theorem setOf_mem_stellarSubdivision_facet (hB : B.IsPure n) {W : Finset ι} (hW : W ∈ B)
    (hWc : W.card = n + 1) {v : ι} (hv : ({v} : Finset ι) ∉ B) (j : ℕ) :
    {τ | τ ∈ stellarSubdivision B W v ∧ τ.card = j + 1} =
      ({τ | τ ∈ B ∧ τ.card = j + 1} \ {W}) ∪
        (((W.powersetCard j).erase W).image (insert v) : Finset (Finset ι)) := by
  have hvB : ∀ τ ∈ B, v ∉ τ := fun τ hτ hvτ => hv ((B.isRelLowerSet_faces hτ).2
    (Finset.singleton_subset_iff.mpr hvτ) (Finset.singleton_nonempty v))
  ext τ
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Finset.coe_image, Set.mem_image,
    Finset.mem_coe, Finset.mem_erase, Finset.mem_powersetCard]
  change _ ∧ _ ↔ ((_ ∧ _) ∧ _) ∨ _
  rw [mem_stellarSubdivision_facet_iff hB hW hWc]
  constructor
  · rintro ⟨⟨hvτ, hτ, hne⟩ | ⟨hvτ, hsub, hne⟩, hc⟩
    · exact Or.inl ⟨⟨hτ, hc⟩, hne⟩
    · exact Or.inr ⟨τ.erase v, ⟨hne, hsub, by rw [Finset.card_erase_of_mem hvτ, hc]; rfl⟩,
        Finset.insert_erase hvτ⟩
  · rintro (⟨⟨hτ, hc⟩, hne⟩ | ⟨ρ, ⟨hne, hsub, hc⟩, rfl⟩)
    · exact ⟨Or.inl ⟨hvB τ hτ, hτ, hne⟩, hc⟩
    · have hvρ : v ∉ ρ := fun h => hvB W hW (hsub h)
      exact ⟨Or.inr ⟨Finset.mem_insert_self v ρ, by rwa [Finset.erase_insert hvρ], by
        rwa [Finset.erase_insert hvρ]⟩, by rw [Finset.card_insert_of_notMem hvρ, hc]⟩

theorem faceCount_stellarSubdivision_eq (hfin : B.faces.Finite) (hB : B.IsPure n) {W : Finset ι}
    (hW : W ∈ B) (hWc : W.card = n + 1) {v : ι} (hv : ({v} : Finset ι) ∉ B) (j : ℕ) :
    (stellarSubdivision B W v).faceCount j =
      ({τ | τ ∈ B ∧ τ.card = j + 1} \ {W} : Set (Finset ι)).ncard +
        ((W.powersetCard j).erase W).card := by
  have hvB : ∀ τ ∈ B, v ∉ τ := fun τ hτ hvτ => hv ((B.isRelLowerSet_faces hτ).2
    (Finset.singleton_subset_iff.mpr hvτ) (Finset.singleton_nonempty v))
  rw [faceCount_def, setOf_mem_stellarSubdivision_facet hB hW hWc hv, Set.ncard_union_eq _
    (hfin.subset fun τ (hτ : τ ∈ {τ | τ ∈ B ∧ τ.card = j + 1} \ {W}) => hτ.1.1)
      (Finset.finite_toSet _),
    Set.ncard_coe_finset, Finset.card_image_of_injOn]
  · intro s hs t ht hst
    have hs' := (Finset.mem_powersetCard.mp (Finset.mem_erase.mp hs).2).1
    have ht' := (Finset.mem_powersetCard.mp (Finset.mem_erase.mp ht).2).1
    have h : insert v s = insert v t := hst
    rw [← Finset.erase_insert fun h => hvB W hW (hs' h), h,
      Finset.erase_insert fun h => hvB W hW (ht' h)]
  · refine Set.disjoint_left.mpr fun τ hτ hτ' => ?_
    obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp hτ'
    exact hvB _ hτ.1.1 (Finset.mem_insert_self v ρ)

/-- Stacking at a facet of dimension `n` adds `C(n + 1, j)` faces of each dimension `j < n`. -/
theorem faceCount_stellarSubdivision_facet (hfin : B.faces.Finite) (hB : B.IsPure n) {W : Finset ι}
    (hW : W ∈ B) (hWc : W.card = n + 1) {v : ι} (hv : ({v} : Finset ι) ∉ B) {j : ℕ} (hj : j < n) :
    (stellarSubdivision B W v).faceCount j = B.faceCount j + (n + 1).choose j := by
  rw [faceCount_stellarSubdivision_eq hfin hB hW hWc hv, Finset.erase_eq_of_notMem,
    Finset.card_powersetCard, hWc, Set.sdiff_singleton_eq_self, ← faceCount_def]
  · rintro ⟨-, h⟩
    omega
  · rw [Finset.mem_powersetCard]
    rintro ⟨-, h⟩
    omega

/-- Stacking at a facet of dimension `n` replaces this facet by `n + 1` facets. -/
theorem faceCount_stellarSubdivision_facet_self (hfin : B.faces.Finite) (hB : B.IsPure n)
    {W : Finset ι} (hW : W ∈ B) (hWc : W.card = n + 1) {v : ι} (hv : ({v} : Finset ι) ∉ B) :
    (stellarSubdivision B W v).faceCount n = B.faceCount n + n := by
  have hWm : W ∈ {τ | τ ∈ B ∧ τ.card = n + 1} := ⟨hW, hWc⟩
  have h := Set.ncard_sdiff_singleton_add_one hWm (hfin.subset fun τ hτ => hτ.1)
  rw [faceCount_stellarSubdivision_eq hfin hB hW hWc hv, Finset.erase_eq_of_notMem,
    Finset.card_powersetCard, hWc, Nat.choose_succ_self_right, faceCount_def]
  · omega
  · rw [Finset.mem_powersetCard]
    rintro ⟨-, h⟩
    omega

omit [DecidableEq ι] in
theorem faceCount_simplexBoundary {V : Finset ι} {m j : ℕ} (hV : V.card = m) (hj : j + 1 < m) :
    (simplexBoundary V).faceCount j = m.choose (j + 1) := by
  rw [faceCount_def, ← hV, ← Finset.card_powersetCard, ← Set.ncard_coe_finset]
  congr 1
  ext s
  rw [Finset.mem_coe, Finset.mem_powersetCard]
  constructor
  · rintro ⟨hs, hc⟩
    exact ⟨(mem_simplexBoundary.mp hs).2.1, hc⟩
  · rintro ⟨hs, hc⟩
    refine ⟨mem_simplexBoundary.mpr ⟨Finset.card_pos.mp (by omega), hs, fun h => ?_⟩, hc⟩
    have := Finset.card_le_card h
    omega

theorem finite_and_isPure_of_isStacked (h : IsStacked n B) : B.faces.Finite ∧ B.IsPure n :=
  have h' := IsCombinatorialSphere.isClosedPseudomanifold h.isCombinatorialSphere
  ⟨h'.finite, h'.isWeakPseudomanifold.isPure⟩

/-- **The face numbers of stacked spheres**: `f_j + j C(n + 2, j + 1) = C(n + 1, j) f_0` for
`j < n`. -/
theorem faceCount_of_isStacked (h : IsStacked n B) {j : ℕ} (hj : j < n) :
    B.faceCount j + j * (n + 2).choose (j + 1) = (n + 1).choose j * B.faceCount 0 := by
  induction h with
  | simplexBoundary hV =>
    rw [faceCount_simplexBoundary hV (by omega), faceCount_simplexBoundary hV (by omega),
      Nat.choose_one_right]
    have e := Nat.add_one_mul_choose_eq (n + 1) j
    linarith
  | stack hB hσ hσc hv ih =>
    obtain ⟨hfin, hpure⟩ := finite_and_isPure_of_isStacked hB
    rw [faceCount_stellarSubdivision_facet hfin hpure hσ hσc hv hj,
      faceCount_stellarSubdivision_facet hfin hpure hσ hσc hv (by omega), Nat.choose_zero_right]
    linarith

/-- **The number of facets of stacked spheres**: `f_n + (n + 2) (n - 1) = n f_0` for `n ≥ 1`. -/
theorem faceCount_facets_of_isStacked (hn : 1 ≤ n) (h : IsStacked n B) :
    B.faceCount n + (n + 2) * (n - 1) = n * B.faceCount 0 := by
  induction h with
  | simplexBoundary hV =>
    rw [faceCount_simplexBoundary hV (by omega), faceCount_simplexBoundary hV (by omega),
      Nat.choose_one_right, Nat.choose_succ_self_right]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel]
    ring
  | stack hB hσ hσc hv ih =>
    obtain ⟨hfin, hpure⟩ := finite_and_isPure_of_isStacked hB
    rw [faceCount_stellarSubdivision_facet_self hfin hpure hσ hσc hv,
      faceCount_stellarSubdivision_facet hfin hpure hσ hσc hv (by omega), Nat.choose_zero_right]
    linarith

/-- **Barnette's lower bound theorem, comparison with stacked spheres.** If a finite normal
`n`-pseudomanifold `K`, `n ≥ 1`, and a stacked `n`-sphere `B` have the same number of vertices, then
`f_j(B) ≤ f_j(K)` for all `j`. -/
theorem faceCount_le_of_isStacked {κ : Type*} [DecidableEq κ] {B : PreAbstractSimplicialComplex κ}
    (hn : 1 ≤ n) (hB : IsStacked n B) (hfin : K.faces.Finite) (hK : IsNormalPseudomanifold K n)
    (h0 : B.faceCount 0 = K.faceCount 0) (j : ℕ) : B.faceCount j ≤ K.faceCount j := by
  rcases Nat.lt_trichotomy j n with hj | rfl | hj
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact h0.le
    · have h1 := faceCount_of_isStacked hB hj
      have h2 := choose_mul_faceCount_zero_le hj0 hj hfin hK
      rw [← h0] at h2
      omega
  · have h1 := faceCount_facets_of_isStacked hn hB
    have h2 := mul_faceCount_zero_le_facets hn hfin hK
    rw [← h0] at h2
    omega
  · rw [faceCount_eq_zero_of_bound (d := n + 1)
      (fun σ hσ => (finite_and_isPure_of_isStacked hB).2.card_le hσ) (by omega)]
    exact Nat.zero_le _

/-- Stacked spheres of dimension `n ≥ 2` have `h_1 = h_2`, that is, `g_2 = 0`. -/
theorem hNumber_two_of_isStacked (hn : 2 ≤ n) (h : IsStacked n B) :
    B.hNumber (n + 1) 2 = B.hNumber (n + 1) 1 := by
  have h1 := faceCount_of_isStacked h (j := 1) (by omega)
  rw [hNumber_two (by omega), hNumber_one (by omega)]
  have h3 : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
    rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right, add_comm]
  rw [Nat.choose_one_right, one_mul, h3] at h1
  zify at h1 ⊢
  linarith

end TopComb.Rigidity
