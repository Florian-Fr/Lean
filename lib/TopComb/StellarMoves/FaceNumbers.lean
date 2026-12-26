module

public import TopComb.StellarMoves.Pachner
public import TopComb.FaceNumbers.CohenMacaulay
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.DehnSommerville

/-!
# Face numbers under stellar subdivisions and bistellar moves

The changes of the `f`-polynomial, the numbers of faces and the `h`-polynomial. All formulas follow
from the formulas for sums over the faces, `TopComb.StellarMoves.sum_augFaces_stellarSubdivision`
and `TopComb.StellarMoves.sum_augFaces_bistellarMove`.

* `TopComb.StellarMoves.fPolynomial_stellarSubdivision`,
  `TopComb.StellarMoves.hPolynomial_stellarSubdivision`: for a face `σ` with `s` vertices,
  `h(sd K) = h(K) + (X + X² + ⋯ + X^(s-1)) · h(link σ)`.
* `TopComb.StellarMoves.hNumber_le_hNumber_stellarSubdivision`: the `h`-numbers do not decrease if
  the `h`-numbers of the link are nonnegative.
* `TopComb.StellarMoves.fPolynomial_bistellarMove`,
  `TopComb.StellarMoves.faceCount_bistellarMove`, `TopComb.StellarMoves.hPolynomial_bistellarMove`:
  for a bistellar move at `(P, D)` with `p + q = d + 1` vertices,
  `h(N) = h(M) + (X^q - X^p) / (1 - X)`.
* `TopComb.StellarMoves.hNumber_sub_sub_eq_of_plHomeomorphic`: the differences `h_{d-i} - h_i` of a
  closed combinatorial manifold are invariants of its piecewise linear homeomorphism type. For
  spheres they are zero (the Dehn–Sommerville equations), because they are zero for the boundary of
  a simplex.

## References

* W. B. R. Lickorish, *Simplicial moves on complexes and manifolds*, Geom. Topol. Monogr. 2 (1999),
  299–320, arXiv:math/9911256, Section 5.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex Polynomial

namespace TopComb.StellarMoves

variable {ι : Type*} [DecidableEq ι] {K L M N : PreAbstractSimplicialComplex ι}
  {A B D P σ : Finset ι} {v : ι} {d n : ℕ}

/-! ### Sums over the faces -/

/-- The faces of a finite complex together with the empty set, as a `Finset`. The set
`TopComb.augFaces K` is defined for every complex; see `coe_augFaceFinset`. -/
noncomputable def augFaceFinset (hK : K.faces.Finite) : Finset (Finset ι) := insert ∅ hK.toFinset

theorem mem_augFaceFinset {hK : K.faces.Finite} : σ ∈ augFaceFinset hK ↔ σ = ∅ ∨ σ ∈ K := by
  rw [augFaceFinset, Finset.mem_insert, Set.Finite.mem_toFinset]; rfl

theorem mem_augFaceFinset_iff_augMem {hK : K.faces.Finite} : σ ∈ augFaceFinset hK ↔ AugMem K σ :=
  mem_augFaceFinset

theorem coe_augFaceFinset (hK : K.faces.Finite) :
    (augFaceFinset hK : Set (Finset ι)) = TopComb.augFaces K := Set.ext fun _ => mem_augFaceFinset

theorem finite_faces_link (hK : K.faces.Finite) (σ : Finset ι) : (link K σ).faces.Finite :=
  hK.subset fun _ h => (mem_link.1 h).1

/-- **Sums over the faces of a stellar subdivision.** -/
theorem sum_augFaces_stellarSubdivision {R : Type*} [AddCommGroup R] (hK : K.faces.Finite)
    (hσ : σ ∈ K) (hv : ({v} : Finset ι) ∉ K) (g : Finset ι → R) :
    ∑ τ ∈ augFaceFinset (finite_faces_stellarSubdivision (σ := σ) (v := v) hK), g τ =
      ∑ τ ∈ augFaceFinset hK, g τ - ∑ μ ∈ augFaceFinset (finite_faces_link hK σ), g (σ ∪ μ) +
        ∑ α ∈ σ.ssubsets, ∑ μ ∈ augFaceFinset (finite_faces_link hK σ), g (insert v (α ∪ μ)) := by
  have hσne := nonempty_of_mem hσ
  have hvσ := notMem_of_singleton_notMem hv hσ
  have hlink : ∀ {μ : Finset ι}, μ ∈ augFaceFinset (finite_faces_link hK σ) ↔
      Disjoint μ σ ∧ μ ∪ σ ∈ K := mem_augFaceFinset_iff_augMem.trans (augMem_link hσ)
  have hvμ : ∀ {μ : Finset ι}, μ ∈ augFaceFinset (finite_faces_link hK σ) → v ∉ μ := fun h h' =>
    notMem_of_singleton_notMem hv (hlink.1 h).2 (mem_union_left _ h')
  -- the faces of `K` that contain `σ`
  have h1 : ∑ τ ∈ (augFaceFinset hK).filter (σ ⊆ ·), g τ =
      ∑ μ ∈ augFaceFinset (finite_faces_link hK σ), g (σ ∪ μ) := by
    refine Finset.sum_bij' (fun τ _ => τ \ σ) (fun μ _ => σ ∪ μ) ?_ ?_ ?_ ?_ ?_
    · intro τ hτ
      rw [Finset.mem_filter, mem_augFaceFinset] at hτ
      refine hlink.2 ⟨sdiff_disjoint, ?_⟩
      rw [sdiff_union_of_subset hτ.2]
      exact hτ.1.resolve_left fun h => hσne.ne_empty (subset_empty.1 (h ▸ hτ.2))
    · intro μ hμ
      rw [Finset.mem_filter, mem_augFaceFinset, union_comm]
      exact ⟨.inr (hlink.1 hμ).2, subset_union_right⟩
    · intro τ hτ
      exact union_sdiff_of_subset (Finset.mem_filter.1 hτ).2
    · intro μ hμ
      rw [union_sdiff_left]
      exact sdiff_eq_self_of_disjoint (hlink.1 hμ).1
    · intro τ hτ
      rw [union_sdiff_of_subset (Finset.mem_filter.1 hτ).2]
  -- the faces that contain `v`
  have h2 :
      ∑ τ ∈ (augFaceFinset (finite_faces_stellarSubdivision (σ := σ) (v := v) hK)).filter (v ∈ ·),
        g τ =
      ∑ α ∈ σ.ssubsets, ∑ μ ∈ augFaceFinset (finite_faces_link hK σ), g (insert v (α ∪ μ)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij' (fun τ _ => (τ.erase v ∩ σ, τ.erase v \ σ))
      (fun x _ => insert v (x.1 ∪ x.2)) ?_ ?_ ?_ ?_ ?_
    · intro τ hτ
      rw [Finset.mem_filter, mem_augFaceFinset] at hτ
      have h3 := hτ.1.resolve_left fun h => notMem_empty v (h ▸ hτ.2)
      rw [mem_stellarSubdivision_iff] at h3
      obtain ⟨-, h4, h5⟩ := h3.resolve_left fun h => h.1 hτ.2
      rw [Finset.mem_product, Finset.mem_ssubsets, hlink, sdiff_union_self_eq_union]
      exact ⟨inter_subset_right.ssubset_of_ne fun h => h4 (inter_eq_right.1 h), sdiff_disjoint, h5⟩
    · rintro ⟨α, μ⟩ hx
      rw [Finset.mem_product, Finset.mem_ssubsets] at hx
      obtain ⟨hα, hμ⟩ := hx
      have hvα : v ∉ α := fun h => hvσ (hα.subset h)
      rw [Finset.mem_filter, mem_augFaceFinset]
      refine ⟨.inr ?_, mem_insert_self _ _⟩
      rw [insert_mem_stellarSubdivision_iff fun h => (mem_union.1 h).elim hvα (hvμ hμ)]
      refine ⟨fun h => hα.not_subset fun x hx => ?_, ?_⟩
      · exact (mem_union.1 (h hx)).resolve_right fun h' => disjoint_left.1 (hlink.1 hμ).1 h' hx
      · convert (hlink.1 hμ).2 using 1
        ext x
        have h7 : α ⊆ σ := (show α ⊂ σ from hα).subset
        have := @h7 x
        simp only [mem_union]
        tauto
    · intro τ hτ
      rw [union_comm, sdiff_union_inter, insert_erase (Finset.mem_filter.1 hτ).2]
    · rintro ⟨α, μ⟩ hx
      rw [Finset.mem_product, Finset.mem_ssubsets] at hx
      obtain ⟨hα, hμ⟩ := hx
      have hvα : v ∉ α := fun h => hvσ (hα.subset h)
      have hd := (hlink.1 hμ).1
      have e : (insert v (α ∪ μ)).erase v = α ∪ μ :=
        erase_insert fun h => (mem_union.1 h).elim hvα (hvμ hμ)
      refine Prod.ext ?_ ?_
      · change (insert v (α ∪ μ)).erase v ∩ σ = α
        rw [e, union_inter_distrib_right, inter_eq_left.2 hα.subset,
          disjoint_iff_inter_eq_empty.1 hd, union_empty]
      · change (insert v (α ∪ μ)).erase v \ σ = μ
        rw [e, union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 hα.subset, empty_union,
          sdiff_eq_self_of_disjoint hd]
    · intro τ hτ
      rw [union_comm, sdiff_union_inter, insert_erase (Finset.mem_filter.1 hτ).2]
  -- the other faces
  have h3 : (augFaceFinset (finite_faces_stellarSubdivision (σ := σ) (v := v) hK)).filter (v ∉ ·) =
      (augFaceFinset hK).filter (¬ σ ⊆ ·) := by
    ext τ
    rw [Finset.mem_filter, Finset.mem_filter, mem_augFaceFinset, mem_augFaceFinset]
    constructor
    · rintro ⟨rfl | h, h'⟩
      · exact ⟨.inl rfl, fun h => hσne.ne_empty (subset_empty.1 h)⟩
      · have := (mem_stellarSubdivision_iff_of_notMem h').1 h
        exact ⟨.inr this.1, this.2⟩
    · rintro ⟨rfl | h, h'⟩
      · exact ⟨.inl rfl, notMem_empty _⟩
      · have hvτ := notMem_of_singleton_notMem hv h
        exact ⟨.inr ((mem_stellarSubdivision_iff_of_notMem hvτ).2 ⟨h, h'⟩), hvτ⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ (v ∈ ·), h2, h3,
    ← Finset.sum_filter_add_sum_filter_not (augFaceFinset hK) (σ ⊆ ·), h1]
  abel

/-- **Sums over the faces after a bistellar move.** -/
theorem sum_augFaces_bistellarMove {R : Type*} [AddCommGroup R] (hM : M.faces.Finite)
    (hN : (bistellarMove M P D).faces.Finite) (hP : P ∈ M) (hDne : D.Nonempty) (hD : D ∉ M)
    (hl : link M P = simplexBoundary D) (g : Finset ι → R) :
    ∑ τ ∈ augFaceFinset hN, g τ = ∑ τ ∈ augFaceFinset hM, g τ - ∑ α ∈ D.ssubsets, g (P ∪ α) +
      ∑ β ∈ P.ssubsets, g (D ∪ β) := by
  have hPne := nonempty_of_mem hP
  have hPD := disjoint_of_link_eq hP hD hl
  have hlP : ∀ {α : Finset ι}, α ∈ D.ssubsets ↔ Disjoint α P ∧ α ∪ P ∈ M := fun {α} => by
    rw [← augMem_link hP, hl, augMem_simplexBoundary hDne, Finset.mem_ssubsets]
  have key : ∀ {E F : Finset ι}, Disjoint E F → ∀ (S : Finset (Finset ι)),
      (∀ τ, τ ∈ S ↔ E ⊆ τ ∧ τ ⊆ E ∪ F ∧ ¬ F ⊆ τ) → ∑ τ ∈ S, g τ = ∑ α ∈ F.ssubsets, g (E ∪ α) := by
    intro E F hEF S hS
    refine Finset.sum_bij' (fun τ _ => τ \ E) (fun α _ => E ∪ α) ?_ ?_ ?_ ?_ ?_
    · intro τ hτ
      obtain ⟨h1, h2, h3⟩ := (hS τ).1 hτ
      rw [Finset.mem_ssubsets]
      refine ⟨sdiff_le_iff.2 h2, fun h => h3 (h.trans sdiff_subset)⟩
    · intro α hα
      rw [Finset.mem_ssubsets] at hα
      refine (hS _).2 ⟨subset_union_left, union_subset_union Finset.Subset.rfl hα.subset,
        fun h => ?_⟩
      exact hα.not_subset fun x hx => (mem_union.1 (h hx)).resolve_left (disjoint_right.1 hEF hx)
    · exact fun τ hτ => union_sdiff_of_subset ((hS τ).1 hτ).1
    · intro α hα
      rw [Finset.mem_ssubsets] at hα
      rw [union_sdiff_left]
      exact sdiff_eq_self_of_disjoint (disjoint_of_subset_left hα.subset hEF.symm)
    · intro τ hτ
      rw [union_sdiff_of_subset ((hS τ).1 hτ).1]
  -- the removed faces
  have h1 : ∑ τ ∈ (augFaceFinset hM).filter (P ⊆ ·), g τ = ∑ α ∈ D.ssubsets, g (P ∪ α) := by
    refine key hPD _ fun τ => ?_
    rw [Finset.mem_filter, mem_augFaceFinset]
    constructor
    · rintro ⟨h, h'⟩
      have h := h.resolve_left fun h => hPne.ne_empty (subset_empty.1 (h ▸ h'))
      have h2 : τ \ P ∈ D.ssubsets :=
        hlP.2 ⟨sdiff_disjoint, by rwa [sdiff_union_of_subset h']⟩
      rw [Finset.mem_ssubsets] at h2
      exact ⟨h', sdiff_le_iff.1 h2.subset, fun h3 => hD (mem_of_subset h h3 hDne)⟩
    · rintro ⟨h2, h3, h4⟩
      refine ⟨.inr ?_, h2⟩
      have h5 : τ \ P ∈ D.ssubsets := by
        rw [Finset.mem_ssubsets]
        exact ⟨sdiff_le_iff.2 h3, fun h => h4 (h.trans sdiff_subset)⟩
      have := (hlP.1 h5).2
      rwa [sdiff_union_of_subset h2] at this
  -- the inserted faces
  have h2 : ∑ τ ∈ (augFaceFinset hN).filter (D ⊆ ·), g τ = ∑ β ∈ P.ssubsets, g (D ∪ β) := by
    refine key hPD.symm _ fun τ => ?_
    rw [Finset.mem_filter, mem_augFaceFinset, mem_bistellarMove hPne hPD]
    constructor
    · rintro ⟨h, h'⟩
      rcases h with rfl | ⟨h, -⟩ | ⟨-, h3, h4⟩
      · exact absurd (subset_empty.1 h') hDne.ne_empty
      · exact absurd (mem_of_subset h h' hDne) hD
      · exact ⟨h', union_comm P D ▸ h3, h4⟩
    · rintro ⟨h2, h3, h4⟩
      exact ⟨.inr (.inr ⟨hDne.mono h2, union_comm P D ▸ h3, h4⟩), h2⟩
  have h3 : (augFaceFinset hN).filter (¬ D ⊆ ·) = (augFaceFinset hM).filter (¬ P ⊆ ·) := by
    ext τ
    rw [Finset.mem_filter, Finset.mem_filter, mem_augFaceFinset, mem_augFaceFinset,
      mem_bistellarMove hPne hPD]
    constructor
    · rintro ⟨h, h'⟩
      rcases h with rfl | ⟨h, h4⟩ | ⟨h5, h3, h4⟩
      · exact ⟨.inl rfl, fun h => hPne.ne_empty (subset_empty.1 h)⟩
      · exact ⟨.inr h, h4⟩
      · refine ⟨.inr ?_, h4⟩
        have h6 : τ \ P ∈ D.ssubsets := by
          rw [Finset.mem_ssubsets]
          exact ⟨sdiff_le_iff.2 h3, fun h => h' (h.trans sdiff_subset)⟩
        have := (hlP.1 h6).2
        rw [sdiff_union_self_eq_union] at this
        exact mem_of_subset this subset_union_left h5
    · rintro ⟨rfl | h, h'⟩
      · exact ⟨.inl rfl, fun h => hDne.ne_empty (subset_empty.1 h)⟩
      · exact ⟨.inr (.inl ⟨h, h'⟩), fun h3 => hD (mem_of_subset h h3 hDne)⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ (D ⊆ ·), h2, h3,
    ← Finset.sum_filter_add_sum_filter_not (augFaceFinset hM) (P ⊆ ·), h1]
  abel

/-! ### Sums over the proper subsets of a set -/

theorem powerset_eq_insert (σ : Finset ι) : σ.powerset = insert σ σ.ssubsets :=
  (Finset.insert_erase (Finset.mem_powerset_self σ)).symm

theorem sum_ssubsets_pow (σ : Finset ι) :
    ∑ α ∈ σ.ssubsets, (Polynomial.X : ℤ[X]) ^ α.card =
      (1 + Polynomial.X) ^ σ.card - Polynomial.X ^ σ.card := by
  have h := Finset.sum_pow_mul_eq_add_pow (Polynomial.X : ℤ[X]) 1 σ
  simp only [one_pow, mul_one] at h
  rw [powerset_eq_insert σ, Finset.sum_insert (by simp)] at h
  rw [add_comm 1 Polynomial.X, ← h]
  ring

theorem sum_ssubsets_pow_mul (σ : Finset ι) :
    ∑ α ∈ σ.ssubsets, (Polynomial.X : ℤ[X]) ^ α.card * (1 - Polynomial.X) ^ (σ.card - 1 - α.card) =
      ∑ i ∈ Finset.range σ.card, Polynomial.X ^ i := by
  have hX : (1 - Polynomial.X : ℤ[X]) ≠ 0 := fun h => by
    have := congrArg (Polynomial.eval 0) h
    simp at this
  have h := Finset.sum_pow_mul_eq_add_pow (Polynomial.X : ℤ[X]) (1 - Polynomial.X) σ
  rw [powerset_eq_insert σ, Finset.sum_insert (by simp)] at h
  simp only [Nat.sub_self, pow_zero, mul_one, add_sub_cancel, one_pow] at h
  have h2 : (∑ α ∈ σ.ssubsets,
      (Polynomial.X : ℤ[X]) ^ α.card * (1 - Polynomial.X) ^ (σ.card - 1 - α.card)) *
      (1 - Polynomial.X) =
      ∑ α ∈ σ.ssubsets, (Polynomial.X : ℤ[X]) ^ α.card *
        (1 - Polynomial.X) ^ (σ.card - α.card) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα => ?_
    have := card_lt_card (Finset.mem_ssubsets.1 hα)
    rw [mul_assoc, ← pow_succ]
    congr 2
    omega
  refine mul_right_cancel₀ hX ?_
  rw [h2, eq_sub_of_add_eq' h, geom_sum_mul_neg]

/-! ### Stellar subdivisions -/

theorem card_le_of_mem_link (hσ : σ ∈ K) (hd : ∀ τ ∈ K, τ.card ≤ d) :
    ∀ μ, AugMem (link K σ) μ → μ.card ≤ d - σ.card := by
  intro μ hμ
  rw [augMem_link hσ] at hμ
  have := hd _ hμ.2
  rw [card_union_of_disjoint hμ.1] at this
  omega

theorem card_le_of_mem_stellarSubdivision (hd : ∀ τ ∈ K, τ.card ≤ d) :
    ∀ τ ∈ stellarSubdivision K σ v, τ.card ≤ d := by
  intro τ hτ
  rcases mem_stellarSubdivision_iff.1 hτ with ⟨-, h, -⟩ | ⟨h1, h2, h3⟩
  · exact hd τ h
  · refine le_trans ?_ (hd _ h3)
    have h4 : τ.erase v ⊂ τ.erase v ∪ σ :=
      subset_union_left.ssubset_of_ne fun h => h2 (h ▸ subset_union_right)
    have := card_lt_card h4
    rw [card_erase_of_mem h1] at this
    omega

theorem sum_link_eq {R : Type*} [AddCommMonoid R] (hK : K.faces.Finite) (hσ : σ ∈ K)
    (g h : Finset ι → R) (hgh : ∀ μ, Disjoint μ σ → μ ∪ σ ∈ K → g μ = h μ) :
    ∑ μ ∈ augFaceFinset (finite_faces_link hK σ), g μ =
      ∑ μ ∈ augFaceFinset (finite_faces_link hK σ), h μ :=
  Finset.sum_congr rfl fun μ hμ => by
    have := (augMem_link hσ).1 (mem_augFaceFinset_iff_augMem.1 hμ)
    exact hgh μ this.1 this.2

/-- The number of vertices of the faces that contain the vertex of the subdivision. -/
theorem card_insert_union (hσ : σ ∈ K) (hv : ({v} : Finset ι) ∉ K) {α μ : Finset ι} (hα : α ⊂ σ)
    (hμ : Disjoint μ σ) (hμK : μ ∪ σ ∈ K) : (insert v (α ∪ μ)).card = α.card + μ.card + 1 := by
  rw [card_insert_of_notMem, card_union_of_disjoint (disjoint_of_subset_left hα.subset hμ.symm)]
  intro h
  rcases mem_union.1 h with h | h
  · exact notMem_of_singleton_notMem hv hσ (hα.subset h)
  · exact notMem_of_singleton_notMem hv hμK (mem_union_left _ h)

/-- **The `f`-polynomial of a stellar subdivision** at a face `σ` with `s` vertices:
`f(sd K) = f(K) + (X ((1 + X)^s - X^s) - X^s) f(link σ)`. -/
theorem fPolynomial_stellarSubdivision (hK : K.faces.Finite) (hσ : σ ∈ K)
    (hv : ({v} : Finset ι) ∉ K) (hd : ∀ τ ∈ K, τ.card ≤ d) :
    (stellarSubdivision K σ v).fPolynomial d = K.fPolynomial d +
      (Polynomial.X * ((1 + Polynomial.X) ^ σ.card - Polynomial.X ^ σ.card) -
        Polynomial.X ^ σ.card) * (link K σ).fPolynomial (d - σ.card) := by
  have hσne := nonempty_of_mem hσ
  rw [fPolynomial_eq_sum_augFaces
      (fun _ => mem_augFaceFinset (hK := finite_faces_stellarSubdivision hK))
      (card_le_of_mem_stellarSubdivision hd),
    fPolynomial_eq_sum_augFaces (fun _ => mem_augFaceFinset (hK := hK)) hd,
    fPolynomial_eq_sum_augFaces (fun _ => mem_augFaceFinset (hK := finite_faces_link hK σ))
      (fun μ hμ => card_le_of_mem_link hσ hd μ (.inr hμ)),
    sum_augFaces_stellarSubdivision hK hσ hv, ← sum_ssubsets_pow _]
  have h1 : ∑ μ ∈ augFaceFinset (finite_faces_link hK σ), (Polynomial.X : ℤ[X]) ^ (σ ∪ μ).card =
      Polynomial.X ^ σ.card *
        ∑ μ ∈ augFaceFinset (finite_faces_link hK σ), Polynomial.X ^ μ.card := by
    rw [Finset.mul_sum]
    refine sum_link_eq hK hσ _ _ fun μ h _ => ?_
    rw [card_union_of_disjoint h.symm, pow_add]
  have h2 : ∑ α ∈ σ.ssubsets, ∑ μ ∈ augFaceFinset (finite_faces_link hK σ),
      (Polynomial.X : ℤ[X]) ^ (insert v (α ∪ μ)).card =
      Polynomial.X * (∑ α ∈ σ.ssubsets, Polynomial.X ^ α.card) *
        ∑ μ ∈ augFaceFinset (finite_faces_link hK σ), Polynomial.X ^ μ.card := by
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_link_eq hK hσ _ _ fun μ h h' => ?_
    rw [card_insert_union hσ hv (Finset.mem_ssubsets.1 hα) h h']
    ring
  rw [h1, h2]
  ring

/-- **The `h`-polynomial of a stellar subdivision** at a face `σ` with `s` vertices:
`h(sd K) = h(K) + (X + X² + ⋯ + X^(s-1)) h(link σ)`. -/
theorem hPolynomial_stellarSubdivision (hK : K.faces.Finite) (hσ : σ ∈ K)
    (hv : ({v} : Finset ι) ∉ K) (hd : ∀ τ ∈ K, τ.card ≤ d) :
    (stellarSubdivision K σ v).hPolynomial d = K.hPolynomial d +
      (∑ i ∈ Finset.range (σ.card - 1), Polynomial.X ^ (i + 1)) *
        (link K σ).hPolynomial (d - σ.card) := by
  have hσne := nonempty_of_mem hσ
  have hs : 0 < σ.card := card_pos.2 hσne
  have hsd : σ.card ≤ d := hd σ hσ
  rw [hPolynomial_eq_sum_augFaces
      (fun _ => mem_augFaceFinset (hK := finite_faces_stellarSubdivision hK))
      (card_le_of_mem_stellarSubdivision hd),
    hPolynomial_eq_sum_augFaces (fun _ => mem_augFaceFinset (hK := hK)) hd,
    hPolynomial_eq_sum_augFaces (fun _ => mem_augFaceFinset (hK := finite_faces_link hK σ))
      (fun μ hμ => card_le_of_mem_link hσ hd μ (.inr hμ)),
    sum_augFaces_stellarSubdivision hK hσ hv
      (fun τ => (Polynomial.X : ℤ[X]) ^ τ.card * (1 - Polynomial.X) ^ (d - τ.card))]
  set S := ∑ μ ∈ augFaceFinset (finite_faces_link hK σ),
    (Polynomial.X : ℤ[X]) ^ μ.card * (1 - Polynomial.X) ^ (d - σ.card - μ.card)
  have h1 : ∑ μ ∈ augFaceFinset (finite_faces_link hK σ),
      (Polynomial.X : ℤ[X]) ^ (σ ∪ μ).card * (1 - Polynomial.X) ^ (d - (σ ∪ μ).card) =
        Polynomial.X ^ σ.card * S := by
    rw [Finset.mul_sum]
    refine sum_link_eq hK hσ _ _ fun μ h _ => ?_
    rw [card_union_of_disjoint h.symm, pow_add, Nat.sub_sub, mul_assoc]
  have h2 : ∑ α ∈ σ.ssubsets, ∑ μ ∈ augFaceFinset (finite_faces_link hK σ),
      (Polynomial.X : ℤ[X]) ^ (insert v (α ∪ μ)).card *
        (1 - Polynomial.X) ^ (d - (insert v (α ∪ μ)).card) =
      Polynomial.X * (∑ i ∈ Finset.range σ.card, Polynomial.X ^ i) * S := by
    rw [← sum_ssubsets_pow_mul _, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_link_eq hK hσ _ _ fun μ h h' => ?_
    have h3 := card_lt_card (Finset.mem_ssubsets.1 hα)
    have h4 := hd _ h'
    rw [card_union_of_disjoint h] at h4
    rw [card_insert_union hσ hv (Finset.mem_ssubsets.1 hα) h h',
      show d - (α.card + μ.card + 1) = (σ.card - 1 - α.card) + (d - σ.card - μ.card) by omega]
    ring
  have h3 : Polynomial.X * (∑ i ∈ Finset.range σ.card, (Polynomial.X : ℤ[X]) ^ i) =
      ∑ i ∈ Finset.range (σ.card - 1), Polynomial.X ^ (i + 1) + Polynomial.X ^ σ.card := by
    obtain ⟨s, hs'⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    rw [hs', Finset.mul_sum, Nat.succ_eq_add_one, Nat.add_sub_cancel, Finset.sum_range_succ]
    simp only [pow_succ']
  rw [h1, h2, h3]
  ring

/-- **The `h`-numbers of a stellar subdivision.** -/
theorem hNumber_stellarSubdivision (hK : K.faces.Finite) (hσ : σ ∈ K)
    (hv : ({v} : Finset ι) ∉ K) (hd : ∀ τ ∈ K, τ.card ≤ d) (j : ℕ) :
    (stellarSubdivision K σ v).hNumber d j = K.hNumber d j +
      ∑ i ∈ Finset.range (σ.card - 1),
        if i + 1 ≤ j then (link K σ).hNumber (d - σ.card) (j - (i + 1)) else 0 := by
  rw [hNumber_def, hPolynomial_stellarSubdivision hK hσ hv hd, coeff_add, Finset.sum_mul,
    finsetSum_coeff]
  simp only [coeff_X_pow_mul', coeff_hPolynomial]

/-- **Monotonicity.** If the `h`-numbers of the link of `σ` are nonnegative, for example if the
complex is Cohen–Macaulay, then the subdivision at `σ` does not decrease the `h`-numbers. -/
theorem hNumber_le_hNumber_stellarSubdivision (hK : K.faces.Finite) (hσ : σ ∈ K)
    (hv : ({v} : Finset ι) ∉ K) (hd : ∀ τ ∈ K, τ.card ≤ d)
    (hl : ∀ i, 0 ≤ (link K σ).hNumber (d - σ.card) i) (j : ℕ) :
    K.hNumber d j ≤ (stellarSubdivision K σ v).hNumber d j := by
  rw [hNumber_stellarSubdivision hK hσ hv hd]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ?_)
  split_ifs
  exacts [hl _, le_rfl]

/-! ### Bistellar moves -/

theorem card_le_of_mem_bistellarMove (hPne : P.Nonempty) (hPD : Disjoint P D)
    (hd : ∀ τ ∈ M, τ.card ≤ d) (hcard : P.card + D.card ≤ d + 1) :
    ∀ τ ∈ bistellarMove M P D, τ.card ≤ d := by
  intro τ hτ
  rcases (mem_bistellarMove hPne hPD).1 hτ with h | ⟨-, h1, h2⟩
  · exact hd τ h.1
  · have := card_lt_card (h1.ssubset_of_ne fun h => h2 (h ▸ subset_union_left))
    rw [card_union_of_disjoint hPD] at this
    omega

theorem finite_faces_bistellarMove (hM : M.faces.Finite) (hP : P ∈ M) (hDne : D.Nonempty)
    (hD : D ∉ M) (hl : link M P = simplexBoundary D) : (bistellarMove M P D).faces.Finite :=
  (IsBistellarMove.finite_faces_iff ⟨P, D, hP, hDne, hD, hl, rfl⟩).1 hM

theorem card_union_ssubset {E F α : Finset ι} (h : Disjoint E F) (hα : α ∈ F.ssubsets) :
    (E ∪ α).card = E.card + α.card :=
  card_union_of_disjoint (disjoint_of_subset_right (Finset.mem_ssubsets.1 hα).subset h)

/-- **The `f`-polynomial after a bistellar move** at `(P, D)` with `p` and `q` vertices:
`f(N) = f(M) + X^q (1 + X)^p - X^p (1 + X)^q`. -/
theorem fPolynomial_bistellarMove (hM : M.faces.Finite) (hP : P ∈ M) (hDne : D.Nonempty)
    (hD : D ∉ M) (hl : link M P = simplexBoundary D) (hd : ∀ τ ∈ M, τ.card ≤ d)
    (hcard : P.card + D.card ≤ d + 1) :
    (bistellarMove M P D).fPolynomial d = M.fPolynomial d +
      Polynomial.X ^ D.card * (1 + Polynomial.X) ^ P.card -
      Polynomial.X ^ P.card * (1 + Polynomial.X) ^ D.card := by
  have hPne := nonempty_of_mem hP
  have hPD := disjoint_of_link_eq hP hD hl
  have hN := finite_faces_bistellarMove hM hP hDne hD hl
  rw [fPolynomial_eq_sum_augFaces (fun _ => mem_augFaceFinset (hK := hN))
      (card_le_of_mem_bistellarMove hPne hPD hd hcard),
    fPolynomial_eq_sum_augFaces (fun _ => mem_augFaceFinset (hK := hM)) hd,
    sum_augFaces_bistellarMove hM hN hP hDne hD hl]
  have h1 : ∑ α ∈ D.ssubsets, (Polynomial.X : ℤ[X]) ^ (P ∪ α).card =
      Polynomial.X ^ P.card * ((1 + Polynomial.X) ^ D.card - Polynomial.X ^ D.card) := by
    rw [← sum_ssubsets_pow _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α hα => by rw [card_union_ssubset hPD hα, pow_add]
  have h2 : ∑ α ∈ P.ssubsets, (Polynomial.X : ℤ[X]) ^ (D ∪ α).card =
      Polynomial.X ^ D.card * ((1 + Polynomial.X) ^ P.card - Polynomial.X ^ P.card) := by
    rw [← sum_ssubsets_pow _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α hα => by rw [card_union_ssubset hPD.symm hα, pow_add]
  rw [h1, h2]
  ring

/-- **The numbers of faces after a bistellar move** at `(P, D)`, for the faces with `j`
vertices. -/
theorem faceCount_bistellarMove (hM : M.faces.Finite) (hP : P ∈ M) (hDne : D.Nonempty)
    (hD : D ∉ M) (hl : link M P = simplexBoundary D) (hd : ∀ τ ∈ M, τ.card ≤ d)
    (hcard : P.card + D.card ≤ d + 1) {j : ℕ} (hj : j ≤ d) :
    ((bistellarMove M P D).augFaceCount j : ℤ) = M.augFaceCount j +
      (if D.card ≤ j then (P.card.choose (j - D.card) : ℤ) else 0) -
      (if P.card ≤ j then (D.card.choose (j - P.card) : ℤ) else 0) := by
  have h := congrArg (fun p => p.coeff j) (fPolynomial_bistellarMove hM hP hDne hD hl hd hcard)
  simpa only [coeff_fPolynomial, hj, ite_true, coeff_add, coeff_sub, coeff_X_pow_mul',
    coeff_one_add_X_pow] using h

/-- **The `h`-polynomial after a bistellar move** at `(P, D)` with `p` and `q` vertices, where
`p + q = d + 1`: `h(N) = h(M) + X^q (1 + ⋯ + X^(p-1)) - X^p (1 + ⋯ + X^(q-1))`. -/
theorem hPolynomial_bistellarMove (hM : M.faces.Finite) (hP : P ∈ M) (hDne : D.Nonempty)
    (hD : D ∉ M) (hl : link M P = simplexBoundary D) (hd : ∀ τ ∈ M, τ.card ≤ d)
    (hcard : P.card + D.card = d + 1) :
    (bistellarMove M P D).hPolynomial d = M.hPolynomial d +
      Polynomial.X ^ D.card * ∑ i ∈ Finset.range P.card, Polynomial.X ^ i -
      Polynomial.X ^ P.card * ∑ i ∈ Finset.range D.card, Polynomial.X ^ i := by
  have hPne := nonempty_of_mem hP
  have hPD := disjoint_of_link_eq hP hD hl
  have hN := finite_faces_bistellarMove hM hP hDne hD hl
  rw [hPolynomial_eq_sum_augFaces (fun _ => mem_augFaceFinset (hK := hN))
      (card_le_of_mem_bistellarMove hPne hPD hd hcard.le),
    hPolynomial_eq_sum_augFaces (fun _ => mem_augFaceFinset (hK := hM)) hd,
    sum_augFaces_bistellarMove hM hN hP hDne hD hl
      (fun τ => (Polynomial.X : ℤ[X]) ^ τ.card * (1 - Polynomial.X) ^ (d - τ.card))]
  have key : ∀ {E F : Finset ι}, F.Nonempty → Disjoint E F → E.card + F.card = d + 1 →
      ∑ α ∈ F.ssubsets, (Polynomial.X : ℤ[X]) ^ (E ∪ α).card *
        (1 - Polynomial.X) ^ (d - (E ∪ α).card) =
        Polynomial.X ^ E.card * ∑ i ∈ Finset.range F.card, Polynomial.X ^ i := by
    intro E F hF hEF hc
    rw [← sum_ssubsets_pow_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [card_union_ssubset hEF hα, pow_add, mul_assoc,
      show d - (E.card + α.card) = F.card - 1 - α.card by omega]
  rw [key hDne hPD hcard, key hPne hPD.symm (by omega)]
  ring

/-- **The `h`-numbers after a bistellar move** at `(P, D)`. -/
theorem hNumber_bistellarMove (hM : M.faces.Finite) (hP : P ∈ M) (hDne : D.Nonempty)
    (hD : D ∉ M) (hl : link M P = simplexBoundary D) (hd : ∀ τ ∈ M, τ.card ≤ d)
    (hcard : P.card + D.card = d + 1) {i : ℕ} (hi : i ≤ d) :
    (bistellarMove M P D).hNumber d i = M.hNumber d i +
      (if D.card ≤ i then 1 else 0) - (if P.card ≤ i then 1 else 0) := by
  have key : ∀ a b : ℕ, a + b = d + 1 →
      ((Polynomial.X : ℤ[X]) ^ a * ∑ i ∈ Finset.range b, Polynomial.X ^ i).coeff i =
        if a ≤ i then 1 else 0 := by
    intro a b hab
    rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [finsetSum_coeff]
      simp only [coeff_X_pow]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (by omega))]
    · rfl
  rw [hNumber_def, hPolynomial_bistellarMove hM hP hDne hD hl hd hcard, coeff_sub, coeff_add,
    key _ _ (by omega), key _ _ hcard, coeff_hPolynomial]

/-! ### Closed manifolds -/

/-- In a pure complex of dimension `n` the two simplices of a bistellar move have `n + 2` vertices
together. -/
theorem card_add_card_of_isPure (hpure : IsPure M n) (hP : P ∈ M) (hDne : D.Nonempty) (hD : D ∉ M)
    (hl : link M P = simplexBoundary D) : P.card + D.card = n + 2 := by
  have hPD := disjoint_of_link_eq hP hD hl
  obtain ⟨x, hx⟩ := hDne
  have h1 : AugMem (link M P) (D.erase x) := by
    rw [hl, augMem_simplexBoundary ⟨x, hx⟩]; exact erase_ssubset hx
  have h2 := ((augMem_link hP).1 h1).2
  have h3 : link M (D.erase x ∪ P) = ⊥ := by
    refine eq_bot_iff.2 fun ρ hρ => ?_
    obtain ⟨h4, h5, h6⟩ := mem_link.1 (show ρ ∈ link M _ from hρ)
    rw [disjoint_union_right] at h5
    have h7 : AugMem (link M P) (ρ ∪ D.erase x) := by
      rw [augMem_link hP, union_assoc, disjoint_union_left]
      exact ⟨⟨h5.2, disjoint_of_subset_left (erase_subset _ _) hPD.symm⟩, h6⟩
    rw [hl, augMem_simplexBoundary ⟨x, hx⟩] at h7
    refine (h7.not_subset ?_).elim
    obtain ⟨y, hy⟩ := nonempty_of_mem h4
    have hyx : y = x := by
      by_contra hne
      exact disjoint_left.1 h5.1 hy (mem_erase.2 ⟨hne, h7.subset (mem_union_left _ hy)⟩)
    intro z hz
    by_cases hzx : z = x
    · exact mem_union_left _ (hzx ▸ hyx ▸ hy)
    · exact mem_union_right _ (mem_erase.2 ⟨hzx, hz⟩)
  have h4 := (hpure.link_eq_bot_iff h2).1 h3
  rw [card_union_of_disjoint (disjoint_of_subset_left (erase_subset _ _) hPD.symm),
    card_erase_of_mem hx] at h4
  have := card_pos.2 ⟨x, hx⟩
  omega

theorem IsClosedManifold.card_le (h : IsClosedManifold K n) : ∀ τ ∈ K, τ.card ≤ n + 1 := by
  intro τ hτ
  have h1 := dimension_le_iff.1 h.2.dimension_le _ hτ
  have h2 : τ.card - 1 ≤ n := by exact_mod_cast h1
  omega

/-- **Bistellar moves do not change the differences `h_{n+1-i} - h_i`** of a closed manifold. -/
theorem IsClosedManifold.hNumber_sub_sub_eq_of_isBistellarMove (hM : IsClosedManifold M n)
    (h : IsBistellarMove M N) {i : ℕ} (hi : i ≤ n + 1) :
    N.hNumber (n + 1) (n + 1 - i) - N.hNumber (n + 1) i =
      M.hNumber (n + 1) (n + 1 - i) - M.hNumber (n + 1) i := by
  obtain ⟨P, D, hP, hDne, hD, hl, rfl⟩ := h
  have hcard := card_add_card_of_isPure hM.2.isPure hP hDne hD hl
  rw [hNumber_bistellarMove hM.1 hP hDne hD hl hM.card_le hcard hi,
    hNumber_bistellarMove hM.1 hP hDne hD hl hM.card_le hcard (Nat.sub_le _ _)]
  split_ifs <;> omega

theorem hNumber_map_of_injOn {κ : Type*} [DecidableEq κ] {f : ι → κ}
    (hf : {x | ({x} : Finset ι) ∈ K}.InjOn f) (d i : ℕ) :
    (K.map f).hNumber d i = K.hNumber d i := by
  classical
  -- the other points go to a copy of `ι`
  let g : ι → κ ⊕ ι := fun x => if ({x} : Finset ι) ∈ K then Sum.inl (f x) else Sum.inr x
  have hg : Function.Injective g := by
    intro x y hxy
    simp only [g] at hxy
    split_ifs at hxy with h1 h2 h2
    exacts [hf h1 h2 (Sum.inl_injective hxy), Sum.inr_injective hxy]
  have e : K.map g = (K.map f).map Sum.inl := by
    rw [PreAbstractSimplicialComplex.map_map]
    exact map_congr fun x hx => by simp only [g, Function.comp_apply]; rw [ite_eq_left hx]
  rw [← FaceNumbers.hNumber_map K ⟨g, hg⟩, Function.Embedding.coeFn_mk, e]
  exact (FaceNumbers.hNumber_map (K.map f) ⟨Sum.inl, Sum.inl_injective⟩ d i).symm

/-- **A piecewise linear invariant.** The differences `h_{n+1-i} - h_i` agree for piecewise linearly
homeomorphic closed manifolds of dimension `n`. -/
theorem hNumber_sub_sub_eq_of_plHomeomorphic {κ : Type*} [DecidableEq κ]
    {L : PreAbstractSimplicialComplex κ} (hK : IsClosedManifold K n) (hL : IsClosedManifold L n)
    (h : PLHomeomorphic K L) {i : ℕ} (hi : i ≤ n + 1) :
    K.hNumber (n + 1) (n + 1 - i) - K.hNumber (n + 1) i =
      L.hNumber (n + 1) (n + 1 - i) - L.hNumber (n + 1) i := by
  obtain ⟨f, g, hf, hg, he⟩ := (sameBistellarType_iff_plHomeomorphic hK hL).2 h
  have hK' := (isClosedManifold_map_iff_of_injOn hf).2 hK
  rw [← hNumber_map_of_injOn hf, ← hNumber_map_of_injOn hf, ← hNumber_map_of_injOn hg,
    ← hNumber_map_of_injOn hg]
  generalize K.map f = M at *
  generalize L.map g = N at *
  unfold BistellarEquivalent at he
  induction he with
  | rel M N h' => exact (hK'.hNumber_sub_sub_eq_of_isBistellarMove h' hi).symm
  | refl => rfl
  | symm M N h' ih => exact
      (ih (BistellarEquivalent.isClosedManifold (Relation.EqvGen.symm _ _ h') hK')).symm
  | trans M N O h1 _ ih1 ih2 =>
    exact (ih1 hK').trans (ih2 (BistellarEquivalent.isClosedManifold h1 hK'))

/-- **The Dehn–Sommerville equations for combinatorial spheres** as a corollary of Pachner's
theorem: they hold for the boundary of a simplex and are preserved by bistellar moves. The theorem
`PreAbstractSimplicialComplex.IsEulerianSphere.hNumber_sub_eq` is more general and does not use
moves. -/
theorem hNumber_sub_eq_of_isCombinatorialSphere (hK : IsCombinatorialSphere K n) {i : ℕ}
    (hi : i ≤ n + 1) : K.hNumber (n + 1) (n + 1 - i) = K.hNumber (n + 1) i := by
  have hS : IsCombinatorialSphere (simplexBoundary (Finset.univ : Finset (Fin (n + 2)))) n :=
    isCombinatorialSphere_simplexBoundary (by simp)
  have h := hNumber_sub_sub_eq_of_plHomeomorphic (isClosedManifold_of_isCombinatorialSphere hK)
    (isClosedManifold_of_isCombinatorialSphere hS)
    ((sameBistellarType_simplexBoundary hK).sameStellarType hK.finite_faces
      hS.finite_faces).plHomeomorphic hi
  rw [hNumber_simplexBoundary (by simp) hi, hNumber_simplexBoundary (by simp) (Nat.sub_le _ _)] at h
  omega

end TopComb.StellarMoves
