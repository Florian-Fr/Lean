module

public import TopComb.GNumbers.FlagSpheres
public import TopComb.GNumbers.IndependenceNumber

/-!
# Faces of a sphere whose unions are not faces

* `TopComb.GNumbers.faceGraph L q`: the graph on the faces of `L` with `q` vertices in which two
  faces are adjacent if their union is a face. For `q = 1` this is the graph of the complex.
* `TopComb.GNumbers.IsSphereInClass.card_faces_le_gNumber`: let `L` be a homology sphere of
  dimension `d` whose missing faces have dimension at most `j`, and `q ≤ i`, `2 i + q ≤ d + 1`,
  `j + i + q ≤ d + 1`. If the faces of a family have `q` vertices, and the union of any two of them
  is not a face, then their number is at most `g_i`.
* `TopComb.GNumbers.IsSphereInClass.indepNum_faceGraph_le_gNumber`: the same for the independence
  number of `faceGraph L q`.
* `TopComb.GNumbers.sq_faceCount_le_indepNum_mul`: Turán's bound for this graph:
  `f_r ^ 2 ≤ α * 16 ^ (r + 1) * (f_r + ⋯ + f_(2 r + 1))` for the independence number `α` of
  `faceGraph L (r + 1)` and any finite complex.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.GTheorem

namespace TopComb.GNumbers

universe u v

variable {ι : Type v} [DecidableEq ι] {L : PreAbstractSimplicialComplex ι}

/-- The graph on the faces of `L` with `q` vertices in which two different faces are adjacent if
their union is a face of `L`. -/
def faceGraph (L : PreAbstractSimplicialComplex ι) (q : ℕ) :
    SimpleGraph {σ : Finset ι // σ ∈ L ∧ σ.card = q} where
  Adj σ τ := σ ≠ τ ∧ σ.1 ∪ τ.1 ∈ L
  symm := ⟨fun σ τ h => ⟨h.1.symm, by rw [Finset.union_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem faceGraph_adj {q : ℕ} {σ τ : {σ : Finset ι // σ ∈ L ∧ σ.card = q}} :
    (faceGraph L q).Adj σ τ ↔ σ ≠ τ ∧ σ.1 ∪ τ.1 ∈ L := Iff.rfl

section Spheres

variable {k : Type u} [Field k] [CharP k 2] [Finite ι] {d j i q : ℕ}

/-- **Families of faces whose unions are not faces.** Let `L` be a homology sphere of dimension `d`
over a field of characteristic two whose missing faces have dimension at most `j`, and let `q ≤ i`,
`2 i + q ≤ d + 1` and `j + i + q ≤ d + 1`. A family of faces with `q` vertices such that the union
of any two of them is not a face has at most `g_i(L)` elements. -/
theorem IsSphereInClass.card_faces_le_gNumber (h : IsSphereInClass k j d L) (hq : q ≤ i)
    (hi : 2 * i + q ≤ d + 1) (hij : j + i + q ≤ d + 1) {A : Finset (Finset ι)}
    (hA : ∀ σ ∈ A, σ ∈ L ∧ σ.card = q) (hne : ∀ σ ∈ A, ∀ τ ∈ A, σ ≠ τ → σ ∪ τ ∉ L) :
    (A.card : ℤ) ≤ gNumber L (d + 1) i := by
  have := Fintype.ofFinite ι
  rw [← finrank_stressPiece h.isGorensteinStar (by omega), ← Fintype.card_coe A]
  refine Nat.cast_le.mpr (card_le_finrank_of_faces (fun σ : A => σ.1) (fun σ => σ.1) (fun _ => 0)
    (fun σ => (hA σ σ.2).1) (fun σ => subset_rfl) (fun σ => ?_) (fun σ => ?_) (fun σ => ?_)
    fun σ τ hστ _ => hne τ τ.2 σ σ.2 fun h => hστ (Subtype.ext h.symm))
  · rw [(hA σ σ.2).2]
    exact hq
  · rw [(hA σ σ.2).2]
    omega
  · exact h.stressPiece_link (hA σ σ.2).1 (by rw [(hA σ σ.2).2]; omega)
      (by rw [(hA σ σ.2).2]; omega)

/-- The independence number of the graph on the faces with `q` vertices of a homology sphere of
dimension `d` whose missing faces have dimension at most `j` is at most `g_i`, if `q ≤ i`,
`2 i + q ≤ d + 1` and `j + i + q ≤ d + 1`. -/
theorem IsSphereInClass.indepNum_faceGraph_le_gNumber (h : IsSphereInClass k j d L) (hq : q ≤ i)
    (hi : 2 * i + q ≤ d + 1) (hij : j + i + q ≤ d + 1) :
    ((faceGraph L q).indepNum : ℤ) ≤ gNumber L (d + 1) i := by
  have := Fintype.ofFinite {σ : Finset ι // σ ∈ L ∧ σ.card = q}
  obtain ⟨s, hs⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := faceGraph L q)
  rw [← hs.card_eq, ← Finset.card_map (Function.Embedding.subtype _)]
  refine h.card_faces_le_gNumber hq hi hij (fun σ hσ => ?_) fun σ hσ τ hτ hne hmem => ?_
  · obtain ⟨σ, -, rfl⟩ := Finset.mem_map.mp hσ
    exact σ.2
  · obtain ⟨σ, hσ', rfl⟩ := Finset.mem_map.mp hσ
    obtain ⟨τ, hτ', rfl⟩ := Finset.mem_map.mp hτ
    have h1 : σ ≠ τ := fun h => hne (congrArg _ h)
    exact hs.isIndepSet hσ' hτ' h1 ⟨h1, hmem⟩

end Spheres

/-- **Turán's bound for the faces with `r + 1` vertices** of a finite complex:
`f_r ^ 2 ≤ α * 16 ^ (r + 1) * (f_r + ⋯ + f_(2 r + 1))`, where `α` is the independence number of the
graph `faceGraph L (r + 1)`. A face with at most `2 r + 2` vertices is the union of at most
`16 ^ (r + 1)` pairs of its subsets. -/
theorem sq_faceCount_le_indepNum_mul [Finite ι] (L : PreAbstractSimplicialComplex ι) (r : ℕ) :
    L.faceCount r ^ 2 ≤ (faceGraph L (r + 1)).indepNum *
      (16 ^ (r + 1) * ∑ j ∈ Finset.Icc r (2 * r + 1), L.faceCount j) := by
  classical
  have := Fintype.ofFinite ι
  have hF (j : ℕ) : (Finset.univ.filter fun σ : Finset ι => σ ∈ L ∧ σ.card = j + 1).card =
      L.faceCount j := by
    rw [faceCount_def, ← Set.ncard_coe_finset]
    congr 1
    ext σ
    simp
  have h1 := sq_card_le_cliqueNum_mul (faceGraph L (r + 1))ᶜ
  rw [SimpleGraph.cliqueNum_compl, Fintype.card_subtype, hF] at h1
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  set T := Finset.univ.filter fun ρ : Finset ι => ρ ∈ L ∧ ρ.card ∈ Finset.Icc (r + 1) (2 * r + 2)
    with hT
  have h2 : T.card = ∑ j ∈ Finset.Icc r (2 * r + 1), L.faceCount j := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun ρ : Finset ι => ρ.card - 1)
      (t := Finset.Icc r (2 * r + 1))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [← hF]
      congr 1
      ext ρ
      rw [Finset.mem_Icc] at hj
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h3, h4⟩, h5⟩
        exact ⟨h3, by omega⟩
      · rintro ⟨h3, h4⟩
        exact ⟨⟨h3, by omega⟩, by omega⟩
    · intro ρ hρ
      have h3 := Finset.mem_Icc.mp (Finset.mem_filter.mp hρ).2.2
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩)
  rw [← h2]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun p => p.1.1 ∪ p.2.1)
    (fun p hp => ?_) _ fun ρ hρ => ?_
  · have h3 : p.1.1 ∪ p.2.1 ∈ L := by
      by_cases h4 : p.1 = p.2
      · rw [h4, Finset.union_self]
        exact p.2.2.1
      · by_contra h5
        exact (Finset.mem_filter.mp hp).2 ((SimpleGraph.compl_adj _ _ _).mpr
          ⟨h4, fun h6 => h5 h6.2⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact p.1.2.2.symm.le.trans (Finset.card_le_card Finset.subset_union_left)
    · have := Finset.card_union_le p.1.1 p.2.1
      have := p.1.2.2
      have := p.2.2.2
      omega
  · have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hρ).2.2).2
    refine (Finset.card_le_card_of_injOn (t := ρ.powerset ×ˢ ρ.powerset)
      (fun p => (p.1.1, p.2.1)) (fun p hp => ?_) fun p _ p' _ hpp => ?_).trans ?_
    · have h4 : p.1.1 ∪ p.2.1 = ρ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (h4 ▸ Finset.subset_union_left),
          Finset.mem_powerset.mpr (h4 ▸ Finset.subset_union_right)⟩)
    · exact Prod.ext (Subtype.ext (congrArg Prod.fst hpp)) (Subtype.ext (congrArg Prod.snd hpp))
    · rw [Finset.card_product, Finset.card_powerset, ← pow_add,
        show 16 ^ (r + 1) = 2 ^ (4 * (r + 1)) by rw [pow_mul]; norm_num]
      exact Nat.pow_le_pow_right two_pos (by omega)

end TopComb.GNumbers
