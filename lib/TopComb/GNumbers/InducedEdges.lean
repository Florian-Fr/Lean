module

public import TopComb.GNumbers.DegreeTwo

/-!
# Affine stresses of degree two and the edges in sets of vertices

Let `L` be a finite simplicial complex, and let `A_2` be the part of degree two of the quotient of
its face ring by `d + 2` generic linear forms, whose dimension is the number `g_2` if `L` is a
normal pseudomanifold of dimension `d ≥ 2`.

* `TopComb.GNumbers.faceCount_one_add_choose_le`: `f_1 + C(d + 2, 2) ≤ dim A_2 + (d + 1) f_0` for
  every complex with at least `d + 2` vertices.
* `TopComb.GNumbers.finrank_stressPiece_le_of_le`: the dimensions of the graded pieces of a
  subcomplex are at most those of the complex.
* `TopComb.GNumbers.card_edgesIn_add_choose_le`: **a set `W` of at least `d + 2` vertices of a
  normal pseudomanifold of dimension `d ≥ 2` contains at most `(d + 1) |W| - C(d + 2, 2) + g_2`
  edges**.

The finite set of the edges in `W` is `TopComb.GNumbers.edgesIn L W`.

## References

* G. Kalai, *Rigidity and the lower bound theorem 1*, Invent. Math. 88 (1987), 125–151.
* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.GTheorem Module
  TopComb.Pseudomanifold

namespace TopComb.GNumbers

/-! ### Edges in sets of vertices -/

section Edges

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {W : Finset ι}

open Classical in
/-- The edges of the complex `K` with both vertices in the finite set `W`. -/
noncomputable def edgesIn (K : PreAbstractSimplicialComplex ι) (W : Finset ι) :
    Finset (Finset ι) :=
  (W.powersetCard 2).filter (· ∈ K)

theorem mem_edgesIn {e : Finset ι} : e ∈ edgesIn K W ↔ e ⊆ W ∧ e.card = 2 ∧ e ∈ K := by
  classical
  rw [edgesIn, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

theorem edgesIn_mono {W' : Finset ι} (h : W ⊆ W') : edgesIn K W ⊆ edgesIn K W' := fun _ he =>
  mem_edgesIn.mpr ⟨(mem_edgesIn.mp he).1.trans h, (mem_edgesIn.mp he).2⟩

open Classical in
/-- The edges in `W ∪ {a}` are the edges in `W` and the edges that join `a` to elements of `W`. -/
theorem card_edgesIn_insert [DecidableEq ι] {a : ι} (ha : a ∉ W) :
    (edgesIn K (insert a W)).card =
      (edgesIn K W).card + (W.filter fun u => {a, u} ∈ K).card := by
  have hinj : Set.InjOn (fun u => ({a, u} : Finset ι)) (W.filter fun u => {a, u} ∈ K) := by
    intro u hu v _ huv
    have hua : u ≠ a := fun h => ha (h ▸ (Finset.mem_filter.mp hu).1)
    have h1 : u ∈ ({a, v} : Finset ι) := by
      rw [← show ({a, u} : Finset ι) = {a, v} from huv]
      simp
    simpa [hua] using h1
  rw [← Finset.card_image_of_injOn hinj, ← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    rw [Finset.mem_union, Finset.mem_image, mem_edgesIn, mem_edgesIn]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hae : a ∈ e
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (show (e.erase a).card = 1 by
          rw [Finset.card_erase_of_mem hae, h2])
        have he : e = {a, u} := by rw [← Finset.insert_erase hae, hu]
        have hu' : u ∈ e.erase a := hu ▸ Finset.mem_singleton_self u
        refine .inr ⟨u, Finset.mem_filter.mpr ⟨?_, he ▸ h3⟩, he.symm⟩
        exact (Finset.mem_insert.mp (h1 (Finset.mem_of_mem_erase hu'))).resolve_left
          (Finset.ne_of_mem_erase hu')
      · exact .inl ⟨(Finset.subset_insert_iff_of_notMem hae).mp h1, h2, h3⟩
    · rintro (⟨h1, h2⟩ | ⟨u, hu, rfl⟩)
      · exact ⟨h1.trans (Finset.subset_insert _ _), h2⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hu
        refine ⟨?_, Finset.card_pair fun h => ha (h ▸ h1), h2⟩
        exact Finset.insert_subset_insert _ (Finset.singleton_subset_iff.mpr h1)
  · refine Finset.disjoint_left.mpr fun e he he' => ?_
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp he'
    exact ha ((mem_edgesIn.mp he).1 (Finset.mem_insert_self _ _))

open Classical in
theorem card_edgesIn_insert_le [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (W : Finset ι)
    (a : ι) : (edgesIn K (insert a W)).card ≤
      (edgesIn K W).card + (W.filter fun u => {a, u} ∈ K).card := by
  by_cases ha : a ∈ W
  · rw [Finset.insert_eq_of_mem ha]
    exact Nat.le_add_right _ _
  · exact (card_edgesIn_insert ha).le

/-- The numbers of edges in the union and the intersection of two sets of vertices. -/
theorem card_edgesIn_add_card_edgesIn_le [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    (P Q : Finset ι) : (edgesIn K P).card + (edgesIn K Q).card ≤
      (edgesIn K (P ∪ Q)).card + (edgesIn K (P ∩ Q)).card := by
  rw [← Finset.card_union_add_card_inter]
  refine Nat.add_le_add (Finset.card_le_card (Finset.union_subset
    (edgesIn_mono Finset.subset_union_left) (edgesIn_mono Finset.subset_union_right)))
    (Finset.card_le_card fun e he => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_inter.mp he
  exact mem_edgesIn.mpr ⟨Finset.subset_inter (mem_edgesIn.mp h1).1 (mem_edgesIn.mp h2).1,
    (mem_edgesIn.mp h1).2⟩

/-- The subcomplex of the faces that are contained in `W`. -/
def inducedOn (K : PreAbstractSimplicialComplex ι) (W : Finset ι) :
    PreAbstractSimplicialComplex ι where
  faces := {σ | σ ∈ K ∧ σ ⊆ W}
  isRelLowerSet_faces := fun _ hσ => ⟨(K.isRelLowerSet_faces hσ.1).1, fun _ hτ hne =>
    ⟨(K.isRelLowerSet_faces hσ.1).2 hτ hne, hτ.trans hσ.2⟩⟩

theorem mem_inducedOn {σ : Finset ι} : σ ∈ inducedOn K W ↔ σ ∈ K ∧ σ ⊆ W := Iff.rfl

theorem inducedOn_le : inducedOn K W ≤ K := fun _ hσ => hσ.1

theorem faceCount_one_inducedOn : (inducedOn K W).faceCount 1 = (edgesIn K W).card := by
  rw [faceCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext e
  rw [Finset.mem_coe, mem_edgesIn]
  exact ⟨fun h => ⟨h.1.2, h.2, h.1.1⟩, fun h => ⟨⟨h.2.2, h.1⟩, h.2.1⟩⟩

theorem faceCount_zero_inducedOn (hW : ∀ v ∈ W, {v} ∈ K) :
    (inducedOn K W).faceCount 0 = W.card := by
  rw [← Rigidity.ncard_vertices, ← Set.ncard_coe_finset]
  congr 1
  ext v
  exact ⟨fun h => Finset.singleton_subset_iff.mp h.2,
    fun h => ⟨hW v h, Finset.singleton_subset_iff.mpr h⟩⟩

end Edges

/-! ### Subcomplexes -/

section Subcomplexes

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] {L L' : PreAbstractSimplicialComplex ι}
  {d : ℕ}

/-- **Affine `2`-stresses of arbitrary complexes**: for a complex with at least `d + 2` vertices the
space of affine `2`-stresses has at least the dimension `f_1 - (d + 1) f_0 + C(d + 2, 2)`. -/
theorem faceCount_one_add_choose_le (hc : d + 2 ≤ L.faceCount 0) :
    L.faceCount 1 + (d + 2).choose 2 ≤
      finrank (GenericField k ι (d + 1)) (stressPiece k L d 2) + (d + 1) * L.faceCount 0 := by
  classical
  have := Fintype.ofFinite {v | {v} ∈ L}
  let A : Fin (d + 2) → ι → GenericField k ι (d + 1) := fun r v =>
    algebraMap (MvPolynomial (Fin (d + 2) × ι) k) _ (MvPolynomial.X (r, v))
  have h1 := finrank_quotientPiece_two_add_rank (L := L) (A := A)
  have h2 : (quadricMatrix L A).rank + (d + 2).choose 2 ≤ (d + 2) * L.faceCount 0 := by
    refine rank_quadricMatrix_add_choose_le fun y hy => ?_
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin (d + 2)) (β := {v | {v} ∈ L}) (by rwa [Fintype.card_fin, card_vertices_eq])
    exact eq_zero_of_dotProduct_generic (e.trans (Function.Embedding.subtype _))
      fun s => hy _ (e s).2
  have h5 : finrank (GenericField k ι (d + 1)) (stressPiece k L d 2) =
      finrank (GenericField k ι (d + 1)) (quotientPiece (faceFormIdeal L A) 2) :=
    congrArg (fun I : Ideal (MvPolynomial ι (GenericField k ι (d + 1))) =>
      finrank (GenericField k ι (d + 1)) (quotientPiece I 2)) (stressIdeal_eq_genericIdeal L d)
  rw [h5]
  have h6 : (d + 2) * L.faceCount 0 = (d + 1) * L.faceCount 0 + L.faceCount 0 := by ring
  omega

/-- A subcomplex has at most as many linearly independent affine stresses as the complex. -/
theorem finrank_stressPiece_le_of_le (h : L' ≤ L) (i : ℕ) :
    finrank (GenericField k ι (d + 1)) (stressPiece k L' d i) ≤
      finrank (GenericField k ι (d + 1)) (stressPiece k L d i) := by
  have hI : (stressIdeal k L d).restrictScalars (GenericField k ι (d + 1)) ≤
      (stressIdeal k L' d).restrictScalars (GenericField k ι (d + 1)) := stressIdeal_anti h
  have h1 : (stressPiece k L d i).map (Submodule.factor hI) = stressPiece k L' d i := by
    rw [stressPiece, quotientPiece, ← Submodule.map_comp, Submodule.factor_comp_mk]
    rfl
  rw [← h1]
  exact Submodule.finrank_map_le _ _

/-- The number `g_2` in terms of the numbers of vertices and edges. -/
theorem gNumber_two {ι : Type*} (L : PreAbstractSimplicialComplex ι) (hd : 1 ≤ d) :
    gNumber L (d + 1) 2 = L.faceCount 1 - (d + 1) * L.faceCount 0 + ((d + 2).choose 2 : ℕ) := by
  change L.hNumber (d + 1) 2 - L.hNumber (d + 1) 1 = _
  rw [Rigidity.hNumber_two (by omega), hNumber_one (by omega)]
  have h3 : (d + 2).choose 2 = (d + 1).choose 2 + (d + 1) := by
    rw [Nat.choose_succ_succ' (d + 1) 1, Nat.choose_one_right, add_comm]
  rw [h3]
  push_cast
  ring

/-- **Edges in sets of vertices**: let `L` be a finite normal pseudomanifold of dimension `d ≥ 2`.
A set `W` of at least `d + 2` vertices contains at most `(d + 1) |W| - C(d + 2, 2) + g_2` edges. -/
theorem card_edgesIn_add_choose_le [DecidableEq ι] (hd : 2 ≤ d) (hL : IsNormalPseudomanifold L d)
    {W : Finset ι} (hW : ∀ v ∈ W, {v} ∈ L) (hc : d + 2 ≤ W.card) :
    ((edgesIn L W).card : ℤ) + ((d + 2).choose 2 : ℕ) ≤ (d + 1) * W.card + gNumber L (d + 1) 2 := by
  have h1 := faceCount_one_add_choose_le (k := ℚ) (L := inducedOn L W) (d := d)
    (by rwa [faceCount_zero_inducedOn hW])
  rw [faceCount_zero_inducedOn hW, faceCount_one_inducedOn] at h1
  have h2 := finrank_stressPiece_le_of_le (k := ℚ) (d := d) (inducedOn_le (K := L) (W := W)) 2
  have h3 := finrank_stressPiece_two (k := ℚ) hd hL
  zify at h1 h2
  linarith

end Subcomplexes

end TopComb.GNumbers
