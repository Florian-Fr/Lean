module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
public import TopComb.FaceNumbers.PolytopeShelling
public import TopComb.Rigidity.Pseudomanifold

/-!
# The lower bound theorem

D. Barnette (*The minimum number of vertices of a simple polytope*, Israel J. Math. 10 (1971),
121–125; *A proof of the lower bound conjecture for convex polytopes*, Pacific J. Math. 46 (1973),
349–354) proved that among all simplicial `d`-polytopes with a given number of vertices the stacked
polytopes have the smallest number of faces of each dimension. This file proves the theorem for
finite normal pseudomanifolds, by the method of G. Kalai (*Rigidity and the lower bound theorem 1*,
Invent. Math. 88 (1987), 125–151): the bound for the number of edges is the bound for the rank of
the rigidity matrix of a generically rigid graph, and a double count over the links of the vertices,
due to P. McMullen, M. Perles and D. Walkup, reduces the bounds for the other face numbers to it.

Let `K` be a finite normal pseudomanifold of dimension `n` with face numbers `f_j`.

* `TopComb.Rigidity.mul_faceCount_zero_le`: `(n + 1) f_0 ≤ f_1 + C(n + 2, 2)` for `n ≥ 2`; this
  holds for all strongly connected closed pseudomanifolds.
* `TopComb.Rigidity.hNumber_one_le_hNumber_two`: the same as `h_1 ≤ h_2`, or `g_2 ≥ 0`.
* `TopComb.Rigidity.choose_mul_faceCount_zero_le`: **the lower bound theorem**,
  `C(n + 1, j) f_0 ≤ f_j + j C(n + 2, j + 1)` for `1 ≤ j < n`.
* `TopComb.Rigidity.mul_faceCount_zero_le_facets`: `n f_0 ≤ f_n + (n + 2) (n - 1)` for the number of
  facets.
* `TopComb.Rigidity.lowerBound_of_homeomorph_sphere`, `TopComb.Rigidity.lowerBound_boundaryComplex`:
  the statements for triangulations of spheres and for simplicial polytopes.

`TopComb.Rigidity.Stacked` shows that the stacked spheres have equality.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopComb.Pseudomanifold TopComb.Polytope Metric

namespace TopComb.Rigidity

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {n : ℕ}

/-! ### Counting faces in the links of the vertices -/

/-- The faces of the link of `v` correspond to the faces that contain `v`. -/
theorem faceCount_link_singleton (K : PreAbstractSimplicialComplex ι) (v : ι) (j : ℕ) :
    (link K {v}).faceCount j = {s : Finset ι | s ∈ K ∧ s.card = j + 2 ∧ v ∈ s}.ncard := by
  rw [faceCount_def, ← Set.InjOn.ncard_image (f := fun s : Finset ι => insert v s)]
  · congr 1
    ext s
    constructor
    · rintro ⟨t, ⟨ht, hc⟩, rfl⟩
      exact ⟨insert_mem_link_singleton ht, by
        rw [Finset.card_insert_of_notMem (notMem_of_mem_link_singleton ht), hc],
        Finset.mem_insert_self v t⟩
    · rintro ⟨hs, hc, hv⟩
      have hc' : (s.erase v).card = j + 1 := by rw [Finset.card_erase_of_mem hv, hc]; rfl
      exact ⟨s.erase v, ⟨mem_link_singleton_of (Finset.card_pos.mp (by omega))
        (Finset.notMem_erase v s) (by rwa [Finset.insert_erase hv]), hc'⟩, Finset.insert_erase hv⟩
  · intro s hs t ht hst
    have hst' : insert v s = insert v t := hst
    rw [← Finset.erase_insert (notMem_of_mem_link_singleton hs.1), hst',
      Finset.erase_insert (notMem_of_mem_link_singleton ht.1)]

/-- **Double counting.** The number of faces of dimension `j` in the links of the vertices, summed
over the vertices, is `j + 2` times the number of faces of dimension `j + 1`. -/
theorem sum_faceCount_link (hfin : K.faces.Finite) (j : ℕ) :
    ∑ v ∈ (finite_vertices hfin).toFinset, (link K {v}).faceCount j =
      (j + 2) * K.faceCount (j + 1) := by
  have h1 : ∀ v, (link K {v}).faceCount j =
      ((hfin.toFinset.filter fun s => s.card = j + 2).filter (v ∈ ·)).card := by
    intro v
    rw [faceCount_link_singleton, ← Set.ncard_coe_finset]
    congr 1
    ext s
    simp only [Finset.coe_filter, Finset.mem_filter, Set.Finite.mem_toFinset, and_assoc]
    rfl
  rw [Finset.sum_congr rfl fun v _ => h1 v, faceCount_eq_card_filter hfin]
  have h2 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (v : ι) (s : Finset ι) => v ∈ s)
    (s := (finite_vertices hfin).toFinset) (t := hfin.toFinset.filter fun s => s.card = j + 2)
  refine h2.trans ?_
  rw [mul_comm]
  refine Finset.sum_const_nat fun s hs => ?_
  obtain ⟨hs, hc⟩ := Finset.mem_filter.mp hs
  have hs' : s ∈ K := (Set.Finite.mem_toFinset hfin).mp hs
  rw [← hc]
  congr 1
  ext v
  rw [Finset.mem_bipartiteBelow, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨(K.isRelLowerSet_faces hs').2 (Finset.singleton_subset_iff.mpr h)
    (Finset.singleton_nonempty v), h⟩⟩

omit [DecidableEq ι] in
theorem card_toFinset_vertices (hfin : K.faces.Finite) :
    (finite_vertices hfin).toFinset.card = K.faceCount 0 := by
  rw [← ncard_vertices, Set.ncard_eq_toFinset_card _ (finite_vertices hfin)]

theorem finite_link (hfin : K.faces.Finite) (s : Finset ι) : (link K s).faces.Finite :=
  hfin.subset fun _ hτ => (mem_link.mp hτ).1

/-! ### The number of edges -/

/-- If the graph of a finite complex is generically `d`-rigid, then `d f_0 ≤ f_1 + C(d + 1, 2)`. -/
theorem GenericallyRigid.mul_faceCount_zero_le {k : Type*} [Field k] {d : ℕ} (hfin : K.faces.Finite)
    (h : GenericallyRigid k d (K.oneSkeleton.induce (vertices K))) :
    d * K.faceCount 0 ≤ K.faceCount 1 + (d + 1).choose 2 := by
  classical
  have : Fintype (vertices K) := (finite_vertices hfin).fintype
  have h1 := h.mul_card_le
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_vertices] at h1
  refine h1.trans (Nat.add_le_add_right ?_ _)
  rw [faceCount_eq_card_filter hfin, ← Set.toFinset_card]
  refine Finset.card_le_card_of_injOn (fun e => (e.map Subtype.val).toFinset) ?_ ?_
  · intro e he
    rw [Set.coe_toFinset] at he
    induction e with
    | h u v =>
      obtain ⟨huv, hK⟩ := oneSkeleton_adj.mp (show K.oneSkeleton.Adj u.1 v.1 from he)
      have h2 : (Sym2.map Subtype.val s(u, v)).toFinset = {u.1, v.1} := by
        ext x
        simp [Sym2.mem_toFinset]
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
      change (Sym2.map Subtype.val s(u, v)).toFinset ∈ K ∧
        (Sym2.map Subtype.val s(u, v)).toFinset.card = 1 + 1
      rw [h2]
      exact ⟨hK, Finset.card_pair huv⟩
  · intro e _ e' _ hee
    refine Sym2.map.injective Subtype.val_injective (Sym2.ext fun x => ?_)
    rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset]
    exact Finset.ext_iff.mp hee x

/-- **The lower bound for the number of edges.** A finite strongly connected closed pseudomanifold
of dimension `n ≥ 2` satisfies `(n + 1) f_0 ≤ f_1 + C(n + 2, 2)`. -/
theorem mul_faceCount_zero_le (hn : 2 ≤ n) (hfin : K.faces.Finite) (hK : K.IsPseudomanifold n)
    (hb : K.pseudomanifoldBoundary n = ⊥) :
    (n + 1) * K.faceCount 0 ≤ K.faceCount 1 + (n + 2).choose 2 :=
  (genericallyRigid_oneSkeleton ℚ hn hfin hK hb).mul_faceCount_zero_le hfin

omit [DecidableEq ι] in
/-- The second entry of the `h`-vector in terms of the numbers of vertices and edges. -/
theorem hNumber_two {d : ℕ} (hd : 2 ≤ d) :
    K.hNumber d 2 = K.faceCount 1 - (d - 1) * K.faceCount 0 + (d.choose 2 : ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [hNumber_eq_sum hd]
  simp [Finset.sum_range_succ, augFaceCount_def]
  ring

/-- **The inequality `h_1 ≤ h_2`** for finite strongly connected closed pseudomanifolds of dimension
`n ≥ 2`. -/
theorem hNumber_one_le_hNumber_two (hn : 2 ≤ n) (hfin : K.faces.Finite) (hK : K.IsPseudomanifold n)
    (hb : K.pseudomanifoldBoundary n = ⊥) : K.hNumber (n + 1) 1 ≤ K.hNumber (n + 1) 2 := by
  have h := mul_faceCount_zero_le hn hfin hK hb
  rw [hNumber_two (by omega), hNumber_one (by omega)]
  have h3 : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
    rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right, add_comm]
  zify at h h3 ⊢
  rw [h3] at h
  linarith

/-! ### The other face numbers -/

/-- In a closed 1-pseudomanifold there are as many edges as vertices. -/
theorem faceCount_one_eq_faceCount_zero (hfin : K.faces.Finite)
    (hK : K.IsClosedWeakPseudomanifold 1) :
    K.faceCount 1 = K.faceCount 0 := by
  obtain ⟨hweak, hb⟩ := isClosedWeakPseudomanifold_iff.mp hK
  have h := sum_faceCount_link hfin 0
  have key : ∀ v ∈ (finite_vertices hfin).toFinset, (link K {v}).faceCount 0 = 2 := by
    intro v hv
    have hv' : ({v} : Finset ι) ∈ K := (finite_vertices hfin).mem_toFinset.mp hv
    have h2 := (isInteriorRidge_iff.mp (isInteriorRidge_of_closed hweak hb
      (isRidge_iff.mpr ⟨hv', Finset.card_singleton v⟩))).2
    rw [faceCount_link_singleton, Set.ncard_def,
      show {s : Finset ι | s ∈ K ∧ s.card = 0 + 2 ∧ v ∈ s} = K.incidentFacets 1 {v} from ?_, h2]
    · rfl
    · ext s
      rw [mem_incidentFacets_iff, Finset.singleton_subset_iff]
      change _ ∧ _ ∧ _ ↔ _
      tauto
  rw [Finset.sum_const_nat key, card_toFinset_vertices hfin, zero_add, zero_add] at h
  omega

/-- **The reduction to the number of edges** (P. McMullen, M. Perles, D. Walkup). Let the links of
the vertices of a finite complex satisfy the lower bound for the number of faces of dimension `j`.
Then the difference of the two sides of the lower bound for the faces of dimension `j + 1` is at
least `2 C(n + 1, j) / (j + 2)` times the difference for the edges. -/
theorem two_mul_choose_mul_le (hfin : K.faces.Finite) (n j : ℕ)
    (h : ∀ v, ({v} : Finset ι) ∈ K → (n + 1).choose j * (link K {v}).faceCount 0 ≤
      (link K {v}).faceCount j + j * (n + 2).choose (j + 1)) :
    2 * ((n + 1).choose j : ℤ) *
        (K.faceCount 1 + (n + 3).choose 2 - (n + 2) * K.faceCount 0) ≤
      (j + 2) * (K.faceCount (j + 1) + (j + 1) * (n + 3).choose (j + 2) -
        (n + 2).choose (j + 1) * K.faceCount 0) := by
  have h2 : ∑ v ∈ (finite_vertices hfin).toFinset, (n + 1).choose j * (link K {v}).faceCount 0 ≤
      ∑ v ∈ (finite_vertices hfin).toFinset,
        ((link K {v}).faceCount j + j * (n + 2).choose (j + 1)) :=
    Finset.sum_le_sum fun v hv => h v ((finite_vertices hfin).mem_toFinset.mp hv)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    sum_faceCount_link hfin, sum_faceCount_link hfin, card_toFinset_vertices hfin] at h2
  have e1 := Nat.add_one_mul_choose_eq (n + 1) j
  have e2 := Nat.add_one_mul_choose_eq (n + 2) (j + 1)
  have e3 : (n + 3).choose 2 * 2 = (n + 3) * (n + 2) := by
    have := Nat.add_one_mul_choose_eq (n + 2) 1
    rw [Nat.choose_one_right] at this
    exact this.symm
  simp only [zero_add] at h2
  zify at h2 e1 e2 e3 ⊢
  linear_combination h2 - (2 * (K.faceCount 0 : ℤ) - (n + 3)) * e1 +
    ((n + 1).choose j : ℤ) * e3 + (j + 1 : ℤ) * e2

/-- **The lower bound theorem** (D. Barnette, *A proof of the lower bound conjecture for convex
polytopes* (1973); G. Kalai, *Rigidity and the lower bound theorem 1* (1987), for manifolds;
B. Bagchi and B. Datta, arXiv:0802.3747, for normal pseudomanifolds). A finite normal
pseudomanifold of dimension `n` satisfies `C(n + 1, j) f_0 ≤ f_j + j C(n + 2, j + 1)` for
`1 ≤ j < n`. -/
theorem choose_mul_faceCount_zero_le {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) (hfin : K.faces.Finite)
    (hK : IsNormalPseudomanifold K n) :
    (n + 1).choose j * K.faceCount 0 ≤ K.faceCount j + j * (n + 2).choose (j + 1) := by
  have hedge : ∀ {n : ℕ} {K : PreAbstractSimplicialComplex ι}, 2 ≤ n → K.faces.Finite →
      IsNormalPseudomanifold K n →
      (n + 1) * K.faceCount 0 ≤ K.faceCount 1 + (n + 2).choose 2 := fun hn hfin hK =>
    mul_faceCount_zero_le hn hfin (isPseudomanifold_of_isNormalPseudomanifold hK)
      (isClosedWeakPseudomanifold_iff.mp hK.isClosedWeakPseudomanifold).2
  induction j, hj using Nat.le_induction generalizing n K with
  | base =>
    rw [Nat.choose_one_right, one_mul]
    exact hedge hjn hfin hK
  | succ j hj ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := hedge (by omega) hfin hK
    have h2 := two_mul_choose_mul_le hfin n j fun v hv => ih (by omega) (finite_link hfin _)
      (hK.link_singleton (by omega) hv)
    have hB : (0 : ℤ) ≤ 2 * (n + 1).choose j := by positivity
    have hpos : (0 : ℤ) < j + 2 := by positivity
    zify at h1 ⊢
    have h3 := (mul_nonneg hB (sub_nonneg.mpr h1))
    have h4 := (mul_nonneg_iff_of_pos_left hpos).mp (h3.trans (le_of_eq_of_le (by ring) h2))
    linarith

/-- The reduction to the number of edges for the number of facets: let the links of the vertices of
a finite complex satisfy the lower bound for the number of faces of dimension `n ≥ 1`. Then the
difference of the two sides of the lower bound for the faces of dimension `n + 1` is at least
`2 n / (n + 2)` times the difference for the edges. -/
theorem two_mul_mul_le (hfin : K.faces.Finite) (hn : 1 ≤ n)
    (h : ∀ v, ({v} : Finset ι) ∈ K → n * (link K {v}).faceCount 0 ≤
      (link K {v}).faceCount n + (n + 2) * (n - 1)) :
    2 * (n : ℤ) * (K.faceCount 1 + (n + 3).choose 2 - (n + 2) * K.faceCount 0) ≤
      (n + 2) * (K.faceCount (n + 1) + (n + 3) * n - (n + 1) * K.faceCount 0) := by
  have h2 : ∑ v ∈ (finite_vertices hfin).toFinset, n * (link K {v}).faceCount 0 ≤
      ∑ v ∈ (finite_vertices hfin).toFinset,
        ((link K {v}).faceCount n + (n + 2) * (n - 1)) :=
    Finset.sum_le_sum fun v hv => h v ((finite_vertices hfin).mem_toFinset.mp hv)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    sum_faceCount_link hfin, sum_faceCount_link hfin, card_toFinset_vertices hfin] at h2
  have e3 : (n + 3).choose 2 * 2 = (n + 3) * (n + 2) := by
    have := Nat.add_one_mul_choose_eq (n + 2) 1
    rw [Nat.choose_one_right] at this
    exact this.symm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [zero_add, Nat.add_sub_cancel] at h2 ⊢
  zify at h2 e3 ⊢
  linear_combination h2 + (m + 1 : ℤ) * e3

/-- **The lower bound for the number of facets.** A finite normal pseudomanifold of dimension
`n ≥ 1` satisfies `n f_0 ≤ f_n + (n + 2) (n - 1)`. -/
theorem mul_faceCount_zero_le_facets (hn : 1 ≤ n) (hfin : K.faces.Finite)
    (hK : IsNormalPseudomanifold K n) :
    n * K.faceCount 0 ≤ K.faceCount n + (n + 2) * (n - 1) := by
  induction n, hn using Nat.le_induction generalizing K with
  | base =>
    rw [faceCount_one_eq_faceCount_zero hfin hK.isClosedWeakPseudomanifold]
    simp
  | succ n hn ih =>
    have h1 := mul_faceCount_zero_le (by omega) hfin (isPseudomanifold_of_isNormalPseudomanifold hK)
      (isClosedWeakPseudomanifold_iff.mp hK.isClosedWeakPseudomanifold).2
    have h2 := two_mul_mul_le hfin hn fun v hv => ih (finite_link hfin _)
      (hK.link_singleton (by omega) hv)
    have hpos : (0 : ℤ) < n + 2 := by positivity
    rw [Nat.add_sub_cancel]
    zify at h1 ⊢
    have h3 := mul_nonneg (by positivity : (0 : ℤ) ≤ 2 * n) (sub_nonneg.mpr h1)
    have h4 := (mul_nonneg_iff_of_pos_left hpos).mp (h3.trans (le_of_eq_of_le (by ring) h2))
    linarith

/-! ### Spheres and polytopes -/

/-- **The lower bound theorem for triangulated spheres.** A triangulation of the sphere `S^n`,
`n ≥ 2`, with face numbers `f_j` satisfies `C(n + 1, j) f_0 ≤ f_j + j C(n + 2, j + 1)` for
`1 ≤ j < n` and `n f_0 ≤ f_n + (n + 2) (n - 1)`. The triangulation need not be combinatorial. -/
theorem lowerBound_of_homeomorph_sphere (hn : 2 ≤ n) (hfin : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (∀ j, 1 ≤ j → j < n →
      (n + 1).choose j * K.faceCount 0 ≤ K.faceCount j + j * (n + 2).choose (j + 1)) ∧
    n * K.faceCount 0 ≤ K.faceCount n + (n + 2) * (n - 1) := by
  have hK := isNormalPseudomanifold_of_homeomorph_sphere (by omega) hfin e
  exact ⟨fun j hj hjn => choose_mul_faceCount_zero_le hj hjn hfin hK,
    mul_faceCount_zero_le_facets (by omega) hfin hK⟩

/-- **Barnette's lower bound theorem for simplicial polytopes.** A simplicial polytope of dimension
`d ≥ 3` with face numbers `f_j` satisfies `C(d, j) f_0 ≤ f_j + j C(d + 1, j + 1)` for
`1 ≤ j ≤ d - 2` and `(d - 1) f_0 ≤ f_{d-1} + (d + 1) (d - 2)`. -/
theorem lowerBound_boundaryComplex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {P : Set E} (hP : Convex.IsPolytope P)
    (hsimp : IsSimplicial P) {d : ℕ} (hd3 : 3 ≤ d) (hd : Module.finrank ℝ (vectorSpan ℝ P) = d) :
    (∀ j, 1 ≤ j → j + 2 ≤ d → d.choose j * (boundaryComplex P).faceCount 0 ≤
      (boundaryComplex P).faceCount j + j * (d + 1).choose (j + 1)) ∧
    (d - 1) * (boundaryComplex P).faceCount 0 ≤
      (boundaryComplex P).faceCount (d - 1) + (d + 1) * (d - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hK := isClosedPseudomanifold_boundaryComplex hP hsimp (by omega) hd
  have hfin := finite_boundaryComplex hP
  have hne := FaceNumbers.boundaryComplex_ne_bot hP hsimp hd
  have hN := isNormalPseudomanifold_of_isClosedPseudomanifold (by omega) hK hne
  exact ⟨fun j hj hjn => choose_mul_faceCount_zero_le hj (by omega) hfin hN,
    mul_faceCount_zero_le_facets (by omega) hfin hN⟩

end TopComb.Rigidity
