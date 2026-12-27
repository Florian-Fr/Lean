module

public import TopComb.Polytopes.CappedPrisms
public import TopComb.Polytopes.CyclicFaceVectors
public import TopComb.Polytopes.SimpleForms

/-!
# Lecture 8: connected sums and f-vectors that are not unimodal in low dimensions

G. M. Ziegler, *Lectures on Polytopes*, Example 8.41, pp. 274–275.

`fVector P k` is the entry `f_(k-1)` of the f-vector. The lists begin with `f_(-1) = 1` and end with
`f_(d-1)`. The predicate `IsConnectedSum P F P' v S` says that `S` arises from `P` and `P'` by the
construction of the example: a hyperplane cuts off the vertex `v` of `P'`, and a projective map
moves the rest of `P'` so that the section becomes the facet `F` of `P` and the union `S` is convex.
-/

public section

open Set Convex TopComb TopComb.Polytope TopComb.Polytopes TopComb.FaceNumbers
open TopComb.PolytopeTverberg

namespace LecturesOnPolytopes

variable {E E' V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The construction -/

/-- **Example 8.41, the gluing** (p. 274), for facets that are projectively equivalent. Let `F` and
`G` be facets of the polytopes `P` and `P'`, and let the projective map of `T` be a bijection of `G`
onto `F`. Then some projective map, defined and injective on `P'` and equal to the given one on `G`,
sends `P'` to a polytope `R` such that `P ∩ R = F` and `P ∪ R` is a polytope of the dimension of
`P`. The proper faces of `P ∪ R` are the proper faces of `P` and those of `R` without `F`, and
`f_i (P ∪ R) = f_i (P) + f_i (P') - f_i (F)`, with `- 2` in place of `- f_i (F)` for the facets. -/
theorem example_8_41_gluing {P F : Set E} {P' G : Set E'} (hP : IsPolytope P) (hP' : IsPolytope P')
    (hF : IsFacet P F) (hG : IsFacet P' G) {T : E' × ℝ →ₗ[ℝ] E × ℝ} (hT : G ⊆ projectiveDomain T)
    (hinj : InjOn (projectiveMap T) G) (hTG : projectiveMap T '' G = F) :
    ∃ T' : E' × ℝ →ₗ[ℝ] E × ℝ, P' ⊆ projectiveDomain T' ∧ InjOn (projectiveMap T') P' ∧
      EqOn (projectiveMap T') (projectiveMap T) G ∧ ∃ R, R = projectiveMap T' '' P' ∧
      P ∩ R = F ∧ IsPolytope (P ∪ R) ∧ affineDim (P ∪ R) = affineDim P ∧
      (∀ K, IsFace (P ∪ R) K ↔ K = P ∪ R ∨ (IsFace P K ∧ K ≠ P ∧ K ≠ F) ∨
        (IsFace R K ∧ K ≠ R ∧ K ≠ F)) ∧
      (∀ k < affineDim P, fVector (P ∪ R) k + fVector F k = fVector P k + fVector P' k) ∧
      fVector (P ∪ R) (affineDim P) + 2 = fVector P (affineDim P) + fVector P' (affineDim P) := by
  obtain ⟨T', h1, h2, h3, h4⟩ := exists_isFacetGluing hP hP' hF hG hT hinj hTG
  have h5 := hP'.image_projectiveMap h1
  have h6 : ∀ k, fVector (projectiveMap T' '' P') k = fVector P' k := fun k =>
    (fVector_eq_of_orderIso hP' h5 (projectiveFaceOrderIso hP'.convex h1 h2) k).symm
  refine ⟨T', h1, h2, fun x hx => ?_, _, rfl, h4.inter_eq, h4.isPolytope hP h5, h4.affineDim_union,
    fun K => h4.isFace_union_iff hP h5, fun k hk => ?_, ?_⟩
  · refine projectiveMap_eq_of_map (hT hx).ne' ?_
    rw [h3 x hx, map_prod_one (hT hx).ne']
  · rw [h4.fVector_union_add hP h5 hk, h6]
  · rw [h4.fVector_union_add_two hP h5, h6]

/-- **Example 8.41** (Eckhoff, pp. 274–275). Let `P` be a simplicial and `P'` a simple polytope of
the same dimension `d ≥ 2`. For every facet `F` of `P` and every vertex `v` of `P'` there is a
connected sum. Every connected sum `S` is a polytope of dimension `d` with the f-vector
`(1, f_0 + f_0' - 1, f_1 + f_1', …, f_(d-2) + f_(d-2)', f_(d-1) + f_(d-1)' - 1)`. -/
theorem example_8_41 {d : ℕ} (hd : 2 ≤ d) {P F : Set E} {P' : Set E'} {v : E'} (hP : IsPolytope P)
    (hs : IsSimplicial P) (hPd : affineDim P = d) (hP' : IsPolytope P') (hs' : IsSimple P')
    (hPd' : affineDim P' = d) (hF : IsFacet P F) (hv : v ∈ P'.extremePoints ℝ) :
    (∃ S, IsConnectedSum P F P' v S) ∧ ∀ S, IsConnectedSum P F P' v S →
      IsPolytope S ∧ affineDim S = d ∧ fVector S 0 = 1 ∧
        fVector S 1 + 1 = fVector P 1 + fVector P' 1 ∧
        (∀ k, 2 ≤ k → k < d → fVector S k = fVector P k + fVector P' k) ∧
        fVector S d + 1 = fVector P d + fVector P' d := by
  have hdim : affineDim P = affineDim P' := hPd.trans hPd'.symm
  refine ⟨exists_isConnectedSum hP hP' hdim hF
    ((isSimplicial_iff_isSimplex hP).1 hs F hF.1 hF.2.2.1) (hs'.isSimpleVertex hv), fun S hS => ?_⟩
  refine ⟨hS.isPolytope hP hP', hS.affineDim_eq.trans hPd, fVector_zero S, ?_, fun k hk hkd => ?_,
    ?_⟩
  · have h := hS.fVector_add hP hP' hdim (k := 1) le_rfl (by omega)
    rwa [ite_eq_left rfl, ite_eq_right (by omega)] at h
  · have h := hS.fVector_add hP hP' hdim (k := k) (by omega) (by omega)
    rwa [ite_eq_right (by omega), ite_eq_right (by omega)] at h
  · have h := hS.fVector_add hP hP' hdim (k := d) (by omega) hPd.ge
    rwa [ite_eq_right (by omega), ite_eq_left hPd.symm] at h

/-- **Example 8.41, the sum of two simplices** (p. 274): a connected sum of two simplices of
dimension `d` is combinatorially equivalent to a capped prism, the convex hull of the prism
`[0, 1] × D` over a simplex `D` of dimension `d - 1` and a point beyond the base `{0} × D`. The case
of the page is `d = 3`. -/
theorem example_8_41_capped_prism {d : ℕ} {P F S : Set E} {P' : Set E'} {v : E'} {D : Set V}
    (hP : IsSimplex P) (hPd : affineDim P = d + 1) (hP' : IsSimplex P')
    (hPd' : affineDim P' = d + 1) (hS : IsConnectedSum P F P' v S) (hD : IsSimplex D)
    (hne : D.Nonempty) (hDd : affineDim D = d) {a : ℝ × V}
    (ha : IsBeyond (Icc (0 : ℝ) 1 ×ˢ D) ({(0 : ℝ)} ×ˢ D) a) :
    Nonempty (FaceLattice S ≃o FaceLattice (convexHull ℝ (insert a (Icc (0 : ℝ) 1 ×ˢ D)))) :=
  hS.nonempty_orderIso_cappedPrism hP hP' (hPd.trans hPd'.symm) hD
    (by rw [faceRank_of_nonempty hne, hDd, hPd]) ha

/-! ### The peaks for cyclic polytopes -/

/-- **The peak of the f-vector of a cyclic polytope with many vertices** (p. 275): for `d ≥ 3` and
all sufficiently large `n` the f-vector of `C_d(n)` increases strictly up to dimension
`⌊3 (d - 1) / 4⌋` and decreases strictly from there. -/
theorem page_275_peak {d : ℕ} (hd : 3 ≤ d) :
    ∃ n₀, ∀ N, n₀ ≤ N + 1 → ∀ t : Fin (N + 1) → ℝ, StrictMono t →
      (∀ k ≤ 3 * (d - 1) / 4,
        fVector (cyclicPolytope d t) k < fVector (cyclicPolytope d t) (k + 1)) ∧
      ∀ k, 3 * (d - 1) / 4 < k → k < d →
        fVector (cyclicPolytope d t) (k + 1) < fVector (cyclicPolytope d t) k :=
  exists_forall_fVector_cyclicPolytope_peak hd

/-- **The peak of the f-vector of the polar** (p. 275): for `d ≥ 3` and all sufficiently large `n`
the f-vector of a polytope that is polar to `C_d(n)` increases strictly up to dimension
`⌈(d - 1) / 4⌉ = ⌊(d + 2) / 4⌋` and decreases strictly from there. -/
theorem page_275_polar_peak {d : ℕ} (hd : 3 ≤ d) :
    ∃ n₀, ∀ N, n₀ ≤ N + 1 → ∀ t : Fin (N + 1) → ℝ, StrictMono t → ∀ {Q : Set E'},
      IsPolytope Q → IsCombinatoriallyPolar (cyclicPolytope d t) Q →
      (∀ k ≤ (d + 2) / 4, fVector Q k < fVector Q (k + 1)) ∧
      ∀ k, (d + 2) / 4 < k → k < d → fVector Q (k + 1) < fVector Q k := by
  obtain ⟨n₀, h⟩ := exists_forall_fVector_polar_peak hd
  exact ⟨n₀, fun N hN t ht _ hQ hpol => h N hN t ht hQ hpol⟩

/-- **The f-vectors are not unimodal for `d ≥ 8` and large `n`** (p. 275): every connected sum of
`C_d(n)` and a polar polytope has `f_2 > f_m < f_(d-3)` for `m = ⌊(d - 1) / 2⌋`. -/
theorem page_275_nonunimodal {d : ℕ} (hd : 8 ≤ d) :
    ∃ n₀, ∀ N, n₀ ≤ N + 1 → ∀ t : Fin (N + 1) → ℝ, StrictMono t → ∀ {Q : Set E'},
      IsPolytope Q → IsCombinatoriallyPolar (cyclicPolytope d t) Q → ∀ {F S v},
      IsConnectedSum (cyclicPolytope d t) F Q v S →
      fVector S ((d + 1) / 2) < fVector S 3 ∧ fVector S ((d + 1) / 2) < fVector S (d - 2) ∧
        ¬IsUnimodalUpTo (d + 1) (fVector S) := by
  obtain ⟨n₀, h⟩ := exists_forall_not_isUnimodalUpTo hd
  exact ⟨n₀, fun N hN t ht _ hQ hpol _ _ _ hS => h N hN t ht hQ hpol hS⟩

/-! ### The two examples -/

/-- The connected sums of `C_d(N + 1)` and a polar polytope, with a list of the entries of the
f-vector, and a valley in this list. -/
private theorem example_aux {d N : ℕ} (hd : 2 ≤ d) (hdN : d ≤ N) {l : List ℕ}
    (hl : ((List.range (d + 1)).map fun k => if k = 0 then 1 else
      cyclicFaceNumber (N + 1) d k + cyclicFaceNumber (N + 1) d (d + 1 - k) -
        (if k = 1 then 1 else 0) - (if k = d then 1 else 0)) = l)
    {i j m : ℕ} (hij : i ≤ j) (hjm : j ≤ m) (hm : m ≤ d) (h1 : l[j]?.getD 0 < l[i]?.getD 0)
    (h2 : l[j]?.getD 0 < l[m]?.getD 0) {t : Fin (N + 1) → ℝ} (ht : StrictMono t) {Q : Set E'}
    (hQ : IsPolytope Q) (hpol : IsCombinatoriallyPolar (cyclicPolytope d t) Q)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : IsFacet (cyclicPolytope d t) F) {v : E'}
    (hv : v ∈ Q.extremePoints ℝ) :
    (∃ S, IsConnectedSum (cyclicPolytope d t) F Q v S) ∧
      ∀ S, IsConnectedSum (cyclicPolytope d t) F Q v S → IsPolytope S ∧ affineDim S = d ∧
        (List.range (d + 1)).map (fVector S) = l ∧ fVector S j < fVector S i ∧
        fVector S j < fVector S m ∧ ¬IsUnimodalUpTo (d + 1) (fVector S) := by
  have hC := isPolytope_cyclicPolytope d t
  have hsC : IsSimplicial (cyclicPolytope d t) := isSimplicial_hull_cyclicPts ht
  have hdC : affineDim (cyclicPolytope d t) = d := finrank_vectorSpan_hull_cyclicPts ht hdN
  obtain ⟨h3, h4⟩ := example_8_41 hd hC hsC hdC hQ ((hpol.isSimplicial_iff hC hQ).1 hsC)
    ((hpol.affineDim_eq hC hQ).symm.trans hdC) hF hv
  refine ⟨h3, fun S hS => ?_⟩
  obtain ⟨h5, h6, h7, -⟩ := h4 S hS
  have h8 : (List.range (d + 1)).map (fVector S) = l := by
    rw [← hl]
    refine List.map_congr_left fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.1 (List.mem_range.1 hk)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [ite_eq_left rfl, h7]
    · have h9 := hS.fVector_polar hC hQ hpol hk0 (hkd.trans hdC.ge)
      rw [hdC, fVector_cyclicPolytope ht hd hdN hkd,
        fVector_cyclicPolytope ht hd hdN (by omega : d + 1 - k ≤ d)] at h9
      rw [ite_eq_right hk0.ne', ← h9]
      omega
  have h9 : ∀ i ≤ d, l[i]?.getD 0 = fVector S i := by
    intro i hi
    rw [← h8, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  rw [h9 _ (by omega), h9 _ (by omega)] at h1 h2
  exact ⟨h5, h6, h8, h1, h2, not_isUnimodalUpTo hij hjm (by omega) h1 h2⟩

/-- For `n > d ≥ 2` there are a cyclic polytope `C_d(n)`, a polar polytope, a facet of the first
and a vertex of the second. -/
private theorem exists_data {d N : ℕ} (hd : 2 ≤ d) (hdN : d ≤ N) :
    ∃ t : Fin (N + 1) → ℝ, StrictMono t ∧ ∃ (k : ℕ) (Q : Set (EuclideanSpace ℝ (Fin k))),
      IsPolytope Q ∧ IsCombinatoriallyPolar (cyclicPolytope d t) Q ∧
      (∃ F, IsFacet (cyclicPolytope d t) F) ∧ ∃ v, v ∈ Q.extremePoints ℝ := by
  have ht : StrictMono fun i : Fin (N + 1) => (i : ℝ) :=
    Nat.strictMono_cast.comp Fin.val_strictMono
  have hC := isPolytope_cyclicPolytope d fun i : Fin (N + 1) => (i : ℝ)
  have hdC : affineDim (cyclicPolytope d fun i : Fin (N + 1) => (i : ℝ)) = d :=
    finrank_vectorSpan_hull_cyclicPts ht hdN
  have hne := nonempty_of_affineDim_pos (P := cyclicPolytope d fun i : Fin (N + 1) => (i : ℝ))
    (by omega)
  obtain ⟨Q, hQ, hQne, -, hpol⟩ := exists_isCombinatoriallyPolar hC hne
  obtain ⟨F, hF, -⟩ := exists_isFacet_notMem_of_affineDim_pos hC (by omega) 0
  exact ⟨_, ht, _, Q, hQ, hpol, ⟨F, hF⟩, hQ.isCompact.extremePoints_nonempty hQne⟩

/-- **Example 8.41, dimension 8** (p. 275): the connected sums of the cyclic polytope `C_8(25)` and
a polar polytope, at any facet and any vertex. They have `7149` vertices, and
`f_2 > f_3 = f_4 < f_5`. -/
theorem example_8_41_dim_8 {t : Fin 25 → ℝ} (ht : StrictMono t) {Q : Set E'} (hQ : IsPolytope Q)
    (hpol : IsCombinatoriallyPolar (cyclicPolytope 8 t) Q) {F : Set (EuclideanSpace ℝ (Fin 8))}
    (hF : IsFacet (cyclicPolytope 8 t) F) {v : E'} (hv : v ∈ Q.extremePoints ℝ) :
    (∃ S, IsConnectedSum (cyclicPolytope 8 t) F Q v S) ∧
      ∀ S, IsConnectedSum (cyclicPolytope 8 t) F Q v S → IsPolytope S ∧ affineDim S = 8 ∧
        (List.range 9).map (fVector S) =
          [1, 7149, 28800, 46800, 46400, 46400, 46800, 28800, 7149] ∧
        fVector S 4 < fVector S 3 ∧ fVector S 4 < fVector S 6 ∧
        ¬IsUnimodalUpTo 9 (fVector S) :=
  example_aux (by omega) (by omega) (by decide +kernel) (by omega) (by omega) (by omega)
    (by decide) (by decide) ht hQ hpol hF hv

/-- **Example 8.41, dimension 9** (p. 275): the connected sums of the cyclic polytope `C_9(18)` and
a polar polytope, at any facet and any vertex. They have `1447` vertices, and `f_3 > f_4 < f_5`. -/
theorem example_8_41_dim_9 {t : Fin 18 → ℝ} (ht : StrictMono t) {Q : Set E'} (hQ : IsPolytope Q)
    (hpol : IsCombinatoriallyPolar (cyclicPolytope 9 t) Q) {F : Set (EuclideanSpace ℝ (Fin 9))}
    (hF : IsFacet (cyclicPolytope 9 t) F) {v : E'} (hv : v ∈ Q.extremePoints ℝ) :
    (∃ S, IsConnectedSum (cyclicPolytope 9 t) F Q v S) ∧
      ∀ S, IsConnectedSum (cyclicPolytope 9 t) F Q v S → IsPolytope S ∧ affineDim S = 9 ∧
        (List.range 10).map (fVector S) =
          [1, 1447, 6588, 12984, 15618, 15552, 15618, 12984, 6588, 1447] ∧
        fVector S 5 < fVector S 4 ∧ fVector S 5 < fVector S 6 ∧
        ¬IsUnimodalUpTo 10 (fVector S) :=
  example_aux (by omega) (by omega) (by decide +kernel) (by omega) (by omega) (by omega)
    (by decide) (by decide) ht hQ hpol hF hv

/-- **Example 8.41, the two polytopes** (p. 275): there are polytopes of dimension `8` with `7149`
vertices and of dimension `9` with `1447` vertices that have the two f-vectors of the page. So the
f-vectors of polytopes of dimension `8` and `9` are not always unimodal. -/
theorem example_8_41_exists :
    (∃ S : Set (EuclideanSpace ℝ (Fin 8)), IsPolytope S ∧ affineDim S = 8 ∧
      (S.extremePoints ℝ).ncard = 7149 ∧ (List.range 9).map (fVector S) =
        [1, 7149, 28800, 46800, 46400, 46400, 46800, 28800, 7149] ∧
      ¬IsUnimodalUpTo 9 (fVector S)) ∧
    ∃ S : Set (EuclideanSpace ℝ (Fin 9)), IsPolytope S ∧ affineDim S = 9 ∧
      (S.extremePoints ℝ).ncard = 1447 ∧ (List.range 10).map (fVector S) =
        [1, 1447, 6588, 12984, 15618, 15552, 15618, 12984, 6588, 1447] ∧
      ¬IsUnimodalUpTo 10 (fVector S) := by
  constructor
  · obtain ⟨t, ht, k, Q, hQ, hpol, ⟨F, hF⟩, v, hv⟩ := exists_data (d := 8) (N := 24) (by omega)
      (by omega)
    obtain ⟨⟨S, hS⟩, h⟩ := example_8_41_dim_8 ht hQ hpol hF hv
    obtain ⟨h1, h2, h3, -, -, h4⟩ := h S hS
    refine ⟨S, h1, h2, ?_, h3, h4⟩
    rw [← fVector_one h1]
    exact Option.some_injective _ (congrArg (fun l => l[1]?) h3)
  · obtain ⟨t, ht, k, Q, hQ, hpol, ⟨F, hF⟩, v, hv⟩ := exists_data (d := 9) (N := 17) (by omega)
      (by omega)
    obtain ⟨⟨S, hS⟩, h⟩ := example_8_41_dim_9 ht hQ hpol hF hv
    obtain ⟨h1, h2, h3, -, -, h4⟩ := h S hS
    refine ⟨S, h1, h2, ?_, h3, h4⟩
    rw [← fVector_one h1]
    exact Option.some_injective _ (congrArg (fun l => l[1]?) h3)

end LecturesOnPolytopes
