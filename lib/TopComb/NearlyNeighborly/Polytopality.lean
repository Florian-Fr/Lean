module

public import TopComb.FaceNumbers.CyclicFaceNumbers
public import TopComb.GTheorem.BallBoundary
public import TopComb.NearlyNeighborly.Eulerian
public import TopComb.NearlyNeighborly.PolytopalPoints

/-!
# Missing faces of vertex links and polytopality of neighborly spheres

Let `K` be a neighborly sphere of dimension `2 k - 1` with `n ≥ 2 k + 2` vertices. If `K` is
polytopal, then the link of each vertex has exactly `binom (n - k - 3) (k - 1)` missing faces of
dimension `k`. So the numbers of missing faces of the links can show that a neighborly sphere is not
polytopal.

For the proof the vertices of the polytope are moved into general position. A set of `k + 1`
vertices is a missing face of the link of `v` if and only if it is a face of the hull of the
vertices different from `v` and not a face of the polytope. The number of these sets follows from
the equations of Dehn and Sommerville for the two polytopes and the link.

* `TopComb.NearlyNeighborly.missingFaceCount_link_of_isPolytopal`: **the number of missing faces of
  dimension `k` of the vertex links of polytopal neighborly spheres** of dimension `2 k - 1`.
* `TopComb.NearlyNeighborly.not_isPolytopal_of_missingFaceCount_link_ne`: **the condition for
  polytopality**; `TopComb.NearlyNeighborly.not_isPolytopal_of_homeomorph_sphere` is the version
  for triangulations of spheres.
* `TopComb.NearlyNeighborly.exists_isMinimalNonFace_link_of_isPolytopal`: the vertex links of
  polytopal neighborly spheres of dimension `2 k - 1` or `2 k` have a missing face of dimension at
  least `k`.
* `TopComb.NearlyNeighborly.not_isPolytopal_of_forall_card_eq`: a neighborly sphere of dimension
  `2 k - 1` or `2 k` is not polytopal if all missing faces of some vertex link have dimension
  `k - 1`.

## References

* I. Novik, H. Zheng, *Missing faces of neighborly and nearly neighborly polytopes and spheres*,
  arXiv:2505.20699, Theorem 4.3 and Section 4.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.FaceNumbers

namespace TopComb.NearlyNeighborly

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {S : Finset ι} {d k : ℕ}

/-! ### Face numbers -/

/-- If all nonempty sets of at most `j` vertices are faces, then `f_{j-1} = binom n j`. -/
theorem augFaceCount_eq_choose_of_forall (hKS : ∀ σ ∈ K, σ ⊆ S) {j : ℕ}
    (h : ∀ t ⊆ S, t.Nonempty → #t ≤ j → t ∈ K) : K.augFaceCount j = (#S).choose j := by
  rw [GTheorem.augFaceCount_eq_ncard, ← card_powersetCard, ← Set.ncard_coe_finset]
  congr 1
  ext σ
  rw [mem_coe, mem_powersetCard]
  constructor
  · rintro ⟨rfl | hσ, hc⟩
    · exact ⟨empty_subset _, hc⟩
    · exact ⟨hKS σ hσ, hc⟩
  · rintro ⟨hσ, hc⟩
    exact ⟨σ.eq_empty_or_nonempty.imp id fun hne => h σ hσ hne hc.le, hc⟩

/-- The `h`-numbers of a complex that satisfies the equations of Dehn and Sommerville and contains
all sets of at most `k` vertices. -/
theorem hNumber_eq_choose_of_forall (hKS : ∀ σ ∈ K, σ ⊆ S) (hd : d < #S) (hk : k ≤ d)
    (h : ∀ t ⊆ S, t.Nonempty → #t ≤ k → t ∈ K) {i : ℕ} (hi : i ≤ k) :
    K.hNumber d i = (#S - d + i - 1).choose i :=
  hNumber_eq_of_augFaceCount_eq hd (hi.trans hk) fun _ hj =>
    augFaceCount_eq_choose_of_forall hKS fun t ht hne hc => h t ht hne (hc.trans (hj.trans hi))

/-- The number `f_i` of a complex of dimension `d - 1` that satisfies the equations of Dehn and
Sommerville and contains all sets of at most `k` vertices, where `d - k - 1 ≤ i ≤ k`. -/
theorem augFaceCount_succ_eq_of_forall (hKS : ∀ σ ∈ K, σ ⊆ S) (hd : d < #S) (hk : k ≤ d)
    (h : ∀ t ⊆ S, t.Nonempty → #t ≤ k → t ∈ K)
    (hsymm : ∀ i ≤ d, K.hNumber d (d - i) = K.hNumber d i) {i m : ℕ} (hi : i ≤ k) (hm : m ≤ k)
    (him : i + 1 + m = d) : (K.augFaceCount (i + 1) : ℤ) =
      (#S).choose (i + 1) - (#S - d + i).choose (i + 1) + (#S - d + m - 1).choose m := by
  have h1 := augFaceCount_eq_sum_hNumber (K := K) (d := d) (j := i + 1) (by omega)
  have h2 := sum_choose_mul_choose (n := #S) (d := d) (j := i + 1) (by omega) hd
  rw [sum_range_succ] at h1 h2
  have h3 : K.hNumber d (i + 1) = (#S - d + m - 1).choose m := by
    rw [← hNumber_eq_choose_of_forall hKS hd hk h hm, ← hsymm m (by omega)]
    congr 1
    omega
  rw [h3, sum_congr rfl fun j hj => by
    rw [hNumber_eq_choose_of_forall hKS hd hk h (i := j) (by have := mem_range.1 hj; omega)]] at h1
  rw [Nat.sub_self, Nat.choose_zero_right, one_mul,
    show #S - d + (i + 1) - 1 = #S - d + i by omega] at h2
  rw [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul] at h1
  have h4 := congrArg (Nat.cast (R := ℤ)) h2
  push_cast at h4
  linarith

/-- The `h`-numbers determine the numbers of faces. -/
theorem augFaceCount_congr {L : PreAbstractSimplicialComplex ι}
    (h : ∀ i ≤ d, K.hNumber d i = L.hNumber d i) {j : ℕ} (hj : j ≤ d) :
    K.augFaceCount j = L.augFaceCount j := by
  have h1 := augFaceCount_eq_sum_hNumber (K := K) hj
  rw [sum_congr rfl fun i hi => by rw [h i (by have := mem_range.1 hi; omega)],
    ← augFaceCount_eq_sum_hNumber (K := L) hj] at h1
  exact_mod_cast h1

variable [DecidableEq ι]

theorem mem_link_vertex {v : ι} {σ : Finset ι} (hσ : σ.Nonempty) :
    σ ∈ link K {v} ↔ v ∉ σ ∧ insert v σ ∈ K := by
  rw [mem_link_iff_of_nonempty hσ, disjoint_singleton_right, union_comm, ← insert_eq]

/-- The link of a vertex of an Eulerian complex is Eulerian. -/
theorem isEulerianSphere_link_vertex (hK : K.IsEulerianSphere (d + 1)) {v : ι} (hv : {v} ∈ K) :
    (link K {v}).IsEulerianSphere d := by
  obtain ⟨hfin, hc, -, hl⟩ := isEulerianSphere_iff.1 hK
  have hne : ∀ σ ∈ link K {v}, σ.Nonempty := fun σ hσ => ((link K {v}).isRelLowerSet_faces hσ).1
  refine isEulerianSphere_iff.2 ⟨hfin.subset fun σ hσ => ?_, fun σ hσ => ?_, ?_, fun σ hσ => ?_⟩
  · obtain ⟨-, h1⟩ := (mem_link_vertex (hne σ hσ)).1 hσ
    exact (K.isRelLowerSet_faces h1).2 (subset_insert _ _) (hne σ hσ)
  · obtain ⟨h1, h2⟩ := (mem_link_vertex (hne σ hσ)).1 hσ
    have h3 := hc _ h2
    rw [card_insert_of_notMem h1] at h3
    omega
  · have h1 := hl _ hv
    rwa [card_singleton, Nat.add_sub_cancel] at h1
  · obtain ⟨h1, h2⟩ := (mem_link_vertex (hne σ hσ)).1 hσ
    have h3 : link (link K {v}) σ = link K (insert v σ) := by
      refine SetLike.ext fun ρ => ?_
      by_cases hρ : ρ.Nonempty
      · rw [mem_link_iff_of_nonempty hρ, mem_link_iff_of_nonempty hρ,
          mem_link_vertex (hρ.mono subset_union_left), disjoint_insert_right, notMem_union,
          union_insert]
        tauto
      · exact iff_of_false (fun h => hρ ((link _ _).isRelLowerSet_faces h).1)
          fun h => hρ ((link _ _).isRelLowerSet_faces h).1
    have h4 := hl _ h2
    rwa [card_insert_of_notMem h1, Nat.add_sub_add_right, ← h3] at h4

omit [DecidableEq ι] in
theorem ncard_eq_add {p q r : Finset ι → Prop} (hp : {σ | p σ}.Finite)
    (h : ∀ σ, p σ ↔ q σ ∨ r σ) (hqr : ∀ σ, q σ → ¬r σ) :
    {σ | p σ}.ncard = {σ | q σ}.ncard + {σ | r σ}.ncard := by
  have h1 : {σ | p σ} = {σ | q σ} ∪ {σ | r σ} := Set.ext h
  rw [h1] at hp ⊢
  exact Set.ncard_union_eq (Set.disjoint_left.2 hqr) (hp.subset Set.subset_union_left)
    (hp.subset Set.subset_union_right)

/-- The faces with `j + 1` elements either do not contain `v` or come from faces of the link. -/
theorem faceCount_eq_add_augFaceCount_link (hK : K.faces.Finite) {v : ι} (hv : {v} ∈ K) (j : ℕ) :
    K.faceCount j = {σ | (σ ∈ K ∧ v ∉ σ) ∧ #σ = j + 1}.ncard + (link K {v}).augFaceCount j := by
  have h1 : (link K {v}).augFaceCount j = {σ | (σ ∈ K ∧ v ∈ σ) ∧ #σ = j + 1}.ncard := by
    rw [GTheorem.augFaceCount_eq_ncard]
    have key : ∀ σ, σ = ∅ ∨ σ ∈ link K {v} → v ∉ σ ∧ insert v σ ∈ K := by
      rintro σ (rfl | hσ)
      · exact ⟨notMem_empty v, by simpa using hv⟩
      · exact (mem_link_vertex ((link K {v}).isRelLowerSet_faces hσ).1).1 hσ
    refine Set.ncard_congr (fun σ _ => insert v σ) ?_ ?_ ?_
    · rintro σ ⟨hσ, hc⟩
      exact ⟨⟨(key σ hσ).2, mem_insert_self _ _⟩, by rw [card_insert_of_notMem (key σ hσ).1, hc]⟩
    · rintro σ τ ⟨hσ, -⟩ ⟨hτ, -⟩ h
      rw [← erase_insert (key σ hσ).1, ← erase_insert (key τ hτ).1, h]
    · rintro σ ⟨⟨hσ, hvσ⟩, hc⟩
      refine ⟨σ.erase v, ⟨?_, by rw [card_erase_of_mem hvσ, hc, Nat.add_sub_cancel]⟩,
        insert_erase hvσ⟩
      refine (σ.erase v).eq_empty_or_nonempty.imp id fun hne => (mem_link_vertex hne).2
        ⟨notMem_erase _ _, by rwa [insert_erase hvσ]⟩
  rw [h1, faceCount_def]
  exact ncard_eq_add (hK.subset fun σ h2 => h2.1) (fun σ => by tauto) fun σ h2 h3 => h2.1.2 h3.1.2

/-! ### Polytopal neighborly complexes -/

section Points

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {p : ι → E}

/-- If all faces of a neighborly Eulerian complex are exact for points in general position, then
the faces are the nonempty supported sets. -/
theorem mem_iff_isSupportedOn (hK : K.IsEulerianSphere (Module.finrank ℝ E)) (hk1 : 1 ≤ k)
    (hd : Module.finrank ℝ E = 2 * k ∨ Module.finrank ℝ E = 2 * k + 1)
    (hKS : ∀ σ ∈ K, σ ⊆ S) (hS : Module.finrank ℝ E < #S)
    (hnb : ∀ t ⊆ S, t.Nonempty → #t ≤ k → t ∈ K) (hg : IsGenericOn p S)
    (hex : ∀ σ ∈ K, IsExactOn p S σ) {σ : Finset ι} :
    σ ∈ K ↔ σ.Nonempty ∧ IsSupportedOn p S σ := by
  classical
  obtain ⟨hfin, hc, -, -⟩ := isEulerianSphere_iff.1 hK
  have hv : ∀ i ∈ S, IsExactOn p S {i} := fun i hi => hex _ (hnb _ (singleton_subset_iff.2 hi)
    (singleton_nonempty i) (by rwa [card_singleton]))
  have hsub : ∀ τ ∈ K, τ ∈ supportComplex p S := fun τ hτ => by
    refine ⟨(K.isRelLowerSet_faces hτ).1, (hex τ hτ).isSupportedOn ?_⟩
    by_contra! h
    have := (card_le_card h).trans (hc τ hτ)
    omega
  have hLS : ∀ τ ∈ supportComplex p S, τ ⊆ S := fun τ hτ => hτ.2.1
  have hnbL : ∀ t ⊆ S, t.Nonempty → #t ≤ k → t ∈ supportComplex p S := fun t ht hne hc =>
    hsub t (hnb t ht hne hc)
  refine ⟨hsub σ, fun hσ => ?_⟩
  -- the `h`-numbers agree
  have h1 : ∀ i ≤ k, K.hNumber (Module.finrank ℝ E) i =
      (supportComplex p S).hNumber (Module.finrank ℝ E) i := fun i hi => by
    rw [hNumber_eq_choose_of_forall hKS hS (by omega) hnb hi,
      hNumber_eq_choose_of_forall hLS hS (by omega) hnbL hi]
  have h2 : ∀ i ≤ Module.finrank ℝ E, K.hNumber (Module.finrank ℝ E) i =
      (supportComplex p S).hNumber (Module.finrank ℝ E) i := fun i hi => by
    rcases le_or_gt i k with h3 | h3
    · exact h1 i h3
    · have h4 := hK.hNumber_sub_eq (k := Module.finrank ℝ E - i) (Nat.sub_le _ _)
      have h5 := hNumber_supportComplex_sub hg (by omega) hS hv (i := Module.finrank ℝ E - i)
        (Nat.sub_le _ _)
      rw [Nat.sub_sub_self hi] at h4 h5
      rw [h4, h5]
      exact h1 _ (by omega)
  have hσc : #σ ≤ Module.finrank ℝ E := by
    obtain ⟨hσS, l, c, -, h3, j, hj, h4⟩ := hσ.2
    have hl : l ≠ 0 := by
      rintro rfl
      obtain ⟨i, hi⟩ := hσ.1
      have := h3 i hi
      simp only [zero_apply] at this h4
      exact h4.ne this
    exact (card_le_card fun i hi => mem_filter.2 ⟨hσS hi, h3 i hi⟩).trans (hg.card_filter_le hl c)
  have h3 := augFaceCount_congr h2 hσc
  obtain ⟨j, hj⟩ : ∃ j, #σ = j + 1 := ⟨#σ - 1, by have := hσ.1.card_pos; omega⟩
  rw [hj, augFaceCount_succ, augFaceCount_succ, faceCount_def, faceCount_def] at h3
  have hLfin : {τ | τ ∈ supportComplex p S ∧ #τ = j + 1}.Finite :=
    S.powerset.finite_toSet.subset fun τ hτ => mem_coe.2 (mem_powerset.2 (hLS τ hτ.1))
  have h5 : {τ | τ ∈ K ∧ #τ = j + 1} ⊆ {τ | τ ∈ supportComplex p S ∧ #τ = j + 1} :=
    fun τ hτ => ⟨hsub τ hτ.1, hτ.2⟩
  have h4 := Set.eq_of_subset_of_ncard_le h5 h3.ge hLfin
  exact (h4.ge (⟨hσ, hj⟩ : σ ∈ supportComplex p S ∧ #σ = j + 1)).1

end Points

section Main

variable {v : ι} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : ι → E}

/-- Points in general position for the vertices of a complex `K` such that the faces are the
nonempty supported sets. -/
structure Realizes (p : ι → E) (S : Finset ι) (K : PreAbstractSimplicialComplex ι) : Prop where
  generic : IsGenericOn p S
  mem_iff : ∀ σ, σ ∈ K ↔ σ.Nonempty ∧ IsSupportedOn p S σ
  exact : ∀ σ ∈ K, IsExactOn p S σ
  vertex : ∀ i ∈ S, {i} ∈ K

omit [FiniteDimensional ℝ E] in
theorem Realizes.isExactOn_erase (h : Realizes p S K) (v : ι) :
    ∀ i ∈ S.erase v, IsExactOn p (S.erase v) {i} := fun i hi =>
  (h.exact _ (h.vertex i (mem_of_mem_erase hi))).mono_left (erase_subset _ _)
    (singleton_subset_iff.2 hi)

omit [FiniteDimensional ℝ E] in
/-- A face that does not contain `v` is a face of the hull of the other points. -/
theorem Realizes.mem_erase (h : Realizes p S K) (hS : ∀ σ ∈ K, #σ + 1 < #S) {σ : Finset ι}
    (hσ : σ ∈ K) (hvσ : v ∉ σ) : σ ∈ supportComplex p (S.erase v) := by
  obtain ⟨hne, hs⟩ := (h.mem_iff σ).1 hσ
  have h1 : σ ⊆ S.erase v := subset_erase.2 ⟨hs.1, hvσ⟩
  refine ⟨hne, ((h.exact σ hσ).mono_left (erase_subset _ _) h1).isSupportedOn ?_⟩
  by_contra! h2
  have h3 := card_le_card h2
  have h4 := pred_card_le_card_erase (s := S) (a := v)
  have := hS σ hσ
  omega

/-- **Visible faces and the link.** If a face `σ` of the hull of the points different from `p v` is
not a face of `K`, then `insert v τ` is a face of `K` for all faces `τ ⊆ σ` of `K`. -/
theorem Realizes.insert_mem (h : Realizes p S K) (hv : v ∈ S)
    (hS : Module.finrank ℝ E < #(S.erase v)) {σ τ : Finset ι}
    (hσ : σ ∈ supportComplex p (S.erase v)) (hσK : σ ∉ K) (hτσ : τ ⊆ σ) (hτ : τ ∈ K) :
    insert v τ ∈ K := by
  classical
  have h1 := hσ.2.isExactOn (h.generic.mono (erase_subset _ _)) hS (h.isExactOn_erase v)
  obtain ⟨-, l, c, -, h2, j, hj, h3⟩ := hσ.2
  exact (h.mem_iff _).2 ⟨insert_nonempty _ _, h1.insert_of_subset
    (fun h4 => hσK ((h.mem_iff σ).2 ⟨hσ.1, h4⟩)) hv
    ⟨j, hj, fun h4 => h3.ne (h2 j h4)⟩ hτσ (h.exact τ hτ)⟩

/-- The missing faces of dimension `k` of the link of `v` are the visible faces of dimension `k`. -/
theorem Realizes.isMinimalNonFace_link_iff (h : Realizes p S K) (hk : 2 ≤ k)
    (hd : Module.finrank ℝ E = 2 * k) (hn : 2 * k + 2 ≤ #S)
    (hnb : ∀ t ⊆ S, t.Nonempty → #t ≤ k → t ∈ K) (hv : v ∈ S) {σ : Finset ι} (hσ : #σ = k + 1) :
    (link K {v}).IsMinimalNonFace σ ↔ σ ∈ supportComplex p (S.erase v) ∧ σ ∉ K := by
  have hW : #(S.erase v) = #S - 1 := card_erase_of_mem hv
  have hex : ∀ t ⊆ S, #t ≤ k → IsExactOn p S t := fun t ht hc => by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact isExactOn_empty p S
    · exact h.exact t (hnb t ht hne hc)
  have hσne : σ.Nonempty := card_pos.1 (by omega)
  rw [isMinimalNonFace_iff, mem_link_vertex hσne]
  constructor
  · rintro ⟨-, h1, h2⟩
    have h3 : ∀ i ∈ σ, v ∉ σ.erase i ∧ insert v (σ.erase i) ∈ K := fun i hi => by
      have h4 : (σ.erase i).Nonempty := card_pos.1 (by rw [card_erase_of_mem hi]; omega)
      exact (mem_link_vertex h4).1 (h2 h4 (erase_ssubset hi))
    have hvσ : v ∉ σ := fun hvσ => by
      obtain ⟨i, hi, hiv⟩ := exists_mem_ne (by omega : 1 < #σ) v
      exact (h3 i hi).1 (Finset.mem_erase.2 ⟨hiv.symm, hvσ⟩)
    have hσS : σ ⊆ S := fun i hi => by
      obtain ⟨j, hj, hji⟩ := exists_mem_ne (by omega : 1 < #σ) i
      exact ((h.mem_iff _).1 (h3 j hj).2).2.1
        (mem_insert_of_mem (Finset.mem_erase.2 ⟨hji.symm, hi⟩))
    have hσW : σ ⊆ S.erase v := subset_erase.2 ⟨hσS, hvσ⟩
    have h4 : ∀ i ∈ σ, IsExactOn p S (insert v (σ.erase i)) := fun i hi =>
      h.exact _ (h3 i hi).2
    refine ⟨⟨hσne, isSupportedOn_erase_of_forall hd (by omega) h.generic
      ((h.generic.mono (erase_subset _ _)).nonempty_interior (by omega)) hex hv hσW hσ h4⟩,
      fun h5 => h1 ⟨hvσ, ?_⟩⟩
    refine (h.mem_iff _).2 ⟨insert_nonempty _ _, isSupportedOn_of_forall_erase hd h.generic
      (h.generic.nonempty_interior (by omega)) hex (insert_subset hv hσS)
      (by rw [card_insert_of_notMem hvσ, hσ]) ?_ fun i hi => ?_⟩
    · by_contra! h6
      have h7 := card_le_card h6
      rw [card_insert_of_notMem hvσ, hσ] at h7
      omega
    · rcases mem_insert.1 hi with rfl | hi
      · rw [erase_insert hvσ]
        exact h.exact σ h5
      · rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi hvσ).symm]
        exact h4 i hi
  · rintro ⟨h1, h2⟩
    have hvσ : v ∉ σ := (subset_erase.1 h1.2.1).2
    refine ⟨hσne, fun h3 => h2 ((K.isRelLowerSet_faces h3.2).2 (subset_insert _ _) hσne),
      fun t ht hts => (mem_link_vertex ht).2 ⟨fun h3 => hvσ (hts.subset h3), ?_⟩⟩
    refine h.insert_mem hv (by omega) h1 h2 hts.subset (hnb t ?_ ht ?_)
    · exact (hts.subset.trans h1.2.1).trans (erase_subset _ _)
    · have := card_lt_card hts
      omega

end Main

/-- The vertices of a polytopal neighborly complex can be realized by points in general position. -/
theorem exists_realizes (hK : K.IsEulerianSphere d) (hk1 : 1 ≤ k)
    (hd : d = 2 * k ∨ d = 2 * k + 1) (hn : d < K.faceCount 0) (hnb : IsNeighborlyComplex K k)
    (h : IsPolytopal K) : ∃ p : ι → EuclideanSpace ℝ (Fin d),
      Realizes p (vertexFinset K (IsEulerianSphere.finite hK)) K := by
  obtain ⟨hfin, hc, -, -⟩ := isEulerianSphere_iff.1 hK
  have hS := card_vertexFinset hfin
  obtain ⟨p, hg, hex⟩ := exists_isGenericOn_of_isPolytopal h hfin (card_pos.1 (by omega)) hc
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  refine ⟨p, hg, fun σ => ?_, hex, fun i hi => (mem_vertexFinset hfin).1 hi⟩
  exact mem_iff_isSupportedOn (by rwa [hE]) hk1 (by rwa [hE])
    (fun σ hσ => subset_vertexFinset hfin hσ) (by rw [hE]; omega)
    (fun t ht hne htc => hnb.mem hfin (by omega) ht hne htc) hg hex

/-- **Missing faces of the vertex links of polytopal neighborly spheres.** Let `k ≥ 2`, and let `K`
be a `k`-neighborly Eulerian sphere of dimension `2 k - 1` with `n ≥ 2 k + 2` vertices. If `K` is
polytopal, then the link of each vertex has exactly `binom (n - k - 3) (k - 1)` missing faces of
dimension `k`. -/
theorem missingFaceCount_link_of_isPolytopal (hk : 2 ≤ k) (hK : K.IsEulerianSphere (2 * k))
    (hn : 2 * k + 2 ≤ K.faceCount 0) (hnb : IsNeighborlyComplex K k) (h : IsPolytopal K) {v : ι}
    (hv : {v} ∈ K) :
    missingFaceCount (link K {v}) k = (K.faceCount 0 - k - 3).choose (k - 1) := by
  classical
  obtain ⟨p, hp⟩ := exists_realizes hK (by omega) (Or.inl rfl) (by omega) hnb h
  have hfin := IsEulerianSphere.finite hK
  have hcK := (isEulerianSphere_iff.1 hK).2.1
  set S := vertexFinset K hfin
  have hS : #S = K.faceCount 0 := card_vertexFinset hfin
  have hvS : v ∈ S := (mem_vertexFinset hfin).2 hv
  have hW : #(S.erase v) = #S - 1 := card_erase_of_mem hvS
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * k))) = 2 * k := finrank_euclideanSpace_fin
  have hKS : ∀ σ ∈ K, σ ⊆ S := fun σ hσ => subset_vertexFinset hfin hσ
  have hnbK : ∀ t ⊆ S, t.Nonempty → #t ≤ k → t ∈ K := fun t ht hne hc =>
    hnb.mem hfin (by omega) ht hne hc
  set L := supportComplex p (S.erase v)
  have hLS : ∀ σ ∈ L, σ ⊆ S.erase v := fun σ hσ => hσ.2.1
  have hKL : ∀ σ ∈ K, v ∉ σ → σ ∈ L := fun σ hσ hvσ =>
    hp.mem_erase (fun τ hτ => by have := hcK τ hτ; omega) hσ hvσ
  have hnbL : ∀ t ⊆ S.erase v, t.Nonempty → #t ≤ k → t ∈ L := fun t ht hne hc =>
    hKL t (hnbK t (subset_erase.1 ht).1 hne hc) (subset_erase.1 ht).2
  -- the link
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hlk : (link K {v}).IsEulerianSphere (2 * j + 1) := isEulerianSphere_link_vertex hK hv
  have hlkS : ∀ σ ∈ link K {v}, σ ⊆ S.erase v := fun σ hσ => by
    obtain ⟨h1, h2⟩ := (mem_link_vertex ((link K {v}).isRelLowerSet_faces hσ).1).1 hσ
    exact subset_erase.2 ⟨(subset_insert _ _).trans (hKS _ h2), h1⟩
  have hnblk : ∀ t ⊆ S.erase v, t.Nonempty → #t ≤ j → t ∈ link K {v} := fun t ht hne hc => by
    obtain ⟨h1, h2⟩ := subset_erase.1 ht
    refine (mem_link_vertex hne).2 ⟨h2, hnbK _ (insert_subset hvS h1) (insert_nonempty _ _) ?_⟩
    rw [card_insert_of_notMem h2]
    omega
  -- the face numbers
  have e1 := augFaceCount_succ_eq_of_forall hKS (d := 2 * (j + 1)) (by omega) (by omega) hnbK
    (fun i hi => hK.hNumber_sub_eq hi) (i := j + 1) (m := j) le_rfl (by omega) (by omega)
  have e2 := augFaceCount_succ_eq_of_forall hLS (d := 2 * (j + 1)) (by omega) (by omega) hnbL
    (fun i hi => by
      have h1 := hNumber_supportComplex_sub (hp.generic.mono (erase_subset v S)) (by omega)
        (by omega) (hp.isExactOn_erase v) (i := i) (by omega)
      rwa [hE] at h1) (i := j + 1) (m := j) le_rfl (by omega) (by omega)
  have e3 := augFaceCount_succ_eq_of_forall hlkS (d := 2 * j + 1) (by omega) (by omega) hnblk
    (fun i hi => hlk.hNumber_sub_eq hi) (i := j) (m := j) le_rfl le_rfl (by omega)
  -- the missing faces
  have hLfin : L.faces.Finite := (S.erase v).powerset.finite_toSet.subset fun σ hσ =>
    mem_coe.2 (mem_powerset.2 (hLS σ hσ))
  have e4 := faceCount_eq_add_augFaceCount_link hfin hv (j + 1)
  have e5 : L.faceCount (j + 1) = {σ | (σ ∈ K ∧ v ∉ σ) ∧ #σ = j + 1 + 1}.ncard +
      missingFaceCount (link K {v}) (j + 1) := by
    have h1 : {σ | (link K {v}).IsMinimalNonFace σ ∧ #σ = j + 1 + 1} =
        {σ | (σ ∈ L ∧ σ ∉ K) ∧ #σ = j + 1 + 1} := by
      ext σ
      exact and_congr_left fun hσ =>
        hp.isMinimalNonFace_link_iff hk hE (by omega) hnbK hvS hσ
    rw [missingFaceCount, h1, faceCount_def]
    refine ncard_eq_add (hLfin.subset fun σ h2 => h2.1) (fun σ => ⟨?_, ?_⟩)
      fun σ h2 h3 => h3.1.2 h2.1.1
    · rintro ⟨h2, h3⟩
      by_cases h4 : σ ∈ K
      · exact Or.inl ⟨⟨h4, (subset_erase.1 (hLS σ h2)).2⟩, h3⟩
      · exact Or.inr ⟨⟨h2, h4⟩, h3⟩
    · rintro (⟨⟨h2, h3⟩, h4⟩ | ⟨⟨h2, -⟩, h4⟩)
      · exact ⟨hKL σ h2 h3, h4⟩
      · exact ⟨h2, h4⟩
  rw [augFaceCount_succ] at e1 e2
  rw [hW] at e2 e3
  -- the binomial coefficients
  obtain ⟨m, hm⟩ : ∃ m, #S = 2 * j + 4 + m := ⟨#S - (2 * j + 4), by omega⟩
  rw [← hS, hm]
  rw [hm] at e1 e2 e3
  have a1 : 2 * j + 4 + m - 2 * (j + 1) + (j + 1) = j + m + 2 + 1 := by omega
  have a2 : 2 * j + 4 + m - 2 * (j + 1) + j - 1 = j + m + 1 := by omega
  have a3 : 2 * j + 4 + m - 1 - 2 * (j + 1) + (j + 1) = j + m + 2 := by omega
  have a4 : 2 * j + 4 + m - 1 - 2 * (j + 1) + j - 1 = j + m := by omega
  have a5 : 2 * j + 4 + m - 1 - (2 * j + 1) + j = j + m + 2 := by omega
  have a6 : j + m + 2 - 1 = j + m + 1 := by omega
  have a7 : 2 * j + 4 + m - 1 = 2 * j + 3 + m := by omega
  have a8 : 2 * j + 4 + m = 2 * j + 3 + m + 1 := by omega
  have a9 : 2 * j + 4 + m - (j + 1) - 3 = j + m := by omega
  rw [a1, a2, a8, Nat.choose_succ_succ, Nat.choose_succ_succ] at e1
  rw [a3, a4, a7] at e2
  rw [a5, a6, a7] at e3
  rw [a9, Nat.add_sub_cancel]
  push_cast at e1 e2 e3
  zify at e4 e5 ⊢
  linarith

/-- **A condition for polytopality of neighborly spheres** (I. Novik, H. Zheng, arXiv:2505.20699,
Theorem 4.3). Let `k ≥ 2`, and let `K` be a `k`-neighborly Eulerian sphere of dimension `2 k - 1`
with `n ≥ 2 k + 2` vertices. If the number of missing faces of dimension `k` of the link of some
vertex is not `binom (n - k - 3) (k - 1)`, then `K` is not polytopal. -/
theorem not_isPolytopal_of_missingFaceCount_link_ne (hk : 2 ≤ k) (hK : K.IsEulerianSphere (2 * k))
    (hn : 2 * k + 2 ≤ K.faceCount 0) (hnb : IsNeighborlyComplex K k) {v : ι} (hv : {v} ∈ K)
    (hm : missingFaceCount (link K {v}) k ≠ (K.faceCount 0 - k - 3).choose (k - 1)) :
    ¬IsPolytopal K := fun h =>
  hm (missingFaceCount_link_of_isPolytopal hk hK hn hnb h hv)

/-- **A condition for polytopality of neighborly triangulations of spheres** (I. Novik, H. Zheng,
arXiv:2505.20699, Theorem 4.3). Let `k ≥ 2`, and let `K` be a `k`-neighborly triangulation of the
sphere of dimension `2 k - 1` with `n ≥ 2 k + 2` vertices. If the number of missing faces of
dimension `k` of the link of some vertex is not `binom (n - k - 3) (k - 1)`, then `K` is not
polytopal. -/
theorem not_isPolytopal_of_homeomorph_sphere (hk : 2 ≤ k) (hfin : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k))) 1)
    (hn : 2 * k + 2 ≤ K.faceCount 0) (hnb : IsNeighborlyComplex K k) {v : ι} (hv : {v} ∈ K)
    (hm : missingFaceCount (link K {v}) k ≠ (K.faceCount 0 - k - 3).choose (k - 1)) :
    ¬IsPolytopal K := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact not_isPolytopal_of_missingFaceCount_link_ne hk
    (isEulerianSphere_of_homeomorph_sphere (d := 2 * j + 1) hfin e) hn hnb hv hm

/-! ### Missing faces of large dimension -/

/-- **Large missing faces of the vertex links of polytopal neighborly spheres.** Let `k ≥ 2` and
`d ∈ {2 k, 2 k + 1}`, and let `K` be a `k`-neighborly Eulerian complex of dimension `d - 1`. If `K`
is polytopal, then the link of each vertex has a missing face of dimension at least `k`. -/
theorem exists_isMinimalNonFace_link_of_isPolytopal (hk : 2 ≤ k) (hd : d = 2 * k ∨ d = 2 * k + 1)
    (hK : IsEulerian K d) (hnb : IsNeighborlyComplex K k) (h : IsPolytopal K) {v : ι}
    (hv : {v} ∈ K) : ∃ σ, (link K {v}).IsMinimalNonFace σ ∧ k + 1 ≤ #σ := by
  classical
  have hn := hK.lt_faceCount_zero (by omega)
  obtain ⟨p, hp⟩ := exists_realizes hK.1 (by omega) hd hn hnb h
  have hfin := IsEulerianSphere.finite hK.1
  have hcK := (isEulerianSphere_iff.1 hK.1).2.1
  set S := vertexFinset K hfin
  have hS : #S = K.faceCount 0 := card_vertexFinset hfin
  have hvS : v ∈ S := (mem_vertexFinset hfin).2 hv
  have hW : #(S.erase v) = #S - 1 := card_erase_of_mem hvS
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hKS : ∀ σ ∈ K, σ ⊆ S := fun σ hσ => subset_vertexFinset hfin hσ
  have hnbK : ∀ t ⊆ S, t.Nonempty → #t ≤ k → t ∈ K := fun t ht hne hc =>
    hnb.mem hfin (by omega) ht hne hc
  -- a set of vertices of the link all of whose subsets of smaller size are faces of the link
  suffices h1 : ∃ σ ⊆ S.erase v, k + 1 ≤ #σ ∧ insert v σ ∉ K ∧
      ∀ t ⊂ σ, t.Nonempty → insert v t ∈ K by
    obtain ⟨σ, h2, h3, h4, h5⟩ := h1
    have hvσ := (subset_erase.1 h2).2
    have hne : σ.Nonempty := card_pos.1 (by omega)
    exact ⟨σ, isMinimalNonFace_iff.2 ⟨hne, fun h6 => h4 ((mem_link_vertex hne).1 h6).2,
      fun t ht hts => (mem_link_vertex ht).2 ⟨fun h6 => hvσ (hts.subset h6), h5 t hts ht⟩⟩, h3⟩
  rcases Nat.lt_or_ge (d + 1) (#S) with hlt | hle
  · set L := supportComplex p (S.erase v)
    have hKL : ∀ σ ∈ K, v ∉ σ → σ ∈ L := fun σ hσ hvσ =>
      hp.mem_erase (fun τ hτ => by have := hcK τ hτ; omega) hσ hvσ
    -- some face of the smaller polytope is visible
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ, σ ∈ L ∧ σ ∉ K := by
      by_contra! hLK
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      have hlk : (link K {v}).IsEulerianSphere e := isEulerianSphere_link_vertex hK.1 hv
      have h1 : ∀ j, K.augFaceCount (j + 1) =
          L.augFaceCount (j + 1) + (link K {v}).augFaceCount j := fun j => by
        rw [augFaceCount_succ, augFaceCount_succ, faceCount_eq_add_augFaceCount_link hfin hv,
          L.faceCount_def]
        congr 2
        ext σ
        exact and_congr_left fun _ => ⟨fun h2 => hKL σ h2.1 h2.2,
          fun h2 => ⟨hLK σ h2, (subset_erase.1 h2.2.1).2⟩⟩
      have hS' : e + 1 < #(S.erase v) := by omega
      have top : ∀ (M : PreAbstractSimplicialComplex ι) (m : ℕ),
          (∀ i ≤ m, M.hNumber m (m - i) = M.hNumber m i) →
          ∑ i ∈ range (m + 1), (-1 : ℤ) ^ (m - i) * (M.augFaceCount i : ℤ) = 1 := fun M m hM => by
        have h2 := hM 0 (Nat.zero_le m)
        rw [Nat.sub_zero, hNumber_eq_sum le_rfl, hNumber_eq_sum (Nat.zero_le m)] at h2
        simpa using h2
      have t1 := top K (e + 1) fun i hi => hK.1.hNumber_sub_eq hi
      have t2 := top L (e + 1) fun i hi => by
        have h1 := hNumber_supportComplex_sub (hp.generic.mono (erase_subset v S)) (by omega)
          (by omega) (hp.isExactOn_erase v) (i := i) (by omega)
        rwa [hE] at h1
      have t3 := top (link K {v}) e fun i hi => hlk.hNumber_sub_eq hi
      rw [sum_range_succ'] at t1 t2
      simp only [h1, Nat.add_sub_add_right, augFaceCount_zero, Nat.cast_add, mul_add,
        sum_add_distrib] at t1 t2
      rw [t3] at t1
      linarith
    obtain ⟨σ, hσ, hmin⟩ := exists_min_image
      {σ ∈ (S.erase v).powerset | σ ∈ L ∧ σ ∉ K} card
      ⟨σ₀, mem_filter.2 ⟨mem_powerset.2 hσ₀.1.2.1, hσ₀⟩⟩
    obtain ⟨hσW, hσL, hσK⟩ := mem_filter.1 hσ
    rw [mem_powerset] at hσW
    refine ⟨σ, hσW, ?_, fun h2 => ?_, fun t hts hne => ?_⟩
    · by_contra! h2
      exact hσK (hnbK σ (hσW.trans (erase_subset _ _)) hσL.1 (by omega))
    · exact hσK ((K.isRelLowerSet_faces h2).2 (subset_insert _ _) hσL.1)
    · refine hp.insert_mem hvS (by omega) hσL hσK hts.subset ?_
      by_contra h2
      have h3 := hmin t (mem_filter.2 ⟨mem_powerset.2 (hts.subset.trans hσW),
        (L.isRelLowerSet_faces hσL).2 hts.subset hne, h2⟩)
      exact h3.not_gt (card_lt_card hts)
  · -- the boundary of a simplex
    have hSd : #S = d + 1 := by omega
    have h1 : ∀ i ≤ d, K.hNumber d i = (#S - d + i - 1).choose i := fun i hi => by
      rcases le_or_gt i k with h2 | h2
      · exact hNumber_eq_choose_of_forall hKS (by omega) (by omega) hnbK h2
      · have h3 := hK.1.hNumber_sub_eq (k := d - i) (Nat.sub_le _ _)
        rw [Nat.sub_sub_self hi] at h3
        rw [h3, hNumber_eq_choose_of_forall hKS (by omega) (by omega) hnbK (i := d - i) (by omega)]
        have h4 : ∀ i, #S - d + i - 1 = i := fun i => by omega
        rw [h4, h4, Nat.choose_self, Nat.choose_self]
    have h2 : IsNeighborlyComplex K d := by
      rw [IsNeighborlyComplex, ← hS]
      exact (forall_hNumber_eq_choose_iff (by omega) le_rfl).1 h1 d le_rfl
    refine ⟨S.erase v, Subset.rfl, by omega, fun h3 => ?_, fun t hts hne => ?_⟩
    · have := hcK _ h3
      rw [insert_erase hvS] at this
      omega
    · refine h2.mem hfin (by omega) (insert_subset hvS (hts.subset.trans (erase_subset _ _)))
        (insert_nonempty _ _) ?_
      have := card_lt_card hts
      have := card_insert_le v t
      omega

/-- **Vertex links with small missing faces** (I. Novik, H. Zheng, arXiv:2505.20699, Section 4). Let
`k ≥ 2` and `d ∈ {2 k, 2 k + 1}`, and let `K` be a `k`-neighborly Eulerian complex of dimension
`d - 1`. If all missing faces of the link of some vertex have dimension `k - 1`, then `K` is not
polytopal. -/
theorem not_isPolytopal_of_forall_card_eq (hk : 2 ≤ k) (hd : d = 2 * k ∨ d = 2 * k + 1)
    (hK : IsEulerian K d) (hnb : IsNeighborlyComplex K k) {v : ι} (hv : {v} ∈ K)
    (hm : ∀ σ, (link K {v}).IsMinimalNonFace σ → #σ = k) : ¬IsPolytopal K := fun h => by
  obtain ⟨σ, h1, h2⟩ := exists_isMinimalNonFace_link_of_isPolytopal hk hd hK hnb h hv
  have := hm σ h1
  omega

end TopComb.NearlyNeighborly
