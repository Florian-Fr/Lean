module

public import TopComb.FaceRing.ReisnerCriterion
public import TopComb.LocalHomology.Munkres
public import TopComb.MonomialIdeals.Depth

/-!
# The depth of a face ring

Let `K` be a simplicial complex on a finite set of vertices, `k` a field, `S` the polynomial ring in
the vertices and `𝔪` the ideal of the variables. The depth of the face ring `k[K]` is
`Ideal.depth 𝔪 k[K]`, the least `i` with `Ext^i(S / 𝔪, k[K]) ≠ 0`.

* `TopComb.FaceRingLocalCohomology.linkAvoiding`: the faces of the link of `σ` that are disjoint
  from a set `U` of vertices. `TopComb.FaceRingLocalCohomology.acyc_linkAvoiding`: if the reduced
  homology of the link of every face `σ` vanishes on the chains with fewer than `r - |σ|` vertices,
  the homology of these complexes vanishes on the chains with fewer than `r - |σ| - |U|` vertices.
* `TopComb.FaceRingLocalCohomology.le_depth_iff`: **depth and links**: `depth k[K] ≥ r` if and only
  if for every face `σ`, including the empty face, `H̃_i(link σ; k) = 0` for `i < r - |σ| - 1`.
* `TopComb.FaceRingLocalCohomology.succ_le_depth_iff_skeleton`: **depth and skeleta**: for a complex
  of dimension at least `m`, `depth k[K] ≥ m + 1` if and only if the `m`-skeleton is Cohen–Macaulay.
  So `depth k[K] - 1` is the largest dimension of a Cohen–Macaulay skeleton
  (`TopComb.FaceRingLocalCohomology.depth_eq_iff_skeleton`).
* `TopComb.FaceRingLocalCohomology.succ_le_depth_iff_of_homeomorph`,
  `TopComb.FaceRingLocalCohomology.depth_congr`: **the depth is a topological invariant**.

## References

* D. E. Smith, *On the Cohen–Macaulay property in commutative algebra and simplicial topology*,
  Pacific J. Math. 141 (1990).
* T. Hibi, *Quotient algebras of Stanley–Reisner rings and local cohomology*, J. Algebra 140 (1991).
* J. Munkres, *Topological results in combinatorics*, Michigan Math. J. 31 (1984), 113–128.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.SetChain TopComb.FaceRing TopComb.MonomialIdeals

universe u w

namespace TopComb.FaceRingLocalCohomology

/-! ### Links and deletions of vertices -/

section Chains

variable {α : Type*} [LinearOrder α] {S : Set (Finset α)}

/-- The faces of the link of `σ` that are disjoint from the set `U` of vertices. -/
def linkAvoiding (S : Set (Finset α)) (σ U : Finset α) : Set (Finset α) :=
  {s | s ∈ Leray.link S σ ∧ Disjoint s U}

theorem mem_linkAvoiding {σ U s : Finset α} :
    s ∈ linkAvoiding S σ U ↔ (Disjoint s σ ∧ s ∪ σ ∈ S) ∧ Disjoint s U := Iff.rfl

theorem isLowerSet_linkAvoiding (hS : IsLowerSet S) (σ U : Finset α) :
    IsLowerSet (linkAvoiding S σ U) := fun _ _ hts hs =>
  ⟨Leray.isLowerSet_link hS σ hts hs.1, hs.2.mono_left hts⟩

@[simp] theorem linkAvoiding_empty (σ : Finset α) : linkAvoiding S σ ∅ = Leray.link S σ := by
  ext s
  simp [linkAvoiding]

/-- The faces of a complex `S` that avoid `U` form the subcomplex that is induced on the complement
of `U`. So `linkAvoiding` is an induced subcomplex of the link in `TopComb.Leray`. -/
theorem linkAvoiding_eq_induced [Fintype α] (σ U : Finset α) :
    linkAvoiding S σ U = Leray.induced (Leray.link S σ) Uᶜ := by
  ext s
  rw [Leray.mem_induced, Finset.subset_compl_iff_disjoint_right]
  rfl

theorem linkAvoiding_eq_empty (hS : IsLowerSet S) {σ : Finset α} (hσ : σ ∉ S) (U : Finset α) :
    linkAvoiding S σ U = ∅ := by
  ext s
  simp [linkAvoiding, Leray.link_eq_empty hS hσ]

/-- Vertices of `σ` do not occur in the link of `σ`. -/
theorem linkAvoiding_insert_of_mem {σ : Finset α} {v : α} (hv : v ∈ σ) (U : Finset α) :
    linkAvoiding S σ (insert v U) = linkAvoiding S σ U := by
  ext s
  rw [mem_linkAvoiding, mem_linkAvoiding, disjoint_insert_right]
  exact and_congr_right fun h => and_iff_right fun hs => disjoint_left.mp h.1 hs hv

theorem vertexDeletion_linkAvoiding (σ U : Finset α) (v : α) :
    Leray.vertexDeletion (linkAvoiding S σ U) v = linkAvoiding S σ (insert v U) := by
  ext s
  rw [Leray.mem_vertexDeletion, mem_linkAvoiding, mem_linkAvoiding, disjoint_insert_right]
  tauto

theorem vertexLink_linkAvoiding {σ U : Finset α} {v : α} (hσ : v ∉ σ) (hU : v ∉ U) :
    Leray.vertexLink (linkAvoiding S σ U) v = linkAvoiding S (insert v σ) U := by
  ext s
  rw [Leray.mem_vertexLink, mem_linkAvoiding, mem_linkAvoiding, disjoint_insert_left,
    disjoint_insert_left, disjoint_insert_right, insert_union, union_insert]
  tauto

variable {R : Type*} [CommRing R]

/-- A family without faces has no homology. -/
theorem acyc_empty (j : ℕ) : Acyc R (∅ : Set (Finset α)) j :=
  Leray.acyc_of_card_ne fun _ h => absurd h (Set.notMem_empty _)

/-- **From links to deletions.** If the reduced homology of the link of every face `σ` vanishes on
the chains with fewer than `r - |σ|` vertices, the homology of the subcomplex of the faces of the
link that are disjoint from `U` vanishes on the chains with fewer than `r - |σ| - |U|` vertices. -/
theorem acyc_linkAvoiding (hS : IsLowerSet S) {r : ℕ}
    (h : ∀ σ ∈ S, ∀ j, j + σ.card < r → Acyc R (Leray.link S σ) j) (U : Finset α) :
    ∀ (σ : Finset α) (j : ℕ), j + σ.card + U.card < r → Acyc R (linkAvoiding S σ U) j := by
  induction U using Finset.induction_on with
  | empty =>
    intro σ j hj
    rw [linkAvoiding_empty]
    by_cases hσ : σ ∈ S
    · exact h σ hσ j hj
    · rw [Leray.link_eq_empty hS hσ]
      exact acyc_empty j
  | insert v U hv ih =>
    intro σ j hj
    rw [card_insert_of_notMem hv] at hj
    by_cases hvσ : v ∈ σ
    · rw [linkAvoiding_insert_of_mem hvσ]
      exact ih σ j (by omega)
    · rw [← vertexDeletion_linkAvoiding]
      refine Leray.acyc_vertexDeletion (isLowerSet_linkAvoiding hS σ U) (ih σ j (by omega)) ?_
      rw [vertexLink_linkAvoiding hvσ hv]
      exact ih _ j (by rw [card_insert_of_notMem hvσ]; omega)

end Chains

/-! ### The Koszul cohomology of the face ring -/

section Koszul

variable {ι : Type*} [LinearOrder ι] {k : Type*} [Field k] {K : PreAbstractSimplicialComplex ι}

export TopComb.MonomialIdeals (isLowerSet_augFaces)

theorem augFaces_link {σ : Finset ι} (hσ : σ ∈ augFaces K) :
    augFaces (link K σ) = Leray.link (augFaces K) σ :=
  Set.ext fun _ => mem_augFaces_link hσ

variable [Fintype ι]

theorem linkAvoiding_empty_compl (W : Finset ι) :
    linkAvoiding (augFaces K) ∅ Wᶜ = restrictFaces K W := by
  ext s
  rw [mem_linkAvoiding, union_empty, disjoint_compl_right_iff]
  simp [restrictFaces]

/-- **Koszul cohomology and links.** The Koszul cohomology of the face ring for the variables
vanishes in all degrees below `r` if and only if for every face `σ`, including the empty face, the
reduced homology of the link of `σ` vanishes on the chains with fewer than `r - |σ|` vertices. -/
theorem forall_koszulExact_iff {r : ℕ} :
    (∀ i < r, KoszulExact (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i) ↔
      ∀ σ ∈ augFaces K, IsAcyclicBelow k (link K σ) (r - σ.card) := by
  constructor
  · intro h σ hσ
    refine isAcyclicBelow_iff.mpr fun j hj => ?_
    rw [augFaces_link hσ]
    exact acyc_link_of_forall_disjoint k σ (isLowerSet_augFaces K)
      (fun U j hj => acyc_restriction_of_koszulExact (h _ hj)) (by omega)
  · intro h i hi
    have h' : ∀ σ ∈ augFaces K, ∀ j, j + σ.card < r → Acyc k (Leray.link (augFaces K) σ) j :=
      fun σ hσ j hj => augFaces_link hσ ▸ isAcyclicBelow_iff.mp (h σ hσ) j (by omega)
    rcases le_or_gt i (Fintype.card ι) with hin | hin
    · rw [koszulExact_iff (j := Fintype.card ι - i) _ _ (by omega),
        (koszulHomologyEquiv k K _).toEquiv.subsingleton_congr]
      refine @Pi.instSubsingleton _ _ fun W => ?_
      have h1 : Acyc k (restrictFaces K W.1) (W.1.card - (Fintype.card ι - i)) := by
        rw [← linkAvoiding_empty_compl]
        refine acyc_linkAvoiding (isLowerSet_augFaces K) h' _ ∅ _ ?_
        have h2 := card_compl_add_card W.1
        have h3 := W.2
        rw [card_empty]
        omega
      have := subsingleton_homologyOfCard_iff.mpr h1
      infer_instance
    · intro f hf _
      refine ⟨0, fun _ _ => rfl, fun τ => ?_⟩
      rw [hf τ (by have := card_le_univ τ; omega), koszulDiff_apply]
      exact Finset.sum_eq_zero fun v _ => smul_zero _

end Koszul

/-! ### Depth -/

section Depth

variable {ι : Type w} [Fintype ι] {k : Type u} [Field k]
  {K : PreAbstractSimplicialComplex ι}

variable (k K) in
/-- The depth of the face ring `k[K]`: Mathlib's `Ideal.depth` for the ideal of the variables of the
polynomial ring, the least `i` with `Ext^i(k, k[K]) ≠ 0`. -/
def faceDepth : ℕ∞ :=
  (Ideal.span (Set.range (X : ι → MvPolynomial ι k))).depth
    (ModuleCat.of (MvPolynomial ι k) (K.StanleyReisnerRing k))

theorem natCast_le_depth_iff {R : Type u} [CommRing R] {N M : ModuleCat.{u} R} {n : ℕ} :
    (n : ℕ∞) ≤ N.depth M ↔ ∀ i < n, Subsingleton (CategoryTheory.Abelian.Ext N M i) := by
  constructor
  · exact fun h i hi => ModuleCat.subsingleton_ext_of_lt_depth
      (lt_of_lt_of_le (Nat.cast_lt.mpr hi) h)
  · exact fun h => le_sSup fun i hi => h i (Nat.cast_lt.mp hi)

theorem natCast_le_faceDepth_iff_koszulExact [LinearOrder ι] {r : ℕ} :
    (r : ℕ∞) ≤ faceDepth k K ↔
      ∀ i < r, KoszulExact (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i := by
  rw [faceDepth, Ideal.depth, ModuleCat.depth_eq_of_iso_left _
    (Shrink.linearEquiv (MvPolynomial ι k) _).toModuleIso, natCast_le_depth_iff]
  exact forall₂_congr fun i _ => subsingleton_ext_iff_koszulExact.{u} X _
    (koszulCycles_le_koszulBoundaries_X k) i

variable [DecidableEq ι]

/-- **Depth and links.** The depth of the face ring `k[K]` is at least `r` if and only if for every
face `σ` of `K`, including the empty face, the reduced homology `H̃_i(link σ; k)` vanishes for all
`i < r - |σ| - 1`. -/
theorem le_depth_iff {r : ℕ} :
    (r : ℕ∞) ≤ faceDepth k K ↔ ∀ σ ∈ augFaces K, IsAcyclicBelow k (link K σ) (r - σ.card) := by
  obtain ⟨o⟩ := exists_linearOrder ι
  have hdec : ‹DecidableEq ι› = o.toDecidableEq := Subsingleton.elim _ _
  subst hdec
  rw [natCast_le_faceDepth_iff_koszulExact, forall_koszulExact_iff]

/-- The depth of the face ring is at most the number of vertices of each facet. -/
theorem faceDepth_le_card {σ : Finset ι} (hσ : Maximal (· ∈ augFaces K) σ) :
    faceDepth k K ≤ σ.card := by
  refine ENat.forall_natCast_le_iff_le.mp fun r hr => ?_
  rw [Nat.cast_le]
  by_contra! hlt
  obtain ⟨v, hv⟩ := ((le_depth_iff.mp hr σ hσ.prop).mono (by omega : 1 ≤ r - σ.card)).exists_mem
  obtain ⟨hdis, hvσ⟩ := (mem_link_iff_of_nonempty (singleton_nonempty v)).mp hv
  have := hσ.2 (Or.inr hvσ) subset_union_right (mem_union_left _ (mem_singleton_self v))
  exact disjoint_singleton_left.mp hdis this

/-- The depth of a face ring is finite: it is at most the number of vertices. -/
theorem faceDepth_le_card_univ : faceDepth k K ≤ Fintype.card ι := by
  obtain ⟨σ, -, hσ⟩ := (Set.toFinite (augFaces K)).exists_le_maximal (empty_mem_augFaces (K := K))
  exact (faceDepth_le_card hσ).trans (Nat.cast_le.mpr (card_le_univ σ))

omit [Fintype ι] in
/-- The links of the `m`-skeleton have the homology of the links of `K` in the degrees that occur in
the condition for Cohen–Macaulay complexes of dimension `m`. -/
theorem isAcyclicBelow_link_skeleton_iff {R : Type*} [CommRing R] {m : ℕ} {σ : Finset ι}
    (hc : σ.card ≤ m + 1) :
    IsAcyclicBelow R (link (K.skeleton m) σ) (m + 1 - σ.card) ↔
      IsAcyclicBelow R (link K σ) (m + 1 - σ.card) :=
  isAcyclicBelow_congr fun s hs => by
    rw [mem_link_skeleton_iff, and_iff_left (by omega)]

/-- **Depth and skeleta** (D. E. Smith, 1990; T. Hibi, 1991). Let `K` be a complex of dimension at
least `m`. The depth of the face ring `k[K]` is at least `m + 1` if and only if the `m`-skeleton of
`K` is Cohen–Macaulay over `k`. -/
theorem succ_le_depth_iff_skeleton {m : ℕ} (hm : ∃ σ ∈ K, σ.card = m + 1) :
    ((m + 1 : ℕ) : ℕ∞) ≤ faceDepth k K ↔ IsCohenMacaulay k (K.skeleton m) := by
  obtain ⟨ρ, hρ, hρm⟩ := hm
  have hS : ∀ σ, σ ∈ K.skeleton m ↔ σ ∈ K ∧ σ.card ≤ m + 1 := fun σ => mem_skeleton
  have hSaug : ∀ σ ∈ augFaces K, σ.card ≤ m + 1 → σ ∈ augFaces (K.skeleton m) := fun σ h₁ h₂ =>
    h₁.imp id fun h => (hS σ).mpr ⟨h, h₂⟩
  rw [le_depth_iff]
  constructor
  · intro h
    refine isCohenMacaulay_of_isAcyclicBelow_link (fun σ hσ => ((hS σ).mp hσ).2) fun σ hσ => ?_
    have hc : σ.card ≤ m + 1 := by
      rcases hσ with rfl | hσ
      · simp
      · exact ((hS σ).mp hσ).2
    exact (isAcyclicBelow_link_skeleton_iff hc).mpr
      (h σ (hσ.imp id fun h => ((hS σ).mp h).1))
  · intro h σ hσ
    have hpure := LocalHomology.isPure_of_isCohenMacaulay h (fun σ hσ => ((hS σ).mp hσ).2)
      ⟨ρ, (hS ρ).mpr ⟨hρ, hρm.le⟩, hρm⟩
    have hneS : K.skeleton m ≠ ⊥ := fun h => notMem_bot (h ▸ (hS ρ).mpr ⟨hρ, hρm.le⟩)
    rcases le_or_gt σ.card (m + 1) with hc | hc
    · exact (isAcyclicBelow_link_skeleton_iff hc).mp
        ((isCohenMacaulay_iff_of_isPure hpure hneS).mp h σ (hSaug σ hσ hc))
    · rw [Nat.sub_eq_zero_of_le hc.le]
      exact isAcyclicBelow_zero

omit [Fintype ι] [DecidableEq ι] in
/-- Subsets of the faces of the largest dimension are faces of all smaller dimensions. -/
theorem exists_mem_card_eq {d : ℕ} (hσ : ∃ σ ∈ K, σ.card = d + 1) {n : ℕ} (hn : n ≤ d) :
    ∃ σ ∈ K, σ.card = n + 1 := by
  obtain ⟨σ, hσ, hc⟩ := hσ
  obtain ⟨τ, hτ, hτc⟩ := exists_subset_card_eq (s := σ) (n := n + 1) (by omega)
  exact ⟨τ, (K.isRelLowerSet_faces hσ).2 hτ (card_pos.mp (by omega)), hτc⟩

/-- The depth of a face ring is at most the Krull dimension. -/
theorem faceDepth_le_dimension {d : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (hσ : ∃ σ ∈ K, σ.card = d + 1) : faceDepth k K ≤ (d + 1 : ℕ) := by
  classical
  obtain ⟨σ, hσK, hc⟩ := hσ
  rw [← hc]
  refine faceDepth_le_card ⟨Or.inr hσK, fun τ hτ hs => (eq_of_subset_of_card_le hs ?_).ge⟩
  rcases hτ with rfl | hτ
  · simp
  · exact hc ▸ hd τ hτ

/-- The complexes with a vertex have a face ring of positive depth. -/
theorem one_le_faceDepth (hK : K ≠ ⊥) : 1 ≤ faceDepth k K := by
  obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hK
  have h : ((1 : ℕ) : ℕ∞) ≤ faceDepth k K := le_depth_iff.mpr fun τ hτ => by
    rcases τ.eq_empty_or_nonempty with rfl | hne
    · rw [link_empty]
      exact isAcyclicBelow_one_of_mem hσ
    · rw [Nat.sub_eq_zero_of_le hne.card_pos]
      exact isAcyclicBelow_zero
  simpa using h

/-- **The depth is the largest dimension of a Cohen–Macaulay skeleton, plus one.** Let `K ≠ ∅` have
dimension `d`. For `m ≤ d` the depth of `k[K]` is `m + 1` if and only if the `m`-skeleton is
Cohen–Macaulay and, for `m < d`, the `(m + 1)`-skeleton is not. -/
theorem depth_eq_iff_skeleton {d m : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (hσ : ∃ σ ∈ K, σ.card = d + 1) (hm : m ≤ d) :
    faceDepth k K = (m + 1 : ℕ) ↔ IsCohenMacaulay k (K.skeleton m) ∧
      (m < d → ¬ IsCohenMacaulay k (K.skeleton (m + 1))) := by
  have hex := fun n (hn : n ≤ d) => exists_mem_card_eq hσ hn
  have hle := faceDepth_le_dimension (k := k) hd hσ
  rw [← succ_le_depth_iff_skeleton (hex m hm)]
  rcases hm.lt_or_eq with hlt | rfl
  · rw [← succ_le_depth_iff_skeleton (hex (m + 1) hlt), not_le]
    have hne : faceDepth k K ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    lift faceDepth k K to ℕ using hne with e
    simp only [Nat.cast_inj, Nat.cast_le, Nat.cast_lt]
    omega
  · exact ⟨fun h => ⟨h.ge, fun h => absurd h (lt_irrefl _)⟩, fun h => le_antisymm hle h.1⟩

/-- **Reisner's theorem in terms of the depth.** For a complex of dimension `d` the depth of `k[K]`
is at most `d + 1`, the Krull dimension, with equality if and only if `K` is Cohen–Macaulay over
`k`. -/
theorem faceDepth_eq_iff_isCohenMacaulay {d : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (hσ : ∃ σ ∈ K, σ.card = d + 1) :
    faceDepth k K = (d + 1 : ℕ) ↔ IsCohenMacaulay k K := by
  rw [depth_eq_iff_skeleton hd hσ le_rfl, and_iff_left fun h => absurd h (lt_irrefl d),
    show K.skeleton d = K from SetLike.ext fun σ => mem_skeleton.trans (and_iff_left_of_imp (hd σ))]

end Depth

/-! ### Topological invariance -/

section Topology

variable {k : Type} [Field k] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
  {X : Type} [TopologicalSpace X]

/-- **Depth, homology and local homology** (J. Munkres, 1984). Let `X` be triangulated by a complex
`K` of dimension at least `m`. The depth of the face ring `k[K]` is at least `m + 1` if and only if
`H̃_i(X; k) = 0` and `H_i(X, X ∖ {x}; k) = 0` for all points `x` and all `i < m`. -/
theorem succ_le_depth_iff_of_homeomorph {m : ℕ} (hm : ∃ σ ∈ K, σ.card = m + 1)
    (e : Nerve.Poly K ≃ₜ X) : ((m + 1 : ℕ) : ℕ∞) ≤ faceDepth k K ↔
      LocalHomology.IsHomologyAcyclicBelow k X m ∧ LocalHomology.IsLocallyAcyclicBelow k X m := by
  classical
  rw [succ_le_depth_iff_skeleton hm, LocalHomology.isCohenMacaulay_skeleton_iff hm e]

theorem faceDepth_bot : faceDepth k (⊥ : PreAbstractSimplicialComplex ι) = 0 := by
  classical
  refine le_antisymm (faceDepth_le_card (σ := ∅) ⟨empty_mem_augFaces, fun τ hτ _ => ?_⟩) zero_le
  exact (hτ.resolve_right notMem_bot).le

/-- **The depth of the face ring is a topological invariant** (J. Munkres, 1984). If the polyhedra
of two finite complexes are homeomorphic, for example if one is a subdivision of the other, their
face rings over the field `k` have the same depth. -/
theorem depth_congr (e : Nerve.Poly K ≃ₜ Nerve.Poly L) : faceDepth k K = faceDepth k L := by
  classical
  by_cases hK : K = ⊥
  · have hL : L = ⊥ := by
      by_contra hL
      exact LocalHomology.nonempty_poly_iff.mp
        ((LocalHomology.nonempty_poly_iff.mpr hL).map e.symm) hK
    subst hK hL
    rw [faceDepth_bot, faceDepth_bot]
  have hL : L ≠ ⊥ :=
    LocalHomology.nonempty_poly_iff.mp ((LocalHomology.nonempty_poly_iff.mpr hK).map e)
  obtain ⟨d, hd, hσ⟩ := (eq_bot_or_exists_card_eq K).resolve_left hK
  obtain ⟨d', hd', hσ'⟩ := (eq_bot_or_exists_card_eq L).resolve_left hL
  obtain rfl := LocalHomology.dimension_eq_of_homeomorph hd hσ hd' hσ' e
  obtain ⟨n, f, hf, ⟨e'⟩⟩ := LocalHomology.exists_relabel L
  have key : ∀ m ≤ d, ((m + 1 : ℕ) : ℕ∞) ≤ faceDepth k K ↔ ((m + 1 : ℕ) : ℕ∞) ≤ faceDepth k L := by
    intro m hm
    rw [succ_le_depth_iff_of_homeomorph (exists_mem_card_eq hσ hm) (e.trans e'),
      succ_le_depth_iff_of_homeomorph (exists_mem_card_eq hσ' hm) e']
  have h1 := faceDepth_le_dimension (k := k) hd hσ
  have h2 := faceDepth_le_dimension (k := k) hd' hσ'
  have h3 := one_le_faceDepth (k := k) hK
  have h4 := one_le_faceDepth (k := k) hL
  have hne1 : faceDepth k K ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1
  have hne2 : faceDepth k L ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h2
  lift faceDepth k K to ℕ using hne1 with a
  lift faceDepth k L to ℕ using hne2 with b
  simp only [Nat.cast_le, Nat.one_le_cast, Nat.cast_inj] at *
  have h5 := (key (a - 1) (by omega)).mp (by omega)
  have h6 := (key (b - 1) (by omega)).mpr (by omega)
  omega

end Topology

end TopComb.FaceRingLocalCohomology
