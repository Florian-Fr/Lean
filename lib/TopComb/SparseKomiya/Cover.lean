module

public import TopComb.Polytope.ColorfulKomiya
import TopComb.MatroidGeometry.UniformMatroid
import TopComb.SelectionStructures.KomiyaMatroid
import Mathlib.Topology.ShrinkingLemma

/-!
# The sparse colorful Komiya theorem

Let `P` be a polytope of dimension at most `k - 1`, and for every color `i` in a set of `n ≥ k`
colors let `A i τ`, `τ` a nonempty face of `P`, be sets. If any `n - k + 1` colors together form a
Komiya cover of `P`, the family is a `k`-weakly Komiya cover.

* `IsWeaklyKomiyaCover`: `m`-weakly Komiya covers.
* `IsWeaklyKomiyaCover.exists_injective_mem_convexHull`: for a `k`-weakly Komiya cover by closed
  sets, points `y i τ ∈ τ` and `p ∈ P` there are `k` distinct colors `π j` and faces `τ j` such that
  `p` lies in the convex hull of the points `y (π j) (τ j)` and the sets `A (π j) (τ j)` have a
  common point in `P`.
* `IsWeaklyKomiyaCover.exists_injective_mem_convexHull_of_isOpen`: the same for sets that are open
  in `P`.
* `exists_injective_mem_convexHull_of_ne`: both statements for families indexed by the nonempty
  proper faces of `P`.

For `n = k` these are the colorful theorems `Polytope.colorful_komiya` and
`Polytope.colorful_komiya_isOpen`. The statement for closed sets is Komiya's theorem for matroids
(`SelectionStructures.exists_isBase_mem_convexHull`) for the uniform matroid of rank `k` on the
colors. Open sets are replaced by closed subsets that form a `k`-weakly Komiya cover.

The results are Definition 1.4 and Theorem 1.5 of D. McGinnis and S. Zerbib, *A sparse colorful
polytopal KKM theorem*, arXiv:2112.14421.
-/

@[expose] public section

noncomputable section

open Set TopComb.Polytope

namespace TopComb.SparseKomiya

/-- **Closed shrinkings of open covers.** Finitely many closed subsets `F c` of a compact set `Q`
are covered by some of finitely many sets `A j` that are open in `Q`, where `j ∈ S c`. Then there
are closed sets `B j ⊆ A j` with the same property. -/
theorem exists_isClosed_subset_of_isOpen {X J C : Type*} [TopologicalSpace X] [T2Space X]
    [Finite J] [Finite C] {Q : Set X} (hQ : IsCompact Q) {A : J → Set X}
    (hA : ∀ j, IsOpen (((↑) : Q → X) ⁻¹' A j)) {F : C → Set X} (hF : ∀ c, IsClosed (F c))
    (hFQ : ∀ c, F c ⊆ Q) {S : C → Set J} (hcov : ∀ c, F c ⊆ ⋃ j ∈ S c, A j) :
    ∃ B : J → Set X, (∀ j, IsClosed (B j)) ∧ (∀ j, B j ⊆ A j) ∧ ∀ c, F c ⊆ ⋃ j ∈ S c, B j := by
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  have h : ∀ c, ∃ v : S c → Set Q, ((↑) : Q → X) ⁻¹' F c ⊆ iUnion v ∧ (∀ j, IsClosed (v j)) ∧
      ∀ j, v j ⊆ ((↑) : Q → X) ⁻¹' A j := fun c => by
    refine exists_subset_iUnion_closed_subset ((hF c).preimage continuous_subtype_val)
      (fun j => hA j) (fun _ _ => toFinite _) fun x hx => ?_
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (hcov c hx)
    exact mem_iUnion.2 ⟨⟨j, hj⟩, hxj⟩
  choose v hv hvc hvA using h
  refine ⟨fun j => ⋃ (c : C) (hj : j ∈ S c), (↑) '' v c ⟨j, hj⟩, fun j => ?_, fun j => ?_,
    fun c x hx => ?_⟩
  · exact isClosed_iUnion_of_finite fun c => isClosed_iUnion_of_finite fun hj =>
      hQ.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ (hvc c _)
  · refine iUnion₂_subset fun c hj => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hvA c _ hx
  · obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.1 (hv c (show (⟨x, hFQ c hx⟩ : Q) ∈ _ from hx))
    exact mem_iUnion₂.2 ⟨j, hj, mem_iUnion₂.2 ⟨c, hj, _, hxj, rfl⟩⟩

variable {ι : Type*} [Fintype ι]

/-- **`m`-weakly Komiya covers** (Definition 1.4 of arXiv:2112.14421). The sets `A i τ`, for the
colors `i ∈ ι` and the nonempty faces `τ` of the polytope `P`, form an `m`-weakly Komiya cover if
for every set `I` of `n - m + 1` colors, `n` the number of all colors, every face `σ` of `P` is
contained in the union of the sets `A i τ` with `i ∈ I` and `τ ⊆ σ`. The face `P` itself is allowed
as an index; the definition in the paper is the case that the sets `A i P` are empty. -/
def IsWeaklyKomiyaCover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (P : Set E)
    (A : ι → NonemptyFace P → Set E) : Prop :=
  ∀ I : Finset ι, I.card = Fintype.card ι - m + 1 → ∀ σ : NonemptyFace P,
    σ.1 ⊆ ⋃ (τ : NonemptyFace P) (_ : τ.1 ⊆ σ.1), ⋃ i ∈ I, A i τ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E} {k : ℕ}

/-- **The sparse colorful Komiya theorem** (Theorem 1.5 of D. McGinnis and S. Zerbib, *A sparse
colorful polytopal KKM theorem*, arXiv:2112.14421). Let `P` be a polytope of dimension at most
`k - 1` and let the closed sets `A i τ`, for `n ≥ k` colors `i` and the nonempty faces `τ` of `P`,
form a `k`-weakly Komiya cover. Let `y i τ ∈ τ` and `p ∈ P`. Then there are distinct colors
`π 0, …, π (k - 1)` and faces `τ 0, …, τ (k - 1)` such that `p` lies in the convex hull of the
points `y (π j) (τ j)` and the sets `A (π j) (τ j)` have a common point in `P`. -/
theorem IsWeaklyKomiyaCover.exists_injective_mem_convexHull {A : ι → NonemptyFace P → Set E}
    (h : IsWeaklyKomiyaCover k P A) (hk : k ≤ Fintype.card ι) (hP : Convex.IsPolytope P)
    (hdim : Convex.affineDim P < k) (hA : ∀ i τ, IsClosed (A i τ)) {y : ι → NonemptyFace P → E}
    (hy : ∀ i τ, y i τ ∈ τ.1) {p : E} (hp : p ∈ P) :
    ∃ (π : Fin k → ι) (τ : Fin k → NonemptyFace P), Function.Injective π ∧
      p ∈ convexHull ℝ (range fun j => y (π j) (τ j)) ∧ ∃ x ∈ P, ∀ j, x ∈ A (π j) (τ j) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have hr : d + 1 ≤ Nat.card ι := by rwa [Nat.card_eq_fintype_card]
  obtain ⟨B, hB, τ, hpB, x, hx, hxA⟩ := SelectionStructures.exists_isBase_mem_convexHull
    (MatroidGeometry.uniformMatroid ι (d + 1) hr) MatroidGeometry.eRank_uniformMatroid hP
    (Nat.lt_succ_iff.1 hdim) hy hA (fun W' hW' σ => by
      -- the complement of `W'` has at most `d` elements
      have hcard : W'ᶜ.ncard ≤ d := by
        by_contra hlt
        obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq (s := W'ᶜ) (n := d + 1) (by omega)
        have h1 := (MatroidGeometry.indep_uniformMatroid (hr := hr)).2 hJc.le
        have h2 := (h1.eRk_eq_encard ▸ Matroid.eRk_mono _ hJ).trans hW'
        rw [← (toFinite J).cast_ncard_eq, hJc] at h2
        have : d + 1 ≤ d := by exact_mod_cast h2
        omega
      have hW : Fintype.card ι - (d + 1) + 1 ≤ W'.toFinset.card := by
        have := ncard_add_ncard_compl W'
        rw [Nat.card_eq_fintype_card] at this
        rw [← ncard_eq_toFinset_card']
        omega
      obtain ⟨I, hI, hIc⟩ := Finset.exists_subset_card_eq hW
      refine (h I hIc σ).trans (iUnion₂_mono fun τ _ => ?_)
      exact biUnion_subset_biUnion_left fun i hi => mem_toFinset.1 (hI hi)) hp
  have hBc : B.card = d + 1 := by
    rw [← ncard_coe_finset]
    exact MatroidGeometry.isBase_uniformMatroid.1 hB
  let e := (B.equivFinOfCardEq hBc).symm
  refine ⟨fun j => e j, fun j => τ (e j), Subtype.val_injective.comp e.injective, ?_, x, hx,
    fun j => hxA _ (e j).2⟩
  convert hpB using 2
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨e j, (e j).2, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨e.symm ⟨i, hi⟩, by simp⟩

/-- **The sparse colorful Komiya theorem for open sets** (the remark after Theorem 1.5 of
arXiv:2112.14421): the statement of `IsWeaklyKomiyaCover.exists_injective_mem_convexHull` for sets
`A i τ` that are open in `P`. -/
theorem IsWeaklyKomiyaCover.exists_injective_mem_convexHull_of_isOpen
    {A : ι → NonemptyFace P → Set E} (h : IsWeaklyKomiyaCover k P A) (hk : k ≤ Fintype.card ι)
    (hP : Convex.IsPolytope P) (hdim : Convex.affineDim P < k)
    (hA : ∀ i τ, IsOpen (((↑) : P → E) ⁻¹' A i τ)) {y : ι → NonemptyFace P → E}
    (hy : ∀ i τ, y i τ ∈ τ.1) {p : E} (hp : p ∈ P) :
    ∃ (π : Fin k → ι) (τ : Fin k → NonemptyFace P), Function.Injective π ∧
      p ∈ convexHull ℝ (range fun j => y (π j) (τ j)) ∧ ∃ x ∈ P, ∀ j, x ∈ A (π j) (τ j) := by
  classical
  have : Finite (NonemptyFace P) := NonemptyFace.finite hP
  obtain ⟨B, hB, hBA, hcov⟩ := exists_isClosed_subset_of_isOpen hP.isCompact
    (A := fun q : ι × NonemptyFace P => A q.1 q.2) (fun q => hA q.1 q.2)
    (C := {I : Finset ι // I.card = Fintype.card ι - k + 1} × NonemptyFace P)
    (F := fun c => c.2.1) (fun c => (c.2.2.1.isCompact hP.isCompact).isClosed)
    (fun c => c.2.subset) (S := fun c => {q | q.1 ∈ c.1.1 ∧ q.2.1 ⊆ c.2.1}) fun c x hx => by
      obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 (h c.1.1 c.1.2 c.2 hx)
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hxτ
      exact mem_iUnion₂.2 ⟨(i, τ), ⟨hi, hτ⟩, hxi⟩
  have hB' : IsWeaklyKomiyaCover k P fun i τ => B (i, τ) := fun I hI σ x hx => by
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hcov (⟨I, hI⟩, σ) hx)
    exact mem_iUnion₂.2 ⟨q.2, hq.2, mem_iUnion₂.2 ⟨q.1, hq.1, hxq⟩⟩
  obtain ⟨π, τ, hπ, hpc, x, hx, hxB⟩ :=
    hB'.exists_injective_mem_convexHull hk hP hdim (fun i τ => hB (i, τ)) hy hp
  exact ⟨π, τ, hπ, hpc, x, hx, fun j => hBA (π j, τ j) (hxB j)⟩

/-- **The sparse colorful Komiya theorem for the proper faces** (Theorem 1.5 of arXiv:2112.14421,
closed and open sets). Let `P` be a polytope of dimension at most `k - 1`, and for `n ≥ k` colors
`i` and the nonempty proper faces `τ` of `P` let `y i τ ∈ τ` be points and `A i τ` sets, all of
them closed or all of them open in `P`. If for every set `I` of `n - k + 1` colors and every
nonempty face `σ` of `P` the sets `A i τ` with `i ∈ I` and `τ ⊆ σ` cover `σ`, then for every
`p ∈ P` there are distinct colors `π 0, …, π (k - 1)` and proper faces `τ 0, …, τ (k - 1)` such that
`p` lies in the convex hull of the points `y (π j) (τ j)` and the sets `A (π j) (τ j)` have a common
point in `P`. -/
theorem exists_injective_mem_convexHull_of_ne (hk : k ≤ Fintype.card ι) (hP : Convex.IsPolytope P)
    (hdim : Convex.affineDim P < k) {A : ι → {τ : NonemptyFace P // τ.1 ≠ P} → Set E}
    (hA : (∀ i τ, IsClosed (A i τ)) ∨ ∀ i τ, IsOpen (((↑) : P → E) ⁻¹' A i τ))
    (hcov : ∀ I : Finset ι, I.card = Fintype.card ι - k + 1 → ∀ σ : NonemptyFace P,
      σ.1 ⊆ ⋃ (τ : {τ : NonemptyFace P // τ.1 ≠ P}) (_ : τ.1.1 ⊆ σ.1), ⋃ i ∈ I, A i τ)
    {y : ι → {τ : NonemptyFace P // τ.1 ≠ P} → E} (hy : ∀ i τ, y i τ ∈ τ.1.1) {p : E}
    (hp : p ∈ P) :
    ∃ (π : Fin k → ι) (τ : Fin k → {τ : NonemptyFace P // τ.1 ≠ P}), Function.Injective π ∧
      p ∈ convexHull ℝ (range fun j => y (π j) (τ j)) ∧ ∃ x ∈ P, ∀ j, x ∈ A (π j) (τ j) := by
  classical
  let A' : ι → NonemptyFace P → Set E := fun i τ => if h : τ.1 ≠ P then A i ⟨τ, h⟩ else ∅
  let y' : ι → NonemptyFace P → E := fun i τ => if h : τ.1 ≠ P then y i ⟨τ, h⟩ else p
  have hy' : ∀ i τ, y' i τ ∈ τ.1 := fun i τ => by
    by_cases h : τ.1 = P
    · simpa [y', h] using hp
    · simpa [y', h] using hy i ⟨τ, h⟩
  have hcov' : IsWeaklyKomiyaCover k P A' := fun I hI σ x hx => by
    obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 (hcov I hI σ hx)
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hxτ
    exact mem_iUnion₂.2 ⟨τ.1, hτ, mem_iUnion₂.2 ⟨i, hi, by simpa [A', τ.2] using hxi⟩⟩
  obtain ⟨π, τ, hπ, hpc, x, hx, hxA⟩ : ∃ (π : Fin k → ι) (τ : Fin k → NonemptyFace P),
      Function.Injective π ∧ p ∈ convexHull ℝ (range fun j => y' (π j) (τ j)) ∧
        ∃ x ∈ P, ∀ j, x ∈ A' (π j) (τ j) := by
    rcases hA with hA | hA
    · refine hcov'.exists_injective_mem_convexHull hk hP hdim (fun i τ => ?_) hy' hp
      by_cases h : τ.1 = P <;> simp [A', h, hA]
    · refine hcov'.exists_injective_mem_convexHull_of_isOpen hk hP hdim (fun i τ => ?_) hy' hp
      by_cases h : τ.1 = P <;> simp [A', h, hA]
  have hτ : ∀ j, (τ j).1 ≠ P := fun j h => by simpa [A', h] using hxA j
  exact ⟨π, fun j => ⟨τ j, hτ j⟩, hπ, by simpa [y', hτ] using hpc, x, hx,
    fun j => by simpa [A', hτ] using hxA j⟩

end TopComb.SparseKomiya
