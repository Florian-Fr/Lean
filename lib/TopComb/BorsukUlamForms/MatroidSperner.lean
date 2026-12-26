module

public import TopComb.FixedPointTheorems.SphereSperner
public import TopComb.ManifoldFaceNumbers.HomologyManifold
public import PaperLib.AlgebraicTopology.SimplicialComplex.Sperner
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Sperner's lemma with labels in a matroid

L. Lovász generalized Sperner's lemma as follows. Let the vertices of a triangulated closed manifold
of dimension `n` be labeled by the elements of a matroid of rank `n + 1` without loops. Then there
is not exactly one facet whose labels form a basis of the matroid. Sperner's lemma is the case of
the matroid whose only basis is the set of the colors.

The proof reduces the theorem to the case of colors. Let the labels `b₀, …, b_n` of a facet be a
basis, and let `F_i` be the closure of `{b₀, …, b_{i-1}}`. Every element of the matroid is in
exactly one of the sets `F_{i+1} \ F_i`, since the matroid has no loops; let `i` be its color. If
`e₀, …, e_n` have the colors `0, …, n`, then the closure of `{e₀, …, e_{i-1}}` is `F_i` for every
`i`, so they are a basis. The number of the facets that have all colors is even, and the given facet
is one of them. So there is a second one, and its labels form a basis.

* `exists_flag_coloring`: the coloring of the elements of the matroid.
* `exists_ne_isBase_of_even`: a second basis, if the numbers of facets with all colors are even.
* `exists_ne_isBase_of_isWeakPseudomanifold`: for finite weak pseudomanifolds without boundary of
  dimension at least `1`.
* `exists_ne_isBase_of_chartedSpace`: **the theorem of Lovász** for triangulations of compact
  topological manifolds without boundary of dimension at least `1`.
* `exists_ne_isBase_of_homeomorph_sphere`: for triangulations of spheres of every dimension.

In dimension zero the theorem fails for the manifold with one point.

## References

* L. Lovász, *Matroids and Sperner's lemma*, European J. Combin. 1 (1980), 65–66.
* A. Björner, *Topological methods*, in: Handbook of Combinatorics (R. L. Graham, M. Grötschel,
  L. Lovász, eds.), Elsevier, 1995, pp. 1819–1872, Section 13.
-/

@[expose] public section

open Set Function

namespace TopComb.BorsukUlamForms

/-! ### The flag of a basis -/

section Matroid

variable {E : Type*} {M : Matroid E} {n : ℕ} {b : Fin (n + 1) → E}

/-- The first `k` elements of a sequence. -/
def firstElements (b : Fin (n + 1) → E) (k : ℕ) : Set E := b '' {j | (j : ℕ) < k}

theorem firstElements_zero (b : Fin (n + 1) → E) : firstElements b 0 = ∅ := by
  simp [firstElements]

theorem firstElements_mono (b : Fin (n + 1) → E) {k l : ℕ} (h : k ≤ l) :
    firstElements b k ⊆ firstElements b l :=
  image_mono fun _ hj => lt_of_lt_of_le hj h

theorem firstElements_succ (b : Fin (n + 1) → E) (i : Fin (n + 1)) :
    firstElements b (i + 1) = insert (b i) (firstElements b i) := by
  rw [firstElements, firstElements, ← image_insert_eq]
  congr 1
  ext j
  simp only [mem_ofPred_eq, mem_insert_iff, Fin.ext_iff]
  omega

theorem firstElements_last (b : Fin (n + 1) → E) : firstElements b (n + 1) = range b := by
  rw [firstElements, ← image_univ]
  congr 1
  exact eq_univ_of_forall fun j => j.2

/-- **The flag coloring.** Let `b₀, …, b_n` be a basis of a matroid without loops. There is a
coloring of the elements with the colors `0, …, n` such that `b_i` has the color `i`, and such that
elements `e₀, …, e_n` with the colors `0, …, n` form a basis. -/
theorem exists_flag_coloring [M.Loopless] (hb : Injective b) (hB : M.IsBase (range b)) :
    ∃ c : E → Fin (n + 1), (∀ i, c (b i) = i) ∧
      ∀ e : Fin (n + 1) → E, (∀ i, e i ∈ M.E) → (∀ i, c (e i) = i) → M.IsBase (range e) := by
  classical
  have hex : ∀ e, ∃ i : Fin (n + 1), e ∈ M.E →
      e ∈ M.closure (firstElements b (i + 1)) ∧ e ∉ M.closure (firstElements b i) := by
    intro e
    by_cases he : e ∈ M.E
    · have h : ∃ k, e ∈ M.closure (firstElements b k) :=
        ⟨n + 1, by rwa [firstElements_last, hB.closure_eq]⟩
      have h0 : Nat.find h ≠ 0 := fun h0 => by
        have h1 := Nat.find_spec h
        rw [h0, firstElements_zero, M.closure_empty, M.loops_eq_empty] at h1
        exact h1
      have hle : Nat.find h ≤ n + 1 := Nat.find_le (by rwa [firstElements_last, hB.closure_eq])
      refine ⟨⟨Nat.find h - 1, by omega⟩, fun _ => ⟨?_, Nat.find_min h (Nat.sub_one_lt h0)⟩⟩
      have h1 := Nat.find_spec h
      rwa [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)] at h1
    · exact ⟨0, fun h => absurd h he⟩
  choose c hc using hex
  refine ⟨c, fun i => ?_, fun e heE he => ?_⟩
  · have hiE : b i ∈ M.E := hB.subset_ground (mem_range_self i)
    obtain ⟨h1, h2⟩ := hc (b i) hiE
    have h3 : b i ∈ M.closure (firstElements b (i + 1)) := by
      refine M.mem_closure_of_mem ?_ ((image_subset_range _ _).trans hB.subset_ground)
      rw [firstElements_succ]
      exact mem_insert _ _
    have h4 : b i ∉ M.closure (firstElements b i) := fun h => by
      refine hB.indep.notMem_closure_sdiff_of_mem (mem_range_self i) (M.closure_subset_closure ?_ h)
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨mem_range_self j, fun h' => (hb h' ▸ hj : (i : ℕ) < i).false⟩
    refine le_antisymm (not_lt.1 fun h => h2 ?_) (not_lt.1 fun h => h4 ?_)
    · exact M.closure_subset_closure (firstElements_mono b (Nat.succ_le_of_lt h)) h3
    · exact M.closure_subset_closure (firstElements_mono b (Nat.succ_le_of_lt h)) h1
  · have key : ∀ k ≤ n + 1, M.Indep (firstElements e k) ∧
        M.closure (firstElements e k) = M.closure (firstElements b k) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [firstElements_zero, firstElements_zero]
        exact ⟨M.empty_indep, rfl⟩
      | succ k ih =>
        intro hk
        obtain ⟨h1, h2⟩ := ih (by omega)
        obtain ⟨h3, h4⟩ := hc _ (heE ⟨k, by omega⟩)
        rw [he] at h3 h4
        have e1 := firstElements_succ e ⟨k, by omega⟩
        have e2 := firstElements_succ b ⟨k, by omega⟩
        change firstElements e (k + 1) = _ at e1
        change firstElements b (k + 1) = _ at e2
        change e ⟨k, _⟩ ∈ M.closure (firstElements b (k + 1)) at h3
        change e ⟨k, _⟩ ∉ M.closure (firstElements b k) at h4
        rw [e1, e2]
        refine ⟨Matroid.insert_indep_iff.2 ⟨h1, fun _ => ⟨heE _, h2 ▸ h4⟩⟩, ?_⟩
        rw [M.closure_insert_congr_right h2]
        exact Matroid.closure_insert_congr ⟨e2 ▸ h3, h4⟩
    obtain ⟨h1, h2⟩ := key (n + 1) le_rfl
    rw [firstElements_last] at h1 h2
    rw [firstElements_last, hB.closure_eq] at h2
    exact Matroid.isBase_iff_indep_closure_eq.2 ⟨h1, h2⟩

/-- Let the vertices of a family `K` of finite sets be labeled by a matroid of rank `n + 1` without
loops. If for every coloring of the vertices with `n + 1` colors the number of the members of `K`
with `n + 1` vertices and all colors is even, then there is not exactly one member of `K` with
`n + 1` vertices whose labels form a basis. -/
theorem exists_ne_isBase_of_even {V : Type*} [DecidableEq V] {K : Set (Finset V)} [M.Loopless]
    (hM : M.eRank = n + 1)
    (hK : ∀ c : V → Fin (n + 1),
      Even {σ : Finset V | σ ∈ K ∧ σ.card = n + 1 ∧ σ.image c = Finset.univ}.ncard)
    {lab : V → E} (hlab : ∀ v, lab v ∈ M.E) {σ : Finset V} (hσ : σ ∈ K) (hc : σ.card = n + 1)
    (hB : M.IsBase (lab '' σ)) :
    ∃ τ ∈ K, τ ≠ σ ∧ τ.card = n + 1 ∧ M.IsBase (lab '' τ) := by
  have hinj : InjOn lab σ := by
    refine (σ.finite_toSet.injOn_of_encard_image_eq ?_)
    rw [hB.encard_eq_eRank, hM, encard_coe_eq_coe_finsetCard, hc]
    rfl
  let f : Fin (n + 1) ≃ σ := (finCongr hc.symm).trans σ.equivFin.symm
  let b : Fin (n + 1) → E := fun i => lab (f i)
  have hb : Injective b := fun i j h => f.injective (Subtype.ext (hinj (f i).2 (f j).2 h))
  have hr : range b = lab '' σ := by
    ext e
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨f i, (f i).2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨f.symm ⟨v, hv⟩, by simp [b]⟩
  obtain ⟨c, hcb, hcB⟩ := exists_flag_coloring hb (hr ▸ hB)
  set S := {τ : Finset V | τ ∈ K ∧ τ.card = n + 1 ∧ τ.image (c ∘ lab) = Finset.univ} with hS
  have hσS : σ ∈ S := ⟨hσ, hc, Finset.eq_univ_iff_forall.2 fun i =>
    Finset.mem_image.2 ⟨f i, (f i).2, hcb i⟩⟩
  obtain ⟨τ, hτ, hne⟩ : ∃ τ ∈ S, τ ≠ σ := by
    by_contra! h
    have h1 := hK (c ∘ lab)
    rw [← hS, eq_singleton_iff_unique_mem.2 ⟨hσS, h⟩, ncard_singleton] at h1
    exact Nat.not_even_one h1
  refine ⟨τ, hτ.1, hne, hτ.2.1, ?_⟩
  have hv : ∀ i, ∃ v ∈ τ, c (lab v) = i := fun i => by
    simpa using (hτ.2.2 ▸ Finset.mem_univ i : i ∈ τ.image (c ∘ lab))
  choose v hvτ hvc using hv
  have hvi : Injective v := fun i j h => by rw [← hvc i, h, hvc]
  have h1 : Finset.univ.image v = τ := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 fun i _ => hvτ i) (by
      rw [Finset.card_image_of_injective _ hvi, Finset.card_univ, Fintype.card_fin, hτ.2.1])
  rw [← h1, Finset.coe_image, Finset.coe_univ, image_univ, ← range_comp]
  exact hcB _ (fun i => hlab _) hvc

end Matroid

/-! ### Pseudomanifolds, manifolds and spheres -/

section Complexes

variable {E : Type*} {M : Matroid E} [M.Loopless]

/-- The number of facets with all colors is even for a finite weak pseudomanifold without
boundary. -/
theorem even_ncard_rainbow_of_isWeakPseudomanifold {V : Type*}
    {K : PreAbstractSimplicialComplex V} {n : ℕ} (hn : n ≠ 0) (hK : K.IsWeakPseudomanifold n)
    (hfin : K.faces.Finite) (hbd : ∀ ρ, ¬K.IsBoundaryRidge n ρ) (c : V → Fin (n + 1)) :
    Even {σ : Finset V | σ ∈ K ∧ σ.card = n + 1 ∧ σ.image c = Finset.univ}.ncard := by
  have h := PreAbstractSimplicialComplex.ncard_isPanchromatic_mod_two_eq
    (Nat.one_le_iff_ne_zero.2 hn) hK hfin c
  rw [show {ρ | K.IsBoundaryRidge n ρ ∧ IsSpernerDoor n c ρ} = ∅ from
    eq_empty_of_forall_notMem fun ρ hρ => hbd ρ hρ.1, ncard_empty, Nat.zero_mod] at h
  convert Nat.even_iff.2 h using 5 with σ
  rw [isPanchromatic_iff, ← Finset.coe_inj, Finset.coe_image, Finset.coe_univ]

/-- **The matroid form of Sperner's lemma for pseudomanifolds**: in a finite weak pseudomanifold
without boundary of dimension `n ≥ 1`, with vertices labeled by a matroid of rank `n + 1` without
loops, there is not exactly one facet whose labels form a basis. -/
theorem exists_ne_isBase_of_isWeakPseudomanifold {V : Type*} {K : PreAbstractSimplicialComplex V}
    {n : ℕ} (hn : n ≠ 0) (hK : K.IsWeakPseudomanifold n) (hfin : K.faces.Finite)
    (hbd : ∀ ρ, ¬K.IsBoundaryRidge n ρ) (hM : M.eRank = n + 1) {lab : V → E}
    (hlab : ∀ v, lab v ∈ M.E) {σ : Finset V} (hσ : σ ∈ K) (hc : σ.card = n + 1)
    (hB : M.IsBase (lab '' σ)) : ∃ τ ∈ K, τ ≠ σ ∧ τ.card = n + 1 ∧ M.IsBase (lab '' τ) := by
  classical
  exact exists_ne_isBase_of_even (K := {σ | σ ∈ K}) hM
    (even_ncard_rainbow_of_isWeakPseudomanifold hn hK hfin hbd) hlab hσ hc hB

/-- Triangulations of compact manifolds without boundary are weak pseudomanifolds without
boundary. -/
theorem isWeakPseudomanifold_of_chartedSpace {V : Type} {K : AbstractSimplicialComplex V} {n : ℕ}
    (hn : n ≠ 0) {X : Type} [TopologicalSpace X] [CompactSpace X] [T1Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (h : K.Realization ≃ₜ X) :
    K.faces.Finite ∧ K.toPreAbstractSimplicialComplex.IsWeakPseudomanifold n ∧
      ∀ ρ, ¬K.toPreAbstractSimplicialComplex.IsBoundaryRidge n ρ := by
  classical
  have := h.symm.compactSpace
  have : Finite V := K.compactSpace_realization_iff_finite.1 inferInstance
  have := Fintype.ofFinite V
  let : LinearOrder V := linearOrderOfSTO WellOrderingRel
  have hH := ManifoldFaceNumbers.isHomologyManifold_of_chartedSpace (k := ZMod 2) (d := n)
    (K := K.toPreAbstractSimplicialComplex) ((Nerve.realizationHomeomorph K).symm.trans h)
  have h2 : ∀ ρ, K.toPreAbstractSimplicialComplex.IsRidge n ρ →
      (K.toPreAbstractSimplicialComplex.incidentFacets n ρ).encard = 2 := by
    intro ρ hρ
    rw [← (toFinite _).cast_ncard_eq]
    rw [PreAbstractSimplicialComplex.isRidge_iff] at hρ
    rw [PreAbstractSimplicialComplex.incidentFacets_def]
    exact congrArg _ (hH.ncard_facets hn (.inr hρ.1) hρ.2)
  refine ⟨toFinite _, PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.2
    ⟨hH.isPure, fun ρ hρ => (h2 ρ hρ).le⟩, fun ρ hρ => ?_⟩
  rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff] at hρ
  exact absurd ((h2 ρ hρ.1).symm.trans hρ.2) (by decide)

/-- **The theorem of L. Lovász** (*Matroids and Sperner's lemma*; Björner, *Topological methods*,
Section 13). Let `K` be a triangulation of a compact manifold without boundary of dimension
`n ≥ 1`, with the vertices labeled by a matroid of rank `n + 1` without loops. If the labels of a
facet form a basis, then there is another facet whose labels form a basis. -/
theorem exists_ne_isBase_of_chartedSpace {V : Type} {K : AbstractSimplicialComplex V} {n : ℕ}
    (hn : n ≠ 0) {X : Type} [TopologicalSpace X] [CompactSpace X] [T1Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (h : K.Realization ≃ₜ X)
    (hM : M.eRank = n + 1) {lab : V → E} (hlab : ∀ v, lab v ∈ M.E) {σ : Finset V} (hσ : σ ∈ K)
    (hc : σ.card = n + 1) (hB : M.IsBase (lab '' σ)) :
    ∃ τ ∈ K, τ ≠ σ ∧ τ.card = n + 1 ∧ M.IsBase (lab '' τ) := by
  obtain ⟨h1, h2, h3⟩ := isWeakPseudomanifold_of_chartedSpace (n := n) hn h
  exact exists_ne_isBase_of_isWeakPseudomanifold hn h2 h1 h3 hM hlab hσ hc hB

/-- **The matroid form of Sperner's lemma for spheres** of dimension `n ≥ 0`. -/
theorem exists_ne_isBase_of_homeomorph_sphere {V : Type*} {K : AbstractSimplicialComplex V}
    {n : ℕ} (h : K.Realization ≃ₜ Examples.Sphere n) (hM : M.eRank = n + 1) {lab : V → E}
    (hlab : ∀ v, lab v ∈ M.E) {σ : Finset V} (hσ : σ ∈ K) (hc : σ.card = n + 1)
    (hB : M.IsBase (lab '' σ)) : ∃ τ ∈ K, τ ≠ σ ∧ τ.card = n + 1 ∧ M.IsBase (lab '' τ) := by
  classical
  exact exists_ne_isBase_of_even (K := {σ | σ ∈ K}) hM
    (even_ncard_rainbowFacets_of_homeomorph_sphere h) hlab hσ hc hB

end Complexes

end TopComb.BorsukUlamForms
