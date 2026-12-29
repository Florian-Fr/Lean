module

public import TopComb.BierSymmetry.PolarSupport
public import TopComb.Simplicial.BierBistellar

/-!
# Centrally symmetric Bier spheres

A simplicial complex is centrally symmetric if there is an involution of its vertices that maps
faces to faces and does not fix a nonempty face. It is cs `k`-neighborly if every set of `k`
vertices that does not contain a vertex together with its image is a face.

The Bier sphere of a complex `Δ` on `n` vertices with `Δ = Δ*` is centrally symmetric. The
involution exchanges the two copies of each vertex. If the Bier sphere is cs `k`-neighborly for some
`k ≥ 2` and has `2n` vertices, then this is the only possible involution.

## Main results

* `TopComb.BierSymmetry.IsCentralSymmetry`, `TopComb.BierSymmetry.IsCsNeighborly`.
* `TopComb.BierSymmetry.isCentralSymmetry_bierPre`: **Proposition 3.1**, self-dual complexes have
  centrally symmetric Bier spheres.
* `TopComb.BierSymmetry.isCsNeighborly_bierPre_iff`: **Proposition 3.2**, the complexes with cs
  `k`-neighborly Bier spheres; `TopComb.BierSymmetry.isCsNeighborly_bierPre_iff'` for arbitrary
  involutions and `k ≥ 2`.
* `TopComb.BierSymmetry.not_isCsNeighborly_bierPre_half`: on `2k` elements, `k ≥ 2`, no Bier sphere
  with `4k` vertices is cs `k`-neighborly.

## References

* A. Björner, A. Paffenholz, J. Sjöstrand, G. M. Ziegler, *Bier spheres and posets*, Discrete
  Comput. Geom. 34 (2005), Propositions 6.1 and 6.2.
* T. Holleben, Y. Yang, *Polytopal Bier spheres and nonrealizable central symmetries*,
  arXiv:2608.07233, Section 3.1.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex

namespace TopComb.BierSymmetry

open Bier

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {ι : V → V} {k : ℕ}

/-- The map `ι` is a **central symmetry** of the simplicial complex `K`: it is an involution of the
vertices, it maps faces to faces, and it does not map a nonempty face to itself. -/
structure IsCentralSymmetry (K : PreAbstractSimplicialComplex V) (ι : V → V) : Prop where
  involutive : ∀ v ∈ K.vertices, ι (ι v) = v
  image_mem : ∀ σ ∈ K, σ.image ι ∈ K
  image_ne : ∀ σ ∈ K, σ.image ι ≠ σ

/-- The complex `K` with the central symmetry `ι` is **cs `k`-neighborly**: every set of `k`
vertices without antipodal vertices is a face. -/
structure IsCsNeighborly (K : PreAbstractSimplicialComplex V) (ι : V → V) (k : ℕ) : Prop where
  isCentralSymmetry : IsCentralSymmetry K ι
  mem : ∀ σ : Finset V, (∀ v ∈ σ, v ∈ K.vertices) → σ.card = k → (∀ v ∈ σ, ι v ∉ σ) → σ ∈ K

namespace IsCentralSymmetry

theorem apply_mem (h : IsCentralSymmetry K ι) {v : V} (hv : v ∈ K.vertices) :
    ι v ∈ K.vertices := by
  have := h.image_mem {v} hv
  rwa [image_singleton] at this

theorem apply_ne (h : IsCentralSymmetry K ι) {v : V} (hv : v ∈ K.vertices) : ι v ≠ v := fun he =>
  h.image_ne {v} hv (by rw [image_singleton, he])

theorem pair_notMem (h : IsCentralSymmetry K ι) {v : V} (hv : v ∈ K.vertices) :
    ({v, ι v} : Finset V) ∉ K := fun hcon =>
  h.image_ne _ hcon (by rw [image_insert, image_singleton, h.involutive v hv, pair_comm])

/-- A set of vertices without antipodal vertices can be enlarged to such a set with `k` elements, if
the complex has at least `2k` vertices. -/
theorem exists_superset [Finite V] (h : IsCentralSymmetry K ι) (hk : 2 * k ≤ K.vertices.ncard)
    {σ : Finset V} (hσ : ∀ v ∈ σ, v ∈ K.vertices) (hfree : ∀ v ∈ σ, ι v ∉ σ) (hc : σ.card ≤ k) :
    ∃ τ : Finset V, σ ⊆ τ ∧ (∀ v ∈ τ, v ∈ K.vertices) ∧ (∀ v ∈ τ, ι v ∉ τ) ∧ τ.card = k := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hc
  induction m generalizing σ with
  | zero => exact ⟨σ, subset_rfl, hσ, hfree, by omega⟩
  | succ m ih =>
    have hfin := Set.toFinite K.vertices
    obtain ⟨v, hv, hvσ⟩ : ∃ v ∈ hfin.toFinset, v ∉ σ ∪ σ.image ι := by
      refine exists_mem_notMem_of_card_lt_card ?_
      rw [← Set.ncard_eq_toFinset_card]
      have := card_union_le σ (σ.image ι)
      have := card_image_le (s := σ) (f := ι)
      omega
    rw [Set.Finite.mem_toFinset] at hv
    rw [mem_union, not_or] at hvσ
    have hιv : ι v ∉ σ := fun hcon =>
      hvσ.2 (mem_image.mpr ⟨_, hcon, h.involutive v hv⟩)
    have hfree' : ∀ w ∈ insert v σ, ι w ∉ insert v σ := fun w hw => by
      rw [mem_insert, not_or]
      rcases mem_insert.mp hw with rfl | hw
      · exact ⟨h.apply_ne hv, hιv⟩
      · exact ⟨fun he => hvσ.2 (mem_image.mpr ⟨w, hw, he⟩), hfree w hw⟩
    obtain ⟨τ, hτ, h₁, h₂, h₃⟩ := ih (σ := insert v σ)
      (fun w hw => (mem_insert.mp hw).elim (· ▸ hv) (hσ w)) hfree'
      (by rw [card_insert_of_notMem hvσ.1]; omega) (by rw [card_insert_of_notMem hvσ.1]; omega)
    exact ⟨τ, (subset_insert _ _).trans hτ, h₁, h₂, h₃⟩

end IsCentralSymmetry

/-- Sets with fewer elements are faces, too, if there are enough vertices. -/
theorem IsCsNeighborly.mem_of_card_le [Finite V] (h : IsCsNeighborly K ι k)
    (hk : 2 * k ≤ K.vertices.ncard) {σ : Finset V} (hne : σ.Nonempty)
    (hσ : ∀ v ∈ σ, v ∈ K.vertices) (hfree : ∀ v ∈ σ, ι v ∉ σ) (hc : σ.card ≤ k) : σ ∈ K := by
  obtain ⟨τ, hτ, h₁, h₂, h₃⟩ := h.isCentralSymmetry.exists_superset hk hσ hfree hc
  exact (K.isRelLowerSet_faces (h.mem τ h₁ h₃ h₂)).2 hτ hne

/-- A cs `k`-neighborly complex is cs `j`-neighborly for `1 ≤ j ≤ k`, if it has at least `2k`
vertices. -/
theorem IsCsNeighborly.mono [Finite V] (h : IsCsNeighborly K ι k)
    (hk : 2 * k ≤ K.vertices.ncard) {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : IsCsNeighborly K ι j :=
  ⟨h.isCentralSymmetry, fun _ hσ hc hfree =>
    h.mem_of_card_le hk (card_pos.mp (by omega)) hσ hfree (by omega)⟩

/-! ### Bier spheres -/

variable {α : Type*} [Fintype α] [DecidableEq α] {Δ : Set (Finset α)} {hΔ : IsLowerSet Δ}

omit [Fintype α] [DecidableEq α] in
theorem toLeft_map_inl (A : Finset α) : (A.map .inl : Finset (α ⊕ α)).toLeft = A := by ext; simp

omit [Fintype α] [DecidableEq α] in
theorem toRight_map_inl (A : Finset α) : (A.map .inl : Finset (α ⊕ α)).toRight = ∅ := by ext; simp

omit [Fintype α] [DecidableEq α] in
theorem toLeft_map_inr (A : Finset α) : (A.map .inr : Finset (α ⊕ α)).toLeft = ∅ := by ext; simp

omit [Fintype α] [DecidableEq α] in
theorem toRight_map_inr (A : Finset α) : (A.map .inr : Finset (α ⊕ α)).toRight = A := by ext; simp

omit [Fintype α] in
theorem toLeft_image_swap (σ : Finset (α ⊕ α)) : (σ.image Sum.swap).toLeft = σ.toRight := by
  ext; simp

omit [Fintype α] in
theorem toRight_image_swap (σ : Finset (α ⊕ α)) : (σ.image Sum.swap).toRight = σ.toLeft := by
  ext; simp

theorem map_inl_mem_bierPre {A : Finset α} :
    (A.map .inl : Finset (α ⊕ α)) ∈ bierPre Δ hΔ ↔ A.Nonempty ∧ A ∈ Δ ∧ univ ∉ Δ := by
  rw [mem_bierPre, toLeft_map_inl, toRight_map_inl, compl_empty, map_nonempty]
  simp

theorem map_inr_mem_bierPre {A : Finset α} :
    (A.map .inr : Finset (α ⊕ α)) ∈ bierPre Δ hΔ ↔ A.Nonempty ∧ ∅ ∈ Δ ∧ Aᶜ ∉ Δ := by
  rw [mem_bierPre, toLeft_map_inr, toRight_map_inr, map_nonempty]
  simp

theorem empty_mem_of_mem {σ : Finset (α ⊕ α)} (hσ : σ ∈ bierPre Δ hΔ) : ∅ ∈ Δ :=
  hΔ (empty_subset _) (mem_bierPre.mp hσ).2.1

theorem univ_notMem_of_mem {σ : Finset (α ⊕ α)} (hσ : σ ∈ bierPre Δ hΔ) : univ ∉ Δ := fun h =>
  (mem_bierPre.mp hσ).2.2.1 (hΔ (subset_univ _) h)

theorem swap_notMem {σ : Finset (α ⊕ α)} (hσ : σ ∈ bierPre Δ hΔ) {v : α ⊕ α} (hv : v ∈ σ) :
    v.swap ∉ σ := by
  have hd := disjoint_left.mp (mem_bierPre.mp hσ).2.2.2
  rcases v with i | i
  · exact fun h => hd (a := i) (by simpa using hv) (by simpa using h)
  · exact fun h => hd (a := i) (by simpa using h) (by simpa using hv)

/-- **Proposition 3.1 of arXiv:2608.07233** (Björner, Paffenholz, Sjöstrand, Ziegler,
Proposition 6.1). If `Δ` contains exactly one set of each complementary pair, that is, `Δ = Δ*`,
then the exchange of the two copies of the ground set is a central symmetry of the Bier sphere. -/
theorem isCentralSymmetry_bierPre (h : ∀ A, A ∈ Δ ↔ Aᶜ ∉ Δ) :
    IsCentralSymmetry (bierPre Δ hΔ) Sum.swap := by
  refine ⟨fun v _ => v.swap_swap, fun σ hσ => ?_, fun σ hσ he => ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_bierPre.mp hσ
    exact mem_bierPre.mpr ⟨h₁.image _, by rwa [toLeft_image_swap, h],
      by rwa [toRight_image_swap, ← h], by
        rw [toLeft_image_swap, toRight_image_swap]; exact h₄.symm⟩
  · obtain ⟨v, hv⟩ := (mem_bierPre.mp hσ).1
    exact swap_notMem hσ hv (he ▸ mem_image_of_mem _ hv)

/-- If the exchange of the two copies is a central symmetry and the Bier sphere has a face, then
`Δ = Δ*`. -/
theorem selfDual_of_isCentralSymmetry (h : IsCentralSymmetry (bierPre Δ hΔ) Sum.swap)
    {σ : Finset (α ⊕ α)} (hσ : σ ∈ bierPre Δ hΔ) (A : Finset α) : A ∈ Δ ↔ Aᶜ ∉ Δ := by
  have h₀ := empty_mem_of_mem hσ
  have h₁ := univ_notMem_of_mem hσ
  have hl : ((A.map .inl : Finset (α ⊕ α)).image Sum.swap) = A.map .inr := by
    ext x; rcases x with x | x <;> simp
  have hr : ((A.map .inr : Finset (α ⊕ α)).image Sum.swap) = A.map .inl := by
    ext x; rcases x with x | x <;> simp
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [h₀, h₁]
  · constructor
    · intro hAΔ
      have := h.image_mem _ (map_inl_mem_bierPre.mpr ⟨hA, hAΔ, h₁⟩)
      rw [hl] at this
      exact (map_inr_mem_bierPre.mp this).2.2
    · intro hAΔ
      have := h.image_mem _ (map_inr_mem_bierPre.mpr ⟨hA, h₀, hAΔ⟩)
      rw [hr] at this
      exact (map_inl_mem_bierPre.mp this).2.1

/-- If `Δ` is self-dual and contains all sets with one element, the Bier sphere has `2n`
vertices. -/
theorem vertices_bierPre_eq_univ (h : ∀ A, A ∈ Δ ↔ Aᶜ ∉ Δ) (h₁ : ∀ i, {i} ∈ Δ) :
    (bierPre Δ hΔ).vertices = Set.univ := by
  refine Set.eq_univ_of_forall fun v => ?_
  rcases v with i | i
  · have h₀ : ∅ ∈ Δ := hΔ (empty_subset _) (h₁ i)
    have := (map_inl_mem_bierPre (hΔ := hΔ) (A := {i})).mpr
      ⟨singleton_nonempty i, h₁ i, by rw [h] at h₀; simpa using h₀⟩
    rwa [map_singleton] at this
  · have := (map_inr_mem_bierPre (hΔ := hΔ) (A := {i})).mpr
      ⟨singleton_nonempty i, hΔ (empty_subset _) (h₁ i), (h _).mp (h₁ i)⟩
    rwa [map_singleton] at this

theorem ncard_vertices_eq (h : (bierPre Δ hΔ).vertices = Set.univ) :
    (bierPre Δ hΔ).vertices.ncard = 2 * Fintype.card α := by
  rw [h, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum]
  omega

/-- **Proposition 3.2 of arXiv:2608.07233** (Björner, Paffenholz, Sjöstrand, Ziegler,
Proposition 6.2). For `1 ≤ k ≤ (n - 1) / 2` the Bier sphere of `Δ` has `2n` vertices and is cs
`k`-neighborly for the exchange of the two copies of the ground set, if and only if `Δ = Δ*` and
`Δ` contains all sets with at most `k` elements. -/
theorem isCsNeighborly_bierPre_iff (hk : 1 ≤ k) (hkn : 2 * k < Fintype.card α) :
    ((bierPre Δ hΔ).vertices = Set.univ ∧ IsCsNeighborly (bierPre Δ hΔ) Sum.swap k) ↔
      (∀ A, A ∈ Δ ↔ Aᶜ ∉ Δ) ∧ ∀ B : Finset α, B.card ≤ k → B ∈ Δ := by
  constructor
  · rintro ⟨hv, h⟩
    obtain ⟨i⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    have hi : ({.inl i} : Finset (α ⊕ α)) ∈ bierPre Δ hΔ :=
      (hv ▸ Set.mem_univ _ : Sum.inl i ∈ (bierPre Δ hΔ).vertices)
    refine ⟨selfDual_of_isCentralSymmetry h.isCentralSymmetry hi, fun B hB => ?_⟩
    rcases B.eq_empty_or_nonempty with rfl | hne
    · exact empty_mem_of_mem hi
    · refine (map_inl_mem_bierPre.mp (h.mem_of_card_le (σ := B.map .inl) ?_ (by simpa using hne)
        (fun v _ => hv ▸ Set.mem_univ v) (fun v hv => ?_) (by simpa using hB))).2.1
      · rw [ncard_vertices_eq hv]
        omega
      · obtain ⟨j, -, rfl⟩ := mem_map.mp hv
        simp
  · rintro ⟨h, hB⟩
    refine ⟨vertices_bierPre_eq_univ h fun i => hB _ (by simpa using hk),
      isCentralSymmetry_bierPre h, fun σ _ hc hfree => ?_⟩
    have hcard := card_toLeft_add_card_toRight (u := σ)
    refine mem_bierPre.mpr ⟨card_pos.mp (by omega), hB _ (by omega),
      (h _).mp (hB _ (by omega)), disjoint_left.mpr fun i hi hi' => ?_⟩
    exact hfree (.inl i) (by simpa using hi) (by simpa using hi')

/-- **The central symmetry is unique.** If the Bier sphere has `2n` vertices and is cs
`k`-neighborly for some `k` with `2 ≤ k ≤ n`, then the antipode of each vertex is its other copy. -/
theorem IsCsNeighborly.eq_swap {ι : α ⊕ α → α ⊕ α} (h : IsCsNeighborly (bierPre Δ hΔ) ι k)
    (hv : (bierPre Δ hΔ).vertices = Set.univ) (hk : 2 ≤ k) (hkn : k ≤ Fintype.card α) :
    ι = Sum.swap := by
  have hv' : ∀ v, v ∈ (bierPre Δ hΔ).vertices := fun v => hv ▸ Set.mem_univ v
  have hc := h.isCentralSymmetry
  funext v
  by_contra hne
  have hmem : ({v, v.swap} : Finset (α ⊕ α)) ∈ bierPre Δ hΔ := by
    refine h.mem_of_card_le (by rw [ncard_vertices_eq hv]; omega) (insert_nonempty _ _)
      (fun w _ => hv' w) (fun w hw => ?_) (card_le_two.trans hk)
    rw [mem_insert, mem_singleton] at hw ⊢
    rw [not_or]
    rcases hw with rfl | rfl
    · exact ⟨hc.apply_ne (hv' _), hne⟩
    · refine ⟨fun he => hne ?_, hc.apply_ne (hv' _)⟩
      rw [← hc.involutive _ (hv' v.swap), he]
  exact swap_notMem hmem (v := v) (by simp) (by simp)

/-- **Proposition 3.2 for arbitrary central symmetries.** For `2 ≤ k ≤ (n - 1) / 2` the Bier sphere
of `Δ` has `2n` vertices and is cs `k`-neighborly for some central symmetry, if and only if
`Δ = Δ*` and `Δ` contains all sets with at most `k` elements. -/
theorem isCsNeighborly_bierPre_iff' (hk : 2 ≤ k) (hkn : 2 * k < Fintype.card α) :
    ((bierPre Δ hΔ).vertices = Set.univ ∧ ∃ ι, IsCsNeighborly (bierPre Δ hΔ) ι k) ↔
      (∀ A, A ∈ Δ ↔ Aᶜ ∉ Δ) ∧ ∀ B : Finset α, B.card ≤ k → B ∈ Δ := by
  rw [← isCsNeighborly_bierPre_iff (hΔ := hΔ) (by omega) hkn]
  refine ⟨fun ⟨hv, ι, h⟩ => ⟨hv, ?_⟩, fun ⟨hv, h⟩ => ⟨hv, _, h⟩⟩
  rwa [h.eq_swap hv hk (by omega)] at h

/-- **The largest possible neighborliness.** Let the ground set have `2k` elements, `k ≥ 2`. No Bier
sphere with `4k` vertices is cs `k`-neighborly: the sets with `k` elements would be faces of `Δ`,
but `Δ` contains only one set of each complementary pair. So the range `2 ≤ k ≤ (d - 2) / 2` for
Bier spheres with `2d` vertices, `d` even, is the largest possible. -/
theorem not_isCsNeighborly_bierPre_half (hk : 2 ≤ k) (hα : Fintype.card α = 2 * k)
    (hv : (bierPre Δ hΔ).vertices = Set.univ) (ι : α ⊕ α → α ⊕ α) :
    ¬ IsCsNeighborly (bierPre Δ hΔ) ι k := by
  intro h
  rw [h.eq_swap hv hk (by omega)] at h
  have key : ∀ A : Finset α, A.card = k → A ∈ Δ := fun A hA =>
    (map_inl_mem_bierPre.mp (h.mem (A.map .inl) (fun v _ => hv ▸ Set.mem_univ v) (by simpa using hA)
      fun v hv => by obtain ⟨j, -, rfl⟩ := mem_map.mp hv; simp)).2.1
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := k)
    (by rw [card_univ]; omega)
  have hA' := key A hA
  obtain ⟨i, hi⟩ : A.Nonempty := card_pos.mp (by omega)
  rw [selfDual_of_isCentralSymmetry h.isCentralSymmetry (σ := {.inl i})
    (hv ▸ Set.mem_univ _ : Sum.inl i ∈ (bierPre Δ hΔ).vertices)] at hA'
  exact hA' (key _ (by rw [card_compl]; omega))

end TopComb.BierSymmetry
