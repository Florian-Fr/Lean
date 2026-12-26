module

public import TopComb.CohenMacaulay.Poset
public import TopComb.CohenMacaulay.RankSelection
public import TopComb.Shelling.InducedSubcomplex

/-!
# Section 11: induced subcomplexes

A. Björner, *Topological methods*, items 11.11–11.14, pp. 1857–1858.

`K.restrict A` is the induced subcomplex of `K` on the set `A` of vertices, and `IsConnBelow n X`
says that the space `X` is `(n - 1)`-connected.

Lemma 11.11 is stated in the case that no face contains two vertices outside of `A`, for the
implication from the large complex to the small one. Theorem 11.13 is stated in full for shellable
complexes; for the Cohen–Macaulay properties there are the case `m = d` and the case of completely
balanced complexes.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.AbstractSimplicialComplex TopComb
  TopologicalSpace

namespace TopologicalMethods

/-! ### Lemma 11.11 -/

/-- **Lemma 11.11** (p. 1857), a case: let `A` be a set of vertices of the finite complex `K` such
that every face of `K` has at most one vertex outside of `A`. If the links of the vertices outside
of `A` and `K` itself are `(n - 1)`-connected, the induced subcomplex on `A` is `(n - 1)`-connected.
-/
theorem lemma_11_11_case {ι : Type} [Finite ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {A : Set ι} {n : ℕ} (hA : ∀ τ ∈ K, ∀ v ∈ τ, ∀ w ∈ τ, v ∉ A → w ∉ A → v = w)
    (hlk : ∀ x ∉ A, {x} ∈ K → IsConnBelow n (Nerve.Poly (link K {x})))
    (hK : IsConnBelow n (Nerve.Poly K)) : IsConnBelow n (Nerve.Poly (K.restrict A)) := by
  have hL : ∀ τ, τ ∈ (K.restrict A).map Subtype.val ↔ τ ∈ K ∧ ∀ v ∈ τ, v ∉ Aᶜ := fun τ => by
    rw [mem_map_restrict_iff]
    simp only [Set.mem_compl_iff, not_not]
    rfl
  have h := isConnBelow_poly_deletion_set (Set.toFinite Aᶜ) hA hK hlk hL
  exact (IsConnBelow.homeomorph_iff (Nerve.relabelHomeomorph (K.restrict A)
    (Function.Embedding.subtype (· ∈ A))) n).2 h

/-- **Lemma 11.11** (p. 1857), the homology version of the same case, for complexes of any size: if
the links of the vertices outside of `A` and `K` itself are `(n - 2)`-acyclic over the ring `R`,
then so is the induced subcomplex on `A`. -/
theorem lemma_11_11_case_homology {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {R : Type*} [CommRing R] {A : Set ι} {n : ℕ}
    (hA : ∀ τ ∈ K, ∀ v ∈ τ, ∀ w ∈ τ, v ∉ A → w ∉ A → v = w)
    (hlk : ∀ x ∉ A, {x} ∈ K → IsAcyclicBelow R (link K {x}) n) (hK : IsAcyclicBelow R K n) :
    IsAcyclicBelow R (K.restrict A) n := by
  have hL : ∀ τ, τ ∈ (K.restrict A).map Subtype.val ↔ τ ∈ K ∧ ∀ v ∈ τ, v ∉ Aᶜ := fun τ => by
    rw [mem_map_restrict_iff]
    simp only [Set.mem_compl_iff, not_not]
    rfl
  obtain ⟨o⟩ := exists_linearOrder ι
  rw [← isAcyclicBelow_map_iff Subtype.val_injective]
  exact IsAcyclicBelow.deletion hL hA hK hlk

/-! ### Theorem 11.13 -/

section Restriction

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d m : ℕ} {A : Set ι}

theorem isPure_restrict (hK : K.IsPure d) (hm : 1 ≤ m)
    (hA : ∀ σ ∈ K, σ.card = d + 1 → (A ∩ σ : Set ι).ncard = m) : (K.restrict A).IsPure (m - 1) := by
  classical
  refine isPure_iff.2 fun σ hσ => ?_
  obtain ⟨ρ, hρ, hsub, hc⟩ := hK.exists_coface ((mem_restrict_iff_map K A σ).1 hσ)
  have hmap : (ρ.subtype (· ∈ A)).map (Function.Embedding.subtype (· ∈ A)) = ρ.filter (· ∈ A) :=
    subtype_map _
  have hcard : (ρ.subtype (· ∈ A)).card = m := by
    rw [← card_map (Function.Embedding.subtype (· ∈ A)), hmap, ← hA ρ hρ hc,
      ← Set.ncard_coe_finset, coe_filter]
    congr 1
    ext x
    exact and_comm
  refine ⟨ρ.subtype (· ∈ A), (mem_restrict_iff_map K A _).2 ?_, fun x hx => ?_, by omega⟩
  · rw [hmap]
    refine (K.isRelLowerSet_faces hρ).2 (filter_subset _ _) ?_
    rw [← card_pos, ← hmap, card_map]
    omega
  · exact mem_subtype.2 (hsub (mem_map_of_mem _ hx))

/-- **Theorem 11.13** (p. 1858) for shellable complexes: let `K` be a shellable complex of dimension
`d` and let `A` be a set of vertices such that `|A ∩ σ| = m ≥ 1` for every facet `σ`. Then the
induced subcomplex on `A` is shellable of dimension `m - 1`. -/
theorem theorem_11_13_shellable (hK : K.IsShellable d) (hm : 1 ≤ m)
    (hA : ∀ σ ∈ K, σ.card = d + 1 → (A ∩ σ : Set ι).ncard = m) :
    (K.restrict A).IsShellable (m - 1) := by
  obtain ⟨h₁, h₂⟩ := isShellable_iff_isNonpureShellable.1 hK
  refine isShellable_iff_isNonpureShellable.2 ⟨h₁.restrict ?_, isPure_restrict h₂ hm hA⟩
  have key : ∀ τ ∈ K, (∀ σ ∈ K, τ ⊆ σ → σ ⊆ τ) → (τ ∩ A : Set ι).ncard = m := by
    intro τ hτ hmax
    obtain ⟨ρ, hρ, hsub, hc⟩ := h₂.exists_coface hτ
    obtain rfl := subset_antisymm hsub (hmax ρ hρ hsub)
    rw [Set.inter_comm, hA τ hτ hc]
  exact fun τ hτ ρ hρ hτm hρm x _ _ _ => .inr (by rw [key τ hτ hτm, key ρ hρ hρm])

theorem outside_eq (hK : K.IsPure d)
    (hA : ∀ σ ∈ K, σ.card = d + 1 → (A ∩ σ : Set ι).ncard = d) :
    (∀ τ ∈ K, ∀ v ∈ τ, ∀ w ∈ τ, v ∈ Aᶜ → w ∈ Aᶜ → v = w) ∧
      ∀ τ ∈ K, ∃ ρ ∈ K, τ ⊆ ρ ∧ ρ.card = d + 1 ∧ ∃ w ∈ ρ, w ∈ Aᶜ := by
  classical
  have hf : ∀ ρ ∈ K, ρ.card = d + 1 → (ρ.filter (· ∉ A)).card = 1 := by
    intro ρ hρ hc
    have h₁ := card_filter_add_card_filter_not (s := ρ) (· ∈ A)
    have h₂ : (ρ.filter (· ∈ A)).card = d := by
      rw [← hA ρ hρ hc, ← Set.ncard_coe_finset, coe_filter]
      congr 1
      ext x
      exact and_comm
    omega
  refine ⟨fun τ hτ v hv w hw hvA hwA => ?_, fun τ hτ => ?_⟩
  · obtain ⟨ρ, hρ, hsub, hc⟩ := hK.exists_coface hτ
    exact card_le_one.1 (hf ρ hρ hc).le v (mem_filter.2 ⟨hsub hv, hvA⟩) w
      (mem_filter.2 ⟨hsub hw, hwA⟩)
  · obtain ⟨ρ, hρ, hsub, hc⟩ := hK.exists_coface hτ
    obtain ⟨w, hw⟩ := card_pos.1 ((hf ρ hρ hc).symm ▸ one_pos)
    exact ⟨ρ, hρ, hsub, hc, w, (mem_filter.1 hw).1, (mem_filter.1 hw).2⟩

/-- **Theorem 11.13** (p. 1858) for CM complexes, the case `m = d`: let `K` be a pure CM complex of
dimension `d` and let `A` be a set of vertices such that `|A ∩ σ| = d` for every facet `σ`. Then the
induced subcomplex on `A` is CM. -/
theorem theorem_11_13_cohenMacaulay_case [DecidableEq ι] {k : Type*} [CommRing k]
    (h : IsCohenMacaulay k K) (hK : K.IsPure d)
    (hA : ∀ σ ∈ K, σ.card = d + 1 → (A ∩ σ : Set ι).ncard = d) :
    IsCohenMacaulay k (K.restrict A) := by
  have hL : ∀ τ, τ ∈ (K.restrict A).map Subtype.val ↔ τ ∈ K ∧ ∀ v ∈ τ, v ∉ Aᶜ := fun τ => by
    rw [mem_map_restrict_iff]
    simp only [Set.mem_compl_iff, not_not]
    rfl
  rw [← isCohenMacaulay_map_iff Subtype.val_injective]
  obtain ⟨o⟩ := exists_linearOrder ι
  exact h.deletion hL (outside_eq hK hA).1 (outside_eq hK hA).2

/-- **Theorem 11.13** (p. 1858) for homotopy-CM complexes with finitely many vertices, the case
`m = d`. -/
theorem theorem_11_13_homotopyCohenMacaulay_case {ι : Type} [Finite ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {A : Set ι} (h : IsHomotopyCohenMacaulay K)
    (hK : K.IsPure d) (hA : ∀ σ ∈ K, σ.card = d + 1 → (A ∩ σ : Set ι).ncard = d) :
    IsHomotopyCohenMacaulay (K.restrict A) := by
  have hL : ∀ τ, τ ∈ (K.restrict A).map Subtype.val ↔ τ ∈ K ∧ ∀ v ∈ τ, v ∉ Aᶜ := fun τ => by
    rw [mem_map_restrict_iff]
    simp only [Set.mem_compl_iff, not_not]
    rfl
  rw [← isHomotopyCohenMacaulay_map_iff Subtype.val_injective]
  exact h.deletion hL (outside_eq hK hA).1 (outside_eq hK hA).2

end Restriction

/-! ### Completely balanced complexes -/

/-- **Before Theorem 11.14** (p. 1858), the definition: a pure complex `K` of dimension `d` is
**completely balanced** with the type map `t` if `t` is a map from the vertices to `{0, …, d}` whose
restriction to each facet is a bijection. -/
def CompletelyBalanced {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) (t : ι → ℕ) :
    Prop :=
  K.IsPure d ∧ ∀ σ ∈ K, σ.card = d + 1 → Set.BijOn t σ (Set.Iio (d + 1))

section Balanced

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ} {t : ι → ℕ}

theorem CompletelyBalanced.injOn (h : CompletelyBalanced K d t) :
    ∀ τ ∈ K, Set.InjOn t (τ : Set ι) := by
  intro τ hτ
  obtain ⟨ρ, hρ, hsub, hc⟩ := h.1.exists_coface hτ
  exact (h.2 ρ hρ hc).injOn.mono (coe_subset.2 hsub)

theorem CompletelyBalanced.exists_image_eq (h : CompletelyBalanced K d t) :
    ∀ τ ∈ K, ∃ ρ ∈ K, τ ⊆ ρ ∧ ρ.image t = range (d + 1) := by
  intro τ hτ
  obtain ⟨ρ, hρ, hsub, hc⟩ := h.1.exists_coface hτ
  refine ⟨ρ, hρ, hsub, coe_injective ?_⟩
  rw [coe_image, (h.2 ρ hρ hc).image_eq, coe_range]

/-- **Before Theorem 11.14** (p. 1858): the order complex of a pure poset is completely balanced;
the type map is the rank. -/
theorem section_11_poset_balanced {P : Type*} [PartialOrder P]
    (h : (orderComplex P).toPreAbstractSimplicialComplex.IsPure d) :
    CompletelyBalanced (orderComplex P).toPreAbstractSimplicialComplex d
      fun x => (Order.height x).toNat := by
  classical
  obtain ⟨-, h₁, h₂⟩ := toNat_height_of_isPure h
  have h₃ := (injOn_and_exists_image_eq_range h h₁ h₂).1
  refine ⟨h, fun σ hσ hc => ⟨fun x _ => Nat.lt_succ_of_le (h₂ x), h₃ σ hσ, ?_⟩⟩
  have h₄ : σ.image (fun x : P => (Order.height x).toNat) = range (d + 1) :=
    eq_of_subset_of_card_le
      (image_subset_iff.2 fun x _ => mem_range.2 (Nat.lt_succ_of_le (h₂ x)))
      (by rw [card_range, card_image_of_injOn (h₃ σ hσ), hc])
  intro j hj
  obtain ⟨x, hx, rfl⟩ := mem_image.1 (h₄ ▸ mem_range.2 hj)
  exact ⟨x, hx, rfl⟩

/-- **After Theorem 11.13** (p. 1858): the type-selected subcomplexes of a completely balanced CM
complex are CM. -/
theorem section_11_typeSelected [DecidableEq ι] {k : Type*} [CommRing k] (h : IsCohenMacaulay k K)
    (hK : CompletelyBalanced K d t) (J : Set ℕ) : IsCohenMacaulay k (K.restrict (t ⁻¹' J)) :=
  h.colorSelection hK.injOn hK.exists_image_eq J

/-- **After Theorem 11.13** (p. 1858), homotopy version for complexes with finitely many vertices:
the type-selected subcomplexes of a completely balanced homotopy-CM complex are homotopy-CM. -/
theorem section_11_typeSelected_homotopy {ι : Type} [Finite ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {t : ι → ℕ} (h : IsHomotopyCohenMacaulay K)
    (hK : CompletelyBalanced K d t) (J : Set ℕ) :
    IsHomotopyCohenMacaulay (K.restrict (t ⁻¹' J)) :=
  h.colorSelection hK.injOn hK.exists_image_eq J

/-- For nonempty `K` the type-selected subcomplex for a nonempty set `J` has a face with `|J|`
elements. -/
theorem CompletelyBalanced.exists_card_eq (hK : CompletelyBalanced K d t) (hne : K ≠ ⊥)
    {J : Finset ℕ} (hJ : J ⊆ range (d + 1)) (hJne : J.Nonempty) :
    ∃ τ ∈ K.restrict (t ⁻¹' J), τ.card = J.card := by
  classical
  obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hne
  obtain ⟨ρ, hρ, -, him⟩ := hK.exists_image_eq σ hσ
  have hmap : (ρ.subtype (· ∈ t ⁻¹' (J : Set ℕ))).map (Function.Embedding.subtype _) =
      ρ.filter (· ∈ t ⁻¹' (J : Set ℕ)) := subtype_map _
  have himJ : (ρ.filter (· ∈ t ⁻¹' (J : Set ℕ))).image t = J := by
    ext j
    simp only [mem_image, mem_filter, Set.mem_preimage, mem_coe]
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact hx
    · intro hj
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (him ▸ hJ hj)
      exact ⟨x, ⟨hx, hj⟩, rfl⟩
  have hcard : (ρ.filter (· ∈ t ⁻¹' (J : Set ℕ))).card = J.card := by
    rw [← card_image_of_injOn ((hK.injOn ρ hρ).mono (coe_subset.2 (filter_subset _ _))), himJ]
  refine ⟨ρ.subtype (· ∈ t ⁻¹' (J : Set ℕ)), (mem_restrict_iff_map K _ _).2 ?_, ?_⟩
  · rw [hmap]
    exact (K.isRelLowerSet_faces hρ).2 (filter_subset _ _) (card_pos.1 (hcard ▸ hJne.card_pos))
  · rw [← card_map (Function.Embedding.subtype _), hmap, hcard]

/-- **Theorem 11.14** (p. 1858), one implication: if the completely balanced complex `K` is CM, the
type-selected subcomplex for each set `J ⊆ {0, …, d}` is `(|J| - 2)`-acyclic. -/
theorem theorem_11_14_acyclic [DecidableEq ι] {k : Type*} [CommRing k] (h : IsCohenMacaulay k K)
    (hK : CompletelyBalanced K d t) (hne : K ≠ ⊥) {J : Finset ℕ} (hJ : J ⊆ range (d + 1)) :
    IsAcyclicBelow k (K.restrict (t ⁻¹' J)) J.card := by
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · exact isAcyclicBelow_zero
  obtain ⟨τ, hτ, hc⟩ := hK.exists_card_eq hne hJ hJne
  exact hc ▸ (section_11_typeSelected h hK J).isAcyclicBelow hτ

/-- **Theorem 11.14** (p. 1858), one implication, homotopy version for complexes with finitely many
vertices: if the completely balanced complex `K` is homotopy-CM, the type-selected subcomplex for
each nonempty set `J ⊆ {0, …, d}` is `(|J| - 2)`-connected. -/
theorem theorem_11_14_connected {ι : Type} [Finite ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {t : ι → ℕ} (h : IsHomotopyCohenMacaulay K)
    (hK : CompletelyBalanced K d t) (hne : K ≠ ⊥) {J : Finset ℕ} (hJ : J ⊆ range (d + 1))
    (hJne : J.Nonempty) : IsConnBelow (J.card - 1) (Nerve.Poly (K.restrict (t ⁻¹' J))) := by
  obtain ⟨τ, hτ, hc⟩ := hK.exists_card_eq hne hJ hJne
  exact hc ▸ (section_11_typeSelected_homotopy h hK J).isConnBelowDim τ hτ

end Balanced

end TopologicalMethods
