module

public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton
public import TopComb.CohenMacaulay.Homology
public import TopComb.Connectivity.Skeleton

/-!
# Cohen–Macaulay complexes

Let `K` be a simplicial complex and `R` a commutative ring. The complex `K` is *Cohen–Macaulay over
`R`* if for every face `σ` of `K`, including the empty face, the reduced homology groups
`H̃_i(link K σ; R)` vanish for all `i < dim (link K σ)`. It is *homotopy Cohen–Macaulay* if every
such link is `(dim (link K σ) - 1)`-connected.

The complexes are precomplexes (`PreAbstractSimplicialComplex`) on a set of vertices `ι`, and
`augFaces K` is the set of the faces together with `∅`. The definitions do not mention the
dimension: `i < dim L` means that `L` has a face `τ` with more than `i + 1` vertices. So they make
sense for complexes that are not pure and for complexes of infinite dimension.

* `TopComb.IsCohenMacaulay R K`, `TopComb.IsHomotopyCohenMacaulay K`: the definitions.
* `TopComb.IsHomotopyCohenMacaulay.isCohenMacaulay`: **homotopy Cohen–Macaulay complexes are
  Cohen–Macaulay over every commutative ring**.
* `TopComb.IsCohenMacaulay.ringHom`: change of the coefficients; in particular a complex that is
  Cohen–Macaulay over `ℤ` is Cohen–Macaulay over every commutative ring.
* `TopComb.IsCohenMacaulay.link`, `TopComb.IsCohenMacaulay.skeleton` and the same for homotopy
  Cohen–Macaulay complexes: links and skeleta.
* `TopComb.isCohenMacaulay_map_iff`, `TopComb.isHomotopyCohenMacaulay_map_iff`: injective maps of
  the vertices.
* `TopComb.isCohenMacaulay_iff_of_isPure`, `TopComb.isHomotopyCohenMacaulay_iff_of_isPure`: for a
  pure complex of dimension `d`, the conditions with the number `d - |σ|`.

## References

* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28
  (1978), 101–128.
* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226.
-/

@[expose] public section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex TopologicalSpace
  PreAbstractSimplicialComplex

namespace TopComb

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]
  {K L : PreAbstractSimplicialComplex ι} {σ τ : Finset ι}

/-! ### Faces of links -/

theorem mem_link_iff_of_nonempty (hτ : τ.Nonempty) :
    τ ∈ link K σ ↔ Disjoint τ σ ∧ τ ∪ σ ∈ K := by
  rw [mem_link_nonempty]
  exact and_iff_right hτ

theorem mem_augFaces_link (hσ : σ ∈ augFaces K) :
    τ ∈ augFaces (link K σ) ↔ Disjoint τ σ ∧ τ ∪ σ ∈ augFaces K := by
  rcases τ.eq_empty_or_nonempty with rfl | hτ
  · simpa [empty_mem_augFaces] using hσ
  · rw [mem_augFaces_of_nonempty hτ, mem_link_iff_of_nonempty hτ,
      mem_augFaces_of_nonempty (hτ.mono subset_union_left)]

/-- Outside the complex the links are empty. -/
theorem link_eq_bot_of_notMem_augFaces (hσ : σ ∉ augFaces K) : link K σ = ⊥ := by
  rw [mem_augFaces, not_or] at hσ
  exact link_eq_bot_of_notMem (nonempty_iff_ne_empty.2 hσ.1) hσ.2

omit [DecidableEq ι] in
theorem notMem_bot : τ ∉ (⊥ : PreAbstractSimplicialComplex ι) := fun h => h

omit [DecidableEq ι] in
theorem exists_mem_of_ne_bot (h : K ≠ ⊥) : ∃ s, s ∈ K := by
  by_contra! H
  exact h (SetLike.ext fun s => iff_of_false (H s) notMem_bot)

/-! ### The definitions -/

omit [DecidableEq ι] in
variable (R K) in
/-- The reduced homology of `K` with coefficients in `R` vanishes in all degrees below the dimension
of `K`: if `K` has a face with `n` vertices, then `H̃_i(K; R) = 0` for all `i < n - 1`. -/
def IsAcyclicBelowDim : Prop := ∀ τ ∈ K, IsAcyclicBelow R K τ.card

omit [DecidableEq ι] in
variable (K) in
/-- The space of `K` is `(d - 1)`-connected, where `d` is the dimension of `K`: if `K` has a face
with `n` vertices, then it is `(n - 2)`-connected. -/
def IsConnBelowDim : Prop := ∀ τ ∈ K, IsConnBelow (τ.card - 1) (Nerve.Poly K)

variable (R K) in
/-- A complex `K` is **Cohen–Macaulay over `R`** if for every face `σ` of `K`, including the empty
face, the reduced homology of the link of `σ` with coefficients in `R` vanishes in all degrees below
the dimension of the link: if the link has a face with `n` vertices, then `H̃_i(link K σ; R) = 0` for
all `i < n - 1`. -/
def IsCohenMacaulay : Prop :=
  ∀ σ ∈ augFaces K, IsAcyclicBelowDim R (link K σ)

variable (K) in
/-- A complex `K` is **homotopy Cohen–Macaulay** if for every face `σ` of `K`, including the empty
face, the link of `σ` is `(d - 1)`-connected, where `d` is the dimension of the link: if the link
has a face with `n` vertices, it is `(n - 2)`-connected. -/
def IsHomotopyCohenMacaulay : Prop :=
  ∀ σ ∈ augFaces K, IsConnBelowDim (link K σ)

omit [DecidableEq ι] in
/-- If the space of `K` is highly connected up to its dimension, the homology of `K` vanishes below
its dimension. -/
theorem IsConnBelowDim.isAcyclicBelowDim [Small.{0} ι] (h : IsConnBelowDim K) :
    IsAcyclicBelowDim R K := fun τ hτ => by
  have h' := isAcyclicBelow_of_isConnBelow (R := R) (h τ hτ)
  rwa [Nat.sub_add_cancel (card_pos.2 (K.isRelLowerSet_faces hτ).1)] at h'

/-- **Homotopy Cohen–Macaulay complexes are Cohen–Macaulay** over every commutative ring. The vertex
set may be any set that is small, for instance finite or countable, or in `Type`. -/
theorem IsHomotopyCohenMacaulay.isCohenMacaulay [Small.{0} ι] (h : IsHomotopyCohenMacaulay K) :
    IsCohenMacaulay R K := fun σ hσ => (h σ hσ).isAcyclicBelowDim

/-- Change of the coefficients along a ring homomorphism. -/
theorem IsCohenMacaulay.ringHom {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (h : IsCohenMacaulay A K) : IsCohenMacaulay B K :=
  fun σ hσ τ hτ => (h σ hσ τ hτ).ringHom φ

/-- A complex that is Cohen–Macaulay over `ℤ` is Cohen–Macaulay over every commutative ring. -/
theorem IsCohenMacaulay.of_int (h : IsCohenMacaulay ℤ K) : IsCohenMacaulay R K :=
  h.ringHom (Int.castRingHom R)

theorem isCohenMacaulay_bot : IsCohenMacaulay R (⊥ : PreAbstractSimplicialComplex ι) :=
  fun _ _ _ hτ => (notMem_bot (mem_link.1 hτ).1).elim

theorem isHomotopyCohenMacaulay_bot :
    IsHomotopyCohenMacaulay (⊥ : PreAbstractSimplicialComplex ι) :=
  fun _ _ _ hτ => (notMem_bot (mem_link.1 hτ).1).elim

/-- Over the zero ring, every complex is Cohen–Macaulay. -/
theorem isCohenMacaulay_of_subsingleton [Subsingleton R] : IsCohenMacaulay R K :=
  fun _ _ _ _ _ _ _ _ _ _ => ⟨0, SetChain.supp_zero R _ _, Subsingleton.elim _ _⟩

/-- The reduced homology of a Cohen–Macaulay complex vanishes below its dimension. -/
theorem IsCohenMacaulay.isAcyclicBelowDim (h : IsCohenMacaulay R K) : IsAcyclicBelowDim R K := by
  simpa only [link_empty] using h ∅ empty_mem_augFaces

theorem IsCohenMacaulay.isAcyclicBelow (h : IsCohenMacaulay R K) (hτ : τ ∈ K) :
    IsAcyclicBelow R K τ.card := h.isAcyclicBelowDim τ hτ

/-- A homotopy Cohen–Macaulay complex of dimension `d` is `(d - 1)`-connected. -/
theorem IsHomotopyCohenMacaulay.isConnBelowDim (h : IsHomotopyCohenMacaulay K) :
    IsConnBelowDim K := by
  have h' := h ∅ empty_mem_augFaces
  rwa [link_empty] at h'

theorem IsHomotopyCohenMacaulay.isConnBelow (h : IsHomotopyCohenMacaulay K) (hτ : τ ∈ K) :
    IsConnBelow (τ.card - 1) (Nerve.Poly K) := h.isConnBelowDim τ hτ

/-! ### Links -/

theorem union_mem_augFaces_of_mem_link (hσ : σ ∈ augFaces K) (hτ : τ ∈ augFaces (link K σ)) :
    σ ∪ τ ∈ augFaces K := by
  rw [union_comm]
  exact ((mem_augFaces_link hσ).1 hτ).2

/-- **Links of Cohen–Macaulay complexes are Cohen–Macaulay.** -/
theorem IsCohenMacaulay.link (h : IsCohenMacaulay R K) (σ : Finset ι) :
    IsCohenMacaulay R (link K σ) := by
  by_cases hσ : σ ∈ augFaces K
  · intro τ hτ ρ hρ
    rw [link_link ((mem_augFaces_link hσ).1 hτ).1.symm] at hρ ⊢
    exact h _ (union_mem_augFaces_of_mem_link hσ hτ) ρ hρ
  · rw [link_eq_bot_of_notMem_augFaces hσ]
    exact isCohenMacaulay_bot

/-- **Links of homotopy Cohen–Macaulay complexes are homotopy Cohen–Macaulay.** -/
theorem IsHomotopyCohenMacaulay.link (h : IsHomotopyCohenMacaulay K) (σ : Finset ι) :
    IsHomotopyCohenMacaulay (link K σ) := by
  by_cases hσ : σ ∈ augFaces K
  · intro τ hτ ρ hρ
    rw [link_link ((mem_augFaces_link hσ).1 hτ).1.symm] at hρ ⊢
    exact h _ (union_mem_augFaces_of_mem_link hσ hτ) ρ hρ
  · rw [link_eq_bot_of_notMem_augFaces hσ]
    exact isHomotopyCohenMacaulay_bot

/-- A complex is Cohen–Macaulay if and only if its homology vanishes below its dimension and the
links of its vertices are Cohen–Macaulay. -/
theorem isCohenMacaulay_iff_link_singleton : IsCohenMacaulay R K ↔
    IsAcyclicBelowDim R K ∧ ∀ v, {v} ∈ K → IsCohenMacaulay R (link K {v}) := by
  refine ⟨fun h => ⟨h.isAcyclicBelowDim, fun v _ => h.link _⟩, fun ⟨h, h'⟩ σ hσ τ hτ => ?_⟩
  rcases σ.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · rw [link_empty] at hτ ⊢
    exact h τ hτ
  · have hσK := (mem_augFaces_of_nonempty ⟨v, hv⟩).1 hσ
    have hdis : Disjoint {v} (σ.erase v) := by simp
    have he : link (link K {v}) (σ.erase v) = link K σ := by
      rw [link_link hdis, singleton_union, insert_erase hv]
    rw [← he] at hτ ⊢
    refine h' v (singleton_mem_of_mem hσK hv) _ ?_ τ hτ
    refine (mem_augFaces_link (.inr (singleton_mem_of_mem hσK hv))).2 ⟨hdis.symm, ?_⟩
    rwa [union_comm, singleton_union, insert_erase hv]

/-- A complex is homotopy Cohen–Macaulay if and only if it is highly connected and the links of its
vertices are homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_iff_link_singleton : IsHomotopyCohenMacaulay K ↔
    IsConnBelowDim K ∧
    ∀ v, {v} ∈ K → IsHomotopyCohenMacaulay (link K {v}) := by
  refine ⟨fun h => ⟨h.isConnBelowDim, fun v _ => h.link _⟩, fun ⟨h, h'⟩ σ hσ τ hτ => ?_⟩
  rcases σ.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · rw [link_empty] at hτ ⊢
    exact h τ hτ
  · have hσK := (mem_augFaces_of_nonempty ⟨v, hv⟩).1 hσ
    have hdis : Disjoint {v} (σ.erase v) := by simp
    have he : link (link K {v}) (σ.erase v) = link K σ := by
      rw [link_link hdis, singleton_union, insert_erase hv]
    rw [← he] at hτ ⊢
    refine h' v (singleton_mem_of_mem hσK hv) _ ?_ τ hτ
    refine (mem_augFaces_link (.inr (singleton_mem_of_mem hσK hv))).2 ⟨hdis.symm, ?_⟩
    rwa [union_comm, singleton_union, insert_erase hv]

/-! ### Injective maps of the vertices -/

omit [DecidableEq ι] in
theorem mem_augFaces_map_iff {κ : Type*} [DecidableEq κ] {f : ι → κ} {t : Finset κ} :
    t ∈ augFaces (K.map f) ↔ ∃ s ∈ augFaces K, s.image f = t := by
  rw [mem_augFaces, mem_map_iff]
  constructor
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨∅, empty_mem_augFaces, image_empty _⟩
    · exact ⟨s, .inr hs, rfl⟩
  · rintro ⟨s, rfl | hs, rfl⟩
    · exact .inl (image_empty _)
    · exact .inr ⟨s, hs, rfl⟩

omit [DecidableEq ι] in
theorem isAcyclicBelowDim_map_iff {κ : Type*} [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) : IsAcyclicBelowDim R (K.map f) ↔ IsAcyclicBelowDim R K := by
  constructor
  · intro h τ hτ
    have h' := h (τ.image f) (mem_map_iff.2 ⟨τ, hτ, rfl⟩)
    rwa [isAcyclicBelow_map_iff hf, card_image_of_injective _ hf] at h'
  · intro h τ hτ
    obtain ⟨τ, hτ', rfl⟩ := mem_map_iff.1 hτ
    rw [isAcyclicBelow_map_iff hf, card_image_of_injective _ hf]
    exact h τ hτ'

omit [DecidableEq ι] in
theorem isConnBelowDim_map_iff {κ : Type*} [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) : IsConnBelowDim (K.map f) ↔ IsConnBelowDim K := by
  have key : ∀ m : ℕ, IsConnBelow m (Nerve.Poly K) ↔ IsConnBelow m (Nerve.Poly (K.map f)) :=
    IsConnBelow.homeomorph_iff (Nerve.relabelHomeomorph K ⟨f, hf⟩)
  constructor
  · intro h τ hτ
    have h' := h (τ.image f) (mem_map_iff.2 ⟨τ, hτ, rfl⟩)
    rwa [← key, card_image_of_injective _ hf] at h'
  · intro h τ hτ
    obtain ⟨τ, hτ', rfl⟩ := mem_map_iff.1 hτ
    rw [← key, card_image_of_injective _ hf]
    exact h τ hτ'

/-- The Cohen–Macaulay property does not change under injective maps of the vertices. -/
theorem isCohenMacaulay_map_iff {κ : Type*} [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) : IsCohenMacaulay R (K.map f) ↔ IsCohenMacaulay R K := by
  constructor
  · intro h σ hσ
    have h' := h (σ.image f) (mem_augFaces_map_iff.2 ⟨σ, hσ, rfl⟩)
    rwa [← map_link f hf, isAcyclicBelowDim_map_iff hf] at h'
  · intro h σ hσ
    obtain ⟨σ, hσ', rfl⟩ := mem_augFaces_map_iff.1 hσ
    rw [← map_link f hf, isAcyclicBelowDim_map_iff hf]
    exact h σ hσ'

/-- The homotopy Cohen–Macaulay property does not change under injective maps of the vertices. -/
theorem isHomotopyCohenMacaulay_map_iff {κ : Type*} [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) :
    IsHomotopyCohenMacaulay (K.map f) ↔ IsHomotopyCohenMacaulay K := by
  constructor
  · intro h σ hσ
    have h' := h (σ.image f) (mem_augFaces_map_iff.2 ⟨σ, hσ, rfl⟩)
    rwa [← map_link f hf, isConnBelowDim_map_iff hf] at h'
  · intro h σ hσ
    obtain ⟨σ, hσ', rfl⟩ := mem_augFaces_map_iff.1 hσ
    rw [← map_link f hf, isConnBelowDim_map_iff hf]
    exact h σ hσ'

/-! ### Skeleta -/

omit [DecidableEq ι] in
/-- The space of a complex is `(m - 1)`-connected if and only if the space of its `m`-skeleton is
`(m - 1)`-connected. -/
theorem isConnBelow_poly_iff_skeleton (K : PreAbstractSimplicialComplex ι) (m : ℕ) :
    IsConnBelow m (Nerve.Poly K) ↔ IsConnBelow m (Nerve.Poly (K.skeleton m)) := by
  classical
  have h : ((PreCx.toCx K).skeleton m).toPreAbstractSimplicialComplex.map
      (Function.Embedding.subtype _) = K.skeleton m := by
    ext s
    change s ∈ (_ : PreAbstractSimplicialComplex ι) ↔ s ∈ K.skeleton m
    rw [mem_map_iff, mem_skeleton]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hs, hs'⟩ := mem_skeleton.1 hs
      rw [← map_eq_image, card_map]
      exact ⟨hs, hs'⟩
    · rintro ⟨hs, hs'⟩
      rw [← PreCx.toCx_map K, mem_map_iff] at hs
      obtain ⟨s, hs, rfl⟩ := hs
      rw [← map_eq_image, card_map] at hs'
      exact ⟨s, mem_skeleton.2 ⟨hs, hs'⟩, rfl⟩
  rw [← IsConnBelow.homeomorph_iff (PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K)),
    isConnBelow_realization_iff_skeleton,
    IsConnBelow.homeomorph_iff (Nerve.realizationHomeomorph _),
    IsConnBelow.homeomorph_iff (Nerve.relabelHomeomorph _ (Function.Embedding.subtype _)), h]

omit [DecidableEq ι] in
/-- Whether a complex is `(m - 1)`-connected depends only on the faces with at most `m + 1`
vertices. -/
theorem isConnBelow_poly_congr {m : ℕ} (h : ∀ s : Finset ι, s.card ≤ m + 1 → (s ∈ K ↔ s ∈ L)) :
    IsConnBelow m (Nerve.Poly K) ↔ IsConnBelow m (Nerve.Poly L) := by
  have : K.skeleton m = L.skeleton m := SetLike.ext fun s => by
    rw [mem_skeleton, mem_skeleton]
    exact and_congr_left (h s)
  rw [isConnBelow_poly_iff_skeleton, this, ← isConnBelow_poly_iff_skeleton]

theorem mem_link_skeleton_iff {n : ℕ} :
    τ ∈ link (K.skeleton n) σ ↔ τ ∈ link K σ ∧ τ.card + σ.card ≤ n + 1 := by
  rw [mem_link_nonempty, mem_link_nonempty, mem_skeleton]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨h₁, h₂, h₃⟩, by rwa [← card_union_of_disjoint h₂]⟩
  · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
    exact ⟨h₁, h₂, h₃, by rwa [card_union_of_disjoint h₂]⟩

omit [DecidableEq ι] in
theorem augFaces_skeleton_subset {n : ℕ} : augFaces (K.skeleton n) ⊆ augFaces K :=
  augFaces_mono (skeleton_le K n)

/-- **Skeleta of Cohen–Macaulay complexes are Cohen–Macaulay.** -/
theorem IsCohenMacaulay.skeleton (h : IsCohenMacaulay R K) (n : ℕ) :
    IsCohenMacaulay R (K.skeleton n) := by
  intro σ hσ τ hτ
  obtain ⟨hτ, hn⟩ := mem_link_skeleton_iff.1 hτ
  refine (isAcyclicBelow_congr fun s hs => ?_).2 (h σ (augFaces_skeleton_subset hσ) τ hτ)
  rw [mem_link_skeleton_iff, and_iff_left (by omega)]

/-- **Skeleta of homotopy Cohen–Macaulay complexes are homotopy Cohen–Macaulay.** -/
theorem IsHomotopyCohenMacaulay.skeleton (h : IsHomotopyCohenMacaulay K) (n : ℕ) :
    IsHomotopyCohenMacaulay (K.skeleton n) := by
  intro σ hσ τ hτ
  have hpos := card_pos.2 (((K.skeleton n).link σ).isRelLowerSet_faces hτ).1
  obtain ⟨hτ, hn⟩ := mem_link_skeleton_iff.1 hτ
  refine (isConnBelow_poly_congr fun s hs => ?_).2 (h σ (augFaces_skeleton_subset hσ) τ hτ)
  rw [mem_link_skeleton_iff, and_iff_left (by omega)]

/-! ### Pure complexes -/

/-- In a pure complex of dimension `d`, the link of a face `σ` with at most `d` vertices has a face
with `d + 1 - |σ|` vertices. -/
theorem exists_mem_link_card_eq {d : ℕ} (hK : IsPure K d) (hne : K ≠ ⊥) (hσ : σ ∈ augFaces K)
    (hσd : σ.card ≤ d) : ∃ τ ∈ link K σ, τ.card = d + 1 - σ.card := by
  obtain ⟨ρ, hρ, hσρ, hρd⟩ : ∃ ρ ∈ K, σ ⊆ ρ ∧ ρ.card = d + 1 := by
    rcases hσ with rfl | hσ
    · obtain ⟨ρ, hρ⟩ := exists_mem_of_ne_bot hne
      obtain ⟨τ, hτ, -, hτd⟩ := isPure_iff.1 hK ρ hρ
      exact ⟨τ, hτ, empty_subset _, hτd⟩
    · exact isPure_iff.1 hK σ hσ
  refine ⟨ρ \ σ, (mem_link_iff_of_nonempty ?_).2 ⟨sdiff_disjoint, ?_⟩, ?_⟩
  · rw [← card_pos, card_sdiff_of_subset hσρ]
    omega
  · rwa [sdiff_union_of_subset hσρ]
  · rw [card_sdiff_of_subset hσρ, hρd]

theorem card_le_of_mem_link {d : ℕ} (hK : IsPure K d) (hτ : τ ∈ link K σ) :
    τ.card + σ.card ≤ d + 1 := by
  obtain ⟨-, h, h'⟩ := mem_link.1 hτ
  rw [← card_union_of_disjoint h]
  exact hK.card_le h'

/-- A pure complex `K` of dimension `d` is Cohen–Macaulay over `R` if and only if
`H̃_i(link K σ; R) = 0` for every face `σ`, including the empty face, and every `i < d - |σ|`. -/
theorem isCohenMacaulay_iff_of_isPure {d : ℕ} (hK : IsPure K d) (hne : K ≠ ⊥) :
    IsCohenMacaulay R K ↔ ∀ σ ∈ augFaces K, IsAcyclicBelow R (link K σ) (d + 1 - σ.card) := by
  constructor
  · intro h σ hσ
    rcases le_or_gt σ.card d with hd | hd
    · obtain ⟨τ, hτ, hτd⟩ := exists_mem_link_card_eq hK hne hσ hd
      exact hτd ▸ h σ hσ τ hτ
    · rw [Nat.sub_eq_zero_of_le hd]
      exact isAcyclicBelow_zero
  · intro h σ hσ τ hτ
    exact (h σ hσ).mono (by have := card_le_of_mem_link hK hτ; omega)

/-- A pure complex `K` of dimension `d` is homotopy Cohen–Macaulay if and only if for every face
`σ` with at most `d` vertices, including the empty face, the link of `σ` is
`(d - |σ| - 1)`-connected. -/
theorem isHomotopyCohenMacaulay_iff_of_isPure {d : ℕ} (hK : IsPure K d) (hne : K ≠ ⊥) :
    IsHomotopyCohenMacaulay K ↔
      ∀ σ ∈ augFaces K, σ.card ≤ d → IsConnBelow (d - σ.card) (Nerve.Poly (link K σ)) := by
  constructor
  · intro h σ hσ hd
    obtain ⟨τ, hτ, hτd⟩ := exists_mem_link_card_eq hK hne hσ hd
    have := h σ hσ τ hτ
    rwa [show τ.card - 1 = d - σ.card by omega] at this
  · intro h σ hσ τ hτ
    have h₁ := card_le_of_mem_link hK hτ
    have h₂ := card_pos.2 ((K.link σ).isRelLowerSet_faces hτ).1
    exact (h σ hσ (by omega)).mono (by omega)

end TopComb
