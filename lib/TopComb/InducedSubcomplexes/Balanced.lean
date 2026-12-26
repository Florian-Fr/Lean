module

public import TopComb.ComplexClasses.ConnectedLinks
public import TopComb.InducedSubcomplexes.CohenMacaulay
public import TopComb.SimplicialTopology.HomologyAndConnectivity

/-!
# Balanced complexes and their color-selected subcomplexes

Let `K` be a simplicial complex whose vertices are colored with a finite set `C` of colors such that
every maximal face has exactly one vertex of each color. For `J ⊆ C` let `K_J` be the subcomplex
that is induced on the vertices with colors in `J`. The Cohen–Macaulay property of `K` is determined
by the homology of the subcomplexes `K_J`.

* `TopComb.InducedSubcomplexes.IsColorBalanced K t C`: the coloring `t` is injective on every face,
  and every face is contained in a face with all colors in `C`.
* `TopComb.InducedSubcomplexes.isCohenMacaulay_iff_colorSelected`: `K` is Cohen–Macaulay over `R` if
  and only if `H̃_i(K_J; R) = 0` for all `J ⊆ C` and `i < |J| - 1`.
* `TopComb.InducedSubcomplexes.isHomotopyCohenMacaulay_iff_colorSelected`: `K` is homotopy
  Cohen–Macaulay if and only if `K_J` is `(|J| - 2)`-connected for all nonempty `J ⊆ C` and the
  links of nonempty faces that have dimension at least two are simply connected.
* `TopComb.InducedSubcomplexes.isHomotopyCohenMacaulay_iff_colorSelected_of_card_le_three`: for at
  most three colors the condition on the links is not needed.

For four colors the condition on the links cannot be omitted, see
`TopComb.InducedSubcomplexes.BalancedExample`.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Theorem 11.14.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.Nerve
  TopComb.SetChain TopComb.Leray TopologicalSpace

namespace TopComb.InducedSubcomplexes

section Defs

variable {ι κ : Type*} [DecidableEq κ]

/-- The coloring `t` of the vertices is injective on every face of `K`, and every face is contained
in a face whose vertices have all the colors in `C`. For a pure complex of dimension `|C| - 1` this
means that `t` restricts to a bijection between the vertices of each facet and `C`. -/
structure IsColorBalanced (K : PreAbstractSimplicialComplex ι) (t : ι → κ)
    (C : Finset κ) : Prop where
  injOn : ∀ σ ∈ K, Set.InjOn t (σ : Set ι)
  exists_image_eq : ∀ σ ∈ K, ∃ ρ ∈ K, σ ⊆ ρ ∧ ρ.image t = C

variable {K : PreAbstractSimplicialComplex ι} {t : ι → κ} {C : Finset κ}

theorem IsColorBalanced.mem_color (h : IsColorBalanced K t C) {σ : Finset ι} (hσ : σ ∈ K) {v : ι}
    (hv : v ∈ σ) : t v ∈ C := by
  obtain ⟨ρ, -, hsub, rfl⟩ := h.exists_image_eq σ hσ
  exact mem_image_of_mem t (hsub hv)

theorem IsColorBalanced.card_le (h : IsColorBalanced K t C) : ∀ σ ∈ K, σ.card ≤ C.card :=
  fun σ hσ => by
    rw [← card_image_of_injOn (h.injOn σ hσ)]
    exact card_le_card (image_subset_iff.2 fun v hv => h.mem_color hσ hv)

/-- A balanced complex with `d + 1` colors is pure of dimension `d`. -/
theorem IsColorBalanced.isPure (h : IsColorBalanced K t C) {d : ℕ} (hC : C.card = d + 1) :
    K.IsPure d := isPure_iff.2 fun σ hσ => by
  obtain ⟨ρ, hρ, hsub, hρC⟩ := h.exists_image_eq σ hσ
  exact ⟨ρ, hρ, hsub, by rw [← hC, ← hρC, card_image_of_injOn (h.injOn ρ hρ)]⟩

/-- The facets of a balanced complex have `|J|` vertices with colors in `J`. -/
theorem IsColorBalanced.hasUniformTrace (h : IsColorBalanced K t C) {J : Finset κ} (hJ : J ⊆ C) :
    HasUniformTrace K (t ⁻¹' J) J.card := by
  classical
  have key : ∀ ρ ∈ K, ρ.image t = C → (ρ.filter (· ∈ t ⁻¹' (J : Set κ))).card = J.card := by
    intro ρ hρ hC
    rw [← card_image_of_injOn ((h.injOn ρ hρ).mono (coe_subset.2 (filter_subset _ _)))]
    congr 1
    ext c
    simp only [mem_image, mem_filter, Set.mem_preimage, mem_coe]
    constructor
    · rintro ⟨v, ⟨-, hv⟩, rfl⟩
      exact hv
    · intro hc
      obtain ⟨v, hv, rfl⟩ := mem_image.1 (hC ▸ hJ hc)
      exact ⟨v, ⟨hv, hc⟩, rfl⟩
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
  · obtain ⟨ρ, hρ, hsub, hC⟩ := h.exists_image_eq σ hσ
    exact (card_le_card (filter_subset_filter _ hsub)).trans (key ρ hρ hC).le
  · obtain ⟨ρ, hρ, hsub, hC⟩ := h.exists_image_eq σ hσ
    exact ⟨ρ, hρ, hsub, key ρ hρ hC⟩

theorem IsColorBalanced.fullSub_eq (h : IsColorBalanced K t C) : fullSub K (t ⁻¹' C) = K :=
  le_antisymm (fun _ hσ => hσ.1) fun _ hσ => ⟨hσ, fun _ hv => h.mem_color hσ hv⟩

/-- For a nonempty set `J` of colors, the color-selected subcomplex of a nonempty balanced complex
has a face with `|J|` vertices. -/
theorem IsColorBalanced.exists_mem_fullSub (h : IsColorBalanced K t C) (hne : K ≠ ⊥) {J : Finset κ}
    (hJ : J ⊆ C) (hJne : J.Nonempty) : ∃ τ ∈ fullSub K (t ⁻¹' J), τ.card = J.card := by
  classical
  obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hne
  obtain ⟨ρ, hρ, -, hc⟩ := (h.hasUniformTrace hJ).2 σ hσ
  refine ⟨_, ⟨(K.isRelLowerSet_faces hρ).2 (filter_subset _ _) (card_pos.1 ?_),
    fun v hv => (mem_filter.1 (mem_coe.1 hv)).2⟩, hc⟩
  exact hc ▸ hJne.card_pos

variable [DecidableEq ι]

/-- The link of a face of a balanced complex is balanced for the remaining colors. -/
theorem IsColorBalanced.link (h : IsColorBalanced K t C) (σ : Finset ι) :
    IsColorBalanced (link K σ) t (C \ σ.image t) := by
  refine ⟨fun τ hτ => (h.injOn _ (mem_link_nonempty.1 hτ).2.2).mono
    (coe_subset.2 subset_union_left), fun τ hτ => ?_⟩
  obtain ⟨hτne, hd, hτK⟩ := mem_link_nonempty.1 hτ
  obtain ⟨ρ, hρ, hsub, hC⟩ := h.exists_image_eq _ hτK
  have hτρ : τ ⊆ ρ \ σ := fun v hv => mem_sdiff.2 ⟨hsub (mem_union_left _ hv),
    disjoint_left.1 hd hv⟩
  have hσρ : σ ⊆ ρ := subset_union_right.trans hsub
  refine ⟨ρ \ σ, mem_link_nonempty.2 ⟨hτne.mono hτρ, sdiff_disjoint, ?_⟩, hτρ, ?_⟩
  · rwa [sdiff_union_of_subset hσρ]
  · rw [← hC]
    ext c
    simp only [mem_image, mem_sdiff, not_exists, not_and]
    constructor
    · rintro ⟨v, ⟨hv, hvσ⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, fun w hw hwv => hvσ (h.injOn ρ hρ (hσρ hw) hv hwv ▸ hw)⟩
    · rintro ⟨⟨v, hv, rfl⟩, hc⟩
      exact ⟨v, ⟨hv, fun hvσ => hc v hvσ rfl⟩, rfl⟩

end Defs

section Homology

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {R : Type*} [CommRing R]
  {K : PreAbstractSimplicialComplex ι} {t : ι → κ} {C : Finset κ}

omit [DecidableEq κ] in
/-- **The links in the color-selected subcomplexes.** Let the coloring `t` be injective on the faces
of `K`, let `x` be a vertex, and let `J` be a set of colors that does not contain the color `c` of
`x`. If the reduced homology of `K_J` vanishes in the degrees below `m - 1` and that of
`K_{J ∪ {c}}` in the degrees below `m`, then the reduced homology of `(link x)_J` vanishes in the
degrees below `m - 1`. -/
theorem isAcyclicBelow_fullSub_link (ht : ∀ σ ∈ K, Set.InjOn t (σ : Set ι)) {x : ι} (hx : {x} ∈ K)
    {J : Set κ} (hxJ : t x ∉ J) {m : ℕ} (h : IsAcyclicBelow R (fullSub K (t ⁻¹' J)) m)
    (h' : IsAcyclicBelow R (fullSub K (t ⁻¹' insert (t x) J)) (m + 1)) :
    IsAcyclicBelow R (fullSub (link K {x}) (t ⁻¹' J)) m := by
  intro o j hj
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› o.toDecidableEq
  have hlk : vertexLink (augFaces (fullSub K (t ⁻¹' insert (t x) J))) x =
      augFaces (fullSub (link K {x}) (t ⁻¹' J)) := by
    ext s
    rw [mem_vertexLink, mem_augFaces_fullSub, mem_augFaces_fullSub,
      mem_augFaces_link (σ := {x}) (.inr hx), disjoint_singleton_right, union_comm,
      singleton_union, and_assoc]
    refine and_congr_right fun hxs => and_congr_right fun hs => ⟨fun hv v hvs => ?_,
      fun hv v hvs => ?_⟩
    · refine (hv v (mem_insert_of_mem hvs)).resolve_left fun hvx => hxs ?_
      have hs' := (mem_augFaces_of_nonempty (insert_nonempty x s)).1 hs
      exact ht _ hs' (mem_coe.2 (mem_insert_of_mem hvs)) (mem_coe.2 (mem_insert_self x s)) hvx ▸ hvs
    · rcases mem_insert.1 hvs with rfl | hvs
      · exact .inl rfl
      · exact .inr (hv v hvs)
  have hdel : augFaces (fullSub K (t ⁻¹' J)) ⊆
      vertexDeletion (augFaces (fullSub K (t ⁻¹' insert (t x) J))) x := fun s hs => by
    rw [mem_augFaces_fullSub] at hs
    exact ⟨mem_augFaces_fullSub.2 ⟨hs.1, fun v hv => .inr (hs.2 v hv)⟩, fun hxs =>
      hxJ (hs.2 x hxs)⟩
  have hsub : augFaces (fullSub (link K {x}) (t ⁻¹' J)) ⊆ augFaces (fullSub K (t ⁻¹' J)) :=
    fun s hs => by
      rw [mem_augFaces_fullSub, mem_augFaces_link (.inr hx)] at hs
      exact mem_augFaces_fullSub.2 ⟨augFaces_down _ hs.1.2 _ subset_union_left, hs.2⟩
  have hb := boundsIn_of_acyc (v := x) (isAcyclicBelow_iff.1 h' (j + 1) (by omega))
  rw [hlk] at hb
  exact (hb.mono_right hdel).acyc hsub (isAcyclicBelow_iff.1 h j hj)

/-- **Balanced complexes with acyclic color-selected subcomplexes** (A. Björner, *Topological
methods*, Handbook of Combinatorics, 1995, Theorem 11.14, one implication). Let `K` be a balanced
complex with colors in `C`. If `H̃_i(K_J; R) = 0` for all `J ⊆ C` and `i < |J| - 1`, then `K` is
Cohen–Macaulay over `R`. -/
theorem isCohenMacaulay_of_colorSelected (hK : IsColorBalanced K t C)
    (h : ∀ J ⊆ C, IsAcyclicBelow R (fullSub K (t ⁻¹' J)) J.card) : IsCohenMacaulay R K := by
  induction hn : C.card generalizing K C with
  | zero =>
    intro σ _ τ hτ
    have := hK.card_le _ (mem_link_nonempty.1 hτ).2.2
    rw [hn, Nat.le_zero, card_eq_zero, union_eq_empty] at this
    exact absurd this.1 (nonempty_iff_ne_empty.1 (mem_link_nonempty.1 hτ).1)
  | succ n ih =>
    refine isCohenMacaulay_iff_link_singleton.2 ⟨fun τ hτ => ?_, fun x hx => ?_⟩
    · have := h C subset_rfl
      rw [hK.fullSub_eq] at this
      exact this.mono (hK.card_le τ hτ)
    · have hxC : t x ∈ C := hK.mem_color hx (mem_singleton_self x)
      have hl := hK.link {x}
      rw [image_singleton, sdiff_singleton_eq_erase] at hl
      refine ih hl (fun J hJ => ?_) (by rw [card_erase_of_mem hxC, hn]; rfl)
      have hxJ : t x ∉ J := fun hx => notMem_erase _ _ (hJ hx)
      refine isAcyclicBelow_fullSub_link hK.injOn hx (mt mem_coe.1 hxJ)
        (h J (hJ.trans (erase_subset _ _))) ?_
      have := h (insert (t x) J) (insert_subset hxC (hJ.trans (erase_subset _ _)))
      rwa [card_insert_of_notMem hxJ, coe_insert] at this

/-- **Color-selected subcomplexes of Cohen–Macaulay complexes** (A. Björner, *Topological methods*,
Handbook of Combinatorics, 1995, Theorem 11.14). Let `K` be a nonempty balanced complex with colors
in `C`. Then `K` is Cohen–Macaulay over `R` if and only if, for every `J ⊆ C`, the subcomplex `K_J`
that is induced on the vertices with colors in `J` satisfies `H̃_i(K_J; R) = 0` for all
`i < |J| - 1`. -/
theorem isCohenMacaulay_iff_colorSelected (hK : IsColorBalanced K t C) (hne : K ≠ ⊥) :
    IsCohenMacaulay R K ↔ ∀ J ⊆ C, IsAcyclicBelow R (fullSub K (t ⁻¹' J)) J.card := by
  refine ⟨fun h J hJ => ?_, isCohenMacaulay_of_colorSelected hK⟩
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · exact isAcyclicBelow_zero
  obtain ⟨τ, hτ, hc⟩ := hK.exists_mem_fullSub hne hJ hJne
  exact hc ▸ (isCohenMacaulay_fullSub h hK.card_le (hK.hasUniformTrace hJ)).isAcyclicBelow hτ

end Homology

section Homotopy

/-- A complex whose reduced integral homology vanishes in the degrees `-1` and `0` has a
path-connected space. -/
theorem isConnBelow_one_of_isAcyclicBelow {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    (h : IsAcyclicBelow ℤ K 2) : IsConnBelow 1 (Poly K) := by
  classical
  have := ComplexClasses.connectedSpace_poly_iff.2 (isAcyclicBelow_two_iff.1 h)
  let e := PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K)
  have h₁ : ConnectedSpace (PreCx.toCx K).Realization :=
    e.symm.surjective.connectedSpace e.symm.continuous
  have h₂ : PathConnectedSpace (PreCx.toCx K).Realization :=
    pathConnectedSpace_iff_connectedSpace.2 h₁
  exact (isConnBelow_one_iff _).2 ⟨inferInstance, e.surjective.pathConnectedSpace e.continuous⟩

variable {κ : Type*} [DecidableEq κ] {C : Finset κ}

/-- If a balanced complex has at least one face and is homotopy Cohen–Macaulay, the subcomplex on
the vertices with colors in a nonempty set `J ⊆ C` is `(|J| - 2)`-connected. -/
theorem isConnBelow_fullSub_colorSelected {ι : Type*} [DecidableEq ι] {t : ι → κ}
    {K : PreAbstractSimplicialComplex ι} (h : IsHomotopyCohenMacaulay K)
    (hK : IsColorBalanced K t C) (hne : K ≠ ⊥) {J : Finset κ} (hJ : J ⊆ C) (hJne : J.Nonempty) :
    IsConnBelow (J.card - 1) (Poly (fullSub K (t ⁻¹' J))) := by
  obtain ⟨τ, hτ, hc⟩ := hK.exists_mem_fullSub hne hJ hJne
  exact hc ▸ (isHomotopyCohenMacaulay_fullSub h hK.card_le (hK.hasUniformTrace hJ)).isConnBelow hτ

variable {ι : Type} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {t : ι → κ}

/-- A complex whose reduced integral homology vanishes in the degrees below `m` and which is simply
connected if `m ≥ 2` is `(m - 1)`-connected. -/
theorem isConnBelow_poly_of_isAcyclicBelow {m : ℕ} (h : IsAcyclicBelow ℤ K (m + 1))
    (hs : 2 ≤ m → SimplyConnectedSpace (Poly K)) : IsConnBelow m (Poly K) := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · obtain ⟨v, hv⟩ := (h.mono le_rfl).exists_mem
      exact (isConnBelow_zero _).2 (NerveConn.nonempty_poly_of_mem hv)
    · exact isConnBelow_one_of_isAcyclicBelow h
  · have := hs hm
    let e := PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K)
    rw [← IsConnBelow.homeomorph_iff e, SimplicialTopology.isConnBelow_iff_isAcyclicBelow_int hm]
    refine ⟨?_, ?_⟩
    · rwa [← isAcyclicBelow_map_iff (Function.Embedding.subtype _).injective, PreCx.toCx_map]
    · exact isConnBelow_two_iff_simplyConnectedSpace.1
        ((IsConnBelow.homeomorph_iff e 2).2 (isConnBelow_two_iff_simplyConnectedSpace.2 this))

/-- **Balanced complexes with highly connected color-selected subcomplexes** (A. Björner,
*Topological methods*, Handbook of Combinatorics, 1995, Theorem 11.14, one implication, for
complexes with simply connected links). Let `K` be a balanced complex with colors in `C` such that
`K_J` is `(|J| - 2)`-connected for every nonempty `J ⊆ C`, and such that the link of every nonempty
face `σ` with `|σ| + 3 ≤ |C|` is simply connected. Then `K` is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_of_colorSelected (hK : IsColorBalanced K t C)
    (h : ∀ J ⊆ C, J.Nonempty → IsConnBelow (J.card - 1) (Poly (fullSub K (t ⁻¹' J))))
    (hlk : ∀ σ ∈ K, σ.card + 3 ≤ C.card → SimplyConnectedSpace (Poly (link K σ))) :
    IsHomotopyCohenMacaulay K := by
  have hCM : IsCohenMacaulay ℤ K := isCohenMacaulay_of_colorSelected hK fun J hJ => by
    rcases J.eq_empty_or_nonempty with rfl | hJne
    · exact isAcyclicBelow_zero
    · have := isAcyclicBelow_of_isConnBelow (R := ℤ) (h J hJ hJne)
      rwa [Nat.sub_add_cancel hJne.card_pos] at this
  intro σ hσ τ hτ
  obtain ⟨hτne, hd, hτK⟩ := mem_link_nonempty.1 hτ
  rcases σ.eq_empty_or_nonempty with rfl | hσne
  · rw [link_empty] at hτ ⊢
    have hC : C.Nonempty := by
      obtain ⟨v, hv⟩ := hτne
      exact ⟨_, hK.mem_color hτ hv⟩
    have := h C subset_rfl hC
    rw [hK.fullSub_eq] at this
    exact this.mono (Nat.sub_le_sub_right (hK.card_le τ hτ) 1)
  · have h₂ := hK.card_le _ hτK
    rw [card_union_of_disjoint hd] at h₂
    have h₃ := hτne.card_pos
    refine isConnBelow_poly_of_isAcyclicBelow ?_ fun hm => hlk σ
      ((mem_augFaces_of_nonempty hσne).1 hσ) (by omega)
    rw [Nat.sub_add_cancel h₃]
    exact hCM σ hσ τ hτ

/-- **Color-selected subcomplexes of homotopy Cohen–Macaulay complexes** (A. Björner, *Topological
methods*, Handbook of Combinatorics, 1995, Theorem 11.14, with a condition on the links). Let `K` be
a nonempty balanced complex with colors in `C`. Then `K` is homotopy Cohen–Macaulay if and only if
the following two conditions hold: for every nonempty `J ⊆ C` the subcomplex `K_J` that is induced
on the vertices with colors in `J` is `(|J| - 2)`-connected; and the link of every nonempty face `σ`
with `|σ| + 3 ≤ |C|`, that is, with a link of dimension at least two, is simply connected. -/
theorem isHomotopyCohenMacaulay_iff_colorSelected (hK : IsColorBalanced K t C) (hne : K ≠ ⊥) :
    IsHomotopyCohenMacaulay K ↔
      (∀ J ⊆ C, J.Nonempty → IsConnBelow (J.card - 1) (Poly (fullSub K (t ⁻¹' J)))) ∧
        ∀ σ ∈ K, σ.card + 3 ≤ C.card → SimplyConnectedSpace (Poly (link K σ)) := by
  refine ⟨fun h => ⟨fun J hJ hJne => isConnBelow_fullSub_colorSelected h hK hne hJ hJne,
    fun σ hσ hc => ?_⟩, fun h => isHomotopyCohenMacaulay_of_colorSelected hK h.1 h.2⟩
  obtain ⟨ρ, hρ, hsub, hC⟩ := hK.exists_image_eq σ hσ
  have hρc : ρ.card = C.card := by rw [← hC, card_image_of_injOn (hK.injOn ρ hρ)]
  have hc' : (ρ \ σ).card = C.card - σ.card := by rw [card_sdiff_of_subset hsub, hρc]
  refine isConnBelow_two_iff_simplyConnectedSpace.1 ((h σ (.inr hσ) (ρ \ σ) (mem_link_nonempty.2
    ⟨card_pos.1 (by omega), sdiff_disjoint, ?_⟩)).mono (by omega))
  rwa [sdiff_union_of_subset hsub]

/-- **Color-selected subcomplexes of homotopy Cohen–Macaulay complexes** (A. Björner, *Topological
methods*, Handbook of Combinatorics, 1995, Theorem 11.14, for complexes of dimension at most two).
Let `K` be a nonempty balanced complex with at most three colors. Then `K` is homotopy
Cohen–Macaulay if and only if `K_J` is `(|J| - 2)`-connected for every nonempty set `J` of
colors. -/
theorem isHomotopyCohenMacaulay_iff_colorSelected_of_card_le_three (hK : IsColorBalanced K t C)
    (hne : K ≠ ⊥) (hC : C.card ≤ 3) : IsHomotopyCohenMacaulay K ↔
      ∀ J ⊆ C, J.Nonempty → IsConnBelow (J.card - 1) (Poly (fullSub K (t ⁻¹' J))) := by
  rw [isHomotopyCohenMacaulay_iff_colorSelected hK hne, and_iff_left_iff_imp]
  intro _ σ hσ hc
  have := ((K.isRelLowerSet_faces hσ).1).card_pos
  omega

end Homotopy

end TopComb.InducedSubcomplexes
