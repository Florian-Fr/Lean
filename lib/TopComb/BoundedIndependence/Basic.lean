module

public import TopComb.Leray.CollapsibilityNumberMissingFaces
public import TopComb.Leray.CollapsibilityNumberRainbow
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Complexes of graphs with bounded independence number

Let `G` be a graph with vertex set `V`. The complex `Iₙ(G)` consists of the finite sets of vertices
that contain no independent set with `n` elements. For `n = 2` it is the clique complex of `G`. The
sets that are not faces of `Iₙ(G)` contain an independent set with `n` elements, so the theorem of
Kalai and Meshulam on rainbow sets gives rainbow independent sets.

* `TopComb.BoundedIndependence.boundedIndepComplex G n`: the complex `Iₙ(G)`;
* `TopComb.BoundedIndependence.isMissingFace_boundedIndepComplex_iff`: the missing faces are the
  independent sets with `n` elements;
* `TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_induce_iff`: the complex of an
  induced subgraph is an induced subcomplex;
* `TopComb.BoundedIndependence.le_lerayNumber_boundedIndepComplex`: `n - 1 ≤ L(Iₙ(G))` if `G` has an
  independent set with `n` elements;
* `TopComb.BoundedIndependence.rainbowIndepNumber G n`: the least `t` such that every family of `t`
  independent sets with `n` elements has a rainbow independent set with `n` elements;
* `TopComb.BoundedIndependence.rainbowIndepNumber_le_collapsibilityNumber_add_one`: this number is
  at most `C(Iₙ(G)) + 1`.

## References

* M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605.
* R. Aharoni, J. Briggs, J. Kim, M. Kim, *Rainbow independent sets in certain classes of graphs*,
  arXiv:1909.13143.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray

namespace TopComb.BoundedIndependence

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-! ### The complex -/

variable (G n) in
/-- The complex `Iₙ(G)` of the finite sets of vertices that contain no independent set with `n`
elements (arXiv:1912.12605). -/
def boundedIndepComplex : Set (Finset V) := {U | ∀ I ⊆ U, G.IsIndepSet (I : Set V) → #I < n}

theorem mem_boundedIndepComplex {U : Finset V} :
    U ∈ boundedIndepComplex G n ↔ ∀ I ⊆ U, G.IsIndepSet (I : Set V) → #I < n := Iff.rfl

variable (G n) in
theorem isLowerSet_boundedIndepComplex : IsLowerSet (boundedIndepComplex G n) :=
  fun _ _ hba ha I hI => ha I (hI.trans hba)

theorem isIndepSet_mono {s t : Finset V} (hst : s ⊆ t) (h : G.IsIndepSet (t : Set V)) :
    G.IsIndepSet (s : Set V) := Set.Pairwise.mono (coe_subset.2 hst) h

theorem notMem_boundedIndepComplex {U I : Finset V} (hIU : I ⊆ U) (hI : G.IsIndepSet (I : Set V))
    (hn : n ≤ #I) : U ∉ boundedIndepComplex G n := fun h => (h I hIU hI).not_ge hn

theorem notMem_boundedIndepComplex_iff {U : Finset V} :
    U ∉ boundedIndepComplex G n ↔ ∃ I ⊆ U, G.IsIndepSet (I : Set V) ∧ #I = n := by
  refine ⟨fun h => ?_, fun ⟨I, hIU, hI, hn⟩ => notMem_boundedIndepComplex hIU hI hn.ge⟩
  rw [mem_boundedIndepComplex] at h
  push Not at h
  obtain ⟨I, hIU, hI, hn⟩ := h
  obtain ⟨J, hJ, hJn⟩ := exists_subset_card_eq hn
  exact ⟨J, hJ.trans hIU, isIndepSet_mono hJ hI, hJn⟩

/-- A finite set `U` of vertices is a face of `Iₙ(G)` if and only if the independence number of the
induced subgraph `G[U]` is less than `n`. -/
theorem mem_boundedIndepComplex_iff_indepNum_lt {U : Finset V} :
    U ∈ boundedIndepComplex G n ↔ (G.induce (U : Set V)).indepNum < n := by
  classical
  have hindep : ∀ I : Finset (U : Set V), (G.induce (U : Set V)).IsIndepSet (I : Set (U : Set V)) ↔
      G.IsIndepSet (I.map (Function.Embedding.subtype _) : Set V) := fun I => by
    simp only [SimpleGraph.isIndepSet_iff, coe_map, Function.Embedding.coe_subtype]
    rw [Subtype.val_injective.injOn.pairwise_image]
    rfl
  constructor
  · intro h
    obtain ⟨I, hI⟩ := (G.induce (U : Set V)).exists_isNIndepSet_indepNum
    rw [← hI.card_eq, ← card_map (Function.Embedding.subtype _)]
    refine h _ (fun x hx => ?_) ((hindep I).1 hI.isIndepSet)
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact y.2
  · intro h I hIU hI
    have h1 : (I.subtype (· ∈ (U : Set V))).map (Function.Embedding.subtype _) = I :=
      subtype_map_of_mem fun x hx => mem_coe.2 (hIU hx)
    have h2 := ((hindep (I.subtype (· ∈ (U : Set V)))).2 (by rwa [h1])).card_le_indepNum
    rw [← card_map (Function.Embedding.subtype _), h1] at h2
    omega

theorem boundedIndepComplex_mono {m : ℕ} (hmn : m ≤ n) :
    boundedIndepComplex G m ⊆ boundedIndepComplex G n :=
  fun _ hU I hI hI' => (hU I hI hI').trans_le hmn

theorem empty_mem_boundedIndepComplex (hn : 1 ≤ n) : ∅ ∈ boundedIndepComplex G n :=
  fun I hI _ => by
    rw [subset_empty.1 hI, card_empty]
    exact hn

variable (G) in
/-- The complex `I₀(G)` has no faces. -/
theorem boundedIndepComplex_zero : boundedIndepComplex G 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ => notMem_boundedIndepComplex (empty_subset _)
    (by simp [SimpleGraph.IsIndepSet]) le_rfl

variable (G) in
/-- The only face of `I₁(G)` is the empty set. -/
theorem boundedIndepComplex_one : boundedIndepComplex G 1 = {∅} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨empty_mem_boundedIndepComplex le_rfl, fun U hU => ?_⟩
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  exact notMem_boundedIndepComplex (singleton_subset_iff.2 hx)
    (by simp [SimpleGraph.IsIndepSet]) (card_singleton x).ge hU

/-- The complex `I₂(G)` is the clique complex of `G`. -/
theorem mem_boundedIndepComplex_two_iff {U : Finset V} :
    U ∈ boundedIndepComplex G 2 ↔ G.IsClique (U : Set V) := by
  classical
  constructor
  · intro h x hx y hy hxy
    by_contra hadj
    refine notMem_boundedIndepComplex (I := {x, y})
      (insert_subset hx (singleton_subset_iff.2 hy)) ?_ (card_pair hxy).ge h
    rw [coe_pair, SimpleGraph.IsIndepSet, Set.pairwise_pair]
    exact fun _ => ⟨hadj, fun h => hadj h.symm⟩
  · intro h I hIU hI
    by_contra! hcard
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hcard
    exact hI hx hy hxy (h (hIU hx) (hIU hy) hxy)

/-- The missing faces of `Iₙ(G)` are the independent sets with `n` elements. -/
theorem isMissingFace_boundedIndepComplex_iff {t : Finset V} :
    IsMissingFace (boundedIndepComplex G n) t ↔ G.IsIndepSet (t : Set V) ∧ #t = n := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨I, hIt, hI, hIn⟩ := notMem_boundedIndepComplex_iff.1 h1
    by_cases h : I = t
    · exact h ▸ ⟨hI, hIn⟩
    · exact absurd (h2 I (ssubset_of_subset_of_ne hIt h))
        (notMem_boundedIndepComplex Subset.rfl hI hIn.ge)
  · rintro ⟨h1, h2⟩
    exact ⟨notMem_boundedIndepComplex Subset.rfl h1 h2.ge, fun s hs I hI _ =>
      h2 ▸ (card_le_card hI).trans_lt (card_lt_card hs)⟩

/-- An independent set is a face of `Iₙ(G)` if and only if it has fewer than `n` elements. -/
theorem _root_.SimpleGraph.IsIndepSet.mem_boundedIndepComplex_iff {A : Finset V}
    (hA : G.IsIndepSet (A : Set V)) : A ∈ boundedIndepComplex G n ↔ #A < n :=
  ⟨fun h => h A Subset.rfl hA, fun h _ hI _ => (card_le_card hI).trans_lt h⟩

/-! ### Injective maps and induced subgraphs -/

section Relabel

variable {W : Type*}

/-- For an injective map `f` the faces of `Iₙ` for the graph induced on the vertices by `f` are the
sets with image in `Iₙ(G)`. -/
theorem mem_boundedIndepComplex_comap_iff [DecidableEq V] {f : W → V} (hf : Function.Injective f)
    {s : Finset W} :
    s ∈ boundedIndepComplex (G.comap f) n ↔ s.image f ∈ boundedIndepComplex G n := by
  have hindep : ∀ I : Finset W, (G.comap f).IsIndepSet (I : Set W) ↔
      G.IsIndepSet (I.image f : Set V) := fun I => by
    simp only [SimpleGraph.isIndepSet_iff, coe_image]
    rw [hf.injOn.pairwise_image]
    rfl
  constructor
  · intro h I hI hI'
    obtain ⟨J, hJ, rfl⟩ := subset_image_iff.1 hI
    rw [card_image_of_injective _ hf]
    exact h J (coe_subset.1 hJ) ((hindep J).2 hI')
  · intro h I hI hI'
    rw [← card_image_of_injective _ hf]
    exact h _ (image_subset_image hI) ((hindep I).1 hI')

/-- **Induced subgraphs**: the complex `Iₙ(G[W])` is `d`-collapsible if and only if the subcomplex
of `Iₙ(G)` induced on `W` is. -/
theorem isCollapsible_boundedIndepComplex_induce_iff {d : ℕ} (W : Finset V) :
    IsCollapsible d (boundedIndepComplex (G.induce (W : Set V)) n) ↔
      IsCollapsible d (induced (boundedIndepComplex G n) W) := by
  classical
  have hf : Function.Injective (Subtype.val : {x // x ∈ (W : Set V)} → V) := Subtype.val_injective
  rw [← isCollapsible_setOf_image_mem_iff
    (isLowerSet_induced (isLowerSet_boundedIndepComplex G n) W) hf fun t ht x hx => ?_]
  · refine iff_of_eq (congrArg _ (Set.ext fun s => ?_))
    refine (mem_boundedIndepComplex_comap_iff hf).trans (and_iff_left ?_).symm
    intro x hx
    obtain ⟨y, -, rfl⟩ := mem_image.1 hx
    exact y.2
  · exact ⟨⟨x, ht.2 hx⟩, rfl⟩

/-- Isomorphic graphs have complexes `Iₙ` with the same collapsibility. -/
theorem isCollapsible_boundedIndepComplex_iff_of_iso {d : ℕ} {G' : SimpleGraph W} (e : G' ≃g G) :
    IsCollapsible d (boundedIndepComplex G' n) ↔ IsCollapsible d (boundedIndepComplex G n) := by
  classical
  rw [← isCollapsible_setOf_image_mem_iff (isLowerSet_boundedIndepComplex G n) e.injective
    fun t _ x _ => e.surjective x]
  refine iff_of_eq (congrArg _ (Set.ext fun s => ?_))
  have h1 : G.comap e = G' := by
    ext x y
    exact e.map_adj_iff
  change s ∈ boundedIndepComplex G' n ↔ s.image e ∈ boundedIndepComplex G n
  rw [← mem_boundedIndepComplex_comap_iff e.injective, h1]

end Relabel

/-! ### The lower bound from an independent set -/

/-- If `G` has an independent set with `n` elements, then the Leray number of `Iₙ(G)` is at least
`n - 1` (Section 4 of arXiv:1912.12605). -/
theorem le_lerayNumber_boundedIndepComplex [LinearOrder V] (K : Type*) [CommRing K] [Nontrivial K]
    {A : Finset V} (hA : G.IsIndepSet (A : Set V)) (hn : #A = n) :
    ((n - 1 : ℕ) : ℕ∞) ≤ lerayNumber K (boundedIndepComplex G n) := by
  by_contra! hlt
  obtain ⟨d, hd, hdL⟩ := exists_lerayNumber_eq hlt.ne_top
  rw [hd] at hlt
  norm_cast at hlt
  refine notMem_boundedIndepComplex Subset.rfl hA hn.ge
    (hdL.mem_of_forall_card_le fun s _ hsc I hI _ => ?_)
  have := card_le_card hI
  omega

/-- If `G` has an independent set with `n` elements, then the collapsibility number of `Iₙ(G)` is at
least `n - 1` (Section 4 of arXiv:1912.12605). -/
theorem le_collapsibilityNumber_boundedIndepComplex {A : Finset V}
    (hA : G.IsIndepSet (A : Set V)) (hn : #A = n) :
    ((n - 1 : ℕ) : ℕ∞) ≤ collapsibilityNumber (boundedIndepComplex G n) := by
  classical
  have : LinearOrder V := linearOrderOfSTO WellOrderingRel
  exact (le_lerayNumber_boundedIndepComplex ℚ hA hn).trans
    (lerayNumber_le_collapsibilityNumber ℚ (isLowerSet_boundedIndepComplex G n))

/-! ### Rainbow independent sets -/

/-- **Rainbow independent sets from Leray numbers** (Proposition 1.2 of arXiv:1912.12605 for Leray
numbers). If `Iₙ(G)` is `d`-Leray over a field, then every family of at least `d + 1` independent
sets with at least `n` elements has a rainbow independent set with `n` elements. -/
theorem exists_isRainbow_isIndepSet_of_isLeray [LinearOrder V] {K : Type*} [Field K] {d : ℕ}
    (h : IsLeray K d (boundedIndepComplex G n)) {ι : Type*} [Fintype ι]
    (hι : d < Fintype.card ι) (J : ι → Finset V) (hJ : ∀ i, G.IsIndepSet (J i : Set V))
    (hJn : ∀ i, n ≤ #(J i)) : ∃ I, IsRainbow J I ∧ G.IsIndepSet (I : Set V) ∧ #I = n := by
  obtain ⟨s, hs, hsX⟩ := h.exists_isRainbow_notMem (isLowerSet_boundedIndepComplex G n) hι J
    fun i => notMem_boundedIndepComplex Subset.rfl (hJ i) (hJn i)
  obtain ⟨I, hIs, hI, hIn⟩ := notMem_boundedIndepComplex_iff.1 hsX
  exact ⟨I, hs.mono hIs, hI, hIn⟩

/-- **Rainbow independent sets from collapsibility** (Proposition 1.2 of arXiv:1912.12605). If
`Iₙ(G)` is `d`-collapsible, then every family of at least `d + 1` independent sets with at least `n`
elements has a rainbow independent set with `n` elements. -/
theorem exists_isRainbow_isIndepSet_of_isCollapsible {d : ℕ}
    (h : IsCollapsible d (boundedIndepComplex G n)) {ι : Type*} [Fintype ι]
    (hι : d < Fintype.card ι) (J : ι → Finset V) (hJ : ∀ i, G.IsIndepSet (J i : Set V))
    (hJn : ∀ i, n ≤ #(J i)) : ∃ I, IsRainbow J I ∧ G.IsIndepSet (I : Set V) ∧ #I = n := by
  classical
  have : LinearOrder V := linearOrderOfSTO WellOrderingRel
  exact exists_isRainbow_isIndepSet_of_isLeray (K := ℚ)
    (h.isLeray (isLowerSet_boundedIndepComplex G n)) hι J hJ hJn

variable (G n) in
/-- Every family of `t` independent sets of `G` with `n` elements has a rainbow independent set with
`n` elements. The members of the family need not be different. -/
def HasRainbowIndepSets (t : ℕ) : Prop :=
  ∀ J : Fin t → Finset V, (∀ i, G.IsIndepSet (J i : Set V)) → (∀ i, #(J i) = n) →
    ∃ I, IsRainbow J I ∧ G.IsIndepSet (I : Set V) ∧ #I = n

theorem HasRainbowIndepSets.mono {t t' : ℕ} (htt' : t ≤ t') (h : HasRainbowIndepSets G n t) :
    HasRainbowIndepSets G n t' := fun J hJ hJn => by
  obtain ⟨I, hI, hI'⟩ := h (J ∘ Fin.castLE htt') (fun i => hJ _) fun i => hJn _
  exact ⟨I, hI.of_comp (Fin.castLE_injective htt'), hI'⟩

variable (G n) in
/-- The number `f_G(n)` of arXiv:1912.12605: the least `t` such that every family of `t` independent
sets of `G` with `n` elements has a rainbow independent set with `n` elements. -/
def rainbowIndepNumber : ℕ∞ := ⨅ (t : ℕ) (_ : HasRainbowIndepSets G n t), (t : ℕ∞)

theorem rainbowIndepNumber_le_iff {t : ℕ} :
    rainbowIndepNumber G n ≤ t ↔ HasRainbowIndepSets G n t := by
  refine ⟨fun h => ?_, fun h => iInf₂_le t h⟩
  by_contra ht
  have h1 : ((t + 1 : ℕ) : ℕ∞) ≤ rainbowIndepNumber G n := le_iInf₂ fun t' h' => by
    by_contra hlt
    exact ht (h'.mono (by have := not_le.1 hlt; norm_cast at this; omega))
  have := h1.trans h
  norm_cast at this
  omega

theorem rainbowIndepNumber_le_of_isCollapsible {d : ℕ}
    (h : IsCollapsible d (boundedIndepComplex G n)) :
    rainbowIndepNumber G n ≤ ((d + 1 : ℕ) : ℕ∞) :=
  rainbowIndepNumber_le_iff.2 fun J hJ hJn =>
    exists_isRainbow_isIndepSet_of_isCollapsible h (by simp) J hJ fun i => (hJn i).ge

/-- **Rainbow independent sets and collapsibility numbers** (Proposition 1.2 of arXiv:1912.12605):
`f_G(n) ≤ C(Iₙ(G)) + 1`. -/
theorem rainbowIndepNumber_le_collapsibilityNumber_add_one :
    rainbowIndepNumber G n ≤ collapsibilityNumber (boundedIndepComplex G n) + 1 := by
  by_cases h : collapsibilityNumber (boundedIndepComplex G n) = ⊤
  · simp [h]
  · obtain ⟨d, hd, hd'⟩ := exists_collapsibilityNumber_eq h
    rw [hd]
    exact_mod_cast rainbowIndepNumber_le_of_isCollapsible hd'

/-- `f_G(n) ≤ L(Iₙ(G)) + 1` for the Leray number over a field; see Proposition 1.2 of
arXiv:1912.12605 and `rainbowIndepNumber_le_collapsibilityNumber_add_one`. -/
theorem rainbowIndepNumber_le_lerayNumber_add_one [LinearOrder V] (K : Type*) [Field K] :
    rainbowIndepNumber G n ≤ lerayNumber K (boundedIndepComplex G n) + 1 := by
  by_cases h : lerayNumber K (boundedIndepComplex G n) = ⊤
  · simp [h]
  · obtain ⟨d, hd, hd'⟩ := exists_lerayNumber_eq h
    rw [hd]
    exact_mod_cast rainbowIndepNumber_le_iff.2 fun J hJ hJn =>
      exists_isRainbow_isIndepSet_of_isLeray (n := n) hd' (by simp) J hJ fun i => (hJn i).ge

end TopComb.BoundedIndependence
