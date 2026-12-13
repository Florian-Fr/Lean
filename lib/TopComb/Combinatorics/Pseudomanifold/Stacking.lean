module

public import TopComb.Combinatorics.Pseudomanifold.Carried
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic

/-!
# Vertices of degree `n + 1`, stacking and unstacking

For a pseudomanifold `B` of dimension `n` (arXiv:1701.04955, §4):

* `exists_link_eq_simplexBoundary`: Lemma 4.3 of arXiv:1701.04955, in the form used later. If
  `n + 1` facets of a weak `n`-pseudomanifold with connected links lie in a set `W` of `n + 2`
  vertices, then some `v ∈ W` has as link the boundary of the simplex on `W \ {v}`; in particular
  `v` has degree `n + 1` (`exists_degree_eq_of_facets`).
* Stacking a facet `σ` with a new vertex `v` is TauCeti's stellar subdivision
  `stellarSubdivision B σ v`; `IsStacked n B` says that `B` arises from the boundary of an
  `(n + 1)`-simplex by repeated stacking, and `IsStackingVertex B n v` that `B` arises from an
  `n`-pseudomanifold by stacking a facet with `v`. Stacked complexes are combinatorial spheres
  (`IsStacked.isCombinatorialSphere`).
* `unstack B v W`: removing a vertex `v` whose link is the boundary of the simplex on `W`, and
  adding the facet `W`. If `B` is an `n`-pseudomanifold other than the boundary of a simplex, the
  result is an `n`-pseudomanifold with fewer vertices, and stacking `W` with `v` gives back `B`
  (`isClosedPseudomanifold_unstack`, `stellarSubdivision_unstack`). With
  `link_eq_simplexBoundary_of_degree_eq` this shows that a vertex of degree `n + 1` of an
  `n`-pseudomanifold other than the boundary of a simplex is a stacking vertex
  (`isStackingVertex_of_degree_eq`).
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.Pseudomanifold

variable {ι : Type*} [DecidableEq ι]

/-! ### Preliminaries -/

/-- A reflexive transitive closure of a symmetric relation is symmetric. -/
theorem reflTransGen_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih

omit [DecidableEq ι] in
/-- A ridge of a weak pseudomanifold does not lie in three distinct facets. -/
theorem not_three_incidentFacets {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hK : K.IsWeakPseudomanifold n) {ρ : Finset ι} (hρ : K.IsRidge n ρ) {F₁ F₂ F₃ : Finset ι}
    (h₁ : F₁ ∈ K.incidentFacets n ρ) (h₂ : F₂ ∈ K.incidentFacets n ρ)
    (h₃ : F₃ ∈ K.incidentFacets n ρ) (h12 : F₁ ≠ F₂) (h13 : F₁ ≠ F₃) (h23 : F₂ ≠ F₃) : False := by
  have hsub : ({F₁, F₂, F₃} : Set (Finset ι)) ⊆ K.incidentFacets n ρ := by
    intro F hF
    rcases hF with rfl | rfl | rfl <;> assumption
  have hcard : ({F₁, F₂, F₃} : Set (Finset ι)).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by simp [h12, h13]), Set.encard_pair h23]
    rfl
  have h2 := (isWeakPseudomanifold_iff.mp hK).2 hρ
  have := Set.encard_le_encard hsub
  rw [hcard] at this
  have := this.trans h2
  exact absurd this (by decide)

theorem insert_mem_link_singleton {K : PreAbstractSimplicialComplex ι} {v : ι} {ρ : Finset ι}
    (hρ : ρ ∈ link K {v}) : insert v ρ ∈ K := by
  obtain ⟨-, -, h⟩ := mem_link_nonempty.mp hρ
  rwa [Finset.union_comm, ← Finset.insert_eq] at h

theorem mem_link_singleton_of {K : PreAbstractSimplicialComplex ι} {v : ι} {ρ : Finset ι}
    (hne : ρ.Nonempty) (hv : v ∉ ρ) (h : insert v ρ ∈ K) : ρ ∈ link K {v} := by
  refine mem_link_nonempty.mpr ⟨hne, Finset.disjoint_singleton_right.mpr hv, ?_⟩
  rwa [Finset.union_comm, ← Finset.insert_eq]

theorem notMem_of_mem_link_singleton {K : PreAbstractSimplicialComplex ι} {v : ι} {ρ : Finset ι}
    (hρ : ρ ∈ link K {v}) : v ∉ ρ :=
  Finset.disjoint_singleton_right.mp (mem_link_nonempty.mp hρ).2.1

/-! ### Lemma 4.3 -/

/-- **Lemma 4.3 of arXiv:1701.04955**, strong form. Let `K` be a weak `n`-pseudomanifold
(`n ≥ 1`) whose faces of codimension at least two have connected links, `W` a set of `n + 2`
vertices and `v ∈ W` such that `W \ {x}` is a facet of `K` for every `x ∈ W \ {v}`. Then the link
of `v` is the boundary of the simplex on `W \ {v}`. -/
theorem link_eq_simplexBoundary_of_facets {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hK : K.IsWeakPseudomanifold n) (hlinks : HasConnectedLinks K n)
    {W : Finset ι} (hW : W.card = n + 2) {v : ι} (hv : v ∈ W)
    (hfac : ∀ x ∈ W, x ≠ v → W.erase x ∈ K) :
    link K {v} = simplexBoundary (W.erase v) := by
  classical
  set U := W.erase v with hU
  have hUcard : U.card = n + 1 := by rw [Finset.card_erase_of_mem hv, hW]; rfl
  have hvU : v ∉ U := Finset.notMem_erase v W
  have hUW : U ⊆ W := Finset.erase_subset v W
  -- every proper subset of `U` spans a face with `v`
  have hface : ∀ τ ⊆ U, τ ≠ U → insert v τ ∈ K := by
    intro τ hτU hne
    obtain ⟨x, hxU, hxτ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hτU, hne⟩)
    have hxv : x ≠ v := Finset.ne_of_mem_erase hxU
    refine mem_of_mem_of_subset (hfac x (hUW hxU) hxv) ?_ (Finset.insert_nonempty v τ)
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_erase.mpr ⟨fun h => hxv h.symm, hv⟩
    · exact Finset.mem_erase.mpr ⟨fun h => hxτ (h ▸ hy), hUW (hτU hy)⟩
  have hpure := hK.isPure
  -- no face through `v` leaves `W`
  have hmain : ∀ τ ⊆ U, ∀ y, y ∉ W → insert y (insert v τ) ∉ K := by
    by_contra hcon
    push Not at hcon
    let T := U.powerset.filter fun τ => ∃ y, y ∉ W ∧ insert y (insert v τ) ∈ K
    obtain ⟨τ₀, hτ₀U, y₀, hy₀, hτ₀K⟩ := hcon
    have hTne : T.Nonempty := ⟨τ₀, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hτ₀U, y₀, hy₀, hτ₀K⟩⟩
    obtain ⟨τ, hτT, hmax⟩ := T.exists_max_image Finset.card hTne
    obtain ⟨hτU', y, hyW, hτK⟩ := Finset.mem_filter.mp hτT
    have hτU := Finset.mem_powerset.mp hτU'
    have hvτ : v ∉ τ := fun h => hvU (hτU h)
    have hyτ : y ∉ insert v τ := by
      intro h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact hyW hv
      · exact hyW (hUW (hτU h))
    have hcardF : (insert y (insert v τ)).card = τ.card + 2 := by
      rw [Finset.card_insert_of_notMem hyτ, Finset.card_insert_of_notMem hvτ]
    have hle : τ.card + 2 ≤ n + 1 := hcardF ▸ hpure.card_le hτK
    have hτne : τ ≠ U := fun h => by rw [h, hUcard] at hle; omega
    have hσK : insert v τ ∈ K := hface τ hτU hτne
    rcases (by omega : τ.card + 1 = n ∨ τ.card + 2 ≤ n) with hτc | hτc
    · -- `insert v τ` is a ridge in three facets
      have hdiff : (U \ τ).card = 2 := by rw [Finset.card_sdiff_of_subset hτU, hUcard]; omega
      obtain ⟨a, b, hab, hUτ⟩ := Finset.card_eq_two.mp hdiff
      have ha : a ∈ U \ τ := hUτ ▸ Finset.mem_insert_self a {b}
      have hb : b ∈ U \ τ := hUτ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have hfacet : ∀ z ∈ U \ τ, insert z (insert v τ) ∈ K.incidentFacets n (insert v τ) := by
        intro z hz
        obtain ⟨hzU, hzτ⟩ := Finset.mem_sdiff.mp hz
        have hzv : z ≠ v := fun h => hvU (h ▸ hzU)
        refine mem_incidentFacets_iff.mpr ⟨?_, Finset.subset_insert _ _, ?_⟩
        · rw [Finset.insert_comm]
          refine hface (insert z τ) (Finset.insert_subset hzU hτU) fun h => ?_
          have := congrArg Finset.card h
          rw [Finset.card_insert_of_notMem hzτ, hUcard] at this
          omega
        · rw [Finset.card_insert_of_notMem (by simp [hzv, hzτ]),
            Finset.card_insert_of_notMem hvτ]
          omega
      have hρ : K.IsRidge n (insert v τ) :=
        isRidge_iff.mpr ⟨hσK, by rw [Finset.card_insert_of_notMem hvτ]; omega⟩
      refine not_three_incidentFacets hK hρ
        (mem_incidentFacets_iff.mpr ⟨hτK, Finset.subset_insert _ _, by omega⟩)
        (hfacet a ha) (hfacet b hb) ?_ ?_ ?_
      · intro h
        have : y ∈ insert a (insert v τ) := h ▸ Finset.mem_insert_self y _
        rcases Finset.mem_insert.mp this with rfl | h'
        · exact hyW (hUW (Finset.mem_sdiff.mp ha).1)
        · exact hyτ h'
      · intro h
        have : y ∈ insert b (insert v τ) := h ▸ Finset.mem_insert_self y _
        rcases Finset.mem_insert.mp this with rfl | h'
        · exact hyW (hUW (Finset.mem_sdiff.mp hb).1)
        · exact hyτ h'
      · intro h
        have : a ∈ insert b (insert v τ) := h ▸ Finset.mem_insert_self a _
        rcases Finset.mem_insert.mp this with h' | h'
        · exact hab h'
        · rcases Finset.mem_insert.mp h' with h'' | h''
          · exact hvU (h'' ▸ (Finset.mem_sdiff.mp ha).1)
          · exact (Finset.mem_sdiff.mp ha).2 h''
    · -- the link of `insert v τ` is connected; a path from `y` to `W` gives a larger `τ`
      have hconn := hlinks (insert v τ) hσK (by rw [Finset.card_insert_of_notMem hvτ]; omega)
      have hyl : ({y} : Finset ι) ∈ link K (insert v τ) := by
        refine mem_link_nonempty.mpr ⟨Finset.singleton_nonempty y,
          Finset.disjoint_singleton_left.mpr hyτ, ?_⟩
        rwa [← Finset.insert_eq]
      obtain ⟨a, haU, haτ⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨hτU, hτne⟩)
      have hav : a ≠ v := fun h => hvU (h ▸ haU)
      have hal : ({a} : Finset ι) ∈ link K (insert v τ) := by
        refine mem_link_nonempty.mpr ⟨Finset.singleton_nonempty a,
          Finset.disjoint_singleton_left.mpr (by simp [hav, haτ]), ?_⟩
        rw [← Finset.insert_eq, Finset.insert_comm]
        refine hface (insert a τ) (Finset.insert_subset haU hτU) fun h => ?_
        have := congrArg Finset.card h
        rw [Finset.card_insert_of_notMem haτ, hUcard] at this
        omega
      obtain ⟨x, z, hxz, hx, hz⟩ := exists_step_of_reflTransGen (p := fun x => x ∉ W)
        (hconn.2 y a hyl hal) hyW (not_not.mpr (hUW haU))
      simp only [not_not] at hz
      obtain ⟨-, hdisj, hxzK⟩ := mem_link_nonempty.mp hxz
      have hzσ : z ∉ insert v τ := fun h =>
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)) h
      have hzv : z ≠ v := fun h => hzσ (h ▸ Finset.mem_insert_self v τ)
      have hzτ : z ∉ τ := fun h => hzσ (Finset.mem_insert_of_mem h)
      have hzU : z ∈ U := Finset.mem_erase.mpr ⟨hzv, hz⟩
      have hmem : insert z τ ∈ T := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hzU hτU),
          x, hx, ?_⟩
        convert hxzK using 1
        ext t
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        tauto
      have := hmax _ hmem
      rw [Finset.card_insert_of_notMem hzτ] at this
      omega
  ext ρ
  constructor
  · intro hρ
    obtain ⟨hne, -, -⟩ := mem_link_nonempty.mp hρ
    have hvρ := notMem_of_mem_link_singleton hρ
    have hρK := insert_mem_link_singleton hρ
    have hρW : ρ ⊆ W := by
      intro y hy
      by_contra hyW
      refine hmain ∅ (Finset.empty_subset _) y hyW (mem_of_mem_of_subset hρK ?_ (by simp))
      intro t ht
      simp only [Finset.mem_insert, insert_empty_eq, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_insert_of_mem hy
      · exact Finset.mem_insert_self _ _
    have hρU : ρ ⊆ U := fun y hy => Finset.mem_erase.mpr ⟨fun h => hvρ (h ▸ hy), hρW hy⟩
    refine mem_simplexBoundary.mpr ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨hρU, fun h => ?_⟩⟩
    have := hpure.card_le hρK
    rw [Finset.card_insert_of_notMem hvρ, h, hUcard] at this
    omega
  · intro hρ
    obtain ⟨hne, hss⟩ := mem_simplexBoundary.mp hρ
    exact mem_link_singleton_of hne (fun h => hvU (hss.subset h))
      (hface ρ hss.subset (ne_of_ssubset hss))

open scoped Classical in
/-- Among `n + 2` vertices carrying `n + 1` facets, all facets but at most one omit a vertex
other than a fixed `v`. -/
theorem exists_vertex_of_facets {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    {W : Finset ι} (hW : W.card = n + 2) (hfac : n + 1 ≤ (W.filter fun x => W.erase x ∈ K).card) :
    ∃ v ∈ W, ∀ x ∈ W, x ≠ v → W.erase x ∈ K := by
  obtain ⟨X, hX⟩ : ∃ X, X = W.filter fun x => W.erase x ∈ K := ⟨_, rfl⟩
  rw [← hX] at hfac
  have hXW : X ⊆ W := hX ▸ Finset.filter_subset _ _
  have hsd : (W \ X).card ≤ 1 := by
    have := Finset.card_sdiff_add_card_eq_card hXW
    omega
  by_cases h : (W \ X).Nonempty
  · obtain ⟨v, hv⟩ := h
    refine ⟨v, (Finset.mem_sdiff.mp hv).1, fun x hx hxv => ?_⟩
    by_contra hxK
    have hx : x ∈ W \ X := Finset.mem_sdiff.mpr ⟨hx, fun h => by rw [hX, Finset.mem_filter] at h; exact hxK h.2⟩
    exact hxv (Finset.card_le_one.mp hsd x hx v hv)
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    refine ⟨v, hv, fun x hx _ => ?_⟩
    by_contra hxK
    exact h ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun h => by rw [hX, Finset.mem_filter] at h; exact hxK h.2⟩⟩

open scoped Classical in
/-- **Lemma 4.3 of arXiv:1701.04955**, link form. If at least `n + 1` facets of a weak
`n`-pseudomanifold with connected links lie in a set `W` of `n + 2` vertices, some `v ∈ W` has
as link the boundary of the simplex on `W \ {v}`. -/
theorem exists_link_eq_simplexBoundary {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hK : K.IsWeakPseudomanifold n) (hlinks : HasConnectedLinks K n)
    {W : Finset ι} (hW : W.card = n + 2) (hfac : n + 1 ≤ (W.filter fun x => W.erase x ∈ K).card) :
    ∃ v ∈ W, link K {v} = simplexBoundary (W.erase v) := by
  obtain ⟨v, hv, h⟩ := exists_vertex_of_facets hW hfac
  exact ⟨v, hv, link_eq_simplexBoundary_of_facets hK hlinks hW hv h⟩

/-- **Lemma 4.3 of arXiv:1701.04955.** If `n + 1` pairwise distinct facets of a weak
`n`-pseudomanifold with connected links involve only `n + 2` vertices, the complex has a vertex
of degree `n + 1`. -/
theorem exists_degree_eq_of_facets {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hK : K.IsWeakPseudomanifold n) (hlinks : HasConnectedLinks K n)
    (σ : Fin (n + 1) → Finset ι) (hσ : ∀ i, σ i ∈ K ∧ (σ i).card = n + 1)
    (hinj : Function.Injective σ) (hW : (Finset.univ.biUnion σ).card = n + 2) :
    ∃ v, ({v} : Finset ι) ∈ K ∧ degree K v = n + 1 := by
  classical
  set W := Finset.univ.biUnion σ with hWdef
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : W = σ 0 := by
      ext x
      simp only [hWdef, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => Fin.fin_one_eq_zero i ▸ hi, fun h => ⟨0, h⟩⟩
    rw [h0, (hσ 0).2] at hW
    omega
  have hsub : ∀ i, σ i ⊆ W := fun i => Finset.subset_biUnion_of_mem σ (Finset.mem_univ i)
  -- each `σ i` omits exactly one vertex of `W`
  have hmiss : ∀ i, ∃ x ∈ W, σ i = W.erase x := by
    intro i
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (hsub i), hW, (hσ i).2]; omega :
        (W \ σ i).card = 1)
    have hxW : x ∈ W \ σ i := hx ▸ Finset.mem_singleton_self x
    refine ⟨x, (Finset.mem_sdiff.mp hxW).1, Finset.eq_of_subset_of_card_le
      (fun y hy => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hxW).2 (h ▸ hy),
        hsub i hy⟩) ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hxW).1, hW, (hσ i).2]
    omega
  choose x hxW hx using hmiss
  have hxinj : Function.Injective x := fun i j h => hinj (by rw [hx i, hx j, h])
  have hfac : n + 1 ≤ (W.filter fun y => W.erase y ∈ K).card := by
    have : Finset.univ.image x ⊆ W.filter fun y => W.erase y ∈ K := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨hxW i, hx i ▸ (hσ i).1⟩
    have := Finset.card_le_card this
    rwa [Finset.card_image_of_injective _ hxinj, Finset.card_univ, Fintype.card_fin] at this
  obtain ⟨v, hv, hlink⟩ := exists_link_eq_simplexBoundary hK hlinks hW hfac
  have hvcard : (W.erase v).card = n + 1 := by rw [Finset.card_erase_of_mem hv, hW]; rfl
  refine ⟨v, ?_, by rw [degree_eq_of_link_eq (by omega) hlink, hvcard]⟩
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (W.erase v).card)
  have : ({w} : Finset ι) ∈ link K {v} := by
    rw [hlink]
    exact (singleton_mem_simplexBoundary (by omega)).mpr hw
  exact mem_of_mem_of_subset (insert_mem_link_singleton this)
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _)) (Finset.singleton_nonempty v)

/-! ### Stacking -/

/-- `B` is stacked: it arises from the boundary of an `(n + 1)`-simplex by repeatedly stacking
facets, that is, by replacing a facet `σ` by the cone from a new vertex over its boundary
(TauCeti's stellar subdivision of `σ`). -/
inductive IsStacked (n : ℕ) : PreAbstractSimplicialComplex ι → Prop
  | simplexBoundary {V : Finset ι} (hV : V.card = n + 2) : IsStacked n (simplexBoundary V)
  | stack {B : PreAbstractSimplicialComplex ι} {σ : Finset ι} {v : ι} (hB : IsStacked n B)
      (hσ : σ ∈ B) (hσc : σ.card = n + 1) (hv : ({v} : Finset ι) ∉ B) :
      IsStacked n (stellarSubdivision B σ v)

/-- Stacked complexes are combinatorial spheres. -/
theorem IsStacked.isCombinatorialSphere {n : ℕ} {B : PreAbstractSimplicialComplex ι}
    (h : IsStacked n B) : B.IsCombinatorialSphere n := by
  induction h with
  | simplexBoundary hV => exact isCombinatorialSphere_simplexBoundary hV
  | stack _ hσ _ hv ih => exact ih.stellarSubdivision hσ hv

/-- `v` is a stacking vertex of the `n`-pseudomanifold `B`: unstacking `v` gives an
`n`-pseudomanifold `B₀`, that is, `B` arises from `B₀` by stacking a facet with `v`. -/
def IsStackingVertex (B : PreAbstractSimplicialComplex ι) (n : ℕ) (v : ι) : Prop :=
  ∃ (B₀ : PreAbstractSimplicialComplex ι) (σ : Finset ι), IsClosedPseudomanifold B₀ n ∧
    σ ∈ B₀ ∧ σ.card = n + 1 ∧ ({v} : Finset ι) ∉ B₀ ∧ B = stellarSubdivision B₀ σ v

/-- Membership in a complex stacked at a facet `W`. -/
theorem mem_stellarSubdivision_facet_iff {B₀ : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hB₀ : B₀.IsPure n) {W : Finset ι} (hW : W ∈ B₀) (hWc : W.card = n + 1) {v : ι}
    {τ : Finset ι} :
    τ ∈ stellarSubdivision B₀ W v ↔
      (v ∉ τ ∧ τ ∈ B₀ ∧ τ ≠ W) ∨ (v ∈ τ ∧ τ.erase v ⊆ W ∧ τ.erase v ≠ W) := by
  rw [mem_stellarSubdivision_iff]
  have hW' : ∀ {μ}, μ ∈ B₀ → W ⊆ μ → μ = W := fun hμ hWμ =>
    (Finset.eq_of_subset_of_card_le hWμ (by rw [hWc]; exact hB₀.card_le hμ)).symm
  constructor
  · rintro (⟨hv, hτ, hWτ⟩ | ⟨hv, hWτ, hτ⟩)
    · exact Or.inl ⟨hv, hτ, fun h => hWτ (h ▸ Finset.Subset.rfl)⟩
    · have := hW' hτ Finset.subset_union_right
      refine Or.inr ⟨hv, this ▸ Finset.subset_union_left, fun h => hWτ (h ▸ Finset.Subset.rfl)⟩
  · rintro (⟨hv, hτ, hne⟩ | ⟨hv, hsub, hne⟩)
    · exact Or.inl ⟨hv, hτ, fun h => hne (hW' hτ h)⟩
    · refine Or.inr ⟨hv, fun h => hne (Finset.Subset.antisymm hsub h), ?_⟩
      rwa [Finset.union_eq_right.mpr hsub]

/-! ### Unstacking -/

/-- Unstacking: delete the faces containing `v` and add the faces of the simplex on `W`. -/
def unstack (B : PreAbstractSimplicialComplex ι) (v : ι) (W : Finset ι) :
    PreAbstractSimplicialComplex ι where
  faces := {ρ | (ρ ∈ B ∧ v ∉ ρ) ∨ (ρ.Nonempty ∧ ρ ⊆ W)}
  isRelLowerSet_faces := by
    rintro a (⟨haB, hva⟩ | ⟨hne, haW⟩)
    · exact ⟨(B.isRelLowerSet_faces haB).1, fun {b} hba hb =>
        Or.inl ⟨(B.isRelLowerSet_faces haB).2 hba hb, fun h => hva (hba h)⟩⟩
    · exact ⟨hne, fun {b} hba hb => Or.inr ⟨hb, hba.trans haW⟩⟩

omit [DecidableEq ι] in
theorem mem_unstack {B : PreAbstractSimplicialComplex ι} {v : ι} {W ρ : Finset ι} :
    ρ ∈ unstack B v W ↔ (ρ ∈ B ∧ v ∉ ρ) ∨ (ρ.Nonempty ∧ ρ ⊆ W) := Iff.rfl

section LinkFacts

variable {B : PreAbstractSimplicialComplex ι} {n : ℕ} {v : ι} {W : Finset ι}

/-- Consequences of `link B {v} = ∂Δ(W)` with `W.card = n + 1 ≥ 2`. -/
theorem notMem_of_link_eq (hn : 1 ≤ n) (hW : W.card = n + 1)
    (hlink : link B {v} = simplexBoundary W) : v ∉ W := by
  intro hvW
  obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < W.card) v
  have hmem : W.erase w ∈ link B {v} := by
    rw [hlink]
    exact mem_simplexBoundary.mpr ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw]; omega),
      Finset.erase_ssubset hw⟩
  exact notMem_of_mem_link_singleton hmem (Finset.mem_erase.mpr ⟨fun h => hwv h.symm, hvW⟩)

theorem insert_mem_of_link_eq (hn : 1 ≤ n) (hW : W.card = n + 1)
    (hlink : link B {v} = simplexBoundary W) {τ : Finset ι} (hτ : τ ⊆ W) (hne : τ ≠ W) :
    insert v τ ∈ B := by
  rcases τ.eq_empty_or_nonempty with rfl | hτne
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    have : ({w} : Finset ι) ∈ link B {v} := by
      rw [hlink]; exact (singleton_mem_simplexBoundary (by omega)).mpr hw
    exact mem_of_mem_of_subset (insert_mem_link_singleton this) (by simp) (by simp)
  · have : τ ∈ link B {v} := by
      rw [hlink]; exact mem_simplexBoundary.mpr ⟨hτne, Finset.ssubset_iff_subset_ne.mpr ⟨hτ, hne⟩⟩
    exact insert_mem_link_singleton this

theorem mem_of_link_eq (hn : 1 ≤ n) (hW : W.card = n + 1)
    (hlink : link B {v} = simplexBoundary W) {τ : Finset ι} (hτ : τ ⊆ W) (hne : τ ≠ W)
    (hτne : τ.Nonempty) : τ ∈ B :=
  mem_of_mem_of_subset (insert_mem_of_link_eq hn hW hlink hτ hne) (Finset.subset_insert v τ) hτne

theorem erase_subset_of_link_eq (hW : W.card = n + 1)
    (hlink : link B {v} = simplexBoundary W) {ρ : Finset ι} (hρ : ρ ∈ B) (hvρ : v ∈ ρ) :
    ρ.erase v ⊆ W ∧ ρ.erase v ≠ W := by
  rcases (ρ.erase v).eq_empty_or_nonempty with h | hne
  · rw [h]
    exact ⟨Finset.empty_subset _, fun h' => by rw [← h'] at hW; simp at hW⟩
  · have : ρ.erase v ∈ link B {v} :=
      mem_link_singleton_of hne (Finset.notMem_erase v ρ) (by rwa [Finset.insert_erase hvρ])
    rw [hlink] at this
    have := (mem_simplexBoundary.mp this).2
    exact ⟨this.subset, ne_of_ssubset this⟩

theorem singleton_mem_of_link_eq (hn : 1 ≤ n) (hW : W.card = n + 1)
    (hlink : link B {v} = simplexBoundary W) : ({v} : Finset ι) ∈ B := by
  have := insert_mem_of_link_eq hn hW hlink (Finset.empty_subset W)
    (fun h => by rw [← h] at hW; simp at hW)
  simpa using this

/-- If `link B {v} = ∂Δ(W)` and the `n`-pseudomanifold `B` is not the boundary of a simplex, then
`W` is not a face of `B`. -/
theorem notMem_of_link_eq_of_ne (hn : 1 ≤ n) (hB : B.IsPseudomanifold n) (hW : W.card = n + 1)
    (hlink : link B {v} = simplexBoundary W)
    (hne : ∀ V : Finset ι, V.card = n + 2 → B ≠ simplexBoundary V) : W ∉ B := by
  intro hWB
  have hvW := notMem_of_link_eq hn hW hlink
  set V := insert v W with hV
  have hVc : V.card = n + 2 := by rw [Finset.card_insert_of_notMem hvW, hW]
  apply hne V hVc
  have hweak := hB.isWeakPseudomanifold
  have hpure := hweak.isPure
  -- the boundary of the simplex on `V` lies in `B`
  have hsup : ∀ ρ ∈ simplexBoundary V, ρ ∈ B := by
    intro ρ hρ
    obtain ⟨hρne, hρV⟩ := mem_simplexBoundary.mp hρ
    by_cases hvρ : v ∈ ρ
    · have hsub : ρ.erase v ⊆ W := by
        intro x hx
        have hx' := hρV.subset (Finset.mem_of_mem_erase hx)
        rcases Finset.mem_insert.mp hx' with rfl | hx'
        · exact absurd hx (Finset.notMem_erase _ _)
        · exact hx'
      have hne' : ρ.erase v ≠ W := fun h => by
        have : ρ = V := by rw [hV, ← h, Finset.insert_erase hvρ]
        exact (ne_of_ssubset hρV) this
      have := insert_mem_of_link_eq hn hW hlink hsub hne'
      rwa [Finset.insert_erase hvρ] at this
    · refine mem_of_mem_of_subset hWB ?_ hρne
      intro x hx
      rcases Finset.mem_insert.mp (hρV.subset hx) with rfl | hx'
      · exact absurd hx hvρ
      · exact hx'
  -- every facet of `B` lies in `V`, by strong connectivity
  have hWfac : W ∈ B ∧ W.card = n + 1 := ⟨hWB, hW⟩
  have hfacets : ∀ F : {σ : Finset ι // σ ∈ B ∧ σ.card = n + 1}, F.1 ⊆ V := by
    intro F
    have hpath := (isPseudomanifold_iff.mp hB).2 ⟨W, hWfac⟩ F
    induction hpath with
    | refl => exact Finset.subset_insert v W
    | @tail F₁ F₂ _ hadj ih =>
      by_contra hF₂
      obtain ⟨hne₁₂, hcard⟩ := ridgeAdjacent_iff_card_inter.mp hadj
      set ρ := F₁.1 ∩ F₂.1 with hρ
      have hρV : ρ ⊆ V := Finset.inter_subset_left.trans ih
      have hρK : ρ ∈ B := mem_of_mem_of_subset F₁.2.1 Finset.inter_subset_left
        (Finset.card_pos.mp (by omega))
      have hdiff : (V \ ρ).card = 2 := by rw [Finset.card_sdiff_of_subset hρV, hVc, hcard]; omega
      obtain ⟨a, b, hab, hVρ⟩ := Finset.card_eq_two.mp hdiff
      have hmemab : ∀ z ∈ V \ ρ, insert z ρ ∈ B.incidentFacets n ρ := by
        intro z hz
        obtain ⟨hzV, hzρ⟩ := Finset.mem_sdiff.mp hz
        have hcz : (insert z ρ).card = n + 1 := by rw [Finset.card_insert_of_notMem hzρ, hcard]
        refine mem_incidentFacets_iff.mpr ⟨hsup _ (mem_simplexBoundary.mpr
          ⟨Finset.insert_nonempty z ρ, Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.insert_subset hzV hρV, fun h => by rw [h] at hcz; omega⟩⟩),
          Finset.subset_insert z ρ, hcz⟩
      have ha : a ∈ V \ ρ := hVρ ▸ Finset.mem_insert_self a {b}
      have hb : b ∈ V \ ρ := hVρ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have hF₂inc : F₂.1 ∈ B.incidentFacets n ρ :=
        mem_incidentFacets_iff.mpr ⟨F₂.2.1, Finset.inter_subset_right, F₂.2.2⟩
      have hnotV : ∀ z ∈ V \ ρ, F₂.1 ≠ insert z ρ := by
        intro z hz h
        exact hF₂ (h ▸ Finset.insert_subset (Finset.mem_sdiff.mp hz).1 hρV)
      refine not_three_incidentFacets hweak (isRidge_iff.mpr ⟨hρK, hcard⟩) hF₂inc
        (hmemab a ha) (hmemab b hb) (hnotV a ha) (hnotV b hb) fun h => ?_
      have : a ∈ insert b ρ := h ▸ Finset.mem_insert_self a ρ
      rcases Finset.mem_insert.mp this with h' | h'
      · exact hab h'
      · exact (Finset.mem_sdiff.mp ha).2 h'
  ext ρ
  constructor
  · intro hρ
    obtain ⟨F, hF, hρF, hFc⟩ := hpure.exists_coface hρ
    have hFV := hfacets ⟨F, hF, hFc⟩
    refine mem_simplexBoundary.mpr ⟨nonempty_of_mem hρ, Finset.ssubset_iff_subset_ne.mpr
      ⟨hρF.trans hFV, fun h => ?_⟩⟩
    have := hpure.card_le hρ
    rw [h, hVc] at this
    omega
  · exact hsup ρ

variable (hn : 1 ≤ n) (hB : IsClosedPseudomanifold B n) (hW : W.card = n + 1)
  (hlink : link B {v} = simplexBoundary W) (hWB : W ∉ B)
include hn hB hW hlink hWB

omit hB in
/-- Faces of the unstacked complex are faces of `B` without `v`, or `W`. -/
theorem mem_unstack_iff (ρ : Finset ι) :
    ρ ∈ unstack B v W ↔ (ρ ∈ B ∧ v ∉ ρ) ∨ ρ = W := by
  have hvW := notMem_of_link_eq hn hW hlink
  rw [mem_unstack]
  constructor
  · rintro (h | ⟨hne, hρW⟩)
    · exact Or.inl h
    · by_cases h : ρ = W
      · exact Or.inr h
      · exact Or.inl ⟨mem_of_link_eq hn hW hlink hρW h hne, fun hv => hvW (hρW hv)⟩
  · rintro (h | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨Finset.card_pos.mp (by omega), Finset.Subset.rfl⟩

/-- Stacking the facet `W` of the unstacked complex with `v` gives back `B`. -/
theorem stellarSubdivision_unstack : stellarSubdivision (unstack B v W) W v = B := by
  have hvW := notMem_of_link_eq hn hW hlink
  have hpure := hB.isWeakPseudomanifold.isPure
  refine SetLike.ext fun τ => ?_
  rw [mem_stellarSubdivision_iff]
  constructor
  · rintro (⟨hv, hτ, hWτ⟩ | ⟨hv, hWτ, hτ⟩)
    · rcases (mem_unstack_iff hn hW hlink hWB _).mp hτ with h | rfl
      · exact h.1
      · exact absurd Finset.Subset.rfl hWτ
    · rcases (mem_unstack_iff hn hW hlink hWB _).mp hτ with ⟨h, -⟩ | h
      · have hle := hpure.card_le h
        have : W = τ.erase v ∪ W := Finset.eq_of_subset_of_card_le Finset.subset_union_right
          (by omega)
        exact absurd (this ▸ h) hWB
      · have hsub : τ.erase v ⊆ W := h ▸ Finset.subset_union_left
        have := insert_mem_of_link_eq hn hW hlink hsub (fun h' => hWτ (h' ▸ Finset.Subset.rfl))
        rwa [Finset.insert_erase hv] at this
  · intro hτ
    by_cases hv : v ∈ τ
    · obtain ⟨hsub, hne⟩ := erase_subset_of_link_eq hW hlink hτ hv
      refine Or.inr ⟨hv, fun h => hne (Finset.Subset.antisymm hsub h), ?_⟩
      rw [Finset.union_eq_right.mpr hsub]
      exact (mem_unstack_iff hn hW hlink hWB _).mpr (Or.inr rfl)
    · refine Or.inl ⟨hv, (mem_unstack_iff hn hW hlink hWB _).mpr (Or.inl ⟨hτ, hv⟩),
        fun h => hWB ?_⟩
      have := Finset.eq_of_subset_of_card_le h (by rw [hW]; exact hpure.card_le hτ)
      exact this ▸ hτ

/-- The incident facets of a ridge after unstacking. -/
theorem encard_incidentFacets_unstack {ρ : Finset ι} (hρ : (unstack B v W).IsRidge n ρ) :
    ((unstack B v W).incidentFacets n ρ).encard = 2 := by
  have hvW := notMem_of_link_eq hn hW hlink
  have hweak := hB.isWeakPseudomanifold
  have hpure := hweak.isPure
  obtain ⟨hρB₀, hρc⟩ := isRidge_iff.mp hρ
  have hmem : ∀ {ρ : Finset ι}, ρ ∈ unstack B v W ↔ (ρ ∈ B ∧ v ∉ ρ) ∨ ρ = W :=
    fun {ρ} => mem_unstack_iff hn hW hlink hWB ρ
  have hρB : ρ ∈ B ∧ v ∉ ρ := by
    rcases hmem.mp hρB₀ with h | rfl
    · exact h
    · omega
  have hint := isInteriorRidge_of_closed hweak hB.2 (isRidge_iff.mpr ⟨hρB.1, hρc⟩)
  have h2 := (isInteriorRidge_iff.mp hint).2
  by_cases hρW : ρ ⊆ W
  · have hne : ρ ≠ W := fun h => by rw [h] at hρc; omega
    have hvρinc : insert v ρ ∈ B.incidentFacets n ρ :=
      mem_incidentFacets_iff.mpr ⟨insert_mem_of_link_eq hn hW hlink hρW hne,
        Finset.subset_insert v ρ, by rw [Finset.card_insert_of_notMem hρB.2, hρc]⟩
    have heq : (unstack B v W).incidentFacets n ρ =
        insert W (B.incidentFacets n ρ \ {insert v ρ}) := by
      ext F
      simp only [mem_incidentFacets_iff, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]
      rw [hmem]
      constructor
      · rintro ⟨⟨hF, hvF⟩ | rfl, hρF, hFc⟩
        · exact Or.inr ⟨⟨hF, hρF, hFc⟩, fun h => hvF (h ▸ Finset.mem_insert_self v ρ)⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨⟨hF, hρF, hFc⟩, hne'⟩)
        · exact ⟨Or.inr rfl, hρW, hW⟩
        · refine ⟨Or.inl ⟨hF, fun hvF => hne' ?_⟩, hρF, hFc⟩
          exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset hvF hρF)
            (by rw [hFc, Finset.card_insert_of_notMem hρB.2, hρc])).symm
    have hWnot : W ∉ B.incidentFacets n ρ \ {insert v ρ} := fun h =>
      hWB (mem_incidentFacets_iff.mp h.1).1
    rw [heq, Set.encard_insert_of_notMem hWnot,
      Set.encard_sdiff_singleton_of_mem hvρinc, h2]
    rfl
  · have heq : (unstack B v W).incidentFacets n ρ = B.incidentFacets n ρ := by
      ext F
      simp only [mem_incidentFacets_iff]
      rw [hmem]
      constructor
      · rintro ⟨⟨hF, -⟩ | rfl, hρF, hFc⟩
        · exact ⟨hF, hρF, hFc⟩
        · exact absurd hρF hρW
      · rintro ⟨hF, hρF, hFc⟩
        refine ⟨Or.inl ⟨hF, fun hvF => hρW ?_⟩, hρF, hFc⟩
        intro x hx
        exact (erase_subset_of_link_eq hW hlink hF hvF).1
          (Finset.mem_erase.mpr ⟨fun h => hρB.2 (h ▸ hx), hρF hx⟩)
    rw [heq, h2]

/-- Unstacking a vertex whose link is the boundary of a simplex gives an `n`-pseudomanifold. -/
theorem isClosedPseudomanifold_unstack : IsClosedPseudomanifold (unstack B v W) n := by
  have hvW := notMem_of_link_eq hn hW hlink
  have hweak := hB.isWeakPseudomanifold
  have hpure := hweak.isPure
  have hmem : ∀ {ρ : Finset ι}, ρ ∈ unstack B v W ↔ (ρ ∈ B ∧ v ∉ ρ) ∨ ρ = W :=
    fun {ρ} => mem_unstack_iff hn hW hlink hWB ρ
  have hvnot : ∀ {ρ}, ρ ∈ unstack B v W → v ∉ ρ := by
    intro ρ hρ
    rcases hmem.mp hρ with h | rfl
    · exact h.2
    · exact hvW
  have hWmem : W ∈ unstack B v W := hmem.mpr (Or.inr rfl)
  -- purity
  have hpure₀ : (unstack B v W).IsPure n := by
    refine isPure_iff.mpr fun ρ hρ => ?_
    rcases hmem.mp hρ with ⟨hρB, hvρ⟩ | hρW
    · obtain ⟨F, hF, hρF, hFc⟩ := hpure.exists_coface hρB
      by_cases hvF : v ∈ F
      · refine ⟨W, hWmem, ?_, hW⟩
        intro x hx
        exact (erase_subset_of_link_eq hW hlink hF hvF).1
          (Finset.mem_erase.mpr ⟨fun h => hvρ (h ▸ hx), hρF hx⟩)
      · exact ⟨F, hmem.mpr (Or.inl ⟨hF, hvF⟩), hρF, hFc⟩
    · rw [hρW]; exact ⟨W, hWmem, Finset.Subset.rfl, hW⟩
  have hweak₀ : (unstack B v W).IsWeakPseudomanifold n :=
    isWeakPseudomanifold_iff.mpr ⟨hpure₀, fun ρ hρ => by
      rw [encard_incidentFacets_unstack hn hB hW hlink hWB hρ]⟩
  have hclosed : (unstack B v W).pseudomanifoldBoundary n = ⊥ :=
    pseudomanifoldBoundary_eq_bot_iff.mpr fun ρ hb => by
      have h1 := (isBoundaryRidge_iff.mp hb).2
      rw [encard_incidentFacets_unstack hn hB hW hlink hWB (isBoundaryRidge_iff.mp hb).1] at h1
      exact absurd h1 (by decide)
  refine ⟨⟨?_, isPseudomanifold_iff.mpr ⟨hweak₀, ?_⟩, ?_⟩, hclosed⟩
  · -- finiteness
    refine (hB.finite.union (W.powerset.finite_toSet)).subset fun ρ hρ => ?_
    rcases hmem.mp hρ with h | h
    · exact Or.inl h.1
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_powerset.mpr (h ▸ Finset.Subset.rfl)))
  · -- strong connectivity: project galleries of `B`
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    have hF₀ : insert v (W.erase w₀) ∈ B ∧ (insert v (W.erase w₀)).card = n + 1 := by
      refine ⟨insert_mem_of_link_eq hn hW hlink (Finset.erase_subset _ _)
        (fun h => Finset.notMem_erase w₀ W (by rw [h]; exact hw₀)), ?_⟩
      rw [Finset.card_insert_of_notMem (fun h => hvW (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hw₀, hW]
      rfl
    let φ : {σ : Finset ι // σ ∈ B ∧ σ.card = n + 1} →
        {σ : Finset ι // σ ∈ unstack B v W ∧ σ.card = n + 1} := fun F =>
      if h : v ∈ F.1 then ⟨W, hWmem, hW⟩ else ⟨F.1, hmem.mpr (Or.inl ⟨F.2.1, h⟩), F.2.2⟩
    have hlift : ∀ σ : {σ : Finset ι // σ ∈ unstack B v W ∧ σ.card = n + 1},
        ∃ F, φ F = σ := by
      intro σ
      rcases hmem.mp σ.2.1 with ⟨hσB, hvσ⟩ | hσW
      · exact ⟨⟨σ.1, hσB, σ.2.2⟩, by simp only [φ, hvσ, dite_false]⟩
      · refine ⟨⟨_, hF₀⟩, ?_⟩
        simp only [φ, Finset.mem_insert_self, dite_true]
        exact Subtype.ext hσW.symm
    have hstep : ∀ F₁ F₂ : {σ : Finset ι // σ ∈ B ∧ σ.card = n + 1},
        RidgeAdjacent n F₁.1 F₂.1 →
          Relation.ReflTransGen (fun τ₁ τ₂ : {σ : Finset ι // σ ∈ unstack B v W ∧
            σ.card = n + 1} => RidgeAdjacent n τ₁.1 τ₂.1) (φ F₁) (φ F₂) := by
      intro F₁ F₂ hadj
      obtain ⟨hne, hcard⟩ := ridgeAdjacent_iff_card_inter.mp hadj
      -- the mixed case
      have hmixed : ∀ G₁ G₂ : {σ : Finset ι // σ ∈ B ∧ σ.card = n + 1}, v ∈ G₁.1 →
          v ∉ G₂.1 → (G₁.1 ∩ G₂.1).card = n → RidgeAdjacent n W G₂.1 := by
        intro G₁ G₂ hv₁ hv₂ hc
        have hsub : G₁.1 ∩ G₂.1 ⊆ W ∩ G₂.1 := by
          intro x hx
          obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_inter.mpr ⟨(erase_subset_of_link_eq hW hlink G₁.2.1 hv₁).1
            (Finset.mem_erase.mpr ⟨fun h => hv₂ (by rw [← h]; exact hx₂), hx₁⟩), hx₂⟩
        have hWG : W ≠ G₂.1 := fun h => hWB (by rw [h]; exact G₂.2.1)
        refine ridgeAdjacent_iff_card_inter.mpr ⟨hWG, le_antisymm ?_
          (hc.symm.le.trans (Finset.card_le_card hsub))⟩
        by_contra hlt
        have h1 : W ∩ G₂.1 = W := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [hW]; omega)
        have h2 : W ∩ G₂.1 = G₂.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [G₂.2.2]; omega)
        exact hWG (h1.symm.trans h2)
      by_cases hv₁ : v ∈ F₁.1 <;> by_cases hv₂ : v ∈ F₂.1
      · simp only [φ, hv₁, hv₂, dite_true]
        exact Relation.ReflTransGen.refl
      · simp only [φ, hv₁, hv₂, dite_true, dite_false]
        exact Relation.ReflTransGen.single (hmixed F₁ F₂ hv₁ hv₂ hcard)
      · simp only [φ, hv₁, hv₂, dite_true, dite_false]
        exact Relation.ReflTransGen.single (hmixed F₂ F₁ hv₂ hv₁
          (by rw [Finset.inter_comm]; exact hcard)).symm
      · simp only [φ, hv₁, hv₂, dite_false]
        exact Relation.ReflTransGen.single hadj
    intro σ₁ σ₂
    obtain ⟨F₁, rfl⟩ := hlift σ₁
    obtain ⟨F₂, rfl⟩ := hlift σ₂
    exact Relation.ReflTransGen.lift' φ hstep F₁ F₂
      ((isPseudomanifold_iff.mp hB.isPseudomanifold).2 F₁ F₂)
  · -- connected links
    intro τ hτ hτc
    have hτB : τ ∈ B ∧ v ∉ τ := by
      rcases hmem.mp hτ with h | rfl
      · exact h
      · omega
    have hlinkB := hB.hasConnectedLinks τ hτB.1 hτc
    by_cases hτW : τ ⊆ W
    · -- glue the paths of `link B τ` through `v` along the simplex on `W \ τ`
      have hτne : τ ≠ W := fun h => by rw [h] at hτc; omega
      obtain ⟨x₀, hx₀W, hx₀τ⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨hτW, hτne⟩)
      have hcl : ∀ a ∈ W, a ∉ τ → ∀ b ∈ W, b ∉ τ →
          ({a, b} : Finset ι) ∈ link (unstack B v W) τ := by
        intro a ha haτ b hb hbτ
        refine mem_link_nonempty.mpr ⟨Finset.insert_nonempty a {b}, ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · refine (mem_unstack).mpr (Or.inr ⟨by simp, ?_⟩)
          intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with (rfl | rfl) | hx
          · exact ha
          · exact hb
          · exact hτW hx
      refine ⟨⟨x₀, by simpa using hcl x₀ hx₀W hx₀τ x₀ hx₀W hx₀τ⟩, fun x y hx hy => ?_⟩
      have hR : ∀ a b, ({a, b} : Finset ι) ∈ link (unstack B v W) τ →
          ({b, a} : Finset ι) ∈ link (unstack B v W) τ := fun a b h => by
        rwa [Finset.pair_comm]
      -- every vertex of the link reaches `x₀`
      have hreach : ∀ z, ({z} : Finset ι) ∈ link (unstack B v W) τ →
          Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ link (unstack B v W) τ) z x₀ := by
        intro z hz
        obtain ⟨-, hzdis, hzK⟩ := mem_link_nonempty.mp hz
        have hzv : z ≠ v := fun h => hvnot hzK (by simp [h])
        have hzB : ({z} : Finset ι) ∈ link B τ := by
          refine mem_link_nonempty.mpr ⟨Finset.singleton_nonempty z, hzdis, ?_⟩
          rcases hmem.mp hzK with h | h
          · exact h.1
          · have := congrArg Finset.card h
            rw [Finset.card_union_of_disjoint hzdis, Finset.card_singleton, hW] at this
            omega
        have hx₀B : ({x₀} : Finset ι) ∈ link B τ := by
          refine mem_link_nonempty.mpr ⟨Finset.singleton_nonempty x₀,
            Finset.disjoint_singleton_left.mpr hx₀τ, mem_of_link_eq hn hW hlink
              (Finset.union_subset (Finset.singleton_subset_iff.mpr hx₀W) hτW) (fun h => ?_)
              (by simp)⟩
          have := congrArg Finset.card h
          rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hx₀τ),
            Finset.card_singleton, hW] at this
          omega
        have hpath := hlinkB.2 z x₀ hzB hx₀B
        have key : ∀ a, Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ link B τ) a x₀ →
            a = v ∨ Relation.ReflTransGen
              (fun a b => ({a, b} : Finset ι) ∈ link (unstack B v W) τ) a x₀ := by
          intro a hpa
          induction hpa using Relation.ReflTransGen.head_induction_on with
          | refl => exact Or.inr Relation.ReflTransGen.refl
          | @head a b hab _ ih =>
            by_cases hav : a = v
            · exact Or.inl hav
            obtain ⟨-, habdis, habK⟩ := mem_link_nonempty.mp hab
            have haτ : a ∉ τ := Finset.disjoint_left.mp habdis (by simp)
            have hbτ : b ∉ τ := Finset.disjoint_left.mp habdis (by simp)
            rcases ih with rfl | ih
            · -- `a` is a neighbor of `v`, so it lies in `W`
              have haW : a ∈ W := (erase_subset_of_link_eq hW hlink habK (by simp)).1
                (Finset.mem_erase.mpr ⟨hav, by simp⟩)
              exact Or.inr (Relation.ReflTransGen.single (hcl a haW haτ x₀ hx₀W hx₀τ))
            · by_cases hbv' : b = v
              · exfalso
                rcases ih.cases_head with h | ⟨c, hc, -⟩
                · exact hvW (by rw [← hbv', h]; exact hx₀W)
                · obtain ⟨-, -, hcK⟩ := mem_link_nonempty.mp hc
                  exact hvnot hcK (by simp [hbv'])
              refine Or.inr (Relation.ReflTransGen.head ?_ ih)
              refine mem_link_nonempty.mpr ⟨Finset.insert_nonempty a {b}, habdis,
                (mem_unstack).mpr (Or.inl ⟨habK, ?_⟩)⟩
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨⟨fun h => hav h.symm, fun h => hbv' h.symm⟩, hτB.2⟩
        rcases key z hpath with h | h
        · exact absurd h hzv
        · exact h
      exact (hreach x hx).trans (reflTransGen_symm hR (hreach y hy))
    · -- away from `W` the link does not change
      have heq : link (unstack B v W) τ = link B τ := by
        refine SetLike.ext fun ρ => ?_
        simp only [mem_link_nonempty]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        rw [hmem]
        constructor
        · rintro (h | h)
          · exact h.1
          · exact absurd (h ▸ Finset.subset_union_right) hτW
        · intro h
          refine Or.inl ⟨h, fun hv => hτW ?_⟩
          intro x hx
          exact (erase_subset_of_link_eq hW hlink h hv).1
            (Finset.mem_erase.mpr ⟨fun h' => hτB.2 (h' ▸ hx), Finset.mem_union_right _ hx⟩)
      rw [heq]
      exact hlinkB

/-- Unstacking removes the vertex `v`. -/
theorem ncard_vertices_unstack_lt :
    Set.ncard {x | ({x} : Finset ι) ∈ unstack B v W} < Set.ncard {x | ({x} : Finset ι) ∈ B} := by
  have hvW := notMem_of_link_eq hn hW hlink
  have hmem : ∀ {ρ : Finset ι}, ρ ∈ unstack B v W ↔ (ρ ∈ B ∧ v ∉ ρ) ∨ ρ = W :=
    fun {ρ} => mem_unstack_iff hn hW hlink hWB ρ
  have hfin : {x | ({x} : Finset ι) ∈ B}.Finite :=
    (hB.finite.preimage Finset.singleton_injective.injOn)
  refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun h => ?_⟩) hfin
  · rcases hmem.mp hx with h | h
    · exact h.1
    · rw [← h] at hW
      simp at hW
      omega
  · have hv : v ∈ {x | ({x} : Finset ι) ∈ B} := singleton_mem_of_link_eq hn hW hlink
    rw [← h] at hv
    rcases hmem.mp hv with h' | h'
    · exact h'.2 (Finset.mem_singleton_self v)
    · rw [← h'] at hW
      simp at hW
      omega

end LinkFacts

/-! ### Vertices of degree `n + 1` -/

/-- In an `n`-pseudomanifold (`n ≥ 1`), a vertex of degree `n + 1` has as link the boundary of
the simplex on its neighbors. -/
theorem link_eq_simplexBoundary_of_degree_eq {B : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hn : 1 ≤ n) (hB : IsClosedPseudomanifold B n) {v : ι} (hv : ({v} : Finset ι) ∈ B)
    (hdeg : degree B v = n + 1) :
    ∃ W : Finset ι, W.card = n + 1 ∧ link B {v} = simplexBoundary W := by
  classical
  have hweak := hB.isWeakPseudomanifold
  have hpure := hweak.isPure
  have hfinN : {x | ({x} : Finset ι) ∈ link B {v}}.Finite :=
    (hB.finite.preimage Finset.singleton_injective.injOn).subset fun x hx =>
      mem_of_mem_of_subset (insert_mem_link_singleton hx) (by simp) (by simp)
  set N := hfinN.toFinset with hN
  have hNmem : ∀ {x}, x ∈ N ↔ ({x} : Finset ι) ∈ link B {v} := fun {x} => hfinN.mem_toFinset
  have hNcard : N.card = n + 1 := by
    rw [← hdeg, degree, ← Set.ncard_coe_finset, hfinN.coe_toFinset]
  have hvN : v ∉ N := fun h => notMem_of_mem_link_singleton (hNmem.mp h) (by simp)
  -- a subset of `N` spans a face with `v` if it lies in a face containing `v`
  have hsubN : ∀ {F}, F ∈ B → v ∈ F → F.erase v ⊆ N := by
    intro F hF hvF x hx
    refine hNmem.mpr (mem_link_singleton_of (Finset.singleton_nonempty x)
      (by simpa using (Finset.ne_of_mem_erase hx).symm) ?_)
    refine mem_of_mem_of_subset hF ?_ (by simp)
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hvF
    · rw [Finset.mem_singleton.mp hy]; exact Finset.mem_of_mem_erase hx
  obtain ⟨F, hF, hvF, hFc⟩ := hpure.exists_coface hv
  have hvF' : v ∈ F := Finset.singleton_subset_iff.mp hvF
  have hFe : (F.erase v).card = n := by rw [Finset.card_erase_of_mem hvF', hFc]; rfl
  obtain ⟨a, haN, haF⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨hsubN hF hvF', fun h => by rw [h] at hFe; omega⟩)
  have hNa : N = insert a (F.erase v) := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset haN (hsubN hF hvF'))
    (by rw [Finset.card_insert_of_notMem haF, hFe, hNcard])).symm
  -- for every `b ∈ N`, the set `insert v (N.erase b)` is a facet
  have hall : ∀ b ∈ N, insert v (N.erase b) ∈ B := by
    intro b hb
    by_cases hba : b = a
    · subst hba
      rw [hNa, Finset.erase_insert haF, Finset.insert_erase hvF']
      exact hF
    · have hbF : b ∈ F.erase v := by
        rw [hNa] at hb
        rcases Finset.mem_insert.mp hb with h | h
        · exact absurd h hba
        · exact h
      have hbv : b ≠ v := Finset.ne_of_mem_erase hbF
      have hbF' : b ∈ F := Finset.mem_of_mem_erase hbF
      have hρc : (F.erase b).card = n := by rw [Finset.card_erase_of_mem hbF', hFc]; rfl
      have hρ : B.IsRidge n (F.erase b) := isRidge_iff.mpr
        ⟨mem_of_mem_of_subset hF (Finset.erase_subset b F)
          (Finset.card_pos.mp (by omega)), hρc⟩
      obtain ⟨-, σ₁, σ₂, h12, hset⟩ := isInteriorRidge_iff_exists_pair.mp
        (isInteriorRidge_of_closed hweak hB.2 hρ)
      have hFinc : F ∈ B.incidentFacets n (F.erase b) :=
        mem_incidentFacets_iff.mpr ⟨hF, Finset.erase_subset b F, hFc⟩
      obtain ⟨G, hGinc, hGF⟩ : ∃ G ∈ B.incidentFacets n (F.erase b), G ≠ F := by
        rw [hset] at hFinc ⊢
        rcases hFinc with h | h
        · exact ⟨σ₂, Or.inr rfl, fun h' => h12 (h.symm.trans h'.symm)⟩
        · exact ⟨σ₁, Or.inl rfl, fun h' => h12 (h'.trans (Set.mem_singleton_iff.mp h))⟩
      obtain ⟨hGB, hρG, hGc⟩ := mem_incidentFacets_iff.mp hGinc
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_sdiff_of_subset hρG, hGc, hρc]; omega : (G \ F.erase b).card = 1)
      have hzG : z ∈ G \ F.erase b := hz ▸ Finset.mem_singleton_self z
      have hG : G = insert z (F.erase b) := by
        ext t
        constructor
        · intro ht
          by_cases htρ : t ∈ F.erase b
          · exact Finset.mem_insert_of_mem htρ
          · have : t ∈ G \ F.erase b := Finset.mem_sdiff.mpr ⟨ht, htρ⟩
            rw [hz] at this
            rw [Finset.mem_singleton.mp this]
            exact Finset.mem_insert_self z _
        · intro ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact (Finset.mem_sdiff.mp hzG).1
          · exact hρG ht
      have hvρ : v ∈ F.erase b := Finset.mem_erase.mpr ⟨fun h => hbv h.symm, hvF'⟩
      have hzb : z ≠ b := by
        rintro rfl
        exact hGF (by rw [hG, Finset.insert_erase hbF'])
      have hzv : z ≠ v := fun h => (Finset.mem_sdiff.mp hzG).2 (h ▸ hvρ)
      have hzN : z ∈ N := hsubN hGB (hG ▸ Finset.mem_insert_of_mem hvρ)
        (Finset.mem_erase.mpr ⟨hzv, (Finset.mem_sdiff.mp hzG).1⟩)
      have hza : z = a := by
        rw [hNa] at hzN
        rcases Finset.mem_insert.mp hzN with h | h
        · exact h
        · exact absurd (Finset.mem_erase.mpr ⟨hzb, Finset.mem_of_mem_erase h⟩)
            (Finset.mem_sdiff.mp hzG).2
      subst hza
      convert hGB using 1
      rw [hG, hNa]
      ext t
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨htb, rfl | ⟨htv, htF⟩⟩)
        · exact Or.inr ⟨hbv.symm, hvF'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨htb, htF⟩
      · rintro (rfl | ⟨htb, htF⟩)
        · exact Or.inr ⟨hzb, Or.inl rfl⟩
        · by_cases htv : t = v
          · exact Or.inl htv
          · exact Or.inr ⟨htb, Or.inr ⟨htv, htF⟩⟩
  refine ⟨N, hNcard, ?_⟩
  ext ρ
  constructor
  · intro hρ
    have hρN : ρ ⊆ N := fun x hx => hNmem.mpr (mem_of_mem_of_subset hρ
      (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x))
    refine mem_simplexBoundary.mpr ⟨nonempty_of_mem hρ,
      Finset.ssubset_iff_subset_ne.mpr ⟨hρN, fun h => ?_⟩⟩
    have := hpure.card_le (insert_mem_link_singleton hρ)
    rw [Finset.card_insert_of_notMem (notMem_of_mem_link_singleton hρ), h, hNcard] at this
    omega
  · intro hρ
    obtain ⟨hne, hss⟩ := mem_simplexBoundary.mp hρ
    obtain ⟨b, hbN, hbρ⟩ := Finset.exists_of_ssubset hss
    refine mem_link_singleton_of hne (fun h => hvN (hss.subset h))
      (mem_of_mem_of_subset (hall b hbN) ?_ (Finset.insert_nonempty v ρ))
    exact Finset.insert_subset_insert v fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hbρ (h ▸ hx), hss.subset hx⟩

/-- In an `n`-pseudomanifold (`n ≥ 1`) other than the boundary of a simplex, a vertex of degree
`n + 1` is a stacking vertex. -/
theorem isStackingVertex_of_degree_eq {B : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hn : 1 ≤ n) (hB : IsClosedPseudomanifold B n)
    (hne : ∀ V : Finset ι, V.card = n + 2 → B ≠ simplexBoundary V) {v : ι}
    (hv : ({v} : Finset ι) ∈ B) (hdeg : degree B v = n + 1) : IsStackingVertex B n v := by
  obtain ⟨W, hW, hlink⟩ := link_eq_simplexBoundary_of_degree_eq hn hB hv hdeg
  have hWB := notMem_of_link_eq_of_ne hn hB.isPseudomanifold hW hlink hne
  have hmem : ∀ {ρ : Finset ι}, ρ ∈ unstack B v W ↔ (ρ ∈ B ∧ v ∉ ρ) ∨ ρ = W :=
    fun {ρ} => mem_unstack_iff hn hW hlink hWB ρ
  refine ⟨unstack B v W, W, isClosedPseudomanifold_unstack hn hB hW hlink hWB,
    hmem.mpr (Or.inr rfl), hW, fun h => ?_, (stellarSubdivision_unstack hn hB hW hlink hWB).symm⟩
  rcases hmem.mp h with h' | h'
  · exact h'.2 (Finset.mem_singleton_self v)
  · rw [← h'] at hW
    simp at hW
    omega

end TopComb.Pseudomanifold
