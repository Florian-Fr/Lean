module

public import TopComb.BierSpheres.Nonpolytopal

/-!
# Infinite families of nonpolytopal Bier spheres

The Bier sphere of `K_{17,8}` is a link in the Bier spheres of the iterated cones over `K_{17,8}`
and in the Bier spheres of the complexes that arise from `K_{17,8}` by adding ghost vertices, that
is, elements of the ground set that are not vertices. Hence these Bier spheres are not polytopal. If
`K` is not a cone and there is at least one additional ghost vertex, the Bier sphere is not a join
of two complexes that have vertices.

## Main results

* `TopComb.Bier.not_isPolytopal_coneComplex`: the iterated cones over `K_{17,8}`.
* `TopComb.Bier.not_isPolytopal_ghostComplex`, `TopComb.Bier.dimension_ghostComplex`,
  `TopComb.Bier.link_ghostComplex`: the complexes with ghost vertices.
* `TopComb.Bier.isIndecomposable_ghostComplex`: these Bier spheres are not joins.

## References

* A. Ferents, I. Limonchenko, *An explicit example of a nonpolytopal Bier sphere*,
  arXiv:2612.02875, Corollaries 2.4 and 2.6.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex

namespace TopComb

/-- The complex `K` is **indecomposable** if it is not the join of two complexes that have vertices.
The complex is a join if there is a set `S` that contains some but not all vertices such that a set
is a face, or empty, whenever its parts in `S` and outside of `S` are faces or empty. -/
def IsIndecomposable {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V) : Prop :=
  ¬ ∃ S : Finset V, (∃ i ∈ K.vertices, i ∈ S) ∧ (∃ i ∈ K.vertices, i ∉ S) ∧
    ∀ σ : Finset V, (σ ∩ S = ∅ ∨ σ ∩ S ∈ K) → (σ \ S = ∅ ∨ σ \ S ∈ K) → σ = ∅ ∨ σ ∈ K

namespace Bier

variable {α : Type*} [Fintype α] [DecidableEq α] {K : Set (Finset α)}

/-! ### Iterated cones -/

omit [Fintype α] [DecidableEq α] in
/-- The `n`-fold iterated cone over `K`. The apexes are the elements of `Fin n`. -/
def coneComplex (K : Set (Finset α)) (n : ℕ) : Set (Finset (α ⊕ Fin n)) := {S | S.toLeft ∈ K}

omit [Fintype α] [DecidableEq α] in
theorem isLowerSet_coneComplex (hK : IsLowerSet K) (n : ℕ) : IsLowerSet (coneComplex K n) :=
  fun _ _ h hS => hK (toLeft_subset_toLeft h) hS

/-- If vectors support the Bier sphere of an iterated cone over `K`, there are vectors for the Bier
sphere of `K`. -/
theorem hasConicSupport_of_coneComplex (hK : IsLowerSet K) (hemp : ∅ ∈ K) (hu : univ ∉ K) {n : ℕ}
    (h : HasConicSupport (bierPre (coneComplex K n) (isLowerSet_coneComplex hK n))
      (Fintype.card (α ⊕ Fin n))) : HasConicSupport (bierPre K hK) (Fintype.card α) := by
  let F : Finset ((α ⊕ Fin n) ⊕ (α ⊕ Fin n)) :=
    ((∅ : Finset α).disjSum univ).disjSum ((∅ : Finset α).disjSum ∅)
  have hcard : F.card = n := by simp [F]
  have key : ∀ S S' : Finset α, S.disjSum S' = ∅ ∨ S.disjSum S' ∈ bierPre K hK →
      F ∪ (S.disjSum S').map ((Function.Embedding.inl).sumMap .inl) = ∅ ∨
        F ∪ (S.disjSum S').map ((Function.Embedding.inl).sumMap .inl) ∈
          bierPre (coneComplex K n) (isLowerSet_coneComplex hK n) := fun S S' hS => by
    have hmem : S ∈ K ∧ S'ᶜ ∉ K ∧ Disjoint S S' := by
      rcases hS with hS | hS
      · obtain ⟨rfl, rfl⟩ := disjSum_eq_empty.mp hS
        exact ⟨hemp, by rwa [compl_empty], disjoint_empty_left _⟩
      · have := hS.2
        change (S.disjSum S').toLeft ∈ K ∧ (S.disjSum S').toRightᶜ ∉ K ∧ _ at this
        rwa [toLeft_disjSum, toRight_disjSum] at this
    rcases (F ∪ (S.disjSum S').map ((Function.Embedding.inl).sumMap .inl)).eq_empty_or_nonempty
      with hne | hne
    · exact .inl hne
    refine .inr (mem_bierPre.mpr ⟨hne, ?_, fun h => hmem.2.1 ?_, disjoint_left.mpr ?_⟩)
    · change Finset.toLeft (Finset.toLeft _) ∈ K
      convert hmem.1
      ext; simp [F]
    · change Finset.toLeft (Finset.toRight _)ᶜ ∈ K at h
      convert h
      ext; simp [F]
    · rintro (x | x) hx hx'
      · simp only [F, mem_toLeft, mem_toRight, mem_union, mem_map] at hx hx'
        exact disjoint_left.mp hmem.2.2 (by simpa using hx) (by simpa using hx')
      · simp [F] at hx'
  have hF : F = ∅ ∨ F ∈ bierPre (coneComplex K n) (isLowerSet_coneComplex hK n) := by
    simpa using key ∅ ∅ (.inl (by simp))
  have := h.of_union_mem hF (L := bierPre K hK) ((Function.Embedding.inl).sumMap .inl)
    (fun σ hσ => by
      have h := key σ.toLeft σ.toRight (.inr (by rwa [toLeft_disjSum_toRight]))
      rw [toLeft_disjSum_toRight] at h
      refine h.resolve_left fun h => ?_
      obtain ⟨x, hx⟩ := hσ.1
      exact notMem_empty _ (h ▸ mem_union_right F (mem_map_of_mem _ hx))) fun i _ => by
      cases i <;> simp [F]
  rwa [hcard, Fintype.card_sum, Fintype.card_fin, Nat.add_sub_cancel] at this

/-- **Corollary 2.4 of arXiv:2612.02875** (A. Ferents and I. Limonchenko). The Bier spheres of the
iterated cones over `K_{17,8}` are not polytopal. -/
theorem not_isPolytopal_coneComplex (n : ℕ) :
    ¬ IsPolytopal (bierPre (coneComplex (universalComplex (Fin 17) 8) n)
      (isLowerSet_coneComplex isLowerSet_universalComplex n)) := fun h =>
  not_hasConicSupport_universalSphere (hasConicSupport_of_coneComplex _ empty_mem_universalComplex
    (univ_notMem_universalComplex (by simp)) (hasConicSupport_of_isPolytopal _
      (Fintype.card_pos_iff.mpr ⟨.inl (.inl 0)⟩) h))

/-- The Bier sphere of the `n`-fold cone over `K_{17,8}` has dimension `n + 24325`. -/
theorem dimension_coneComplex (n : ℕ) :
    dimension (bierPre (coneComplex (universalComplex (Fin 17) 8) n)
      (isLowerSet_coneComplex isLowerSet_universalComplex n)) = (n + 24325 : ℕ) := by
  refine dimension_bierPre _ ?_ ?_ (by
    rw [Fintype.card_sum, card_universal_seventeen, Fintype.card_fin]
    omega)
  · change (∅ : Finset ((Fin 17 ⊕ Level (Fin 17) 8) ⊕ Fin n)).toLeft ∈ universalComplex (Fin 17) 8
    rw [show (∅ : Finset ((Fin 17 ⊕ Level (Fin 17) 8) ⊕ Fin n)).toLeft = ∅ by ext; simp]
    exact empty_mem_universalComplex
  · change (univ : Finset ((Fin 17 ⊕ Level (Fin 17) 8) ⊕ Fin n)).toLeft ∉
      universalComplex (Fin 17) 8
    rw [show (univ : Finset ((Fin 17 ⊕ Level (Fin 17) 8) ⊕ Fin n)).toLeft = univ by ext; simp]
    exact univ_notMem_universalComplex (by simp)

/-! ### Ghost vertices -/

omit [Fintype α] [DecidableEq α] in
/-- The complex `K` on a ground set with `n` additional elements that are not vertices. -/
def ghostComplex (K : Set (Finset α)) (n : ℕ) : Set (Finset (α ⊕ Fin n)) :=
  {S | S.toLeft ∈ K ∧ S.toRight = ∅}

omit [Fintype α] [DecidableEq α] in
theorem isLowerSet_ghostComplex (hK : IsLowerSet K) (n : ℕ) : IsLowerSet (ghostComplex K n) :=
  fun _ _ h hS => ⟨hK (toLeft_subset_toLeft h) hS.1,
    subset_empty.mp (hS.2 ▸ toRight_subset_toRight h)⟩

omit [Fintype α] [DecidableEq α] in
theorem empty_mem_ghostComplex (hemp : ∅ ∈ K) (n : ℕ) : ∅ ∈ ghostComplex K n := by
  constructor
  · rwa [show (∅ : Finset (α ⊕ Fin n)).toLeft = ∅ by ext; simp]
  · ext; simp

omit [DecidableEq α] in
theorem univ_notMem_ghostComplex (hu : univ ∉ K) (n : ℕ) : univ ∉ ghostComplex K n := fun h => by
  have := h.1
  rw [show (univ : Finset (α ⊕ Fin n)).toLeft = univ by ext; simp] at this
  exact hu this

/-- The Bier sphere `B_n` of `K` with `n` additional ghost vertices. -/
abbrev ghostSphere (hK : IsLowerSet K) (n : ℕ) :
    PreAbstractSimplicialComplex ((α ⊕ Fin n) ⊕ (α ⊕ Fin n)) :=
  bierPre (ghostComplex K n) (isLowerSet_ghostComplex hK n)

omit [Fintype α] [DecidableEq α] in
theorem comapComplex_ghostComplex (n : ℕ) :
    comapComplex ((Function.Embedding.refl α).sumMap Fin.castSuccEmb) (ghostComplex K (n + 1)) =
      ghostComplex K n := by
  ext S
  change _ ∧ _ ↔ _ ∧ _
  refine and_congr ?_ ?_
  · rw [show (S.map ((Function.Embedding.refl α).sumMap Fin.castSuccEmb)).toLeft = S.toLeft by
      ext; simp]
  · rw [show (S.map ((Function.Embedding.refl α).sumMap Fin.castSuccEmb)).toRight =
      S.toRight.map Fin.castSuccEmb by ext; simp, map_eq_empty]

/-- The element `w'` for the last ghost vertex `w`. -/
theorem complFace_ghost (n : ℕ) :
    complFace ((Function.Embedding.refl α).sumMap (Fin.castSuccEmb (n := n))) =
      {.inr (.inr (Fin.last n))} := by
  ext ((x | x) | (x | x))
  · simp [complFace]
  · simp [complFace]
  · simp [complFace]
  · simp only [complFace, mem_map, mem_compl, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain rfl := Sum.inr_injective h
      refine congrArg _ (congrArg _ ?_)
      by_contra hne
      exact hy ⟨.inr (x.castPred hne), by simp⟩
    · intro h
      obtain rfl := Sum.inr_injective (Sum.inr_injective h)
      refine ⟨_, ?_, rfl⟩
      rintro ⟨(y | y), hy⟩
      · simp at hy
      · exact (Fin.castSucc_lt_last y).ne (Sum.inr_injective hy)

/-- **Corollary 2.6 of arXiv:2612.02875**, links. The link of the vertex `w'` in the Bier sphere
with `n + 1` ghost vertices, where `w` is the last ghost vertex, is the Bier sphere with `n` ghost
vertices. -/
theorem link_ghostComplex (hK : IsLowerSet K) (n : ℕ) :
    link (ghostSphere hK (n + 1)) {.inr (.inr (Fin.last n))} =
      (ghostSphere hK n).map (Sum.map (Sum.map id Fin.castSucc) (Sum.map id Fin.castSucc)) := by
  have h := link_bierPre_compl ((Function.Embedding.refl α).sumMap (Fin.castSuccEmb (n := n)))
    (isLowerSet_ghostComplex hK (n + 1))
  rw [complFace_ghost] at h
  simp only [comapComplex_ghostComplex] at h
  exact h

/-- If vectors support the Bier sphere with `n` ghost vertices, there are vectors for the Bier
sphere of `K`. -/
theorem hasConicSupport_of_ghostComplex (hK : IsLowerSet K) (hemp : ∅ ∈ K) (hu : univ ∉ K) {n : ℕ}
    (h : HasConicSupport (ghostSphere hK n) (Fintype.card (α ⊕ Fin n))) :
    HasConicSupport (bierPre K hK) (Fintype.card α) := by
  let e : α ↪ α ⊕ Fin n := .inl
  have he : comapComplex e (ghostComplex K n) = K := by
    ext S
    change _ ∧ _ ↔ _
    rw [show (S.map e).toLeft = S by ext; simp [e], and_iff_left (by ext; simp [e])]
  have hlink := link_bierPre_compl e (isLowerSet_ghostComplex hK n)
  simp only [he] at hlink
  by_cases hn : n = 0
  · subst hn
    have h₁ : complFace e = ∅ := by
      ext ((x | x) | (x | x))
      · simp [complFace]
      · exact x.elim0
      · simp [complFace, e]
      · exact x.elim0
    have h₂ := h.of_union_mem (F := ∅) (.inl rfl) (L := bierPre K hK) (e.sumMap e)
      (fun σ hσ => by
        have : σ.image (Sum.map e e) ∈ link (ghostSphere hK 0) (complFace e) :=
          hlink ▸ ⟨σ, hσ, rfl⟩
        rw [h₁] at this
        rw [map_eq_image, union_comm]
        exact (mem_link_nonempty.mp this).2.2) fun i _ => notMem_empty _
    simpa using h₂
  · have hW : univ.map e ∉ ghostComplex K n := fun h => hu (by
      have := h.1
      rwa [show (univ.map e).toLeft = univ by ext; simp [e]] at this)
    have h₁ : univ.map e ≠ univ := fun h => by
      have := h ▸ mem_univ (Sum.inr (α := α) (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n))
      simp [e] at this
    have h₂ := h.of_link_eq (complFace_mem e (isLowerSet_ghostComplex hK n)
      (empty_mem_ghostComplex hemp n) hW h₁) (e.sumMap e) hlink
    have h₃ : (complFace e).card = n := by
      rw [complFace, card_map, card_compl, card_map, card_univ, Fintype.card_sum, Fintype.card_fin,
        Nat.add_sub_cancel_left]
    rwa [h₃, Fintype.card_sum, Fintype.card_fin, Nat.add_sub_cancel] at h₂

/-- **Corollary 2.6 of arXiv:2612.02875** (A. Ferents and I. Limonchenko). The Bier spheres of
`K_{17,8}` with additional ghost vertices are not polytopal. -/
theorem not_isPolytopal_ghostComplex (n : ℕ) :
    ¬ IsPolytopal (ghostSphere (isLowerSet_universalComplex (R := Fin 17) (r := 8)) n) := fun h =>
  not_hasConicSupport_universalSphere (hasConicSupport_of_ghostComplex _ empty_mem_universalComplex
    (univ_notMem_universalComplex (by simp)) (hasConicSupport_of_isPolytopal _
      (Fintype.card_pos_iff.mpr ⟨.inl (.inl 0)⟩) h))

/-- **Corollary 2.6 of arXiv:2612.02875**, dimension. The Bier sphere of `K_{17,8}` with `n` ghost
vertices has dimension `n + 24325`. -/
theorem dimension_ghostComplex (n : ℕ) :
    dimension (ghostSphere (isLowerSet_universalComplex (R := Fin 17) (r := 8)) n) =
      (n + 24325 : ℕ) :=
  dimension_bierPre _ (empty_mem_ghostComplex empty_mem_universalComplex n)
    (univ_notMem_ghostComplex (univ_notMem_universalComplex (by simp)) n) (by
      rw [Fintype.card_sum, card_universal_seventeen, Fintype.card_fin]
      omega)

/-- If `K` is not a cone, that is, if for every `i` some face `σ` of `K` has the property that
`σ ∪ {i}` is not a face, then the Bier sphere of `K` with at least one additional ghost vertex is
not a join of two complexes with vertices. -/
theorem isIndecomposable_bierPre_ghostComplex (hK : IsLowerSet K) (hemp : ∅ ∈ K) (hu : univ ∉ K)
    (hcone : ∀ i, ∃ σ ∈ K, insert i σ ∉ K) (n : ℕ) : IsIndecomposable (ghostSphere hK (n + 1)) := by
  rintro ⟨S, ⟨a, ha, haS⟩, ⟨b, hb, hbS⟩, hjoin⟩
  let w : (α ⊕ Fin (n + 1)) ⊕ (α ⊕ Fin (n + 1)) := .inr (.inr 0)
  -- the elements of a minimal nonface lie on the same side
  have hmin : ∀ M : Finset ((α ⊕ Fin (n + 1)) ⊕ (α ⊕ Fin (n + 1))), M ∉ ghostSphere hK (n + 1) →
      (∀ M' ⊂ M, M' = ∅ ∨ M' ∈ ghostSphere hK (n + 1)) → ∀ x ∈ M, ∀ y ∈ M, x ∈ S → y ∈ S := by
    intro M hM hM' x hx y hy hxS
    by_contra hyS
    refine ((hjoin M (hM' _ ?_) (hM' _ ?_)).resolve_left ?_) |> hM
    · exact ⟨inter_subset_left, fun h => hyS (mem_inter.mp (h hy)).2⟩
    · exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hx)).2 hxS⟩
    · exact fun h => notMem_empty _ (h ▸ hx)
  -- the primed copies of the elements outside a facet of `K`
  have hprime : ∀ φ, Maximal (· ∈ K) φ → ∀ x y : α ⊕ Fin (n + 1), x ∉ φ.map .inl →
      y ∉ φ.map .inl → (.inr x : (α ⊕ Fin (n + 1)) ⊕ (α ⊕ Fin (n + 1))) ∈ S → .inr y ∈ S := by
    intro φ hφ x y hx hy
    refine hmin ((φ.map .inl)ᶜ.map .inr) (fun h => ?_) (fun M' hM' => ?_) _ (by simpa using hx) _
      (by simpa using hy)
    · refine h.2.2.1 ?_
      rw [show ((φ.map .inl)ᶜ.map .inr : Finset ((α ⊕ Fin (n + 1)) ⊕ (α ⊕ Fin (n + 1)))).toRight =
        (φ.map .inl)ᶜ by ext; simp, compl_compl]
      exact ⟨by rw [show (φ.map .inl : Finset (α ⊕ Fin (n + 1))).toLeft = φ by ext; simp]
                exact hφ.1,
        by ext; simp⟩
    · rcases M'.eq_empty_or_nonempty with h | h
      · exact .inl h
      have hl : M'.toLeft = ∅ := by
        ext z
        simp only [mem_toLeft, notMem_empty, iff_false]
        exact fun hz => by simpa using hM'.1 hz
      refine .inr (mem_bierPre.mpr ⟨h, ?_, fun hK' => hM'.2 ?_,
        by rw [hl]; exact disjoint_empty_left _⟩)
      · rw [hl]
        exact empty_mem_ghostComplex hemp _
      · -- the complement is larger than the facet
        have hsub : φ ⊆ (M'.toRightᶜ).toLeft := fun i hi => by
          rw [mem_toLeft, mem_compl, mem_toRight]
          intro h
          have := hM'.1 h
          simp [hi] at this
        have heq := (hφ.eq_of_le hK'.1 hsub)
        intro z hz
        obtain ⟨z, hz, rfl⟩ := mem_map.mp hz
        change .inr z ∈ M'
        by_contra hcon
        have hz' : z ∈ M'.toRightᶜ := mem_compl.mpr fun h => hcon (mem_toRight.mp h)
        rcases z with z | z
        · refine mem_compl.mp ((mem_map' _).mp hz)
            (mem_map.mpr ⟨z, heq.symm ▸ mem_toLeft.mpr hz', rfl⟩)
        · exact notMem_empty _ (hK'.2 ▸ mem_toRight.mpr hz')
  have hfacet : ∀ σ ∈ K, ∃ φ, Maximal (· ∈ K) φ ∧ σ ⊆ φ := fun σ hσ => by
    obtain ⟨φ, h₁, h₂⟩ := (Set.toFinite K).exists_le_maximal hσ
    exact ⟨φ, h₂, h₁⟩
  -- all primed copies lie on the side of `w`
  have hR : ∀ x : α ⊕ Fin (n + 1),
      (.inr x : (α ⊕ Fin (n + 1)) ⊕ (α ⊕ Fin (n + 1))) ∈ S ↔ w ∈ S := by
    intro x
    obtain ⟨φ, hφ, hx⟩ : ∃ φ, Maximal (· ∈ K) φ ∧ x ∉ φ.map .inl := by
      cases x with
      | inl i =>
        obtain ⟨σ, hσ, hi⟩ := hcone i
        obtain ⟨φ, hφ, hsub⟩ := hfacet σ hσ
        refine ⟨φ, hφ, fun h => hi (hK (insert_subset ?_ hsub) hφ.1)⟩
        simpa using h
      | inr j =>
        obtain ⟨φ, hφ, -⟩ := hfacet ∅ hemp
        exact ⟨φ, hφ, by simp⟩
    have hw : (.inr 0 : α ⊕ Fin (n + 1)) ∉ φ.map .inl := by simp
    exact ⟨hprime φ hφ _ _ hx hw, hprime φ hφ _ _ hw hx⟩
  -- the two copies of an element lie on the same side
  have hside : ∀ x ∈ (ghostSphere hK (n + 1)).vertices, (x ∈ S ↔ w ∈ S) := by
    rintro (x | x) hx
    · rw [← hR x]
      have hnon : ({.inl x, .inr x} : Finset ((α ⊕ Fin (n + 1)) ⊕ (α ⊕ Fin (n + 1)))) ∉
          ghostSphere hK (n + 1) := fun h =>
        disjoint_left.mp h.2.2.2 (show x ∈ _ from mem_toLeft.mpr (by simp))
          (mem_toRight.mpr (by simp))
      have hr : ({.inr x} : Finset ((α ⊕ Fin (n + 1)) ⊕ (α ⊕ Fin (n + 1)))) ∈
          ghostSphere hK (n + 1) := by
        refine mem_bierPre.mpr ⟨singleton_nonempty _, ?_, fun h => ?_, ?_⟩
        · rw [show ({.inr x} : Finset ((α ⊕ Fin (n + 1)) ⊕ (α ⊕ Fin (n + 1)))).toLeft = ∅ by
            ext; simp]
          exact empty_mem_ghostComplex hemp _
        · obtain ⟨i, rfl⟩ : ∃ i, x = .inl i := by
            cases x with
            | inl i => exact ⟨i, rfl⟩
            | inr j =>
              have := h.1
              refine (hu ?_).elim
              convert this
              ext; simp
          have h0 : (0 : Fin (n + 1)) ∈ (({Sum.inr (Sum.inl i)} : Finset ((α ⊕ Fin (n + 1)) ⊕
            (α ⊕ Fin (n + 1)))).toRightᶜ).toRight := by simp
          exact notMem_empty _ (h.2 ▸ h0)
        · rw [show ({.inr x} : Finset ((α ⊕ Fin (n + 1)) ⊕ (α ⊕ Fin (n + 1)))).toLeft = ∅ by
            ext; simp]
          exact disjoint_empty_left _
      have hsub : ∀ M' ⊂ ({.inl x, .inr x} : Finset ((α ⊕ Fin (n + 1)) ⊕ (α ⊕ Fin (n + 1)))),
          M' = ∅ ∨ M' ∈ ghostSphere hK (n + 1) := by
        intro M' hM'
        by_cases h₁ : .inl x ∈ M'
        · refine mem_or_eq_empty_of_subset (.inr hx) fun y hy => ?_
          rcases mem_insert.mp (hM'.1 hy) with rfl | h
          · exact mem_singleton_self _
          · exact (hM'.2 (insert_subset h₁ (singleton_subset_iff.mpr
              (mem_singleton.mp h ▸ hy)))).elim
        · refine mem_or_eq_empty_of_subset (.inr hr) fun y hy => ?_
          rcases mem_insert.mp (hM'.1 hy) with rfl | h
          · exact (h₁ hy).elim
          · exact h
      exact ⟨hmin _ hnon hsub _ (by simp) _ (by simp), hmin _ hnon hsub _ (by simp) _ (by simp)⟩
    · exact hR x
  exact hbS ((hside b hb).mpr ((hside a ha).mp haS))

/-- The complex `K_{m,r}` is not a cone. -/
theorem exists_insert_notMem_universalComplex {R : Type*} [Fintype R] [DecidableEq R] {r : ℕ}
    (hr : r < Fintype.card R) (x : R ⊕ Level R r) :
    ∃ σ ∈ universalComplex R r, insert x σ ∉ universalComplex R r := by
  have hmem : ∀ T : Finset R, T.card = r →
      T.disjSum (∅ : Finset (Level R r)) ∈ universalComplex R r := fun T hT => by
    refine ⟨by rw [toLeft_disjSum, hT], by simp⟩
  cases x with
  | inl i =>
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (s := univ.erase i) (n := r) (by
      rw [card_erase_of_mem (mem_univ i), card_univ]
      omega)
    refine ⟨_, hmem T hTc, fun h => ?_⟩
    have h₁ := h.1
    rw [show (insert (.inl i) (T.disjSum (∅ : Finset (Level R r)))).toLeft = insert i T by
      ext; simp, card_insert_of_notMem fun hi => (mem_erase.mp (hT hi)).1 rfl] at h₁
    omega
  | inr T => exact ⟨_, hmem T.1 T.2, fun h => h.2 T (by simp) fun i hi => by simpa using hi⟩

/-- **Corollary 2.6 of arXiv:2612.02875**, indecomposability. For `n ≥ 1` the Bier sphere of
`K_{17,8}` with `n` additional ghost vertices is not a join of two complexes with vertices. -/
theorem isIndecomposable_ghostComplex {n : ℕ} (hn : 1 ≤ n) :
    IsIndecomposable (ghostSphere (isLowerSet_universalComplex (R := Fin 17) (r := 8)) n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact isIndecomposable_bierPre_ghostComplex _ empty_mem_universalComplex
    (univ_notMem_universalComplex (by simp)) (exists_insert_notMem_universalComplex (by simp)) n

end Bier

end TopComb
