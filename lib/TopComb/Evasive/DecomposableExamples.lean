module

public import TopComb.Evasive.Decomposable
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector

/-!
# Vertex-decomposable, shellable and constructible complexes: examples

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.4, pp. 242–243. The examples show that
the implications between the classes of `TopComb.Evasive.Decomposable` cannot be reversed, and that
neither of the classes of nonevasive and of vertex-decomposable complexes contains the other.

* `TopComb.twoTriangles`: two triangles with a common vertex. This complex is pure and nonevasive,
  but neither shellable nor vertex-decomposable.
* `TopComb.isVertexDecomposable_twoPoints`, `TopComb.not_isNonevasive_twoPoints`: two points form a
  vertex-decomposable complex that is not nonevasive.
* `TopComb.tenTriangles`: a complex with six vertices and ten triangles that is shellable but not
  vertex-decomposable.
* `TopComb.gluedTriangles`: a complex with ten vertices and twenty-one triangles that is
  constructible but not shellable. It is the union of two shellable complexes that meet in a path
  with two edges. No edge is in only one triangle, so the complex is not collapsible, but its
  reduced Euler characteristic is zero, so a shelling would give a collapse to a point.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-! ### Criteria -/

/-- If a complex is shellable of dimension `d` and has two different faces of dimension `d`, then
there are two such faces whose intersection has dimension `d - 1`. -/
theorem IsShellable.exists_card_inter [DecidableEq ι] (h : K.IsShellable d) {s t : Finset ι}
    (hs : s ∈ K) (hsd : s.card = d + 1) (ht : t ∈ K) (htd : t.card = d + 1) (hst : s ≠ t) :
    ∃ u ∈ K, ∃ v ∈ K, u.card = d + 1 ∧ v.card = d + 1 ∧ (u ∩ v).card = d := by
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.1 h
  rw [isShellingOrder_iff_finset] at hF
  have hmem : ∀ i, F i ∈ ofFacets F := fun i =>
    mem_ofFacets_iff.2 ⟨Finset.card_pos.1 (hF.1 i ▸ Nat.succ_pos d), i, Finset.Subset.rfl⟩
  have key : ∀ i j, i < j → ∃ u ∈ ofFacets F, ∃ v ∈ ofFacets F,
      u.card = d + 1 ∧ v.card = d + 1 ∧ (u ∩ v).card = d := fun i j hij => by
    obtain ⟨k, x, -, hx, -, hk⟩ := hF.2 i j hij
    refine ⟨F k, hmem k, F j, hmem j, hF.1 k, hF.1 j, ?_⟩
    rw [hk, Finset.card_erase_of_mem hx, hF.1 j, Nat.add_sub_cancel]
  obtain ⟨-, i, hi⟩ := mem_ofFacets_iff.1 hs
  obtain ⟨-, j, hj⟩ := mem_ofFacets_iff.1 ht
  have hij : i ≠ j := by
    rintro rfl
    exact hst ((Finset.eq_of_subset_of_card_le hi (by rw [hF.1, hsd])).trans
      (Finset.eq_of_subset_of_card_le hj (by rw [hF.1, htd])).symm)
  rcases hij.lt_or_gt with h | h
  exacts [key _ _ h, key _ _ h]

/-- A shellable complex different from `⊥` whose reduced Euler characteristic is zero is
collapsible. -/
theorem IsShellable.collapsible_of_reducedEulerChar_eq_zero (h : K.IsShellable d) (hK : K ≠ ⊥)
    (hχ : K.reducedEulerChar = 0) : Collapsible K := by
  refine h.collapsible_of_hNumber_eq_zero hK ?_
  rw [hNumber_self h.finite_faces fun _ hσ => h.isPure.card_le hσ, hχ, mul_zero]

/-- A pure complex has no maximal face that is smaller than another face. -/
theorem not_isPure_of_card_lt [DecidableEq ι] {σ τ : Finset ι} (hσ : σ ∈ K)
    (hmax : ∀ x, x ∉ σ → insert x σ ∉ K) (hτ : τ ∈ K) (hcard : σ.card < τ.card) :
    ¬ ∃ d, K.IsPure d := by
  rintro ⟨d, hd⟩
  obtain ⟨ω, hω, hsub, hωd⟩ := hd.exists_coface hσ
  have hne : σ ≠ ω := fun e => by
    have := hd.card_le hτ
    rw [e] at hcard
    omega
  obtain ⟨x, hxω, hxσ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
  exact hmax x hxσ ((K.isRelLowerSet_faces hω).2 (Finset.insert_subset hxω hsub)
    (Finset.insert_nonempty _ _))

/-! ### Two triangles with a common vertex -/

/-- Two triangles with a common vertex. -/
def twoTriangles : PreAbstractSimplicialComplex (Fin 5) := ofFacets ![{0, 1, 2}, {0, 3, 4}]

/-- Membership in `twoTriangles`. -/
theorem mem_twoTriangles {σ : Finset (Fin 5)} :
    σ ∈ twoTriangles ↔ σ.Nonempty ∧ ∃ i, σ ⊆ ![{0, 1, 2}, {0, 3, 4}] i := mem_ofFacets_iff

/-- Two triangles with a common vertex form a pure complex. -/
theorem isPure_twoTriangles : twoTriangles.IsPure 2 := isPure_ofFacets (by decide)

/-- Two triangles with a common vertex form a nonevasive complex, since it is a cone. -/
theorem isNonevasive_twoTriangles : IsNonevasive twoTriangles := by
  refine .of_isCone (c := 0) ⟨mem_twoTriangles.2 (by decide), fun σ hσ => ?_⟩ (Set.toFinite _)
  obtain ⟨-, i, hi⟩ := mem_twoTriangles.1 hσ
  have h₀ : ∀ i, (0 : Fin 5) ∈ (![{0, 1, 2}, {0, 3, 4}] : Fin 2 → Finset (Fin 5)) i := by decide
  exact mem_twoTriangles.2 ⟨Finset.insert_nonempty _ _, i, Finset.insert_subset (h₀ i) hi⟩

/-- Two triangles with a common vertex do not form a shellable complex. -/
theorem not_isShellable_twoTriangles (d : ℕ) : ¬ twoTriangles.IsShellable d := fun h => by
  have h₁ : ({0, 1, 2} : Finset (Fin 5)) ∈ twoTriangles := mem_twoTriangles.2 (by decide)
  have h₂ : ({0, 3, 4} : Finset (Fin 5)) ∈ twoTriangles := mem_twoTriangles.2 (by decide)
  obtain rfl : d = 2 := by
    obtain ⟨τ, hτ, -, hd⟩ := h.isPure.exists_coface h₁
    have h₃ := h.isPure.card_le h₁
    have h₄ := isPure_twoTriangles.card_le hτ
    have h₅ : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
    omega
  obtain ⟨u, hu, v, hv, hu₃, hv₃, huv⟩ := IsShellable.exists_card_inter h h₁ (by decide) h₂
    (by decide) (by decide)
  have key : ∀ w ∈ twoTriangles, w.card = 3 → w = {0, 1, 2} ∨ w = {0, 3, 4} := fun w hw hw₃ => by
    obtain ⟨-, i, hi⟩ := mem_twoTriangles.1 hw
    fin_cases i
    · exact Or.inl (Finset.eq_of_subset_of_card_le hi (by rw [hw₃]; decide))
    · exact Or.inr (Finset.eq_of_subset_of_card_le hi (by rw [hw₃]; decide))
  rcases key u hu hu₃ with rfl | rfl <;> rcases key v hv hv₃ with rfl | rfl <;>
    exact absurd huv (by decide)

/-- **A nonevasive complex need not be vertex-decomposable**, even if it is pure: two triangles with
a common vertex. -/
theorem not_isVertexDecomposable_twoTriangles : ¬ IsVertexDecomposable twoTriangles :=
  fun h => not_isShellable_twoTriangles 2 (h.isShellable isPure_twoTriangles)

/-! ### Two points -/

/-- Two points form a vertex-decomposable complex. -/
theorem isVertexDecomposable_twoPoints :
    IsVertexDecomposable (ofFacets ![{0}, {1}] : PreAbstractSimplicialComplex (Fin 2)) := by
  have hmem {σ : Finset (Fin 2)} : σ ∈ ofFacets ![{0}, {1}] ↔ σ.Nonempty ∧
    ∃ i, σ ⊆ ![{0}, {1}] i := mem_ofFacets_iff
  refine .of_link_deletion (v := 1) ⟨0, isPure_ofFacets (by decide)⟩ (hmem.2 (by decide)) ?_ ?_
  · convert IsVertexDecomposable.bot
    refine eq_bot_iff.2 fun σ hσ => ?_
    obtain ⟨hne, hdis, hσ⟩ := mem_link_nonempty.1 hσ
    rw [hmem] at hσ
    have key : ∀ σ : Finset (Fin 2), σ.Nonempty → Disjoint σ {1} →
        ¬ ∃ i, σ ∪ {1} ⊆ (![{0}, {1}] : Fin 2 → Finset (Fin 2)) i := by decide
    exact (key σ hne hdis hσ.2).elim
  · convert isVertexDecomposable_simplex ({0} : Finset (Fin 2))
    refine SetLike.ext fun σ => ?_
    rw [mem_deletion, hmem, mem_simplex]
    revert σ
    decide

/-- Two points do not form a nonevasive complex. -/
theorem not_isNonevasive_twoPoints :
    ¬ IsNonevasive (ofFacets ![{0}, {1}] : PreAbstractSimplicialComplex (Fin 2)) := fun h => by
  have hmem {σ : Finset (Fin 2)} : σ ∈ (ofFacets ![{0}, {1}]).faces ↔ σ.Nonempty ∧
    ∃ i, σ ⊆ ![{0}, {1}] i := mem_ofFacets_iff
  have hχ := h.reducedEulerChar_eq_zero
  have hfin : (ofFacets ![{0}, {1}] : PreAbstractSimplicialComplex (Fin 2)).faces.Finite :=
    Set.toFinite _
  have hT : hfin.toFinset = ({{0}, {1}} : Finset (Finset (Fin 2))) := by
    ext σ
    rw [Set.Finite.mem_toFinset, hmem]
    revert σ
    decide
  rw [reducedEulerChar_def, eulerChar_eq_sum_toFinset hfin, hT] at hχ
  revert hχ
  decide

/-! ### A shellable complex that is not vertex-decomposable -/

/-- Ten triangles with six vertices, in the order of a shelling. -/
def tenTriangles : Fin 10 → Finset (Fin 6) :=
  ![{0, 1, 5}, {0, 3, 5}, {0, 3, 4}, {0, 2, 4}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {1, 2, 3},
    {1, 2, 4}, {1, 2, 5}]

/-- The ten triangles generate a shellable complex. -/
theorem isShellable_tenTriangles : (ofFacets tenTriangles).IsShellable 2 :=
  isShellable_iff.2 ⟨10, tenTriangles, isShellingOrder_iff_finset.2 (by decide +kernel), rfl⟩

/-- **A shellable complex need not be vertex-decomposable.** For each vertex `v` other than `3` the
deletion of `v` in the complex generated by the ten triangles is not pure. The deletion of the
vertex `3` is a triangulated Möbius band, and no deletion of a vertex in it is pure. -/
theorem not_isVertexDecomposable_tenTriangles : ¬ IsVertexDecomposable (ofFacets tenTriangles) := by
  -- for `v ≠ 3`, an edge that is maximal in the deletion of `v`, and a triangle without `v`
  let e : Fin 6 → Finset (Fin 6) := ![{4, 5}, {2, 5}, {1, 4}, ∅, {0, 2}, {0, 1}]
  let t : Fin 6 → Finset (Fin 6) :=
    ![{1, 2, 4}, {0, 2, 4}, {0, 1, 5}, ∅, {0, 1, 5}, {0, 2, 4}]
  have key : ∀ v, v ≠ 3 → (v ∉ e v ∧ v ∉ t v ∧ 3 ∉ e v ∧ 3 ∉ t v) ∧
      ((e v).card = 2 ∧ (t v).card = 3) ∧ ((∃ i, e v ⊆ tenTriangles i) ∧
      ∃ i, t v ⊆ tenTriangles i) ∧
      ∀ x, x ∉ e v → x ≠ v → ¬ ∃ i, insert x (e v) ⊆ tenTriangles i := by
    decide +kernel
  have hne : ∀ {σ : Finset (Fin 6)} {n : ℕ}, σ.card = n + 1 → σ.Nonempty := fun h =>
    Finset.card_pos.1 (h ▸ Nat.succ_pos _)
  intro h
  obtain ⟨-, h | ⟨v, -, -, h⟩⟩ := isVertexDecomposable_iff.1 h
  · exact (h ▸ (mem_ofFacets_iff.2 ⟨by decide, 0, Finset.Subset.rfl⟩ :
      tenTriangles 0 ∈ ofFacets tenTriangles) :
      tenTriangles 0 ∈ (⊥ : PreAbstractSimplicialComplex (Fin 6))).elim
  have hv : v = 3 := by
    by_contra hv
    obtain ⟨⟨hvσ, hvτ, -, -⟩, ⟨hσ₂, hτ₃⟩, ⟨hσ, hτ⟩, hmax⟩ := key v hv
    refine not_isPure_of_card_lt (σ := e v) (τ := t v)
      (mem_deletion.2 ⟨mem_ofFacets_iff.2 ⟨hne hσ₂, hσ⟩, fun h =>
        hvσ (Finset.singleton_subset_iff.1 h)⟩)
      (fun x hx h => ?_) (mem_deletion.2 ⟨mem_ofFacets_iff.2 ⟨hne hτ₃, hτ⟩, fun h =>
        hvτ (Finset.singleton_subset_iff.1 h)⟩) (by omega) h.exists_isPure
    obtain ⟨h, hvx⟩ := mem_deletion.1 h
    exact hmax x hx (fun e => hvx (e ▸ Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)))
      (mem_ofFacets_iff.1 h).2
  subst hv
  obtain ⟨-, h | ⟨w, hw, -, h⟩⟩ := isVertexDecomposable_iff.1 h
  · have hmem : tenTriangles 0 ∈ deletion (ofFacets tenTriangles) {3} :=
      mem_deletion.2 ⟨mem_ofFacets_iff.2 ⟨by decide, 0, Finset.Subset.rfl⟩, by decide⟩
    exact (h ▸ hmem : tenTriangles 0 ∈ (⊥ : PreAbstractSimplicialComplex (Fin 6))).elim
  have hw₃ : w ≠ 3 := fun e => (mem_deletion.1 hw).2 (e ▸ Finset.Subset.rfl)
  obtain ⟨⟨hwσ, hwτ, hσ', hτ'⟩, ⟨hσ₂, hτ₃⟩, ⟨hσ, hτ⟩, hmax⟩ := key w hw₃
  refine not_isPure_of_card_lt (σ := e w) (τ := t w)
    (mem_deletion.2 ⟨mem_deletion.2 ⟨mem_ofFacets_iff.2 ⟨hne hσ₂, hσ⟩, fun h =>
      hσ' (Finset.singleton_subset_iff.1 h)⟩, fun h => hwσ (Finset.singleton_subset_iff.1 h)⟩)
    (fun x hx h => ?_)
    (mem_deletion.2 ⟨mem_deletion.2 ⟨mem_ofFacets_iff.2 ⟨hne hτ₃, hτ⟩, fun h =>
      hτ' (Finset.singleton_subset_iff.1 h)⟩, fun h => hwτ (Finset.singleton_subset_iff.1 h)⟩)
    (by omega) h.exists_isPure
  obtain ⟨h, hwx⟩ := mem_deletion.1 h
  exact hmax x hx (fun e => hwx (e ▸ Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)))
    (mem_ofFacets_iff.1 (mem_deletion.1 h).1).2

/-! ### A constructible complex that is not shellable -/

/-- Nine triangles with the vertices `0, …, 5`, in the order of a shelling. The edges `{3, 5}` and
`{2, 5}` are in one triangle each, and all other edges are in at least two triangles. -/
def nineTriangles : Fin 9 → Finset (Fin 10) :=
  ![{0, 1, 4}, {0, 1, 5}, {0, 2, 4}, {0, 2, 3}, {0, 3, 5}, {2, 3, 4}, {1, 3, 4}, {1, 2, 3},
    {1, 2, 5}]

/-- Twelve triangles with the vertices `2, 3, 5, …, 9`, in the order of a shelling. They arise from
`nineTriangles` if the vertices `0, 1, 4` are renamed to `6, 7, 8` and the edge `{2, 3}` is
subdivided by the vertex `9`. -/
def twelveTriangles : Fin 12 → Finset (Fin 10) :=
  ![{6, 7, 8}, {5, 6, 7}, {2, 6, 8}, {2, 6, 9}, {3, 6, 9}, {3, 5, 6}, {2, 8, 9}, {3, 8, 9},
    {3, 7, 8}, {3, 7, 9}, {2, 7, 9}, {2, 5, 7}]

/-- The union of the complexes generated by `nineTriangles` and `twelveTriangles`. -/
def gluedTriangles : PreAbstractSimplicialComplex (Fin 10) :=
  ofFacets nineTriangles ⊔ ofFacets twelveTriangles

/-- Membership in `gluedTriangles`. -/
theorem mem_gluedTriangles {σ : Finset (Fin 10)} : σ ∈ gluedTriangles ↔ σ.Nonempty ∧
    ((∃ i, σ ⊆ nineTriangles i) ∨ ∃ i, σ ⊆ twelveTriangles i) := by
  rw [gluedTriangles, mem_sup, mem_ofFacets_iff, mem_ofFacets_iff, ← and_or_left]

/-- The nine triangles generate a shellable complex. -/
theorem isShellable_nineTriangles : (ofFacets nineTriangles).IsShellable 2 :=
  isShellable_iff.2 ⟨9, _, isShellingOrder_iff_finset.2 (by decide +kernel), rfl⟩

/-- The twelve triangles generate a shellable complex. -/
theorem isShellable_twelveTriangles : (ofFacets twelveTriangles).IsShellable 2 :=
  isShellable_iff.2 ⟨12, _, isShellingOrder_iff_finset.2 (by decide +kernel), rfl⟩

/-- The two parts of `gluedTriangles` meet in the path with the edges `{3, 5}` and `{2, 5}`. -/
theorem ofFacets_nineTriangles_inf_ofFacets_twelveTriangles :
    ofFacets nineTriangles ⊓ ofFacets twelveTriangles = ofFacets ![{3, 5}, {2, 5}] := by
  have key : ∀ i j, nineTriangles i ∩ twelveTriangles j ⊆ {3, 5} ∨
      nineTriangles i ∩ twelveTriangles j ⊆ {2, 5} := by decide +kernel
  refine SetLike.ext fun σ => ?_
  rw [mem_inf, mem_ofFacets_iff, mem_ofFacets_iff, mem_ofFacets_iff]
  constructor
  · rintro ⟨⟨hσ, i, hi⟩, -, j, hj⟩
    rcases key i j with h | h
    exacts [⟨hσ, 0, (Finset.subset_inter hi hj).trans h⟩,
      ⟨hσ, 1, (Finset.subset_inter hi hj).trans h⟩]
  · rintro ⟨hσ, i, hi⟩
    have key' : ∀ i, (∃ j, ![{3, 5}, {2, 5}] i ⊆ nineTriangles j) ∧
        ∃ j, ![{3, 5}, {2, 5}] i ⊆ twelveTriangles j := by decide +kernel
    exact ⟨⟨hσ, (key' i).1.imp fun _ => hi.trans⟩, hσ, (key' i).2.imp fun _ => hi.trans⟩

/-- The complex `gluedTriangles` is constructible. -/
theorem isConstructible_gluedTriangles : IsConstructible gluedTriangles 3 := by
  have hne {m : ℕ} {F : Fin m → Finset (Fin 10)} (i : Fin m) (h : (F i).Nonempty) :
      ofFacets F ≠ ⊥ := fun e =>
    (e ▸ (mem_ofFacets_iff.2 ⟨h, i, Finset.Subset.rfl⟩ : F i ∈ ofFacets F) :
      F i ∈ (⊥ : PreAbstractSimplicialComplex (Fin 10))).elim
  refine .sup (IsShellable.isConstructible isShellable_nineTriangles (hne 0 (by decide)))
    (IsShellable.isConstructible isShellable_twelveTriangles (hne 0 (by decide))) ?_
  rw [ofFacets_nineTriangles_inf_ofFacets_twelveTriangles]
  exact IsShellable.isConstructible (isShellable_iff.2 ⟨2, _, isShellingOrder_iff_finset.2
    (by decide), rfl⟩) (hne 0 (by decide))

/-- The complex `gluedTriangles` has no free pair, since each edge is in at least two triangles. -/
theorem not_isFreePair_gluedTriangles (σ τ : Finset (Fin 10)) :
    ¬ IsFreePair gluedTriangles σ τ := by
  have h₁ : ∀ i, ∀ a ∈ nineTriangles i, (∃ j, nineTriangles j ≠ nineTriangles i ∧
      (nineTriangles i).erase a ⊂ nineTriangles j) ∨ ∃ j, twelveTriangles j ≠ nineTriangles i ∧
      (nineTriangles i).erase a ⊂ twelveTriangles j := by decide +kernel
  have h₂ : ∀ i, ∀ a ∈ twelveTriangles i, (∃ j, nineTriangles j ≠ twelveTriangles i ∧
      (twelveTriangles i).erase a ⊂ nineTriangles j) ∨ ∃ j, twelveTriangles j ≠ twelveTriangles i ∧
      (twelveTriangles i).erase a ⊂ twelveTriangles j := by decide +kernel
  have hK : gluedTriangles = TauCeti.PreAbstractSimplicialComplex.ofGenerators
      (Set.range nineTriangles ∪ Set.range twelveTriangles) := by
    refine SetLike.ext fun σ => ?_
    rw [mem_gluedTriangles, TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators]
    simp only [Set.mem_union, Set.mem_range, or_and_right, exists_or, exists_exists_eq_and]
  rw [hK]
  refine not_isFreePair_of_forall_erase_ssubset ?_ σ τ
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) a ha
  · rcases h₁ i a ha with ⟨j, hj⟩ | ⟨j, hj⟩
    exacts [⟨_, Or.inl ⟨j, rfl⟩, hj⟩, ⟨_, Or.inr ⟨j, rfl⟩, hj⟩]
  · rcases h₂ i a ha with ⟨j, hj⟩ | ⟨j, hj⟩
    exacts [⟨_, Or.inl ⟨j, rfl⟩, hj⟩, ⟨_, Or.inr ⟨j, rfl⟩, hj⟩]

/-- The reduced Euler characteristic of `gluedTriangles` is zero. -/
theorem reducedEulerChar_gluedTriangles : gluedTriangles.reducedEulerChar = 0 := by
  have hfin : gluedTriangles.faces.Finite := Set.toFinite _
  have hT : hfin.toFinset = Finset.univ.filter fun σ : Finset (Fin 10) => σ.Nonempty ∧
      ((∃ i, σ ⊆ nineTriangles i) ∨ ∃ i, σ ⊆ twelveTriangles i) := by
    ext σ
    rw [Set.Finite.mem_toFinset, Finset.mem_filter_univ]
    exact mem_gluedTriangles
  rw [reducedEulerChar_def, eulerChar_eq_sum_toFinset hfin, hT, sub_eq_zero]
  decide +kernel

/-- **A constructible complex need not be shellable.** -/
theorem not_isShellable_gluedTriangles (d : ℕ) : ¬ gluedTriangles.IsShellable d := fun h => by
  have hmem : ({0, 1, 4} : Finset (Fin 10)) ∈ gluedTriangles :=
    mem_gluedTriangles.2 ⟨by decide, Or.inl ⟨0, Finset.Subset.rfl⟩⟩
  refine not_collapsible_of_forall_not_isFreePair not_isFreePair_gluedTriangles hmem (by decide)
    (IsShellable.collapsible_of_reducedEulerChar_eq_zero h (fun e => ?_)
      reducedEulerChar_gluedTriangles)
  exact (e ▸ hmem : ({0, 1, 4} : Finset (Fin 10)) ∈ (⊥ : PreAbstractSimplicialComplex _)).elim

end TopComb
