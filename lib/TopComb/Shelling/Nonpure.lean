module

public import TopComb.Shelling.FaceLabeling
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.WellFounded
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-!
# Nonpure shellings

Let `P` be a poset of simplices with labelled vertices (`TopComb.FaceLabeling`): the nonempty
simplices of an abstract or of a generalized simplicial complex. A *shelling* is a list
`F₁, F₂, …, F_t` of the maximal simplices such that, for each `k ≥ 2`, the intersection of `F_k`
with `F₁ ∪ ⋯ ∪ F_{k-1}` is pure of dimension `dim F_k - 1`. The maximal simplices may have different
dimensions. The list is a map `F : I → P` from a linear order `I`; in applications `I` may be, for
instance, a set of maximal chains with a lexicographic order, and `I = Fin t` in the definition of
`IsShellable`.

The empty simplex belongs to every complex. So the intersection has to contain a nonempty simplex if
`F_k` is not a single vertex, and it is `{∅}`, of dimension `-1`, if `F_k` is a vertex.

## Main definitions

* `FaceLabeling.attaching F j`: the nonempty simplices in the intersection of `F j` with the earlier
  maximal simplices.
* `FaceLabeling.IsShelling F`, `FaceLabeling.IsShellable`.
* `FaceLabeling.restriction F j`: the set of the vertices `x` of `F j` such that the face opposite
  to `x` lies in an earlier simplex.
* `FaceLabeling.IsSpanning F j`: the simplex `F j` is attached along its entire boundary;
  `FaceLabeling.spanning F` is the set of these simplices.

## Main results

* `FaceLabeling.isShelling_iff`: the criterion for pairs `i < j`; the forms
  `FaceLabeling.isShelling_iff_exists_opposite` and `FaceLabeling.IsShelling.of_exists_opposite`
  with opposite faces are the most convenient ones.
* `FaceLabeling.IsShelling.exists_lt_iff`: a face `σ` of `F j` lies in an earlier simplex if and
  only if `σ` does not contain `restriction F j`. Hence every simplex lies in exactly one interval
  `[restriction F j, F j]` (`FaceLabeling.IsShelling.existsUnique_interval`).
* `FaceLabeling.IsShelling.exists_faceOn_insert`: if `F j` is not spanning, it is attached along a
  cone.
* `FaceLabeling.IsShelling.comp_equiv`: spanning simplices may be moved to any later place of a
  shelling, for instance to the end (`FaceLabeling.IsShelling.exists_spanning_last`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 12.1.1, pp. 211–212.
* A. Björner, M. L. Wachs, *Shellable nonpure complexes and posets. I*, Trans. Amer. Math. Soc. 348
  (1996), 1299–1327.
-/

universe u v w

namespace TopComb.FaceLabeling

variable {P : Type u} {V : Type v} [PartialOrder P] (L : FaceLabeling P V) {I : Type w}
  [LinearOrder I]

/-! ### Definitions -/

omit L in
/-- The nonempty simplices of the intersection of `F j` with the union of the earlier simplices
`F i`, `i < j`. -/
def attaching (F : I → P) (j : I) : Set P := {σ | σ ≤ F j ∧ ∃ i < j, σ ≤ F i}

/-- **Shellings.** The family `F` lists the maximal simplices, each of them once, and for every `j`
that is not the first index the intersection of `F j` with the union of the earlier simplices is
pure of dimension `dim (F j) - 1`: each simplex of it lies in a simplex of it with one vertex less
than `F j`, and it contains a nonempty simplex unless `F j` is a vertex. -/
structure IsShelling (F : I → P) : Prop where
  /-- No simplex of the list is a face of another one. -/
  eq_of_le : ∀ ⦃i j⦄, F i ≤ F j → i = j
  /-- Every simplex is a face of a simplex of the list. -/
  exists_le : ∀ σ, ∃ j, σ ≤ F j
  /-- The intersection has dimension at least `dim (F j) - 1`. -/
  nonempty_attaching : ∀ ⦃i j⦄, i < j → (L.vert (F j)).card = 1 ∨ (attaching F j).Nonempty
  /-- The intersection is pure. -/
  pure : ∀ ⦃j σ⦄, σ ∈ attaching F j → ∃ τ ∈ attaching F j, σ ≤ τ ∧
    (L.vert τ).card + 1 = (L.vert (F j)).card

/-- A finite complex is **shellable** if its maximal simplices can be listed `F₁, …, F_t` such that
the list is a shelling. The maximal simplices need not have the same dimension. -/
def IsShellable : Prop := ∃ (t : ℕ) (F : Fin t → P), L.IsShelling F

open Classical in
/-- The set of the vertices `x` of `F j` such that the face of `F j` opposite to `x` is a face of an
earlier simplex. -/
noncomputable def restriction (F : I → P) (j : I) : Finset V :=
  (L.vert (F j)).filter fun x => ∃ i < j, L.OppositeLE (F j) x (F i)

/-- The simplex `F j` is **spanning** if it is attached along its entire boundary: for each vertex
the opposite face is a face of an earlier simplex. The first simplex is not spanning. -/
def IsSpanning (F : I → P) (j : I) : Prop := L.restriction F j = L.vert (F j)

/-- The set `Σ` of the spanning simplices of a shelling. -/
def spanning (F : I → P) : Set P := {σ | ∃ j, L.IsSpanning F j ∧ F j = σ}

variable {L} {F : I → P} {i j : I}

omit L in
theorem mem_attaching {σ : P} : σ ∈ attaching F j ↔ σ ≤ F j ∧ ∃ i < j, σ ≤ F i := Iff.rfl

theorem mem_restriction {x : V} :
    x ∈ L.restriction F j ↔ x ∈ L.vert (F j) ∧ ∃ i < j, L.OppositeLE (F j) x (F i) := by
  classical
  exact Finset.mem_filter

theorem restriction_subset : L.restriction F j ⊆ L.vert (F j) := fun _ hx =>
  (mem_restriction.mp hx).1

theorem isSpanning_iff_subset : L.IsSpanning F j ↔ L.vert (F j) ⊆ L.restriction F j :=
  ⟨fun h => h.superset, fun h => restriction_subset.antisymm h⟩

/-- The restriction set of the first simplex is empty. -/
theorem restriction_eq_empty_of_forall_le (h : ∀ i, j ≤ i) : L.restriction F j = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hx =>
    let ⟨_, i, hi, _⟩ := mem_restriction.mp hx
    (h i).not_gt hi

/-- The first simplex is not spanning. -/
theorem not_isSpanning_of_forall_le (h : ∀ i, j ≤ i) : ¬ L.IsSpanning F j := fun hj =>
  (L.vert_nonempty (F j)).ne_empty (hj.symm.trans (restriction_eq_empty_of_forall_le h))

/-! ### The list of the maximal simplices -/

theorem IsShelling.injective (hF : L.IsShelling F) : Function.Injective F := fun _ _ h =>
  hF.eq_of_le h.le

/-- The simplices of the list are the maximal ones. -/
theorem IsShelling.isMax_iff (hF : L.IsShelling F) {σ : P} : IsMax σ ↔ ∃ j, F j = σ := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := hF.exists_le σ
    exact ⟨j, (h.eq_of_le hj).symm⟩
  · rintro ⟨j, rfl⟩ τ hτ
    obtain ⟨i, hi⟩ := hF.exists_le τ
    obtain rfl := hF.eq_of_le (hτ.trans hi)
    exact hi

omit [LinearOrder I] in
/-- For a finite complex, a family lists the maximal simplices, each of them once, if and only if it
has the first two properties of `IsShelling`. -/
theorem injective_and_isMax_iff [Finite P] : (Function.Injective F ∧ ∀ σ, IsMax σ ↔ ∃ j, F j = σ) ↔
    (∀ ⦃i j⦄, F i ≤ F j → i = j) ∧ ∀ σ, ∃ j, σ ≤ F j := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun i j hij => h₁ (((h₂ _).mpr ⟨i, rfl⟩).eq_of_le hij), fun σ => ?_⟩
    obtain ⟨τ, hτ, hm⟩ := Finite.exists_le_maximal (p := fun _ : P => True) (a := σ) trivial
    obtain ⟨j, rfl⟩ := (h₂ τ).mp fun ρ hρ => hm.2 trivial hρ
    exact ⟨j, hτ⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun i j h => h₁ h.le, fun σ => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨j, hj⟩ := h₂ σ
      exact ⟨j, (h.eq_of_le hj).symm⟩
    · rintro ⟨j, rfl⟩ τ hτ
      obtain ⟨i, hi⟩ := h₂ τ
      obtain rfl := h₁ (hτ.trans hi)
      exact hi

/-- A complex with a shelling that has a finite list of simplices is finite. -/
theorem IsShelling.finite [Finite I] (hF : L.IsShelling F) : Finite P := by
  have h : ∀ j, Finite (Set.Iic (F j)) := fun j =>
    have : Finite {s : Finset V // s.Nonempty ∧ s ⊆ L.vert (F j)} :=
      .of_injective (β := (L.vert (F j)).powerset)
        (fun s => ⟨s.1, Finset.mem_powerset.mpr s.2.2⟩)
        fun s t e => Subtype.ext (congrArg (fun r => r.1) e)
    .of_equiv _ (L.facesOrderIso (F j)).symm.toEquiv
  refine .of_surjective (α := Σ j, Set.Iic (F j)) (fun x => x.2.1) fun σ => ?_
  obtain ⟨j, hj⟩ := hF.exists_le σ
  exact ⟨⟨j, σ, hj⟩, rfl⟩

/-! ### The criterion for pairs -/

/-- If a face `σ` of `τ` has one vertex less than `τ` and is a face of `ρ`, it is the face of `τ`
opposite to the missing vertex. -/
theorem exists_oppositeLE_of_card {τ ρ σ : P} (hσ : σ ≤ τ) (hρ : σ ≤ ρ)
    (hc : (L.vert σ).card + 1 = (L.vert τ).card) :
    ∃ x ∈ L.vert τ, x ∉ L.vert σ ∧ L.OppositeLE τ x ρ := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (L.vert τ \ L.vert σ).card = 1 by
    rw [Finset.card_sdiff_of_subset (L.vert_mono hσ)]; omega)
  have hx' : x ∈ L.vert τ \ L.vert σ := hx ▸ Finset.mem_singleton_self x
  refine ⟨x, (Finset.mem_sdiff.mp hx').1, (Finset.mem_sdiff.mp hx').2, fun σ' h' hx'' => ?_⟩
  suffices h : σ' ≤ σ from h.trans hρ
  refine (le_iff_vert_subset (L := L) h' hσ).mpr fun y hy => ?_
  by_contra hyσ
  have : y ∈ L.vert τ \ L.vert σ := Finset.mem_sdiff.mpr ⟨L.vert_mono h' hy, hyσ⟩
  rw [hx, Finset.mem_singleton] at this
  exact hx'' (this ▸ hy)

/-- **The criterion for shellings, with opposite faces.** A list of the maximal simplices is a
shelling if and only if for `i < j` there are `k < j` and a vertex `x` of `F j` such that the face
of `F j` opposite to `x` is a face of `F k`, and if for each common face `σ` of `F i` and `F j` the
vertex `x` can be chosen outside `σ`, so that the opposite face contains `σ`. (The first condition
is the second one for the empty simplex.) -/
theorem isShelling_iff_exists_opposite : L.IsShelling F ↔ (∀ ⦃i j⦄, F i ≤ F j → i = j) ∧
    (∀ σ, ∃ j, σ ≤ F j) ∧
    (∀ ⦃i j⦄, i < j → ∃ k < j, ∃ x ∈ L.vert (F j), L.OppositeLE (F j) x (F k)) ∧
    ∀ ⦃i j⦄, i < j → ∀ σ ≤ F j, σ ≤ F i →
      ∃ k < j, ∃ x ∈ L.vert (F j), x ∉ L.vert σ ∧ L.OppositeLE (F j) x (F k) := by
  classical
  constructor
  · intro hF
    have key : ∀ ⦃i j⦄, i < j → ∀ σ ≤ F j, σ ≤ F i →
        ∃ k < j, ∃ x ∈ L.vert (F j), x ∉ L.vert σ ∧ L.OppositeLE (F j) x (F k) := by
      intro i j hij σ hσj hσi
      obtain ⟨τ, ⟨hτ, k, hk, hτk⟩, hστ, hc⟩ := hF.pure ⟨hσj, i, hij, hσi⟩
      obtain ⟨x, hx, hxτ, ho⟩ := exists_oppositeLE_of_card hτ hτk hc
      exact ⟨k, hk, x, hx, fun h => hxτ (L.vert_mono hστ h), ho⟩
    refine ⟨hF.eq_of_le, hF.exists_le, fun i j hij => ?_, key⟩
    rcases hF.nonempty_attaching hij with h | ⟨σ, hσ, k, hk, hσk⟩
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
      refine ⟨i, hij, x, hx ▸ Finset.mem_singleton_self x, fun σ hσ hxσ => ?_⟩
      obtain ⟨y, hy⟩ := L.vert_nonempty σ
      have := L.vert_mono hσ hy
      rw [hx, Finset.mem_singleton] at this
      exact (hxσ (this ▸ hy)).elim
    · obtain ⟨l, hl, x, hx, -, h⟩ := key hk σ hσ hσk
      exact ⟨l, hl, x, hx, h⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have mem : ∀ {j k : I} {x : V}, k < j → L.OppositeLE (F j) x (F k) →
        ∀ hne : ((L.vert (F j)).erase x).Nonempty,
          L.faceOn (F j) _ hne (Finset.erase_subset _ _) ∈ attaching F j := fun hk h hne =>
      ⟨faceOn_le _ _, _, hk, (oppositeLE_iff hne).mp h⟩
    refine ⟨h₁, h₂, fun i j hij => ?_, fun j σ hσ => ?_⟩
    · obtain ⟨k, hk, x, hx, h⟩ := h₃ hij
      rcases ((L.vert (F j)).erase x).eq_empty_or_nonempty with he | hne
      · left
        rw [← Finset.insert_erase hx, he]
        rfl
      · exact Or.inr ⟨_, mem hk h hne⟩
    · obtain ⟨hσj, i, hij, hσi⟩ := hσ
      obtain ⟨k, hk, x, hx, hxσ, h⟩ := h₄ hij σ hσj hσi
      have hsub : L.vert σ ⊆ (L.vert (F j)).erase x :=
        Finset.subset_erase.mpr ⟨L.vert_mono hσj, hxσ⟩
      have hne := (L.vert_nonempty σ).mono hsub
      refine ⟨_, mem hk h hne, (le_faceOn_iff hne _ hσj).mpr hsub, ?_⟩
      rw [vert_faceOn, Finset.card_erase_of_mem hx]
      have := Finset.card_pos.mpr (L.vert_nonempty (F j))
      omega

/-- A sufficient condition for a shelling: the list contains the maximal simplices, and for `i < j`
there are `k < j` and a vertex `x` of `F j` that is not a vertex of `F i` such that the face of
`F j` opposite to `x` is a face of `F k`. For abstract simplicial complexes the condition is also
necessary, see `TopComb.isNonpureShellingOrder_iff_isShelling`. -/
theorem IsShelling.of_exists_opposite (h₁ : ∀ ⦃i j⦄, F i ≤ F j → i = j) (h₂ : ∀ σ, ∃ j, σ ≤ F j)
    (h : ∀ ⦃i j⦄, i < j → ∃ k < j, ∃ x ∈ L.vert (F j), x ∉ L.vert (F i) ∧
      L.OppositeLE (F j) x (F k)) : L.IsShelling F :=
  isShelling_iff_exists_opposite.mpr ⟨h₁, h₂, fun _ _ hij =>
    let ⟨k, hk, x, hx, _, ho⟩ := h hij
    ⟨k, hk, x, hx, ho⟩, fun _ _ hij _ _ hσi =>
    let ⟨k, hk, x, hx, hxi, ho⟩ := h hij
    ⟨k, hk, x, hx, fun hxσ => hxi (L.vert_mono hσi hxσ), ho⟩⟩

/-- **The criterion for shellings.** A list of the maximal simplices is a shelling if and only if,
for all `i < j` and every common face `σ` of `F i` and `F j` with `dim σ ≤ dim F j - 2`, there is
`k < j` such that `F k` and `F j` have a common face that contains `σ` properly. Here `σ` may be the
empty simplex, which gives the first of the two conditions. -/
theorem isShelling_iff : L.IsShelling F ↔ (∀ ⦃i j⦄, F i ≤ F j → i = j) ∧ (∀ σ, ∃ j, σ ≤ F j) ∧
    (∀ ⦃i j⦄, i < j → 2 ≤ (L.vert (F j)).card → ∃ k < j, ∃ τ, τ ≤ F k ∧ τ ≤ F j) ∧
    ∀ ⦃i j⦄, i < j → ∀ σ, σ ≤ F i → σ ≤ F j → (L.vert σ).card + 2 ≤ (L.vert (F j)).card →
      ∃ k < j, ∃ τ, τ ≤ F k ∧ τ ≤ F j ∧ σ < τ := by
  constructor
  · intro hF
    refine ⟨hF.eq_of_le, hF.exists_le, fun i j hij hc => ?_, fun i j hij σ hσi hσj hc => ?_⟩
    · rcases hF.nonempty_attaching hij with h | ⟨σ, hσ, k, hk, hσk⟩
      · omega
      · exact ⟨k, hk, σ, hσk, hσ⟩
    · obtain ⟨τ, ⟨hτ, k, hk, hτk⟩, hστ, hc'⟩ := hF.pure ⟨hσj, i, hij, hσi⟩
      refine ⟨k, hk, τ, hτk, hτ, hστ.lt_of_ne ?_⟩
      rintro rfl
      omega
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨h₁, h₂, fun i j hij => ?_, fun j σ hσ => ?_⟩
    · have := Finset.card_pos.mpr (L.vert_nonempty (F j))
      by_cases hc : 2 ≤ (L.vert (F j)).card
      · obtain ⟨k, hk, τ, hτk, hτ⟩ := h₃ hij hc
        exact Or.inr ⟨τ, hτ, k, hk, hτk⟩
      · exact Or.inl (by omega)
    · induction hn : (L.vert (F j)).card - (L.vert σ).card using Nat.strong_induction_on
        generalizing σ with
      | _ n ih =>
        obtain ⟨hσj, i, hij, hσi⟩ := hσ
        have hlt : σ < F j := hσj.lt_of_ne (by
          rintro rfl
          exact hij.ne' (h₁ hσi))
        have hlt' := L.card_vert_strictMono hlt
        dsimp only at hlt'
        by_cases hc : (L.vert σ).card + 2 ≤ (L.vert (F j)).card
        · obtain ⟨k, hk, τ, hτk, hτ, hστ⟩ := h₄ hij σ hσi hσj hc
          have hcard := L.card_vert_strictMono hστ
          dsimp only at hcard
          obtain ⟨ρ, hρ, hτρ, e⟩ := ih _ (by omega) (σ := τ) ⟨hτ, k, hk, hτk⟩ rfl
          exact ⟨ρ, hρ, hστ.le.trans hτρ, e⟩
        · exact ⟨σ, ⟨hσj, i, hij, hσi⟩, le_rfl, by omega⟩

/-! ### Restriction sets and the partition into intervals -/

/-- **Restriction sets.** A face `σ` of `F j` lies in an earlier simplex of the shelling if and only
if some vertex of `restriction F j` is not in `σ`. -/
theorem IsShelling.exists_lt_iff (hF : L.IsShelling F) {σ : P} (hσ : σ ≤ F j) :
    (∃ i < j, σ ≤ F i) ↔ ¬ L.restriction F j ⊆ L.vert σ := by
  constructor
  · rintro ⟨i, hij, hσi⟩ hsub
    obtain ⟨k, hk, x, hx, hxσ, h⟩ := (isShelling_iff_exists_opposite.mp hF).2.2.2 hij σ hσ hσi
    exact hxσ (hsub (mem_restriction.mpr ⟨hx, k, hk, h⟩))
  · intro h
    obtain ⟨x, hx, hxσ⟩ := Finset.not_subset.mp h
    obtain ⟨-, i, hi, ho⟩ := mem_restriction.mp hx
    exact ⟨i, hi, ho σ hσ hxσ⟩

/-- Only the first simplex of a shelling has an empty restriction set. -/
theorem IsShelling.restriction_nonempty (hF : L.IsShelling F) (hij : i < j) :
    (L.restriction F j).Nonempty :=
  let ⟨k, hk, x, hx, h⟩ := (isShelling_iff_exists_opposite.mp hF).2.2.1 hij
  ⟨x, mem_restriction.mpr ⟨hx, k, hk, h⟩⟩

theorem IsShelling.restriction_eq_empty_iff (hF : L.IsShelling F) :
    L.restriction F j = ∅ ↔ ∀ i, j ≤ i :=
  ⟨fun h _ => le_of_not_gt fun hij => (hF.restriction_nonempty hij).ne_empty h,
    restriction_eq_empty_of_forall_le⟩

/-- **The partition into intervals.** Every simplex `σ` lies between the restriction set of `F j`
and `F j` for exactly one `j`, namely the first index with `σ ≤ F j`. -/
theorem IsShelling.existsUnique_interval [WellFoundedLT I] (hF : L.IsShelling F) (σ : P) :
    ∃! j, σ ≤ F j ∧ L.restriction F j ⊆ L.vert σ := by
  obtain ⟨j, hj, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := I)) {j | σ ≤ F j}
    (hF.exists_le σ)
  have hj : σ ≤ F j := hj
  refine ⟨j, ⟨hj, ?_⟩, ?_⟩
  · by_contra h
    obtain ⟨i, hi, hσi⟩ := (hF.exists_lt_iff hj).mpr h
    exact hmin i hσi hi
  · rintro k ⟨hk, hRk⟩
    refine le_antisymm (le_of_not_gt fun hjk => ?_) (le_of_not_gt (hmin k hk))
    exact (hF.exists_lt_iff hk).mp ⟨j, hjk, hj⟩ hRk

/-- The proper faces of `F j` lie in earlier simplices if and only if `F j` is spanning, for each
`j` that is not the first index. -/
theorem IsShelling.isSpanning_iff (hF : L.IsShelling F) :
    L.IsSpanning F j ↔ (∃ i, i < j) ∧ ∀ σ < F j, ∃ i < j, σ ≤ F i := by
  classical
  constructor
  · intro h
    refine ⟨?_, fun σ hσ => (hF.exists_lt_iff hσ.le).mpr fun h' => ?_⟩
    · obtain ⟨x, hx⟩ := L.vert_nonempty (F j)
      obtain ⟨-, i, hi, -⟩ := mem_restriction.mp (isSpanning_iff_subset.mp h hx)
      exact ⟨i, hi⟩
    · exact hσ.ne (eq_of_le_of_vert_subset hσ.le ((isSpanning_iff_subset.mp h).trans h'))
  · rintro ⟨⟨i, hi⟩, h⟩
    refine isSpanning_iff_subset.mpr fun x hx => ?_
    rcases ((L.vert (F j)).erase x).eq_empty_or_nonempty with he | hne
    · obtain ⟨y, hy⟩ := hF.restriction_nonempty hi
      rcases Finset.eq_empty_iff_forall_notMem.mp he y with h'
      rw [Finset.mem_erase, not_and_or, not_not] at h'
      exact h'.elim (fun e => e ▸ hy) fun e => (e (restriction_subset hy)).elim
    · have hle := faceOn_le (L := L) hne (Finset.erase_subset x _)
      obtain ⟨k, hk, hk'⟩ := h _ (hle.lt_of_ne fun e => Finset.erase_eq_self.mp (by
        have := congrArg L.vert e
        rwa [vert_faceOn] at this) hx)
      exact mem_restriction.mpr ⟨hx, k, hk, (oppositeLE_iff hne).mpr hk'⟩

/-- A face of `F j` that lies in an earlier simplex lies in an earlier simplex that is not spanning.
-/
theorem IsShelling.exists_lt_not_isSpanning [WellFoundedLT I] (hF : L.IsShelling F) {σ : P}
    (hσ : σ ≤ F j) (h : ∃ i < j, σ ≤ F i) : ∃ i < j, ¬ L.IsSpanning F i ∧ σ ≤ F i := by
  obtain ⟨i, ⟨hi, hσi⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := I))
    {i | i < j ∧ σ ≤ F i} h
  refine ⟨i, hi, fun hs => ?_, hσi⟩
  have hlt : σ < F i := hσi.lt_of_ne (by
    rintro rfl
    exact hi.ne (hF.eq_of_le hσ))
  obtain ⟨k, hk, hσk⟩ := (hF.isSpanning_iff.mp hs).2 σ hlt
  exact hmin k ⟨hk.trans hi, hσk⟩ hk

/-- **Attaching along cones.** If `F j` is not spanning and `a` is a vertex of `F j` outside
`restriction F j`, the intersection of `F j` with the earlier simplices is a cone with apex `a`:
with a simplex `σ` it also contains the simplex with the vertices of `σ` and `a`. -/
theorem IsShelling.exists_faceOn_insert [DecidableEq V] (hF : L.IsShelling F) {a : V}
    (ha : a ∈ L.vert (F j)) (haR : a ∉ L.restriction F j) {σ : P} (hσ : σ ∈ attaching F j) :
    ∃ τ ∈ attaching F j, σ ≤ τ ∧ L.vert τ = insert a (L.vert σ) := by
  have hs := Finset.insert_subset ha (L.vert_mono hσ.1)
  have hne := Finset.insert_nonempty a (L.vert σ)
  refine ⟨L.faceOn (F j) _ hne hs, ⟨faceOn_le hne hs, ?_⟩,
    (le_faceOn_iff hne hs hσ.1).mpr (Finset.subset_insert _ _), vert_faceOn hne hs⟩
  refine (hF.exists_lt_iff (faceOn_le hne hs)).mpr fun h => ?_
  rw [vert_faceOn] at h
  exact (hF.exists_lt_iff hσ.1).mp hσ.2 fun x hx =>
    (Finset.mem_insert.mp (h hx)).resolve_left fun e => haR (e ▸ hx)

/-- The apex of the cone in `IsShelling.exists_faceOn_insert` lies in the intersection of `F j` with
the earlier simplices, if there are any. -/
theorem IsShelling.exists_vert_eq_singleton (hF : L.IsShelling F) (hij : i < j) {a : V}
    (ha : a ∈ L.vert (F j)) (haR : a ∉ L.restriction F j) :
    ∃ τ ∈ attaching F j, L.vert τ = {a} := by
  have hs : ({a} : Finset V) ⊆ L.vert (F j) := Finset.singleton_subset_iff.mpr ha
  have hne := Finset.singleton_nonempty a
  refine ⟨L.faceOn (F j) _ hne hs, ⟨faceOn_le hne hs, ?_⟩, vert_faceOn hne hs⟩
  refine (hF.exists_lt_iff (faceOn_le hne hs)).mpr fun h => ?_
  rw [vert_faceOn] at h
  obtain ⟨x, hx⟩ := hF.restriction_nonempty hij
  exact haR (Finset.mem_singleton.mp (h hx) ▸ hx)

/-! ### Change of the order -/

/-- The restriction sets do not change if the index set is replaced by an isomorphic one. -/
theorem restriction_comp_orderIso {J : Type*} [LinearOrder J] (e : J ≃o I) (j : J) :
    L.restriction (F ∘ e) j = L.restriction F (e j) := by
  ext x
  rw [mem_restriction, mem_restriction]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨e i, e.lt_iff_lt.mpr hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨e.symm i, e.symm_apply_lt.mpr hi, by simpa using h⟩

/-- A shelling remains a shelling if the index set is replaced by an isomorphic one. -/
theorem IsShelling.comp_orderIso {J : Type*} [LinearOrder J] (e : J ≃o I) (hF : L.IsShelling F) :
    L.IsShelling (F ∘ e) := by
  have key : ∀ j σ, σ ∈ attaching (F ∘ e) j ↔ σ ∈ attaching F (e j) := fun j σ =>
    and_congr_right fun _ => ⟨fun ⟨i, hi, h⟩ => ⟨e i, e.lt_iff_lt.mpr hi, h⟩,
      fun ⟨i, hi, h⟩ => ⟨e.symm i, e.symm_apply_lt.mpr hi, by simpa using h⟩⟩
  refine ⟨fun i j h => e.injective (hF.eq_of_le h), fun σ => ?_, fun i j hij => ?_,
    fun j σ hσ => ?_⟩
  · obtain ⟨j, hj⟩ := hF.exists_le σ
    exact ⟨e.symm j, by simpa using hj⟩
  · refine (hF.nonempty_attaching (e.lt_iff_lt.mpr hij)).imp id fun ⟨σ, hσ⟩ => ⟨σ, (key j σ).mpr hσ⟩
  · obtain ⟨τ, hτ, h⟩ := hF.pure ((key j σ).mp hσ)
    exact ⟨τ, (key j τ).mpr hτ, h⟩

/-- Shellings are preserved by isomorphisms of the posets of simplices. -/
theorem IsShelling.map_orderIso {Q W : Type*} [PartialOrder Q] {L' : FaceLabeling Q W} (e : P ≃o Q)
    (he : ∀ σ, (L'.vert (e σ)).card = (L.vert σ).card) (hF : L.IsShelling F) :
    L'.IsShelling (e ∘ F) := by
  have key : ∀ j σ, e σ ∈ attaching (e ∘ F) j ↔ σ ∈ attaching F j := fun j σ =>
    and_congr e.le_iff_le (exists_congr fun _ => and_congr_right fun _ => e.le_iff_le)
  refine ⟨fun i j h => hF.eq_of_le (e.le_iff_le.mp h), fun σ => ?_, fun i j hij => ?_,
    fun j σ hσ => ?_⟩
  · obtain ⟨j, hj⟩ := hF.exists_le (e.symm σ)
    exact ⟨j, e.symm_apply_le.mp hj⟩
  · refine (hF.nonempty_attaching hij).imp (fun h => (he _).trans h) fun ⟨σ, hσ⟩ =>
      ⟨e σ, (key j σ).mpr hσ⟩
  · obtain ⟨σ, rfl⟩ := e.surjective σ
    obtain ⟨τ, hτ, h, hc⟩ := hF.pure ((key j σ).mp hσ)
    exact ⟨e τ, (key j τ).mpr hτ, e.monotone h, by rw [he, hc]; exact (he _).symm⟩

/-- Isomorphisms of the posets of simplices preserve the spanning simplices of a shelling. -/
theorem IsShelling.isSpanning_map_orderIso {Q W : Type*} [PartialOrder Q] {L' : FaceLabeling Q W}
    (e : P ≃o Q) (he : ∀ σ, (L'.vert (e σ)).card = (L.vert σ).card) (hF : L.IsShelling F) :
    L'.IsSpanning (e ∘ F) j ↔ L.IsSpanning F j := by
  rw [(hF.map_orderIso e he).isSpanning_iff, hF.isSpanning_iff]
  refine and_congr_right fun _ => ⟨fun h σ hσ => ?_, fun h σ hσ => ?_⟩
  · obtain ⟨i, hi, h⟩ := h (e σ) (e.lt_iff_lt.mpr hσ)
    exact ⟨i, hi, e.le_iff_le.mp h⟩
  · obtain ⟨i, hi, h⟩ := h (e.symm σ) (e.symm_apply_lt.mpr hσ)
    exact ⟨i, hi, e.symm_apply_le.mp h⟩

/-- The spanning simplices of a shelling that is transported along an isomorphism. -/
theorem IsShelling.mem_spanning_map_orderIso {Q W : Type*} [PartialOrder Q] {L' : FaceLabeling Q W}
    (e : P ≃o Q) (he : ∀ σ, (L'.vert (e σ)).card = (L.vert σ).card) (hF : L.IsShelling F) {σ : P} :
    e σ ∈ L'.spanning (e ∘ F) ↔ σ ∈ L.spanning F :=
  exists_congr fun _ => and_congr (hF.isSpanning_map_orderIso e he) e.apply_eq_iff_eq

/-- Shellability is preserved by isomorphisms of the posets of simplices. -/
theorem isShellable_iff_of_orderIso {Q W : Type*} [PartialOrder Q] {L' : FaceLabeling Q W}
    (e : P ≃o Q) (he : ∀ σ, (L'.vert (e σ)).card = (L.vert σ).card) :
    L.IsShellable ↔ L'.IsShellable :=
  ⟨fun ⟨t, F, hF⟩ => ⟨t, e ∘ F, hF.map_orderIso e he⟩, fun ⟨t, F, hF⟩ =>
    ⟨t, e.symm ∘ F, hF.map_orderIso e.symm fun σ => by rw [← he, e.apply_symm_apply]⟩⟩

/-- A complex is shellable if it has a shelling that is indexed by some finite linear order. -/
theorem IsShelling.isShellable [Finite I] (hF : L.IsShelling F) : L.IsShellable := by
  have := Fintype.ofFinite I
  exact ⟨_, F ∘ Fintype.orderIsoFinOfCardEq I rfl, hF.comp_orderIso _⟩

/-- **Rearrangement.** Let `F` be a shelling and let the index set be reordered such that no simplex
that is not spanning is moved behind a later one: if `e a < e b` in the old order and `F (e a)` is
not spanning, then `a < b` in the new order. The result is again a shelling, with the same spanning
simplices. In particular a spanning simplex may be moved to any later place. -/
theorem IsShelling.comp_equiv {J : Type*} [LinearOrder J] [WellFoundedLT I] (hF : L.IsShelling F)
    (e : J ≃ I) (he : ∀ a b, e a < e b → ¬ L.IsSpanning F (e a) → a < b) :
    L.IsShelling (F ∘ e) ∧ ∀ b, L.restriction (F ∘ e) b = L.restriction F (e b) := by
  classical
  -- a face that lies in an earlier simplex of the old order also does in the new order
  have h₁ : ∀ b σ, σ ≤ F (e b) → (∃ i < e b, σ ≤ F i) → ∃ a < b, σ ≤ F (e a) := by
    intro b σ hσ h
    obtain ⟨i, hi, hs, hσi⟩ := hF.exists_lt_not_isSpanning hσ h
    refine ⟨e.symm i, he _ _ (by simpa using hi) (by simpa using hs), by simpa using hσi⟩
  have h₂ : ∀ b σ, σ ≤ F (e b) → (∃ a < b, σ ≤ F (e a)) → ∃ i < e b, σ ≤ F i := by
    rintro b σ hσ ⟨a, hab, hσa⟩
    rcases lt_trichotomy (e a) (e b) with h | h | h
    · exact ⟨e a, h, hσa⟩
    · exact (hab.ne (e.injective h)).elim
    · have hb : L.IsSpanning F (e b) := by
        by_contra hb
        exact (he b a h hb).asymm hab
      refine (hF.isSpanning_iff.mp hb).2 σ (hσ.lt_of_ne ?_)
      rintro rfl
      exact h.ne (hF.eq_of_le hσa)
  -- being the first index
  have h₃ : ∀ b, (∃ i, i < e b) → ∃ a, a < b := by
    rintro b ⟨i, hi⟩
    obtain ⟨m, -, hm⟩ := WellFounded.has_min (wellFounded_lt (α := I)) Set.univ ⟨i, trivial⟩
    have hm' : ∀ k, m ≤ k := fun k => le_of_not_gt (hm k trivial)
    refine ⟨e.symm m, he _ _ (by simpa using (hm' i).trans_lt hi) ?_⟩
    simpa using not_isSpanning_of_forall_le hm'
  have h₄ : ∀ b, (∃ a, a < b) → ∃ i, i < e b := by
    rintro b ⟨a, hab⟩
    by_contra! h
    exact (he b a ((h (e a)).lt_of_ne fun h' => hab.ne' (e.injective h'))
      (not_isSpanning_of_forall_le h)).asymm hab
  have hR : ∀ b x, x ∈ L.vert (F (e b)) → ((∃ a < b, L.OppositeLE (F (e b)) x (F (e a))) ↔
      ∃ i < e b, L.OppositeLE (F (e b)) x (F i)) := by
    intro b x hx
    rcases ((L.vert (F (e b))).erase x).eq_empty_or_nonempty with hem | hne
    · have : ∀ ρ, L.OppositeLE (F (e b)) x ρ := fun ρ σ hσ hxσ => by
        obtain ⟨y, hy⟩ := L.vert_nonempty σ
        refine absurd (Finset.mem_erase.mpr ⟨?_, L.vert_mono hσ hy⟩)
          (Finset.eq_empty_iff_forall_notMem.mp hem y)
        rintro rfl
        exact hxσ hy
      exact ⟨fun ⟨a, ha, _⟩ => (h₄ b ⟨a, ha⟩).imp fun i hi => ⟨hi, this _⟩,
        fun ⟨i, hi, _⟩ => (h₃ b ⟨i, hi⟩).imp fun a ha => ⟨ha, this _⟩⟩
    · simp only [oppositeLE_iff hne]
      exact ⟨h₂ b _ (faceOn_le _ _), h₁ b _ (faceOn_le _ _)⟩
  have hF' := isShelling_iff_exists_opposite.mp hF
  refine ⟨isShelling_iff_exists_opposite.mpr ⟨fun i j h => e.injective (hF.eq_of_le h),
    fun σ => ?_, fun a b hab => ?_, fun a b hab σ hσ hσa => ?_⟩, fun b => ?_⟩
  · obtain ⟨j, hj⟩ := hF.exists_le σ
    exact ⟨e.symm j, by simpa using hj⟩
  · obtain ⟨i, hi⟩ := h₄ b ⟨a, hab⟩
    obtain ⟨k, hk, x, hx, h⟩ := hF'.2.2.1 hi
    obtain ⟨c, hc, h⟩ := (hR b x hx).mpr ⟨k, hk, h⟩
    exact ⟨c, hc, x, hx, h⟩
  · obtain ⟨i, hi, hσi⟩ := h₂ b σ hσ ⟨a, hab, hσa⟩
    obtain ⟨k, hk, x, hx, hxσ, h⟩ := hF'.2.2.2 hi σ hσ hσi
    obtain ⟨c, hc, h⟩ := (hR b x hx).mpr ⟨k, hk, h⟩
    exact ⟨c, hc, x, hx, hxσ, h⟩
  · ext x
    rw [mem_restriction, mem_restriction]
    exact and_congr_right fun hx => hR b x hx

/-- **The spanning simplices at the end.** Every shelling `F₁, …, F_t` has a rearrangement that is a
shelling with the same spanning simplices, in which the spanning simplices come after the other
ones; the order within both groups is not changed. -/
theorem IsShelling.exists_spanning_last {t : ℕ} {F : Fin t → P} (hF : L.IsShelling F) :
    ∃ e : Equiv.Perm (Fin t), L.IsShelling (F ∘ e) ∧
      (∀ b, L.IsSpanning (F ∘ e) b ↔ L.IsSpanning F (e b)) ∧
      (∀ a b, ¬ L.IsSpanning F (e a) → L.IsSpanning F (e b) → a < b) ∧
      ∀ a b, (L.IsSpanning F (e a) ↔ L.IsSpanning F (e b)) → (a < b ↔ e a < e b) := by
  classical
  let key : Fin t → Bool ×ₗ Fin t := fun i => toLex (decide (L.IsSpanning F i), i)
  have hkey : Function.Injective key := fun i j h => congrArg (fun x => (ofLex x).2) h
  let J := Finset.univ.image key
  have hJ : J.card = t := by
    rw [Finset.card_image_of_injective _ hkey, Finset.card_univ, Fintype.card_fin]
  let o := J.orderIsoOfFin hJ
  let e' : Fin t ≃ J := Equiv.ofBijective (fun i => ⟨key i, Finset.mem_image_of_mem _ (by simp)⟩)
    ⟨fun i j h => hkey (congrArg Subtype.val h), fun ⟨x, hx⟩ =>
      let ⟨i, _, h⟩ := Finset.mem_image.mp hx
      ⟨i, Subtype.ext h⟩⟩
  let e : Equiv.Perm (Fin t) := o.toEquiv.trans e'.symm
  have he : ∀ a b, a < b ↔ key (e a) < key (e b) := fun a b => by
    have h : ∀ a, key (e a) = (o a).1 := fun a => congrArg Subtype.val (e'.apply_symm_apply (o a))
    rw [h, h, Subtype.coe_lt_coe, o.lt_iff_lt]
  have hlt : ∀ i j, key i < key j ↔ (¬ L.IsSpanning F i ∧ L.IsSpanning F j) ∨
      ((L.IsSpanning F i ↔ L.IsSpanning F j) ∧ i < j) := fun i j => by
    rw [Prod.Lex.toLex_lt_toLex, Bool.lt_iff, decide_eq_false_iff_not, decide_eq_true_iff,
      decide_eq_decide]
  obtain ⟨h₁, h₂⟩ := hF.comp_equiv e fun a b hab ha => by
    rw [he, hlt]
    by_cases hb : L.IsSpanning F (e b)
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨iff_of_false ha hb, hab⟩
  refine ⟨e, h₁, fun b => ?_, fun a b ha hb => ?_, fun a b hab => ?_⟩
  · rw [IsSpanning, h₂]
    rfl
  · exact (he a b).mpr ((hlt _ _).mpr (Or.inl ⟨ha, hb⟩))
  · rw [he, hlt]
    tauto

end TopComb.FaceLabeling
