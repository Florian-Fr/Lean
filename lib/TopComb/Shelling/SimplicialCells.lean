module

public import TopComb.Shelling.PartialShellings
public import Mathlib.Data.Finset.Grade
public import Mathlib.Order.ModularLattice
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Data.Finset.Interval

/-!
# Shellings of complexes of simplices

In the poset of the faces of a simplex any two facets `a` and `b` of a face have a common facet that
contains all common faces of `a` and `b`. For posets with this property the recursive condition in
the definition of a shelling is superfluous.

* `TopComb.CellShelling.HasCommonFacets x`: the property for all faces of the cell `x`. It holds in
  all lower semimodular lattices (`TopComb.CellShelling.hasCommonFacets_of_lattice`), in particular
  for sets, and it depends only on the poset of the faces of `x`
  (`TopComb.CellShelling.hasCommonFacets_apply_iff`).
* `TopComb.CellShelling.HasCommonFacets.isShelling`: **every order of the facets of a simplex is a
  shelling of its boundary**.
* `TopComb.CellShelling.isShelling_iff_forall_exists`: the criterion for shellings of complexes of
  such cells.
* `TopComb.CellShelling.star`, `TopComb.CellShelling.link`: the star and the link of a face `v` in a
  complex `K`.
* `TopComb.CellShelling.IsShelling.star_filter`, `TopComb.CellShelling.IsShelling.link_map`: **the
  restriction of a shelling of a simplicial complex to a star is a shelling of the star, and it
  gives a shelling of the link** (G. M. Ziegler, *Lectures on Polytopes*, Lemma 8.7).

A simplicial complex is given as a lower set `K` of finite sets, which contains the empty set if it
is not empty.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 8.1.
-/

@[expose] public section

open Set

namespace TopComb.CellShelling

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] {K : Set P} {l : List P} {x v : P}

/-! ### Cells in which facets have common facets -/

/-- Any two facets `a` and `b` of a face of the cell `x` have a common facet that contains all
common faces of `a` and `b`. Simplices have this property. -/
def HasCommonFacets (x : P) : Prop := ∀ ⦃z⦄, z ≤ x → ∀ ⦃a b⦄, a ⋖ z → b ⋖ z → a ≠ b →
  ∃ c, c ⋖ a ∧ c ≤ b ∧ ∀ w ≤ a, w ≤ b → w ≤ c

theorem HasCommonFacets.mono (h : HasCommonFacets x) {y : P} (hy : y ≤ x) : HasCommonFacets y :=
  fun _ hz => h (hz.trans hy)

/-- In a lower semimodular lattice, for example the lattice of all subsets of a set, every element
has the property. -/
theorem hasCommonFacets_of_lattice {L : Type*} [Lattice L] [IsWeakLowerModularLattice L] (x : L) :
    HasCommonFacets x := by
  intro z _ a b ha hb hab
  have hsup : a ⊔ b = z := by
    refine (ha.eq_or_eq le_sup_left (sup_le ha.le hb.le)).resolve_left fun h => ?_
    exact not_le_of_covBy hb ha hab (sup_eq_left.1 h)
  exact ⟨a ⊓ b, inf_covBy_of_covBy_sup_of_covBy_sup_left (hsup ▸ ha) (hsup ▸ hb), inf_le_right,
    fun w h1 h2 => le_inf h1 h2⟩

/-- The property depends only on the poset of the faces of the cell. -/
theorem hasCommonFacets_apply_iff (f : Q ↪o P) (hf : IsLowerSet (range f)) {q : Q} :
    HasCommonFacets (f q) ↔ HasCommonFacets q := by
  have hcov : ∀ {a b}, f a ⋖ f b ↔ a ⋖ b := fun {a b} => hf.ordConnected.apply_covBy_apply_iff f
  constructor
  · intro h z hz a b ha hb hab
    obtain ⟨c, hc, hcb, hw⟩ := h (f.le_iff_le.2 hz) (hcov.2 ha) (hcov.2 hb) (f.injective.ne hab)
    obtain ⟨c, rfl⟩ := hf hc.le ⟨a, rfl⟩
    exact ⟨c, hcov.1 hc, f.le_iff_le.1 hcb,
      fun w h1 h2 => f.le_iff_le.1 (hw _ (f.le_iff_le.2 h1) (f.le_iff_le.2 h2))⟩
  · intro h z hz a b ha hb hab
    obtain ⟨z, rfl⟩ := hf hz ⟨q, rfl⟩
    obtain ⟨a, rfl⟩ := hf ha.le ⟨z, rfl⟩
    obtain ⟨b, rfl⟩ := hf hb.le ⟨z, rfl⟩
    obtain ⟨c, hc, hcb, hw⟩ := h (f.le_iff_le.1 hz) (hcov.1 ha) (hcov.1 hb) fun h => hab (h ▸ rfl)
    refine ⟨f c, hcov.2 hc, f.le_iff_le.2 hcb, fun w h1 h2 => ?_⟩
    obtain ⟨w, rfl⟩ := hf h1 ⟨a, rfl⟩
    exact f.le_iff_le.2 (hw w (f.le_iff_le.1 h1) (f.le_iff_le.1 h2))

/-- A cell whose faces correspond to the subsets of a set has the property. -/
theorem hasCommonFacets_of_orderIso_Iic {α : Type*} (e : Iic x ≃o Set α) : HasCommonFacets x := by
  let f : Set α ↪o P := e.symm.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ Iic x))
  have hr : range f = Iic x := by
    ext y
    exact ⟨by rintro ⟨s, rfl⟩; exact (e.symm s).2, fun hy => ⟨e ⟨y, hy⟩, by simp [f]⟩⟩
  obtain ⟨s, hs⟩ := hr.ge (mem_Iic.2 le_rfl : x ∈ Iic x)
  rw [← hs, hasCommonFacets_apply_iff f (hr ▸ IsLowerSet.Iic x)]
  exact hasCommonFacets_of_lattice s

/-! ### The criterion -/

/-- The facets of a cell, those with a property `p` first. -/
theorem exists_list_covBy {a : P} (ha : (Iic a).Finite) (p : P → Prop) :
    ∃ m₁ m₂ : List P, (m₁ ++ m₂).Nodup ∧ (∀ c, c ∈ m₁ ++ m₂ ↔ c ⋖ a) ∧ (∀ c ∈ m₁, p c) ∧
      ∀ c ∈ m₂, ¬p c := by
  classical
  have hfin : {c | c ⋖ a}.Finite := ha.subset fun c hc => hc.le
  let s := hfin.toFinset.toList
  have hs : ∀ c, c ∈ s ↔ c ⋖ a := fun c => by simp [s]
  refine ⟨s.filter p, s.filter fun c => ¬p c, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · refine List.nodup_append.2 ⟨(Finset.nodup_toList _).filter _, (Finset.nodup_toList _).filter _,
      ?_⟩
    rintro b hb c hc rfl
    simp only [List.mem_filter, decide_eq_true_eq] at hb hc
    exact hc.2 hb.2
  · rw [← hs]
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    tauto
  · simp only [List.mem_filter, decide_eq_true_eq] at hc
    exact hc.2
  · simp only [List.mem_filter, decide_eq_true_eq] at hc
    exact hc.2

/-- The condition of the criterion holds for every shelling. -/
theorem IsShelling.exists_covBy_le (h : IsShelling K l) {u w : List P} {a b y : P}
    (hl : l = u ++ a :: w) (hb : b ∈ u) (hya : y < a) (hyb : y ≤ b) :
    ∃ c, c ⋖ a ∧ y ≤ c ∧ ∃ b' ∈ u, c ≤ b' := by
  cases h with
  | intro next nodup mem_iff boundary initial =>
    obtain ⟨m₁, m₂, hm, h1⟩ := initial u a w hl
    have ha : Maximal (· ∈ K) a := (mem_iff a).1 (by simp [hl])
    obtain ⟨c, hc, hyc⟩ := h1.le ⟨hya, b, hb, hyb⟩
    have hca := (boundary a ha).mem_iff_covBy.1 (hm ▸ List.mem_append_left _ hc)
    exact ⟨c, hca, hyc, (h1.ge ⟨c, hc, le_rfl⟩ : c ∈ Iio a ∩ _).2⟩

/-- If every order of the facets of a cell of the list is a shelling of the boundary of the cell,
then the condition on pairs implies that the list is a shelling. -/
private theorem isShelling_of_forall_exists (hfin : ∀ a : P, (Iic a).Finite) (hnd : l.Nodup)
    (hmem : ∀ a, a ∈ l ↔ Maximal (· ∈ K) a)
    (hall : ∀ a ∈ l, ∀ m : List P, m.Nodup → (∀ c, c ∈ m ↔ c ⋖ a) → IsShelling (Iio a) m)
    (h : ∀ u a w, l = u ++ a :: w → ∀ b ∈ u, ∀ y, y < a → y ≤ b →
      ∃ c, c ⋖ a ∧ y ≤ c ∧ ∃ b' ∈ u, c ≤ b') : IsShelling K l := by
  have hnext : ∀ a, ∃ n : List P, a ∈ l → IsShelling (Iio a) n ∧
      ∀ u w, l = u ++ a :: w → ∃ m₁ m₂, n = m₁ ++ m₂ ∧
        Iio a ∩ {c | ∃ b ∈ u, c ≤ b} = {c | ∃ z ∈ m₁, c ≤ z} := by
    intro a
    by_cases ha : a ∈ l
    swap
    · exact ⟨[], fun h => (ha h).elim⟩
    obtain ⟨u, w, he⟩ := List.append_of_mem ha
    obtain ⟨m₁, m₂, hm, hcov, h1, h2⟩ := exists_list_covBy (hfin a) fun c => ∃ b ∈ u, c ≤ b
    refine ⟨m₁ ++ m₂, fun _ => ⟨hall a ha _ hm hcov, fun u' w' he' => ⟨m₁, m₂, rfl, ?_⟩⟩⟩
    obtain rfl : u' = u := by
      have hnd' := List.nodup_append.1 (he' ▸ hnd)
      exact ((List.append_cons_inj_of_notMem (fun h => hnd'.2.2 a h a (by simp) rfl)
        (List.nodup_cons.1 hnd'.2.1).1).1 (he'.symm.trans he)).1
    ext y
    constructor
    · rintro ⟨hya, b, hb, hyb⟩
      obtain ⟨c, hc, hyc, hb'⟩ := h u' a w he b hb y hya hyb
      exact ⟨c, (List.mem_append.1 ((hcov c).2 hc)).resolve_right fun h' => h2 c h' hb', hyc⟩
    · rintro ⟨c, hc, hyc⟩
      obtain ⟨b, hb, hcb⟩ := h1 c hc
      exact ⟨hyc.trans_lt ((hcov c).1 (List.mem_append_left _ hc)).lt, b, hb, hyc.trans hcb⟩
  choose next hn using hnext
  exact .intro next hnd hmem (fun a ha => (hn a ((hmem a).2 ha)).1)
    fun u a w he => (hn a (by simp [he])).2 u w he

/-- **Every order of the facets of a simplex is a shelling of its boundary.** This holds for all
cells with the property `HasCommonFacets`. -/
theorem HasCommonFacets.isShelling (hfin : ∀ a : P, (Iic a).Finite) (hx : HasCommonFacets x)
    (hnd : l.Nodup) (hmem : ∀ a, a ∈ l ↔ a ⋖ x) : IsShelling (Iio x) l := by
  have hwf : WellFoundedLT P := by
    have hmono : StrictMono fun a : P => (Iic a).ncard := fun a b hab =>
      ncard_lt_ncard ⟨Iic_subset_Iic.2 hab.le, fun h => hab.not_ge (h (mem_Iic.2 le_rfl))⟩ (hfin b)
    exact hmono.wellFoundedLT
  induction x using hwf.induction generalizing l with
  | _ x ih =>
    refine isShelling_of_forall_exists hfin hnd (fun a => (hmem a).trans maximal_mem_Iio_iff.symm)
      (fun a ha m hm hm' => ih a ((hmem a).1 ha).lt (hx.mono ((hmem a).1 ha).le) hm hm') ?_
    rintro u a w rfl b hb y hya hyb
    have hne : a ≠ b := fun h => (List.nodup_append.1 hnd).2.2 b hb a (by simp) h.symm
    obtain ⟨c, hc, hcb, hy⟩ := hx le_rfl ((hmem a).1 (by simp)) ((hmem b).1 (by simp [hb])) hne
    exact ⟨c, hc, hy y hya.le hyb, b, hb, hcb⟩

/-- **The criterion for complexes of simplices.** Let the cells of the list `l` have the property
`HasCommonFacets`. Then `l` is a shelling of `K` if and only if it lists the maximal cells of `K`
without repetition and every common proper face of a cell `a` and a preceding cell lies in a facet
of `a` that is contained in a preceding cell. -/
theorem isShelling_iff_forall_exists (hfin : ∀ a : P, (Iic a).Finite)
    (hl : ∀ a ∈ l, HasCommonFacets a) : IsShelling K l ↔ l.Nodup ∧
      (∀ a, a ∈ l ↔ Maximal (· ∈ K) a) ∧ ∀ u a w, l = u ++ a :: w → ∀ b ∈ u, ∀ y, y < a → y ≤ b →
        ∃ c, c ⋖ a ∧ y ≤ c ∧ ∃ b' ∈ u, c ≤ b' :=
  ⟨fun h => ⟨h.nodup, h.mem_iff, fun _ _ _ he _ hb _ hya hyb => h.exists_covBy_le he hb hya hyb⟩,
    fun h => isShelling_of_forall_exists hfin h.1 h.2.1
      (fun a ha _ hm hm' => (hl a ha).isShelling hfin hm hm') h.2.2⟩

/-! ### Stars and links -/

/-- The **star** of `v` in the complex `K`: the cells of `K` that contain `v`, and their faces. -/
def star (K : Set P) (v : P) : Set P := {c | ∃ a ∈ K, v ≤ a ∧ c ≤ a}

/-- The **link** of `v` in the complex `K`: the cells of the star that do not contain `v`. -/
def link (K : Set P) (v : P) : Set P := {c | c ∈ star K v ∧ ¬v ≤ c}

theorem star_subset (hK : IsLowerSet K) : star K v ⊆ K := fun _ ⟨_, ha, _, hc⟩ => hK hc ha

theorem isLowerSet_star : IsLowerSet (star K v) := fun _ _ h ⟨a, ha, hva, hc⟩ =>
  ⟨a, ha, hva, h.trans hc⟩

theorem isLowerSet_link : IsLowerSet (link K v) := fun _ _ h ⟨h1, h2⟩ =>
  ⟨isLowerSet_star h h1, fun h' => h2 (h'.trans h)⟩

/-- The maximal cells of the star are the maximal cells of the complex that contain `v`. -/
theorem maximal_mem_star_iff (hK : IsLowerSet K) {a : P} :
    Maximal (· ∈ star K v) a ↔ Maximal (· ∈ K) a ∧ v ≤ a := by
  constructor
  · rintro ⟨⟨b, hb, hvb, hab⟩, hmax⟩
    have hva : v ≤ a := hvb.trans (hmax ⟨b, hb, hvb, le_rfl⟩ hab)
    exact ⟨⟨hK hab hb, fun c hc hac => hmax ⟨c, hc, hva.trans hac, le_rfl⟩ hac⟩, hva⟩
  · rintro ⟨h, hva⟩
    exact ⟨⟨a, h.1, hva, le_rfl⟩, fun c hc hac => h.2 (star_subset hK hc) hac⟩

/-- **The restriction of a shelling to a star.** Let `K` be a complex of cells with the property
`HasCommonFacets` in which any two cells have a largest common face. Then the maximal cells that
contain `v`, in the order of a shelling of `K`, are a shelling of the star of `v`. -/
theorem IsShelling.star_filter [DecidableLE P] (hfin : ∀ a : P, (Iic a).Finite)
    (h : IsShelling K l) (hK : IsLowerSet K) (hl : ∀ a ∈ l, HasCommonFacets a)
    (hinf : ∀ a ∈ l, ∀ b ∈ l, ∃ c, IsGLB {a, b} c) (v : P) :
    IsShelling (star K v) (l.filter fun a => v ≤ a) := by
  refine (isShelling_iff_forall_exists hfin fun a ha => hl a (List.mem_filter.1 ha).1).2
    ⟨h.nodup.filter _, fun a => ?_, ?_⟩
  · rw [List.mem_filter, decide_eq_true_eq, h.mem_iff, maximal_mem_star_iff hK]
  · intro u a w he b hb y hya hyb
    obtain ⟨u', t, rfl, rfl, ht⟩ := List.filter_eq_append_iff.1 he
    obtain ⟨u'', w', rfl, hu'', hva, rfl⟩ := List.filter_eq_cons_iff.1 ht
    obtain ⟨hbu, hvb⟩ := List.mem_filter.1 hb
    rw [decide_eq_true_eq] at hva hvb
    have hal : a ∈ u' ++ (u'' ++ a :: w') := by simp
    have hbl : b ∈ u' ++ (u'' ++ a :: w') := by simp [hbu]
    obtain ⟨m, hm⟩ := hinf a hal b hbl
    have hma : m ≤ a := hm.1 (by simp)
    have hmb : m ≤ b := hm.1 (by simp)
    have hle : ∀ {z}, z ≤ a → z ≤ b → z ≤ m := fun h1 h2 => hm.2 (by
      rintro _ (rfl | rfl)
      exacts [h1, h2])
    have hne : m ≠ a := by
      rintro rfl
      have hab := ((h.mem_iff m).1 hal).eq_of_le ((h.mem_iff b).1 hbl).1 hmb
      exact (List.nodup_append.1 h.nodup).2.2 b hbu m (by simp) hab.symm
    obtain ⟨c, hc, hmc, b', hb', hcb'⟩ := h.exists_covBy_le (u := u' ++ u'') (w := w')
      (by simp) (List.mem_append_left _ hbu) (hma.lt_of_ne hne) hmb
    have hvb' : v ≤ b' := (hle hva hvb).trans (hmc.trans hcb')
    refine ⟨c, hc, (hle hya.le hyb).trans hmc, b', ?_, hcb'⟩
    rcases List.mem_append.1 hb' with h' | h'
    · exact List.mem_filter.2 ⟨h', by simpa using hvb'⟩
    · exact (hu'' b' h' (by simpa using hvb')).elim

section Finset

variable {ι : Type*} [DecidableEq ι] {K : Set (Finset ι)} {l : List (Finset ι)}

theorem finite_Iic_finset (a : Finset ι) : (Iic a).Finite := finite_Iic a

theorem hasCommonFacets_finset (a : Finset ι) : HasCommonFacets a := hasCommonFacets_of_lattice a

/-- The link of a vertex consists of the faces that do not contain the vertex and form a face
together with it. -/
theorem mem_link_singleton_iff (hK : IsLowerSet K) {v : ι} {τ : Finset ι} :
    τ ∈ link K {v} ↔ Disjoint τ {v} ∧ τ ∪ {v} ∈ K := by
  change (∃ a ∈ K, {v} ⊆ a ∧ τ ⊆ a) ∧ ¬{v} ⊆ τ ↔ _
  rw [Finset.disjoint_singleton_right, Finset.singleton_subset_iff, and_comm]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨_, h, Finset.subset_union_right,
    Finset.subset_union_left⟩⟩
  rintro ⟨a, ha, hva, hτ⟩
  exact hK (Finset.union_subset hτ hva) ha

/-- The restriction of a shelling of a simplicial complex to the star of a face. -/
theorem IsShelling.star_filter_finset (h : IsShelling K l) (hK : IsLowerSet K) (σ : Finset ι) :
    IsShelling (star K σ) (l.filter fun a => σ ⊆ a) :=
  h.star_filter finite_Iic_finset hK (fun a _ => hasCommonFacets_finset a)
    (fun a _ b _ => ⟨a ⊓ b, isGLB_pair⟩) σ

/-- **The shelling of a link.** Let `l` be a shelling of the simplicial complex `K`. The sets
`a \ σ` for the facets `a ⊇ σ`, in the order of `l`, are a shelling of the link of `σ`, that is, of
the complex of the sets `τ` with `τ ∩ σ = ∅` and `τ ∪ σ ∈ K`. -/
theorem IsShelling.link_map (h : IsShelling K l) (hK : IsLowerSet K) (σ : Finset ι) :
    IsShelling {τ | Disjoint τ σ ∧ τ ∪ σ ∈ K} ((l.filter fun a => σ ⊆ a).map (· \ σ)) := by
  have hstar := h.star_filter_finset hK σ
  have hσ : ∀ a ∈ l.filter fun a => σ ⊆ a, σ ⊆ a := fun a ha => by
    simpa using (List.mem_filter.1 ha).2
  refine (isShelling_iff_forall_exists finite_Iic_finset fun a _ => hasCommonFacets_finset a).2
    ⟨?_, fun a => ?_, ?_⟩
  · refine hstar.nodup.map_on fun a ha b hb hab => ?_
    rw [← Finset.sdiff_union_of_subset (hσ a ha), hab, Finset.sdiff_union_of_subset (hσ b hb)]
  · rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hσa := hσ a ha
      have hmax := (h.mem_iff a).1 (List.mem_filter.1 ha).1
      refine ⟨⟨Finset.sdiff_disjoint, by
        rw [Finset.sdiff_union_of_subset hσa]
        exact hmax.1⟩, ?_⟩
      rintro τ ⟨hτ, hτK⟩ hle
      have h1 : a ⊆ τ ∪ σ := fun x hx => by
        by_cases hxσ : x ∈ σ
        · exact Finset.mem_union_right _ hxσ
        · exact Finset.mem_union_left _ (hle (Finset.mem_sdiff.2 ⟨hx, hxσ⟩))
      have h2 : τ ∪ σ ⊆ a := hmax.2 hτK h1
      exact Finset.subset_sdiff.2 ⟨Finset.subset_union_left.trans h2, hτ⟩
    · rintro ⟨⟨haσ, haK⟩, hmax⟩
      refine ⟨a ∪ σ, List.mem_filter.2 ⟨(h.mem_iff _).2 ⟨haK, fun b hb hle => ?_⟩, ?_⟩, ?_⟩
      · have h1 : σ ⊆ b := Finset.subset_union_right.trans hle
        have h2 : b \ σ ⊆ a := hmax ⟨Finset.sdiff_disjoint, by
          rwa [Finset.sdiff_union_of_subset h1]⟩
          (Finset.subset_sdiff.2 ⟨Finset.subset_union_left.trans hle, haσ⟩)
        rw [← Finset.sdiff_union_of_subset h1]
        exact Finset.union_subset_union h2 Finset.Subset.rfl
      · simp
      · exact Finset.union_sdiff_cancel_right haσ
  · intro u a w he b hb y hya hyb
    obtain ⟨u', t, he', rfl, ht⟩ := List.map_eq_append_iff.1 he
    obtain ⟨a, w', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 ht
    obtain ⟨b, hbu, rfl⟩ := List.mem_map.1 hb
    have hσa := hσ a (by simp [he'])
    have hσb := hσ b (by simp [he', hbu])
    have h1 : y ∪ σ ⊆ a := Finset.union_subset (hya.le.trans Finset.sdiff_subset) hσa
    have h2 : y ∪ σ ⊆ b := Finset.union_subset (hyb.trans Finset.sdiff_subset) hσb
    have hyσ : Disjoint y σ := (Finset.subset_sdiff.1 hya.le).2
    have h3 : y ∪ σ ≠ a := by
      rintro rfl
      exact hya.ne (Finset.union_sdiff_cancel_right hyσ).symm
    obtain ⟨c, hc, hyc, b', hb', hcb'⟩ := hstar.exists_covBy_le he' hbu
      (lt_of_le_of_ne h1 h3) h2
    obtain ⟨x, hx, rfl⟩ := Finset.covBy_iff_exists_insert.1 hc
    have hσc : σ ⊆ c := Finset.subset_union_right.trans hyc
    refine ⟨c \ σ, Finset.covBy_iff_exists_insert.2 ⟨x, fun h => hx (Finset.sdiff_subset h), ?_⟩,
      Finset.subset_sdiff.2 ⟨Finset.subset_union_left.trans hyc, hyσ⟩, b' \ σ,
      List.mem_map_of_mem hb', Finset.sdiff_subset_sdiff hcb' Finset.Subset.rfl⟩
    rw [Finset.insert_sdiff_of_notMem _ fun h => hx (hσc h)]

end Finset

end TopComb.CellShelling
