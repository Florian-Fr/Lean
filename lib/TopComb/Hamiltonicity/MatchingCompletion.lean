module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Completing a perfect matching to a connected union of two matchings

Let `G` be a graph with a partition of its vertices into blocks, and let `σ` be a perfect matching
of the complete graph on the vertices, as an involution without fixed points. If `σ` connects the
blocks, then there is a perfect matching `τ` of `G` inside the blocks such that `σ` and `τ`
together connect all vertices. The blocks are splittable sets: an edge of `G` is splittable, and a
set of even size is splittable if for any two different elements it has a partition into two
splittable sets that separates them. The vertex sets of cubes of positive dimension are
splittable, and for them the statement is a theorem of P. Gregor.

Connectivity is stated with closed sets: a family of relations connects the vertices if a set that
is closed under all of them is empty or the whole set.

## Main results

* `TopComb.Hamiltonicity.IsSplittable`: splittable sets.
* `TopComb.Hamiltonicity.IsSplittable.exists_matching`: the completion for one block.
* `TopComb.Hamiltonicity.exists_matching_of_blocks`: **the completion for a partition into blocks**.

## References

* P. Gregor, *Perfect matchings extending on subcubes to Hamiltonian cycles of hypercubes*, Discrete
  Math. 309 (2009), 1711–1713.
-/

@[expose] public section

open Finset

namespace TopComb.Hamiltonicity

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}

/-- **Splittable sets** of vertices of a graph. The two ends of an edge are splittable. A set `S` of
even size is splittable if for any two different elements `x`, `y` it is the disjoint union of two
splittable sets `L x y` and `S \ L x y` with `x` in the first and `y` in the second. -/
inductive IsSplittable (G : SimpleGraph V) : Finset V → Prop
  | edge {a b : V} (h : G.Adj a b) : IsSplittable G {a, b}
  | split {S : Finset V} (L : V → V → Finset V) (even : Even #S)
      (subset : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → L x y ⊆ S)
      (left : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ∈ L x y)
      (right : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∉ L x y)
      (split_left : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsSplittable G (L x y))
      (split_right : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsSplittable G (S \ L x y)) : IsSplittable G S

/-- Splittable sets have an even number of elements. -/
theorem IsSplittable.even (h : IsSplittable G S) : Even #S := by
  cases h with
  | edge h => rw [card_pair h.ne]; decide
  | split _ h => exact h

/-- A set of even size is splittable if any two different elements of it can be separated by a
partition into two splittable sets. -/
theorem IsSplittable.of_forall (even : Even #S) (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ L ⊆ S, x ∈ L ∧
    y ∉ L ∧ IsSplittable G L ∧ IsSplittable G (S \ L)) : IsSplittable G S := by
  have h' : ∀ x y, ∃ L, x ∈ S → y ∈ S → x ≠ y → L ⊆ S ∧ x ∈ L ∧ y ∉ L ∧
      IsSplittable G L ∧ IsSplittable G (S \ L) := fun x y => by
    by_cases hxy : x ∈ S ∧ y ∈ S ∧ x ≠ y
    · obtain ⟨L, hL⟩ := h x hxy.1 y hxy.2.1 hxy.2.2
      exact ⟨L, fun _ _ _ => hL⟩
    · exact ⟨∅, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hxy⟩
  choose L hL using h'
  exact .split L even (fun x hx y hy hxy => (hL x y hx hy hxy).1)
    (fun x hx y hy hxy => (hL x y hx hy hxy).2.1) (fun x hx y hy hxy => (hL x y hx hy hxy).2.2.1)
    (fun x hx y hy hxy => (hL x y hx hy hxy).2.2.2.1)
    fun x hx y hy hxy => (hL x y hx hy hxy).2.2.2.2

/-- Splittable sets are mapped to splittable sets by injective maps that preserve the edges. -/
theorem IsSplittable.map {W : Type*} [DecidableEq W] {H : SimpleGraph W} (h : IsSplittable G S)
    (f : V ↪ W) (hf : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → H.Adj (f a) (f b)) :
    IsSplittable H (S.map f) := by
  induction h with
  | edge h =>
    rw [map_insert, map_singleton]
    exact .edge (hf _ (by simp) _ (by simp) h)
  | @split S L even subset left right _ _ ih₁ ih₂ =>
    refine .of_forall (by rwa [card_map]) fun x hx y hy hxy => ?_
    obtain ⟨x, hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := mem_map.1 hy
    have hne : x ≠ y := fun h => hxy (h ▸ rfl)
    have hsub := subset x hx' y hy' hne
    refine ⟨(L x y).map f, map_subset_map.2 hsub, mem_map_of_mem f (left x hx' y hy' hne),
      fun h => right x hx' y hy' hne ((mem_map' f).1 h),
      ih₁ x hx' y hy' hne fun a ha b hb => hf a (hsub ha) b (hsub hb), ?_⟩
    rw [← Finset.map_sdiff]
    exact ih₂ x hx' y hy' hne fun a ha b hb => hf a (mem_sdiff.1 ha).1 b (mem_sdiff.1 hb).1

omit [DecidableEq V] in
/-- A finite set that is invariant under an involution without fixed points in it has an even number
of elements. -/
theorem even_card_of_involution {τ : V → V} (hτ : Function.Involutive τ) {C : Finset V}
    (hC : ∀ v ∈ C, τ v ∈ C) (hne : ∀ v ∈ C, τ v ≠ v) : Even #C := by
  have h : ∑ _v ∈ C, (1 : ZMod 2) = 0 :=
    sum_involution (fun v _ => τ v) (fun _ _ => by decide) (fun v hv _ => hne v hv)
      (fun v hv => hC v hv) fun v _ => hτ v
  rw [sum_const, nsmul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

/-- The set `C` is a union of classes of the equivalence relation `r`. -/
def IsClosedUnder (r : Setoid V) (C : Finset V) : Prop := ∀ a b, r a b → (a ∈ C ↔ b ∈ C)

/-- The equivalence relation with the classes that are generated by `r` and by a further relation.
-/
def joinRel (r : Setoid V) (R : V → V → Prop) : Setoid V :=
  Relation.EqvGen.setoid fun a b => r a b ∨ R a b

omit [DecidableEq V] in
theorem isClosedUnder_joinRel {r : Setoid V} {R : V → V → Prop} {C : Finset V} :
    IsClosedUnder (joinRel r R) C ↔ IsClosedUnder r C ∧ ∀ a b, R a b → (a ∈ C ↔ b ∈ C) := by
  refine ⟨fun h => ⟨fun a b hab => h a b (.rel _ _ (.inl hab)),
    fun a b hab => h a b (.rel _ _ (.inr hab))⟩, fun h a b hab => ?_⟩
  induction hab with
  | rel a b hab => exact hab.elim (h.1 a b) (h.2 a b)
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The set `S` lies in one class: every set in question contains `S` or is disjoint from it. -/
theorem subset_or_disjoint_iff {C : Finset V} :
    (∀ a b, a ∈ S ∧ b ∈ S → (a ∈ C ↔ b ∈ C)) ↔ S ⊆ C ∨ Disjoint S C := by
  constructor
  · intro h
    by_cases hS : ∃ x ∈ S, x ∈ C
    · obtain ⟨x, hx, hxC⟩ := hS
      exact .inl fun y hy => (h x y ⟨hx, hy⟩).1 hxC
    · push Not at hS
      exact .inr (disjoint_left.2 hS)
  · rintro (h | h) a b ⟨ha, hb⟩
    · exact iff_of_true (h ha) (h hb)
    · exact iff_of_false (disjoint_left.1 h ha) (disjoint_left.1 h hb)

/-- **Completion inside one block.** Let `S` be splittable and let `r` be an equivalence relation on
the vertices such that every union of classes of `r` has an even number of elements in `S`. Then
there is a perfect matching `τ` of `S` by edges of `G` such that `r` and `τ` together connect all
elements of `S`.

If `S` is not an edge, let `x ∈ S` and let `C` be the class of `x`. The set `S ∩ C` has an even
number of elements and contains `x`, so it contains some `y ≠ x`. Let `S` be the disjoint union of
the splittable sets `L ∋ x` and `R ∋ y`. One completes first in `L`, where `R` is regarded as one
class, and then in `R`. All elements of `L` are connected, and all elements of `R` are connected,
and `x` and `y` are in the class `C`. -/
theorem IsSplittable.exists_matching [Fintype V] (hS : IsSplittable G S) (r : Setoid V)
    (hr : ∀ C, IsClosedUnder r C → Even #(S ∩ C)) :
    ∃ τ : V → V, Function.Involutive τ ∧ (∀ v ∈ S, G.Adj v (τ v) ∧ τ v ∈ S) ∧
      (∀ v, v ∉ S → τ v = v) ∧
        ∀ C, IsClosedUnder r C → (∀ v ∈ C, τ v ∈ C) → S ⊆ C ∨ Disjoint S C := by
  classical
  induction hS generalizing r with
  | @edge a b h =>
    refine ⟨Equiv.swap a b, fun v => Equiv.swap_apply_self a b v, ?_, ?_, ?_⟩
    · simp only [mem_insert, mem_singleton]
      rintro v (rfl | rfl)
      · simpa using h
      · simpa using h.symm
    · intro v hv
      simp only [mem_insert, mem_singleton, not_or] at hv
      exact Equiv.swap_apply_of_ne_of_ne hv.1 hv.2
    · intro C _ hC
      refine subset_or_disjoint_iff.1 ?_
      have h1 : a ∈ C → b ∈ C := fun h => by simpa using hC a h
      have h2 : b ∈ C → a ∈ C := fun h => by simpa using hC b h
      simp only [mem_insert, mem_singleton]
      rintro u v ⟨rfl | rfl, rfl | rfl⟩ <;> tauto
  | @split S L even subset left right hL hR ihL ihR =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨id, fun _ => rfl, by simp, by simp, by simp⟩
    -- the class of `x` contains another element `y` of `S`
    obtain ⟨y, hy, hyx, hxy⟩ : ∃ y ∈ S, y ≠ x ∧ r x y := by
      have hC : IsClosedUnder r (univ.filter fun z => r x z) := fun a b hab => by
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => r.trans h hab, fun h => r.trans h (r.symm hab)⟩
      have hxC : x ∈ S ∩ univ.filter fun z => r x z := by simp [hx]
      obtain ⟨k, hk⟩ := hr _ hC
      have hpos := card_pos.2 ⟨x, hxC⟩
      obtain ⟨y, hy, hne⟩ := exists_mem_ne (s := S ∩ univ.filter fun z => r x z) (by omega) x
      simp only [mem_inter, mem_filter, mem_univ, true_and] at hy
      exact ⟨y, hy.1, hne, hy.2⟩
    have hsub := subset x hx y hy hyx.symm
    have hsum : ∀ C : Finset V, #(S ∩ C) = #(L x y ∩ C) + #((S \ L x y) ∩ C) := fun C => by
      rw [← card_union_of_disjoint (disjoint_sdiff.mono inter_subset_left inter_subset_left),
        ← union_inter_distrib_right, union_sdiff_of_subset hsub]
    -- the completion in the first part, where the second part is one class
    obtain ⟨τ₀, hinv₀, hadj₀, hfix₀, hcon₀⟩ := ihL x hx y hy hyx.symm
      (joinRel r fun a b => a ∈ S \ L x y ∧ b ∈ S \ L x y) fun C hC => by
        rw [isClosedUnder_joinRel, subset_or_disjoint_iff] at hC
        have h1 := hr C hC.1
        rw [hsum] at h1
        refine (Nat.even_add.1 h1).2 ?_
        rcases hC.2 with h | h
        · rw [inter_eq_left.2 h]
          exact (hR x hx y hy hyx.symm).even
        · simp [disjoint_iff_inter_eq_empty.1 h]
    have hne₀ : ∀ v ∈ L x y, τ₀ v ≠ v := fun v hv => (hadj₀ v hv).1.ne'
    -- the completion in the second part
    obtain ⟨τ₁, hinv₁, hadj₁, hfix₁, hcon₁⟩ := ihR x hx y hy hyx.symm
      (joinRel r fun a b => τ₀ a = b) fun C hC => by
        rw [isClosedUnder_joinRel] at hC
        have h1 := hr C hC.1
        rw [hsum] at h1
        refine (Nat.even_add.1 h1).1 (even_card_of_involution hinv₀ (fun v hv => ?_)
          fun v hv => hne₀ v (mem_inter.1 hv).1)
        have hv := mem_inter.1 hv
        exact mem_inter.2 ⟨(hadj₀ v hv.1).2, (hC.2 v _ rfl).1 hv.2⟩
    have hmem₁ : ∀ v, v ∉ L x y → τ₁ v ∉ L x y := fun v hv => by
      by_cases hvS : v ∈ S \ L x y
      · exact (mem_sdiff.1 (hadj₁ v hvS).2).2
      · rwa [hfix₁ v hvS]
    refine ⟨fun v => if v ∈ L x y then τ₀ v else τ₁ v, fun v => ?_, fun v hv => ?_, fun v hv => ?_,
      fun C hC hτ => ?_⟩
    · by_cases hv : v ∈ L x y
      · simp [hv, (hadj₀ v hv).2, hinv₀ v]
      · simp [hv, hmem₁ v hv, hinv₁ v]
    · by_cases hvL : v ∈ L x y
      · simpa [hvL] using ⟨(hadj₀ v hvL).1, hsub (hadj₀ v hvL).2⟩
      · have h1 := hadj₁ v (mem_sdiff.2 ⟨hv, hvL⟩)
        simpa [hvL] using ⟨h1.1, (mem_sdiff.1 h1.2).1⟩
    · have hvL : v ∉ L x y := fun h => hv (hsub h)
      simpa [hvL] using hfix₁ v fun h => hv (mem_sdiff.1 h).1
    · have h0 : ∀ v ∈ C, τ₀ v ∈ C := fun v hv => by
        by_cases hvL : v ∈ L x y
        · simpa [hvL] using hτ v hv
        · rwa [hfix₀ v hvL]
      have h1 : ∀ v ∈ C, τ₁ v ∈ C := fun v hv => by
        by_cases hvL : v ∈ L x y
        · rwa [hfix₁ v fun h => (mem_sdiff.1 h).2 hvL]
        · simpa [hvL] using hτ v hv
      have hRC := hcon₁ C (isClosedUnder_joinRel.2 ⟨hC, fun a b hab =>
        ⟨fun h => hab ▸ h0 a h, fun h => by rw [← hinv₀ a, hab]; exact h0 b h⟩⟩) h1
      have hLC := hcon₀ C (isClosedUnder_joinRel.2 ⟨hC, subset_or_disjoint_iff.2 hRC⟩) h0
      have hxy' := hC x y hxy
      have hxL := left x hx y hy hyx.symm
      have hyR : y ∈ S \ L x y := mem_sdiff.2 ⟨hy, right x hx y hy hyx.symm⟩
      rcases hLC with h | h <;> rcases hRC with h' | h'
      · refine .inl ?_
        rw [← union_sdiff_of_subset hsub]
        exact union_subset h h'
      · exact absurd (hxy'.1 (h hxL)) (disjoint_left.1 h' hyR)
      · exact absurd (hxy'.2 (h' hyR)) (disjoint_left.1 h hxL)
      · refine .inr ?_
        rw [← union_sdiff_of_subset hsub]
        exact disjoint_union_left.2 ⟨h, h'⟩

/-- **Completion of a perfect matching.** Let the vertices of a graph `G` be the disjoint union of
the splittable sets `B i`, and let `σ` be an involution of the vertices without fixed points, whose
pairs need not be edges of `G`. If `σ` connects the sets `B i`, then there is a perfect matching `τ`
of `G` with edges inside the sets `B i` such that `σ` and `τ` connect all vertices.

The sets `B i` are treated one after the other. Let `S` be one of them and let `C` be closed under
`σ`, under the matchings in the sets that are treated already, and under the connection of the other
sets. Then `C` has an even number of elements because of `σ`, and an even number of elements in each
of the sets `B i ≠ S`. So `S ∩ C` has an even number of elements. -/
theorem exists_matching_of_blocks [Fintype V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ι → Finset V} (hB : ∀ i, IsSplittable G (B i))
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j)) (hcover : ∀ v, ∃ i, v ∈ B i) {σ : V → V}
    (hσ : Function.Involutive σ) (hne : ∀ v, σ v ≠ v)
    (hcon : ∀ C : Finset V, (∀ v ∈ C, σ v ∈ C) → (∀ i, B i ⊆ C ∨ Disjoint (B i) C) →
      C = ∅ ∨ C = univ) :
    ∃ τ : V → V, Function.Involutive τ ∧ (∀ v, G.Adj v (τ v)) ∧
      (∀ i, ∀ v ∈ B i, τ v ∈ B i) ∧
        ∀ C : Finset V, (∀ v ∈ C, σ v ∈ C) → (∀ v ∈ C, τ v ∈ C) → C = ∅ ∨ C = univ := by
  classical
  have hcard : ∀ C : Finset V, #C = ∑ i, #(B i ∩ C) := fun C => by
    rw [← card_biUnion fun i _ j _ hij =>
      (hdisj hij).mono inter_subset_left inter_subset_left]
    congr 1
    ext v
    obtain ⟨i, hi⟩ := hcover v
    simp only [mem_biUnion, mem_univ, true_and, mem_inter]
    exact ⟨fun h => ⟨i, hi, h⟩, fun ⟨_, _, h⟩ => h⟩
  have key : ∀ T : Finset ι, ∃ τ : V → V, Function.Involutive τ ∧
      (∀ i ∈ T, ∀ v ∈ B i, G.Adj v (τ v) ∧ τ v ∈ B i) ∧ (∀ i, i ∉ T → ∀ v ∈ B i, τ v = v) ∧
        ∀ C : Finset V, (∀ v ∈ C, σ v ∈ C) → (∀ v ∈ C, τ v ∈ C) →
          (∀ i, i ∉ T → B i ⊆ C ∨ Disjoint (B i) C) → ∀ i, B i ⊆ C ∨ Disjoint (B i) C := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨id, fun _ => rfl, by simp, by simp, fun C _ _ h i => h i (by simp)⟩
    | @insert s T hs ih =>
      obtain ⟨τ₀, hinv₀, hadj₀, hfix₀, hcon₀⟩ := ih
      obtain ⟨τ₁, hinv₁, hadj₁, hfix₁, hcon₁⟩ := (hB s).exists_matching
        (Relation.EqvGen.setoid fun a b =>
          σ a = b ∨ τ₀ a = b ∨ ∃ i, i ∉ insert s T ∧ a ∈ B i ∧ b ∈ B i) fun C hC => by
          have h1 : ∀ v ∈ C, σ v ∈ C := fun v hv => (hC v _ (.rel _ _ (.inl rfl))).1 hv
          have h2 : ∀ v ∈ C, τ₀ v ∈ C := fun v hv => (hC v _ (.rel _ _ (.inr (.inl rfl)))).1 hv
          have h3 : ∀ i, i ∉ insert s T → B i ⊆ C ∨ Disjoint (B i) C := fun i hi =>
            subset_or_disjoint_iff.1 fun a b hab => hC a b (.rel _ _ (.inr (.inr ⟨i, hi, hab⟩)))
          have h4 := even_card_of_involution hσ h1 fun v _ => hne v
          rw [hcard, ← add_sum_erase _ _ (mem_univ s)] at h4
          refine (Nat.even_add.1 h4).2 (even_iff_two_dvd.2 (dvd_sum fun i hi =>
            even_iff_two_dvd.1 ?_))
          have his := (mem_erase.1 hi).1
          by_cases hiT : i ∈ T
          · refine even_card_of_involution hinv₀ (fun v hv => ?_) fun v hv =>
              (hadj₀ i hiT v (mem_inter.1 hv).1).1.ne'
            have hv := mem_inter.1 hv
            exact mem_inter.2 ⟨(hadj₀ i hiT v hv.1).2, h2 v hv.2⟩
          · rcases h3 i (by simp [his, hiT]) with h | h
            · rw [inter_eq_left.2 h]
              exact (hB i).even
            · simp [disjoint_iff_inter_eq_empty.1 h]
      have hnot : ∀ i, i ≠ s → ∀ v ∈ B i, v ∉ B s := fun i hi v hv =>
        disjoint_left.1 (hdisj hi) hv
      have hmem₀ : ∀ v, v ∉ B s → τ₀ v ∉ B s := fun v hv => by
        obtain ⟨i, hi⟩ := hcover v
        have his : i ≠ s := fun h => hv (h ▸ hi)
        by_cases hiT : i ∈ T
        · exact hnot i his _ (hadj₀ i hiT v hi).2
        · rwa [hfix₀ i hiT v hi]
      refine ⟨fun v => if v ∈ B s then τ₁ v else τ₀ v, fun v => ?_, fun i hi v hv => ?_,
        fun i hi v hv => ?_, fun C h1 h2 h3 => ?_⟩
      · by_cases hv : v ∈ B s
        · simp [hv, (hadj₁ v hv).2, hinv₁ v]
        · simp [hv, hmem₀ v hv, hinv₀ v]
      · by_cases his : i = s
        · subst his
          simpa [hv] using hadj₁ v hv
        · simpa [hnot i his v hv] using hadj₀ i (mem_of_mem_insert_of_ne hi his) v hv
      · simp only [mem_insert, not_or] at hi
        simpa [hnot i hi.1 v hv] using hfix₀ i hi.2 v hv
      · have h4 : ∀ v ∈ C, τ₁ v ∈ C := fun v hv => by
          by_cases hvs : v ∈ B s
          · simpa [hvs] using h2 v hv
          · rwa [hfix₁ v hvs]
        have h5 : ∀ v ∈ C, τ₀ v ∈ C := fun v hv => by
          by_cases hvs : v ∈ B s
          · rwa [hfix₀ s hs v hvs]
          · simpa [hvs] using h2 v hv
        have h6 := hcon₁ C (fun a b hab => by
          induction hab with
          | rel a b hab =>
            rcases hab with rfl | rfl | ⟨i, hi, hab⟩
            · exact ⟨h1 a, fun h => by rw [← hσ a]; exact h1 _ h⟩
            · exact ⟨h5 a, fun h => by rw [← hinv₀ a]; exact h5 _ h⟩
            · exact subset_or_disjoint_iff.2 (h3 i hi) a b hab
          | refl => rfl
          | symm a b _ ih => exact ih.symm
          | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂) h4
        refine hcon₀ C h1 h5 fun i hi => ?_
        by_cases his : i = s
        · exact his ▸ h6
        · exact h3 i (by simp [his, hi])
  obtain ⟨τ, h1, h2, -, h3⟩ := key univ
  refine ⟨τ, h1, fun v => ?_, fun i v hv => (h2 i (mem_univ i) v hv).2, fun C hC hC' =>
    hcon C hC (h3 C hC hC' (by simp))⟩
  obtain ⟨i, hi⟩ := hcover v
  exact (h2 i (mem_univ i) v hi).1

end TopComb.Hamiltonicity
