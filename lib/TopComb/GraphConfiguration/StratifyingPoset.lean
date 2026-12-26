module

public import Mathlib.Topology.Metrizable.Basic
public import TopComb.Nerve.OpenGluing

/-!
# Gluing over a finite poset of open sets

Let `P` be a finite poset and let `U p`, `p ∈ P`, be open subsets of a metrizable space `Y` with
`U q ⊆ U p` for `p ≤ q`, such that every point of `U p ∩ U q` lies in `U r` for some `r` above `p`
and `q`. The open stars of the strata of a stratification with finitely many strata are such a
family. In contrast to the nerve lemma, nothing is assumed about the intersections of the sets
`U p`; they are unions of members of the family.

## Main results

* `TopComb.StratifyingPoset.exists_homotopyEquiv`: **the gluing lemma.** A map `f : X → Y` whose
  restrictions `f⁻¹(U p) → U p` are homotopy equivalences is a homotopy equivalence, if the sets
  `U p` cover `Y`.
* `TopComb.StratifyingPoset.exists_homotopyEquiv_inclusion`: the case of an inclusion `A ⊆ B`.
* `TopComb.StratifyingPoset.isHomotopyEquivOn_biUnion_fst`: **the projection lemma.** The space of
  the pairs `(y, t)`, where `t` is a point of the order complex of `P` supported on elements `p`
  with `y ∈ U p`, projects to the union of the sets `U p` by a homotopy equivalence.
* `TopComb.StratifyingPoset.nonempty_homotopyEquiv_orderComplex`: if all sets `U p` are
  contractible, then their union is homotopy equivalent to the order complex of `P`.

The proofs remove a minimal element `p` of `P`: the union for `P` is the union of `U p` and of the
union for `P ∖ {p}`, and these two sets meet in the union for the elements above `p`.

## References

* M. C. McCord, *Singular homology groups and homotopy groups of finite topological spaces*, Duke
  Math. J. 33 (1966), 465–474, Theorem 6. There the conclusion is a weak homotopy equivalence, for
  arbitrary spaces.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Set TopologicalSpace TauCeti TauCeti.AbstractSimplicialComplex
  TopComb.Simplicial unitInterval
open scoped ContinuousMap

namespace TopComb

namespace StratifyingPoset

universe u v w

section Union

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- A subset of a subset, as a subset of the subspace, is homeomorphic to itself. -/
def preimageHomeomorph {A B : Set X} (h : A ⊆ B) : (Subtype.val ⁻¹' A : Set B) ≃ₜ A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Gluing over two relatively open sets**, for subsets of metrizable spaces. -/
theorem isHomotopyEquivOn_union' [MetrizableSpace X] [MetrizableSpace Y] {f : C(X, Y)}
    {A B : Set X} {C D : Set Y} (hA : IsOpen (Subtype.val ⁻¹' A : Set ↥(A ∪ B)))
    (hB : IsOpen (Subtype.val ⁻¹' B : Set ↥(A ∪ B))) (hC : IsOpen C) (hD : IsOpen D)
    (h1 : IsHomotopyEquivOn f A C) (h2 : IsHomotopyEquivOn f B D)
    (h3 : IsHomotopyEquivOn f (A ∩ B) (C ∩ D)) : IsHomotopyEquivOn f (A ∪ B) (C ∪ D) := by
  have hm : MapsTo f (A ∪ B) (C ∪ D) := fun x hx =>
    hx.imp (fun h => h1.mapsTo h) (fun h => h2.mapsTo h)
  let g : C(↥(A ∪ B), ↥(C ∪ D)) := ⟨hm.restrict, f.continuous.restrict hm⟩
  have key : ∀ {S : Set X} {T : Set Y}, S ⊆ A ∪ B → T ⊆ C ∪ D → IsHomotopyEquivOn f S T →
      IsHomotopyEquivOn g (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' T) := by
    rintro S T hS hT ⟨e, he⟩
    exact ⟨((preimageHomeomorph hS).toHomotopyEquiv.trans e).trans
      (preimageHomeomorph hT).symm.toHomotopyEquiv, fun x => Subtype.ext (he _)⟩
  have hc' : ∀ {S : Set Y}, IsOpen S → IsOpen (Subtype.val ⁻¹' S : Set ↥(C ∪ D)) := fun h =>
    h.preimage continuous_subtype_val
  have := (Topology.IsEmbedding.subtypeVal (p := (· ∈ A ∪ B))).metrizableSpace
  have := (Topology.IsEmbedding.subtypeVal (p := (· ∈ C ∪ D))).metrizableSpace
  refine (isHomotopyEquivOn_iff hm).2 (Nerve.exists_homotopyEquiv_of_isOpen_union hA hB
    (hc' hC) (hc' hD) (eq_univ_of_forall fun x => x.2) (eq_univ_of_forall fun x => x.2)
    (key subset_union_left subset_union_left h1) (key subset_union_right subset_union_right h2)
    (key ?_ ?_ h3))
  · exact fun x hx => Or.inl hx.1
  · exact fun x hx => Or.inl hx.1

/-- **Gluing over two open sets**, for subsets of metrizable spaces. -/
theorem isHomotopyEquivOn_union [MetrizableSpace X] [MetrizableSpace Y] {f : C(X, Y)}
    {A B : Set X} {C D : Set Y} (hA : IsOpen A) (hB : IsOpen B) (hC : IsOpen C) (hD : IsOpen D)
    (h1 : IsHomotopyEquivOn f A C) (h2 : IsHomotopyEquivOn f B D)
    (h3 : IsHomotopyEquivOn f (A ∩ B) (C ∩ D)) : IsHomotopyEquivOn f (A ∪ B) (C ∪ D) :=
  isHomotopyEquivOn_union' (hA.preimage continuous_subtype_val)
    (hB.preimage continuous_subtype_val) hC hD h1 h2 h3

end Union

section Directed

variable {P : Type w} [PartialOrder P] {Y : Type v}

/-- **A directed family of sets** on a finite set `S` of indices: the sets decrease with the index,
and every point of `U p ∩ U q` lies in `U r` for some `r ∈ S` above `p` and `q`. -/
structure IsDirectedOn (U : P → Set Y) (S : Finset P) : Prop where
  /-- The sets decrease. -/
  anti : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → U q ⊆ U p
  /-- Intersections are unions of members of the family. -/
  base : ∀ p ∈ S, ∀ q ∈ S, ∀ y ∈ U p, y ∈ U q → ∃ r ∈ S, p ≤ r ∧ q ≤ r ∧ y ∈ U r

variable {U : P → Set Y} {S : Finset P}

theorem IsDirectedOn.erase [DecidableEq P] (h : IsDirectedOn U S) {p : P}
    (hp : Minimal (· ∈ S) p) : IsDirectedOn U (S.erase p) where
  anti q hq r hr := h.anti q (Finset.mem_of_mem_erase hq) r (Finset.mem_of_mem_erase hr)
  base q hq r hr y hyq hyr := by
    obtain ⟨t, ht, h1, h2, h3⟩ := h.base q (Finset.mem_of_mem_erase hq) r
      (Finset.mem_of_mem_erase hr) y hyq hyr
    refine ⟨t, Finset.mem_erase.2 ⟨?_, ht⟩, h1, h2, h3⟩
    rintro rfl
    exact Finset.ne_of_mem_erase hq (le_antisymm h1 (hp.2 (Finset.mem_of_mem_erase hq) h1))

open Classical in
theorem IsDirectedOn.above (h : IsDirectedOn U S) (p : P) :
    IsDirectedOn U (S.filter (p < ·)) where
  anti q hq r hr := h.anti q (Finset.mem_filter.1 hq).1 r (Finset.mem_filter.1 hr).1
  base q hq r hr y hyq hyr := by
    obtain ⟨t, ht, h1, h2, h3⟩ := h.base q (Finset.mem_filter.1 hq).1 r (Finset.mem_filter.1 hr).1
      y hyq hyr
    exact ⟨t, Finset.mem_filter.2 ⟨ht, (Finset.mem_filter.1 hq).2.trans_le h1⟩, h1, h2, h3⟩

omit [PartialOrder P] in
theorem biUnion_erase [DecidableEq P] {p : P} (hp : p ∈ S) :
    (⋃ q ∈ S.erase p, U q) ∪ U p = ⋃ q ∈ S, U q := by
  ext y
  simp only [mem_union, mem_iUnion, Finset.mem_erase, exists_prop]
  constructor
  · rintro (⟨q, ⟨-, hq⟩, hy⟩ | hy)
    exacts [⟨q, hq, hy⟩, ⟨p, hp, hy⟩]
  · rintro ⟨q, hq, hy⟩
    by_cases h : q = p
    · exact Or.inr (h ▸ hy)
    · exact Or.inl ⟨q, ⟨h, hq⟩, hy⟩

open Classical in
theorem IsDirectedOn.biUnion_inter (h : IsDirectedOn U S) {p : P} (hp : Minimal (· ∈ S) p) :
    (⋃ q ∈ S.erase p, U q) ∩ U p = ⋃ q ∈ S.filter (p < ·), U q := by
  ext y
  simp only [mem_inter_iff, mem_iUnion, Finset.mem_erase, Finset.mem_filter, exists_prop]
  constructor
  · rintro ⟨⟨q, ⟨hqp, hq⟩, hy⟩, hyp⟩
    obtain ⟨r, hr, h1, h2, h3⟩ := h.base p hp.1 q hq y hyp hy
    refine ⟨r, ⟨hr, h1.lt_of_ne ?_⟩, h3⟩
    rintro rfl
    exact hqp (le_antisymm h2 (hp.2 hq h2))
  · rintro ⟨q, ⟨hq, hpq⟩, hy⟩
    exact ⟨⟨q, ⟨hpq.ne', hq⟩, hy⟩, h.anti p hp.1 q hq hpq.le hy⟩

end Directed

section Gluing

variable {P : Type w} [PartialOrder P] {X : Type u} [TopologicalSpace X] [MetrizableSpace X]
  {Y : Type v} [TopologicalSpace Y] [MetrizableSpace Y]

/-- **The gluing lemma for directed families of open sets.** If a map `f : X → Y` restricts to
homotopy equivalences `f⁻¹(U p) → U p` for the members of a directed finite family of open sets,
then it restricts to a homotopy equivalence over their union. -/
theorem isHomotopyEquivOn_biUnion (f : C(X, Y)) {U : P → Set Y} (S : Finset P)
    (hS : IsDirectedOn U S) (hU : ∀ p ∈ S, IsOpen (U p))
    (hf : ∀ p ∈ S, IsHomotopyEquivOn f (f ⁻¹' U p) (U p)) :
    IsHomotopyEquivOn f (f ⁻¹' ⋃ p ∈ S, U p) (⋃ p ∈ S, U p) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  subst hn
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, preimage_empty]
    exact ⟨(Homeomorph.refl _).toHomotopyEquiv.trans
      (Homeomorph.empty (X := (∅ : Set X)) (Y := (∅ : Set Y))).toHomotopyEquiv, fun x => x.2.elim⟩
  obtain ⟨p, hp⟩ := S.exists_minimal hne
  have hsub : ∀ {T : Finset P}, T ⊆ S → IsOpen (⋃ q ∈ T, U q) := fun hT =>
    isOpen_biUnion fun q hq => hU q (hT hq)
  have h1 := ih _ (Finset.card_erase_lt_of_mem hp.1) (S.erase p) (hS.erase hp)
    (fun q hq => hU q (Finset.mem_of_mem_erase hq)) (fun q hq => hf q (Finset.mem_of_mem_erase hq))
    rfl
  have h2 := ih _ (Finset.card_lt_card (Finset.filter_ssubset.2 ⟨p, hp.1, lt_irrefl p⟩))
    (S.filter (p < ·)) (hS.above p) (fun q hq => hU q (Finset.mem_filter.1 hq).1)
    (fun q hq => hf q (Finset.mem_filter.1 hq).1) rfl
  rw [← hS.biUnion_inter hp, preimage_inter] at h2
  rw [← biUnion_erase hp.1, preimage_union]
  have ho := hsub (S.erase_subset p)
  exact isHomotopyEquivOn_union (ho.preimage f.continuous) ((hU p hp.1).preimage f.continuous) ho
    (hU p hp.1) h1 (hf p hp.1) h2

/-- **The gluing lemma for a finite poset of open sets.** Let `P` be a finite poset and let `U p`,
`p ∈ P`, be open sets that cover the metrizable space `Y`, with `U q ⊆ U p` for `p ≤ q`, such that
every point of `U p ∩ U q` lies in `U r` for some `r` above `p` and `q`. If a map `f : X → Y`
restricts to homotopy equivalences `f⁻¹(U p) → U p`, then `f` is a homotopy equivalence. -/
theorem exists_homotopyEquiv [Finite P] (f : C(X, Y)) {U : P → Set Y} (hU : ∀ p, IsOpen (U p))
    (hanti : Antitone U) (hbase : ∀ p q, ∀ y ∈ U p, y ∈ U q → ∃ r, p ≤ r ∧ q ≤ r ∧ y ∈ U r)
    (hcover : ⋃ p, U p = univ) (hf : ∀ p, IsHomotopyEquivOn f (f ⁻¹' U p) (U p)) :
    ∃ e : X ≃ₕ Y, e.toFun = f := by
  have := Fintype.ofFinite P
  have h := isHomotopyEquivOn_biUnion f Finset.univ
    ⟨fun p _ q _ h => hanti h, fun p _ q _ y hp hq => by simpa using hbase p q y hp hq⟩
    (fun p _ => hU p) fun p _ => hf p
  simp only [Finset.mem_univ, iUnion_true, hcover, preimage_univ] at h
  obtain ⟨e, he⟩ := h
  exact ⟨((Homeomorph.Set.univ X).symm.toHomotopyEquiv.trans e).trans
    (Homeomorph.Set.univ Y).toHomotopyEquiv, ContinuousMap.ext fun x => he ⟨x, mem_univ x⟩⟩

/-- **The gluing lemma for an inclusion.** Let `A ⊆ B` be subsets of a metrizable space, and let
`W p`, `p ∈ P`, be open sets that cover `B`, with `W q ⊆ W p` for `p ≤ q`, such that every point of
`B ∩ W p ∩ W q` lies in `W r` for some `r` above `p` and `q`. If for every `p` the sets `A ∩ W p`
and `B ∩ W p` are both contractible or both empty, then the inclusion of `A` into `B` is a homotopy
equivalence. -/
theorem exists_homotopyEquiv_inclusion [Finite P] {A B : Set X} (hAB : A ⊆ B) {W : P → Set X}
    (hW : ∀ p, IsOpen (W p)) (hanti : Antitone W)
    (hbase : ∀ p q, ∀ x ∈ B, x ∈ W p → x ∈ W q → ∃ r, p ≤ r ∧ q ≤ r ∧ x ∈ W r)
    (hcover : B ⊆ ⋃ p, W p) (hne : ∀ p, (B ∩ W p).Nonempty → (A ∩ W p).Nonempty)
    (hA : ∀ p, (A ∩ W p).Nonempty → ContractibleSpace ↥(A ∩ W p))
    (hB : ∀ p, (B ∩ W p).Nonempty → ContractibleSpace ↥(B ∩ W p)) :
    ∃ e : A ≃ₕ B, e.toFun = ⟨inclusion hAB, continuous_inclusion hAB⟩ := by
  have := (Topology.IsEmbedding.subtypeVal (p := (· ∈ A))).metrizableSpace
  have := (Topology.IsEmbedding.subtypeVal (p := (· ∈ B))).metrizableSpace
  let g : ∀ {S : Set X} (p : P), (Subtype.val ⁻¹' W p : Set S) ≃ₜ ↥(S ∩ W p) := fun p =>
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine exists_homotopyEquiv (⟨inclusion hAB, continuous_inclusion hAB⟩ : C(A, B))
    (U := fun p => Subtype.val ⁻¹' W p) (fun p => (hW p).preimage continuous_subtype_val)
    (fun p q h x hx => hanti h hx) (fun p q x hp hq => hbase p q x.1 x.2 hp hq)
    (eq_univ_of_forall fun x => ?_) fun p => ?_
  · obtain ⟨p, hp⟩ := mem_iUnion.1 (hcover x.2)
    exact mem_iUnion.2 ⟨p, hp⟩
  · rcases (B ∩ W p).eq_empty_or_nonempty with h | h
    · have h1 : IsEmpty (Subtype.val ⁻¹' W p : Set B) :=
        ⟨fun x => (h ▸ (⟨x.1.2, x.2⟩ : x.1.1 ∈ B ∩ W p) : x.1.1 ∈ (∅ : Set X))⟩
      have h2 : IsEmpty (Subtype.val ⁻¹' W p : Set A) :=
        ⟨fun x => h1.false ⟨⟨x.1.1, hAB x.1.2⟩, x.2⟩⟩
      exact ⟨(Homeomorph.empty (X := (Subtype.val ⁻¹' W p : Set A))).toHomotopyEquiv,
        fun x => h2.elim x⟩
    · have := hB p h
      have := hA p (hne p h)
      have h1 : ContractibleSpace (Subtype.val ⁻¹' W p : Set B) := (g p).contractibleSpace
      have h2 : ContractibleSpace ↥((⟨inclusion hAB, continuous_inclusion hAB⟩ : C(A, B)) ⁻¹'
        (Subtype.val ⁻¹' W p)) := (g (S := A) p).contractibleSpace
      exact isHomotopyEquivOn_of_contractibleSpace
        (⟨inclusion hAB, continuous_inclusion hAB⟩ : C(A, B)) fun _ hx => hx

end Gluing

/-! ### Chains of the poset -/

section Chains

variable {P : Type w} [PartialOrder P] [Fintype P]

/-- The points of the order complex of a finite poset that are supported on a set `S`, given by
their barycentric coordinates. -/
def chainPoints (S : Finset P) : Set (P → ℝ) :=
  {t | (∀ p, 0 ≤ t p) ∧ ∑ p, t p = 1 ∧ (∀ p, t p ≠ 0 → p ∈ S) ∧
    ∀ p q, t p ≠ 0 → t q ≠ 0 → p ≤ q ∨ q ≤ p}

variable {Y : Type v}

/-- The pairs `(y, t)` of a point `y` and a point `t` of the order complex that is supported on
elements `p ∈ S` with `y ∈ U p`. -/
def chainCylinder (U : P → Set Y) (S : Finset P) : Set (Y × (P → ℝ)) :=
  {z | z.2 ∈ chainPoints S ∧ ∀ p, z.2 p ≠ 0 → z.1 ∈ U p}

theorem exists_ne_zero_of_mem_chainPoints {S : Finset P} {t : P → ℝ} (ht : t ∈ chainPoints S) :
    ∃ p, t p ≠ 0 := by
  by_contra! h
  simpa [h] using ht.2.1

theorem lt_one_iff_of_mem_chainPoints {S : Finset P} {t : P → ℝ} (ht : t ∈ chainPoints S) (p : P) :
    t p < 1 ↔ ∃ q ≠ p, t q ≠ 0 := by
  classical
  have h := Finset.add_sum_erase Finset.univ t (Finset.mem_univ p)
  rw [ht.2.1] at h
  constructor
  · intro h1
    by_contra! h2
    rw [Finset.sum_eq_zero fun q hq => h2 q (Finset.ne_of_mem_erase hq)] at h
    linarith
  · rintro ⟨q, hq, hq0⟩
    have h1 : t q ≤ ∑ r ∈ Finset.univ.erase p, t r :=
      Finset.single_le_sum (fun r _ => ht.1 r) (Finset.mem_erase.2 ⟨hq, Finset.mem_univ q⟩)
    have h2 := (ht.1 q).lt_of_ne' hq0
    linarith

/-- Points on a segment between two points whose supports lie in the support of a chain. -/
theorem segment_mem_chainCylinder {U : P → Set Y} {S : Finset P} {y : Y} {t t' t'' : P → ℝ}
    (h : (y, t'') ∈ chainCylinder U S) (ht : t ∈ chainPoints S) (ht' : t' ∈ chainPoints S)
    (h1 : ∀ p, t p ≠ 0 → t'' p ≠ 0) (h2 : ∀ p, t' p ≠ 0 → t'' p ≠ 0) (s : I) :
    (y, (1 - (s : ℝ)) • t + (s : ℝ) • t') ∈ chainCylinder U S := by
  have h0 : ∀ p, ((1 - (s : ℝ)) • t + (s : ℝ) • t') p ≠ 0 → t'' p ≠ 0 := fun p hp => by
    by_cases h3 : t p = 0
    · by_cases h4 : t' p = 0
      · exact absurd (by simp [h3, h4]) hp
      · exact h2 p h4
    · exact h1 p h3
  refine ⟨⟨fun p => ?_, ?_, fun p hp => h.1.2.2.1 p (h0 p hp), fun p q hp hq =>
    h.1.2.2.2 p q (h0 p hp) (h0 q hq)⟩, fun p hp => h.2 p (h0 p hp)⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) (ht.1 p)) (mul_nonneg s.2.1 (ht'.1 p))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ht.2.1, ht'.2.1]
    ring

theorem single_mem_chainPoints [DecidableEq P] {S : Finset P} {p : P} (hp : p ∈ S) :
    Pi.single p (1 : ℝ) ∈ chainPoints S := by
  have h : ∀ q, (Pi.single p (1 : ℝ) : P → ℝ) q ≠ 0 → q = p := fun q hq => by
    by_contra h
    exact hq (Pi.single_eq_of_ne h _)
  refine ⟨fun q => ?_, by simp, fun q hq => h q hq ▸ hp, fun q r hq hr => ?_⟩
  · by_cases hq : q = p
    · subst hq; simp
    · simp [hq]
  · rw [h q hq, h r hr]
    exact Or.inl le_rfl

variable [TopologicalSpace Y]

/-- A map over `Y` of the cylinders with a one-sided inverse that is homotopic to an inverse on the
other side by a homotopy over `Y`. -/
theorem isHomotopyEquivOn_fst_of_retraction {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {A : Set (Y × E)} {B : Set (Y × F)} {T : Set Y}
    (hB : IsHomotopyEquivOn (Prod.fst : Y × F → Y) B T) (k : Y × E → F) (j : F → E)
    (hk : ContinuousOn k A) (hj : Continuous j) (hkB : ∀ z ∈ A, (z.1, k z) ∈ B)
    (hjA : ∀ z ∈ B, (z.1, j z.2) ∈ A) (hkj : ∀ z ∈ B, k (z.1, j z.2) = z.2)
    (H : I × (Y × E) → E) (hH : ContinuousOn H (univ ×ˢ A))
    (hHA : ∀ s, ∀ z ∈ A, (z.1, H (s, z)) ∈ A) (h0 : ∀ z ∈ A, H (0, z) = z.2)
    (h1 : ∀ z ∈ A, H (1, z) = j (k z)) :
    IsHomotopyEquivOn (Prod.fst : Y × E → Y) A T := by
  obtain ⟨e, he⟩ := hB
  have hk' : Continuous fun z : A => k z.1 :=
    hk.comp_continuous continuous_subtype_val fun z => z.2
  have hH' : Continuous fun z : I × A => H (z.1, z.2.1) :=
    hH.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun z => ⟨mem_univ _, z.2.2⟩
  let K : A ≃ₕ B :=
    { toFun := ⟨fun z => ⟨(z.1.1, k z.1), hkB _ z.2⟩,
        ((continuous_fst.comp continuous_subtype_val).prodMk hk').subtype_mk _⟩
      invFun := ⟨fun z => ⟨(z.1.1, j z.1.2), hjA _ z.2⟩, by fun_prop⟩
      left_inv := ContinuousMap.Homotopic.symm ⟨{
        toFun := fun q => ⟨(q.2.1.1, H (q.1, q.2.1)), hHA q.1 _ q.2.2⟩
        continuous_toFun := ((continuous_fst.comp
          (continuous_subtype_val.comp continuous_snd)).prodMk hH').subtype_mk _
        map_zero_left := fun z => Subtype.ext (Prod.ext rfl (h0 _ z.2))
        map_one_left := fun z => Subtype.ext (Prod.ext rfl (h1 _ z.2)) }⟩
      right_inv := by
        have : ∀ z : B, (⟨(z.1.1, k (z.1.1, j z.1.2)), hkB _ (hjA _ z.2)⟩ : B) = z := fun z =>
          Subtype.ext (Prod.ext rfl (hkj _ z.2))
        rw [show (⟨fun z => ⟨(z.1.1, k z.1), hkB _ z.2⟩, _⟩ : C(A, B)).comp
          ⟨fun z => ⟨(z.1.1, j z.1.2), hjA _ z.2⟩, _⟩ = ContinuousMap.id B from
          ContinuousMap.ext this] }
  exact ⟨K.trans e, fun z => he _⟩

/-- The coordinates with index in `T`, normalized; the other coordinates are zero. -/
def restrictCoord [DecidableEq P] (T : Finset P) (t : P → ℝ) (p : P) : ℝ :=
  (∑ q ∈ T, t q)⁻¹ * if p ∈ T then t p else 0

theorem sum_pos_of_mem_chainPoints {S T : Finset P} {t : P → ℝ} (ht : t ∈ chainPoints S)
    (h : ∃ q ∈ T, t q ≠ 0) : 0 < ∑ q ∈ T, t q := by
  obtain ⟨q, hq, h⟩ := h
  exact Finset.sum_pos' (fun r _ => ht.1 r) ⟨q, hq, (ht.1 q).lt_of_ne' h⟩

omit [PartialOrder P] [Fintype P] in
theorem restrictCoord_ne_zero [DecidableEq P] {T : Finset P} {t : P → ℝ} {p : P}
    (h : restrictCoord T t p ≠ 0) : p ∈ T ∧ t p ≠ 0 := by
  unfold restrictCoord at h
  split_ifs at h with hp
  · exact ⟨hp, right_ne_zero_of_mul h⟩
  · simp at h

theorem restrictCoord_mem_chainPoints [DecidableEq P] {S T : Finset P} {t : P → ℝ}
    (ht : t ∈ chainPoints S) (h : ∃ q ∈ T, t q ≠ 0) : restrictCoord T t ∈ chainPoints T := by
  have h1 := sum_pos_of_mem_chainPoints ht h
  refine ⟨fun q => mul_nonneg (inv_nonneg.2 h1.le) ?_, ?_, fun q hq => (restrictCoord_ne_zero hq).1,
    fun q r hq hr => ht.2.2.2 q r (restrictCoord_ne_zero hq).2 (restrictCoord_ne_zero hr).2⟩
  · split_ifs
    exacts [ht.1 q, le_rfl]
  · simp only [restrictCoord, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
    exact inv_mul_cancel₀ h1.ne'

theorem restrictCoord_eq_self [DecidableEq P] {T : Finset P} {t : P → ℝ}
    (ht : t ∈ chainPoints T) : restrictCoord T t = t := by
  have h0 : ∀ q, q ∉ T → t q = 0 := fun q hq => by_contra fun h => hq (ht.2.2.1 q h)
  have h1 : ∑ q ∈ T, t q = 1 := by
    rw [← ht.2.1]
    exact Finset.sum_subset T.subset_univ fun q _ hq => h0 q hq
  funext q
  rw [restrictCoord, h1, inv_one, one_mul]
  split_ifs with hq
  exacts [rfl, (h0 q hq).symm]

omit [PartialOrder P] [Fintype P] in
theorem continuousOn_restrictCoord [DecidableEq P] (T : Finset P) :
    ContinuousOn (restrictCoord T) {t : P → ℝ | ∑ q ∈ T, t q ≠ 0} := by
  refine continuousOn_pi.2 fun p => ContinuousOn.mul (ContinuousOn.inv₀ ?_ fun t ht => ht) ?_
  · exact Continuous.continuousOn (by fun_prop)
  · split_ifs
    exacts [(continuous_apply p).continuousOn, continuousOn_const]

omit [PartialOrder P] [Fintype P] in
theorem continuousOn_segment {A : Set (Y × (P → ℝ))} {k : Y × (P → ℝ) → P → ℝ}
    (hk : ContinuousOn k A) :
    ContinuousOn (fun q : I × (Y × (P → ℝ)) =>
      (1 - (q.1 : ℝ)) • q.2.2 + (q.1 : ℝ) • k q.2) (univ ×ˢ A) := by
  have h1 : ContinuousOn (fun q : I × (Y × (P → ℝ)) => k q.2) (univ ×ˢ A) :=
    hk.comp continuous_snd.continuousOn fun q hq => hq.2
  have h2 : Continuous fun q : I × (Y × (P → ℝ)) => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub h2).smul (continuous_snd.comp continuous_snd)).continuousOn.add
    (h2.continuousOn.smul h1)

/-- Restriction of the pairs with a nonzero coordinate in `T` to the pairs supported on `T`. -/
theorem isHomotopyEquivOn_fst_restrict {U : P → Set Y} {S T : Finset P} (hT : T ⊆ S)
    {V : Set Y} (h : IsHomotopyEquivOn (Prod.fst : Y × (P → ℝ) → Y) (chainCylinder U T) V) :
    IsHomotopyEquivOn (Prod.fst : Y × (P → ℝ) → Y)
      {z | z ∈ chainCylinder U S ∧ ∃ q ∈ T, z.2 q ≠ 0} V := by
  classical
  have hr : ∀ {z : Y × (P → ℝ)}, z ∈ chainCylinder U S ∧ (∃ q ∈ T, z.2 q ≠ 0) →
      restrictCoord T z.2 ∈ chainPoints T := fun hz => restrictCoord_mem_chainPoints hz.1.1 hz.2
  have hTS : ∀ {t : P → ℝ}, t ∈ chainPoints T → t ∈ chainPoints S := fun ht =>
    ⟨ht.1, ht.2.1, fun p hp => hT (ht.2.2.1 p hp), ht.2.2.2⟩
  have hc : ContinuousOn (fun z : Y × (P → ℝ) => restrictCoord T z.2)
      {z | z ∈ chainCylinder U S ∧ ∃ q ∈ T, z.2 q ≠ 0} :=
    (continuousOn_restrictCoord T).comp continuous_snd.continuousOn fun z hz =>
      (sum_pos_of_mem_chainPoints hz.1.1 hz.2).ne'
  refine isHomotopyEquivOn_fst_of_retraction h (fun z => restrictCoord T z.2) id hc continuous_id
    (fun z hz => ⟨hr hz, fun p hp => hz.1.2 p (restrictCoord_ne_zero hp).2⟩)
    (fun z hz => ⟨⟨hTS hz.1, hz.2⟩, ?_⟩) (fun z hz => restrictCoord_eq_self hz.1)
    (fun q => (1 - (q.1 : ℝ)) • q.2.2 + (q.1 : ℝ) • restrictCoord T q.2.2)
    (continuousOn_segment hc) (fun s z hz => ⟨segment_mem_chainCylinder (t'' := z.2) hz.1 hz.1.1
      (hTS (hr hz)) (fun _ h => h) (fun p hp => (restrictCoord_ne_zero hp).2) s, ?_⟩)
    (fun z _ => by simp) (fun z _ => by simp)
  · obtain ⟨q, hq⟩ := exists_ne_zero_of_mem_chainPoints hz.1
    exact ⟨q, hz.1.2.2.1 q hq, hq⟩
  · obtain ⟨q, hq⟩ := exists_ne_zero_of_mem_chainPoints (hr hz)
    have h1 : 0 < restrictCoord T z.2 q := ((hr hz).1 q).lt_of_ne' hq
    have h2 : 0 < z.2 q := (hz.1.1.1 q).lt_of_ne' (restrictCoord_ne_zero hq).2
    refine ⟨q, (restrictCoord_ne_zero hq).1, ne_of_gt ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases s.2.1.eq_or_lt with h0 | h0
    · simpa [← h0] using h2
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 s.2.2) h2.le) (mul_pos h0 h1)

/-- The pairs supported on elements above `p`, for `p ∈ S`, project to `U p` by a homotopy
equivalence. -/
theorem isHomotopyEquivOn_fst_of_bot {U : P → Set Y} {S : Finset P} {p : P} (hp : p ∈ S)
    (hpS : ∀ q ∈ S, p ≤ q) (hU : ∀ q ∈ S, U q ⊆ U p) :
    IsHomotopyEquivOn (Prod.fst : Y × (P → ℝ) → Y) (chainCylinder U S) (U p) := by
  classical
  have hs := single_mem_chainPoints hp
  have h0 : ∀ q, (Pi.single p (1 : ℝ) : P → ℝ) q ≠ 0 → q = p := fun q hq => by
    by_contra h
    exact hq (Pi.single_eq_of_ne h _)
  have hz : ∀ z ∈ chainCylinder U S, z.1 ∈ U p := fun z hz => by
    obtain ⟨q, hq⟩ := exists_ne_zero_of_mem_chainPoints hz.1
    exact hU q (hz.1.2.2.1 q hq) (hz.2 q hq)
  refine isHomotopyEquivOn_fst_of_retraction (B := U p ×ˢ (univ : Set Unit)) (F := Unit) ?_
    (fun _ => ()) (fun _ => Pi.single p 1) continuousOn_const continuous_const
    (fun z h => ⟨hz z h, mem_univ _⟩) (fun z h => ⟨hs, fun q hq => h0 q hq ▸ h.1⟩) (fun _ _ => rfl)
    (fun q => (1 - (q.1 : ℝ)) • q.2.2 + (q.1 : ℝ) • (Pi.single p 1 : P → ℝ))
    (continuousOn_segment (k := fun _ => Pi.single p 1) continuousOn_const) (fun s z h => ?_)
    (fun z _ => by simp) (fun z _ => by simp)
  · exact ⟨{ toFun := ⟨fun z => ⟨z.1.1, z.2.1⟩, by fun_prop⟩
             invFun := ⟨fun y => ⟨(y.1, ()), y.2, mem_univ _⟩, by fun_prop⟩
             left_inv := .refl _
             right_inv := .refl _ }, fun _ => rfl⟩
  · refine ⟨⟨fun q => add_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) (h.1.1 q))
      (mul_nonneg s.2.1 (hs.1 q)), ?_, fun q hq => ?_, fun q r hq hr => ?_⟩, fun q hq => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h.1.2.1, hs.2.1]
      ring
    all_goals
      have key : ∀ q, ((1 - (s : ℝ)) • z.2 + (s : ℝ) • (Pi.single p 1 : P → ℝ)) q ≠ 0 →
          z.2 q ≠ 0 ∨ q = p := fun q hq => by
        by_contra! h'
        exact hq (by simp [h'.1, Pi.single_eq_of_ne h'.2])
    · rcases key q hq with h' | rfl
      exacts [h.1.2.2.1 q h', hp]
    · rcases key q hq with h' | rfl
      · rcases key r hr with h'' | rfl
        exacts [h.1.2.2.2 q r h' h'', Or.inr (hpS q (h.1.2.2.1 q h'))]
      · rcases key r hr with h'' | rfl
        exacts [Or.inl (hpS r (h.1.2.2.1 r h'')), Or.inl le_rfl]
    · rcases key q hq with h' | rfl
      exacts [h.2 q h', hz z h]

/-- The pairs with a nonzero coordinate at a minimal element `p`, and another nonzero coordinate. -/
theorem isHomotopyEquivOn_fst_above [DecidableEq P] {U : P → Set Y} {S T : Finset P} {p : P}
    (hp : Minimal (· ∈ S) p) (hT : ∀ q, q ∈ T ↔ q ∈ S ∧ p < q) (hU : ∀ q ∈ T, U q ⊆ U p) {V : Set Y}
    (h : IsHomotopyEquivOn (Prod.fst : Y × (P → ℝ) → Y) (chainCylinder U T) V) :
    IsHomotopyEquivOn (Prod.fst : Y × (P → ℝ) → Y)
      {z | z ∈ chainCylinder U S ∧ z.2 p ≠ 0 ∧ ∃ q ∈ T, z.2 q ≠ 0} V := by
  have hpT : p ∉ T := fun h' => lt_irrefl p ((hT p).1 h').2
  have hs := single_mem_chainPoints hp.1
  have h0 : ∀ q, (Pi.single p (1 : ℝ) : P → ℝ) q ≠ 0 → q = p := fun q hq => by
    by_contra h
    exact hq (Pi.single_eq_of_ne h _)
  have hTS : ∀ {t : P → ℝ}, t ∈ chainPoints T → t ∈ chainPoints S := fun ht =>
    ⟨ht.1, ht.2.1, fun q hq => ((hT q).1 (ht.2.2.1 q hq)).1, ht.2.2.2⟩
  have hr : ∀ {z : Y × (P → ℝ)}, z ∈ chainCylinder U S ∧ z.2 p ≠ 0 ∧ (∃ q ∈ T, z.2 q ≠ 0) →
      restrictCoord T z.2 ∈ chainPoints T := fun hz => restrictCoord_mem_chainPoints hz.1.1 hz.2.2
  let j : (P → ℝ) → P → ℝ := fun t => (1 / 2 : ℝ) • Pi.single p 1 + (1 / 2 : ℝ) • t
  have hj : Continuous j := by fun_prop
  have hjp : ∀ {t : P → ℝ}, t ∈ chainPoints T → j t p = 1 / 2 := fun {t} ht => by
    have : t p = 0 := by_contra fun h' => hpT (ht.2.2.1 p h')
    simp [j, this]
  have hjq : ∀ {t : P → ℝ}, ∀ q ≠ p, j t q = 1 / 2 * t q := fun q hq => by
    simp [j, Pi.single_eq_of_ne hq]
  have hjS : ∀ {t : P → ℝ}, t ∈ chainPoints T → j t ∈ chainPoints S := fun {t} ht => by
    have key : ∀ q, j t q ≠ 0 → t q ≠ 0 ∨ q = p := fun q hq => by
      by_contra! h'
      exact hq (by rw [hjq q h'.2, h'.1, mul_zero])
    refine ⟨fun q => add_nonneg (mul_nonneg (by norm_num) (hs.1 q))
      (mul_nonneg (by norm_num) (ht.1 q)), ?_, fun q hq => ?_, fun q r hq hr => ?_⟩
    · simp only [j, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, ht.2.1, hs.2.1]
      norm_num
    · rcases key q hq with h' | rfl
      exacts [(hTS ht).2.2.1 q h', hp.1]
    · rcases key q hq with h' | rfl
      · rcases key r hr with h'' | rfl
        exacts [ht.2.2.2 q r h' h'', Or.inr ((hT q).1 (ht.2.2.1 q h')).2.le]
      · rcases key r hr with h'' | rfl
        exacts [Or.inl ((hT r).1 (ht.2.2.1 r h'')).2.le, Or.inl le_rfl]
  have hc : ContinuousOn (fun z : Y × (P → ℝ) => restrictCoord T z.2)
      {z | z ∈ chainCylinder U S ∧ z.2 p ≠ 0 ∧ ∃ q ∈ T, z.2 q ≠ 0} :=
    (continuousOn_restrictCoord T).comp continuous_snd.continuousOn fun z hz =>
      (sum_pos_of_mem_chainPoints hz.1.1 hz.2.2).ne'
  have hsupp : ∀ {z : Y × (P → ℝ)}, z ∈ chainCylinder U S ∧ z.2 p ≠ 0 ∧ (∃ q ∈ T, z.2 q ≠ 0) →
      ∀ q, j (restrictCoord T z.2) q ≠ 0 → z.2 q ≠ 0 := fun {z} hz q hq => by
    by_cases h' : q = p
    · exact h' ▸ hz.2.1
    · rw [hjq q h'] at hq
      exact (restrictCoord_ne_zero (right_ne_zero_of_mul hq)).2
  refine isHomotopyEquivOn_fst_of_retraction h (fun z => restrictCoord T z.2) j hc hj
    (fun z hz => ⟨hr hz, fun q hq => hz.1.2 q (restrictCoord_ne_zero hq).2⟩)
    (fun z hz => ⟨⟨hjS hz.1, fun q hq => ?_⟩, ?_, ?_⟩) (fun z hz => ?_)
    (fun q => (1 - (q.1 : ℝ)) • q.2.2 + (q.1 : ℝ) • j (restrictCoord T q.2.2))
    (continuousOn_segment (k := fun z => j (restrictCoord T z.2)) (hj.comp_continuousOn hc))
    (fun s z hz => ⟨segment_mem_chainCylinder (t'' := z.2) hz.1 hz.1.1 (hjS (hr hz))
      (fun _ h => h) (hsupp hz) s, ?_, ?_⟩)
    (fun z _ => by simp) (fun z _ => by simp)
  · by_cases h' : q = p
    · obtain ⟨r, hr⟩ := exists_ne_zero_of_mem_chainPoints hz.1
      exact h' ▸ hU r (hz.1.2.2.1 r hr) (hz.2 r hr)
    · change j z.2 q ≠ 0 at hq
      rw [hjq q h'] at hq
      exact hz.2 q (right_ne_zero_of_mul hq)
  · change j z.2 p ≠ 0
    rw [hjp hz.1]
    norm_num
  · obtain ⟨r, hr⟩ := exists_ne_zero_of_mem_chainPoints hz.1
    have hrT := hz.1.2.2.1 r hr
    refine ⟨r, hrT, ?_⟩
    change j z.2 r ≠ 0
    rw [hjq r ((hT r).1 hrT).2.ne']
    exact mul_ne_zero (by norm_num) hr
  · have h1 : restrictCoord T (j z.2) = z.2 := by
      have h2 : ∀ q ∈ T, j z.2 q = 1 / 2 * z.2 q := fun q hq => hjq q fun h' => hpT (h' ▸ hq)
      have h3 : ∑ q ∈ T, z.2 q = 1 := by
        rw [← hz.1.2.1]
        exact Finset.sum_subset T.subset_univ fun q _ hq =>
          by_contra fun h => hq (hz.1.2.2.1 q h)
      funext q
      rw [restrictCoord, Finset.sum_congr rfl h2, ← Finset.mul_sum, h3]
      split_ifs with hq
      · rw [h2 q hq]
        ring
      · rw [mul_zero]
        by_contra h
        exact hq (hz.1.2.2.1 q (Ne.symm h))
    exact h1
  · have h1 : 0 < z.2 p := (hz.1.1.1 p).lt_of_ne' hz.2.1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hjp (hr hz)]
    rcases s.2.1.eq_or_lt with h' | h'
    · simpa [← h'] using hz.2.1
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 s.2.2) h1.le)
        (mul_pos h' (by norm_num))).ne'
  · obtain ⟨q, hq⟩ := exists_ne_zero_of_mem_chainPoints (hr hz)
    have hqT := (restrictCoord_ne_zero hq).1
    have h1 : 0 < restrictCoord T z.2 q := ((hr hz).1 q).lt_of_ne' hq
    have h2 : 0 < z.2 q := (hz.1.1.1 q).lt_of_ne' (restrictCoord_ne_zero hq).2
    refine ⟨q, hqT, ne_of_gt ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hjq q fun h' => hpT (h' ▸ hqT)]
    rcases s.2.1.eq_or_lt with h' | h'
    · simpa [← h'] using h2
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 s.2.2) h2.le)
        (mul_pos h' (by linarith))

/-- **The projection lemma for directed families of open sets.** The space of the pairs `(y, t)`,
where `t` is a point of the order complex of the finite set `S`, supported on elements `p` with
`y ∈ U p`, projects to the union of the sets `U p` by a homotopy equivalence. -/
theorem isHomotopyEquivOn_biUnion_fst [MetrizableSpace Y] {U : P → Set Y} (S : Finset P)
    (hS : IsDirectedOn U S) (hU : ∀ p ∈ S, IsOpen (U p)) :
    IsHomotopyEquivOn (Prod.fst : Y × (P → ℝ) → Y) (chainCylinder U S) (⋃ p ∈ S, U p) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  subst hn
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have h1 : IsEmpty (chainCylinder U (∅ : Finset P)) := ⟨fun z => by
      obtain ⟨q, hq⟩ := exists_ne_zero_of_mem_chainPoints z.2.1
      exact Finset.notMem_empty q (z.2.1.2.2.1 q hq)⟩
    have h2 : IsEmpty ↥(⋃ p ∈ (∅ : Finset P), U p) := ⟨fun y => by simpa using y.2⟩
    exact ⟨(Homeomorph.empty).toHomotopyEquiv, fun x => isEmptyElim x⟩
  obtain ⟨p, hp⟩ := S.exists_minimal hne
  have hsub : ∀ {T : Finset P}, T ⊆ S → IsOpen (⋃ q ∈ T, U q) := fun hT =>
    isOpen_biUnion fun q hq => hU q (hT hq)
  have h1 := isHomotopyEquivOn_fst_restrict (S.erase_subset p) (ih _
    (Finset.card_erase_lt_of_mem hp.1) (S.erase p) (hS.erase hp)
    (fun q hq => hU q (Finset.mem_of_mem_erase hq)) rfl)
  have h2 := isHomotopyEquivOn_fst_above hp (T := S.filter (p < ·)) (fun q => Finset.mem_filter)
    (fun q hq => hS.anti p hp.1 q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2.le) (ih _
    (Finset.card_lt_card (Finset.filter_ssubset.2 ⟨p, hp.1, lt_irrefl p⟩))
    (S.filter (p < ·)) (hS.above p) (fun q hq => hU q (Finset.mem_filter.1 hq).1) rfl)
  have h3 := isHomotopyEquivOn_fst_restrict (S := S) (Finset.singleton_subset_iff.2 hp.1)
    (isHomotopyEquivOn_fst_of_bot (U := U) (Finset.mem_singleton_self p)
      (fun q hq => (Finset.mem_singleton.1 hq).ge) fun q hq => by rw [Finset.mem_singleton.1 hq])
  have hA : chainCylinder U S = {z | z ∈ chainCylinder U S ∧ ∃ q ∈ S.erase p, z.2 q ≠ 0} ∪
      {z | z ∈ chainCylinder U S ∧ ∃ q ∈ ({p} : Finset P), z.2 q ≠ 0} := by
    ext z
    constructor
    · intro hz
      obtain ⟨q, hq⟩ := exists_ne_zero_of_mem_chainPoints hz.1
      by_cases h : q = p
      · exact Or.inr ⟨hz, q, Finset.mem_singleton.2 h, hq⟩
      · exact Or.inl ⟨hz, q, Finset.mem_erase.2 ⟨h, hz.1.2.2.1 q hq⟩, hq⟩
    · rintro (h | h)
      exacts [h.1, h.1]
  have hI : {z | z ∈ chainCylinder U S ∧ ∃ q ∈ S.erase p, z.2 q ≠ 0} ∩
      {z | z ∈ chainCylinder U S ∧ ∃ q ∈ ({p} : Finset P), z.2 q ≠ 0} =
      {z | z ∈ chainCylinder U S ∧ z.2 p ≠ 0 ∧ ∃ q ∈ S.filter (p < ·), z.2 q ≠ 0} := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨⟨hz, q, hq, hq0⟩, -, hp0⟩
      refine ⟨hz, hp0, q, Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hq, ?_⟩, hq0⟩
      have hne := Finset.ne_of_mem_erase hq
      rcases hz.1.2.2.2 p q hp0 hq0 with h | h
      · exact h.lt_of_ne hne.symm
      · exact absurd (le_antisymm h (hp.2 (Finset.mem_of_mem_erase hq) h)) hne
    · rintro ⟨hz, hp0, q, hq, hq0⟩
      obtain ⟨hq, hpq⟩ := Finset.mem_filter.1 hq
      exact ⟨⟨hz, q, Finset.mem_erase.2 ⟨hpq.ne', hq⟩, hq0⟩, hz, hp0⟩
  have ho : ∀ (T : Finset P) (B : Set (Y × (P → ℝ))), B ⊆ chainCylinder U S →
      IsOpen (Subtype.val ⁻¹' {z | z ∈ chainCylinder U S ∧ ∃ q ∈ T, z.2 q ≠ 0} : Set B) := by
    intro T B hB
    have : (Subtype.val ⁻¹' {z | z ∈ chainCylinder U S ∧ ∃ q ∈ T, z.2 q ≠ 0} : Set B) =
        ⋃ q ∈ T, {z : B | z.1.2 q ≠ 0} := by
      ext z
      simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, exists_prop]
      exact ⟨fun h => h.2, fun h => ⟨hB z.2, h⟩⟩
    rw [this]
    exact isOpen_biUnion fun q _ => isOpen_ne_fun (by fun_prop) continuous_const
  rw [hA, ← biUnion_erase hp.1]
  rw [← hI, ← hS.biUnion_inter hp] at h2
  exact isHomotopyEquivOn_union' (f := ⟨Prod.fst, continuous_fst⟩) (ho _ _ hA.ge) (ho _ _ hA.ge)
    (hsub (S.erase_subset p)) (hU p hp.1) h1 h3 h2

end Chains

/-! ### The order complex -/

section OrderComplex

variable {P : Type w} [PartialOrder P] [Finite P]

/-- The order complex of a finite poset in barycentric coordinates. -/
theorem nonempty_homeomorph_chainPoints [Fintype P] :
    Nonempty ((orderComplex P).Realization ≃ₜ chainPoints (Finset.univ : Finset P)) := by
  classical
  have hc := continuous_realization_coe (orderComplex P)
  have hcp : CompactSpace (orderComplex P).Realization := inferInstance
  have hemb : Topology.IsClosedEmbedding
      (fun x : (orderComplex P).Realization => (x.1 : P → ℝ)) :=
    hc.isClosedEmbedding (injective_realization_coe _)
  have hr : range (fun x : (orderComplex P).Realization => (x.1 : P → ℝ)) =
      chainPoints Finset.univ := by
    ext t
    constructor
    · rintro ⟨x, rfl⟩
      have hx := AbstractSimplicialComplex.support_mem _ x
      refine ⟨Realization.nonneg _ x, ?_, fun p _ => Finset.mem_univ p, fun p q hp hq =>
        le_or_le_of_mem_orderComplex hx (Finsupp.mem_support_iff.2 hp)
          (Finsupp.mem_support_iff.2 hq)⟩
      rw [← Realization.sum_eq_one _ x, Finsupp.sum_fintype _ _ fun _ => rfl]
    · intro ht
      let τ : Finset P := Finset.univ.filter fun p => t p ≠ 0
      have hτ : τ ∈ orderComplex P := by
        refine mem_orderComplex_iff'.2 ⟨?_, fun p hp q hq =>
          ht.2.2.2 p q (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2⟩
        obtain ⟨p, hp⟩ := exists_ne_zero_of_mem_chainPoints ht
        exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩⟩
      refine ⟨Nerve.realizationMk (Finsupp.equivFunOnFinite.symm t) τ hτ ht.1 ?_ ?_, rfl⟩
      · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        exact ht.2.1
      · intro p hp
        exact Finset.mem_filter.2 ⟨Finset.mem_univ p, Finsupp.mem_support_iff.1 hp⟩
  exact ⟨hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-- **The order complex of a stratifying poset.** Let `P` be a finite poset and let `U p`, `p ∈ P`,
be contractible open sets that cover the metrizable space `Y`, with `U q ⊆ U p` for `p ≤ q`, such
that every point of `U p ∩ U q` lies in `U r` for some `r` above `p` and `q`. Then `Y` is homotopy
equivalent to the order complex of `P`. -/
theorem nonempty_homotopyEquiv_orderComplex {Y : Type v} [TopologicalSpace Y] [MetrizableSpace Y]
    {U : P → Set Y} (hU : ∀ p, IsOpen (U p)) (hanti : Antitone U)
    (hbase : ∀ p q, ∀ y ∈ U p, y ∈ U q → ∃ r, p ≤ r ∧ q ≤ r ∧ y ∈ U r)
    (hcover : ⋃ p, U p = univ) (hc : ∀ p, ContractibleSpace (U p)) :
    Nonempty (Y ≃ₕ (orderComplex P).Realization) := by
  classical
  have := Fintype.ofFinite P
  -- The open star of the vertices above `p` in a cylinder is homotopy equivalent to `U p`.
  have key : ∀ {Y : Type v} [TopologicalSpace Y] {U : P → Set Y}, Antitone U → ∀ p,
      IsHomotopyEquivOn (Prod.fst : Y × (P → ℝ) → Y) {z | z ∈ chainCylinder U Finset.univ ∧
        ∃ q ∈ Finset.univ.filter (p ≤ ·), z.2 q ≠ 0} (U p) := fun hanti p =>
    isHomotopyEquivOn_fst_restrict (Finset.subset_univ _) (isHomotopyEquivOn_fst_of_bot
      (Finset.mem_filter.2 ⟨Finset.mem_univ p, le_rfl⟩) (fun q hq => (Finset.mem_filter.1 hq).2)
      fun q hq => hanti (Finset.mem_filter.1 hq).2)
  obtain ⟨e₁, -⟩ := isHomotopyEquivOn_biUnion_fst (U := U) Finset.univ
    ⟨fun p _ q _ h => hanti h, fun p _ q _ y hp hq => by simpa using hbase p q y hp hq⟩
    fun p _ => hU p
  let Δ : Set (P → ℝ) := chainPoints Finset.univ
  let f : C(chainCylinder U Finset.univ, Δ) := ⟨fun z => ⟨z.1.2, z.2.1⟩, by fun_prop⟩
  let O : P → Set Δ := fun p => {t | ∃ q ∈ Finset.univ.filter (p ≤ ·), t.1 q ≠ 0}
  have hO : ∀ p, ContractibleSpace (O p) := fun p => by
    obtain ⟨e, -⟩ := key (Y := PUnit) (U := fun _ => univ) (fun _ _ _ => subset_rfl) p
    have h1 : ContractibleSpace (univ : Set PUnit.{v + 1}) :=
      (Homeomorph.Set.univ PUnit).contractibleSpace
    have h2 := e.contractibleSpace
    let g : O p ≃ₜ {z : PUnit.{v + 1} × (P → ℝ) | z ∈ chainCylinder (fun _ => univ) Finset.univ ∧
        ∃ q ∈ Finset.univ.filter (p ≤ ·), z.2 q ≠ 0} :=
      { toFun := fun t => ⟨(PUnit.unit, t.1.1), ⟨t.1.2, fun _ _ => mem_univ _⟩, t.2⟩
        invFun := fun z => ⟨⟨z.1.2, z.2.1.1⟩, z.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact g.contractibleSpace
  have hO' : ∀ p, ContractibleSpace (f ⁻¹' O p) := fun p => by
    obtain ⟨e, -⟩ := key hanti p
    have := hc p
    have h2 := e.contractibleSpace
    let g : (f ⁻¹' O p : Set _) ≃ₜ {z : Y × (P → ℝ) | z ∈ chainCylinder U Finset.univ ∧
        ∃ q ∈ Finset.univ.filter (p ≤ ·), z.2 q ≠ 0} :=
      { toFun := fun t => ⟨t.1.1, t.1.2, t.2⟩
        invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact g.contractibleSpace
  obtain ⟨e₂, -⟩ := exists_homotopyEquiv f (U := O)
    (fun p => by
      have : O p = ⋃ q ∈ Finset.univ.filter (p ≤ ·), {t : Δ | t.1 q ≠ 0} := by
        ext t
        simp [O]
      rw [this]
      exact isOpen_biUnion fun q _ => isOpen_ne_fun
        ((continuous_apply q).comp continuous_subtype_val) continuous_const)
    (fun p q h t => by
      rintro ⟨r, hr, hr0⟩
      exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, h.trans (Finset.mem_filter.1 hr).2⟩, hr0⟩)
    (fun p q t => by
      rintro ⟨r, hr, hr0⟩ ⟨s, hs, hs0⟩
      have hr' := (Finset.mem_filter.1 hr).2
      have hs' := (Finset.mem_filter.1 hs).2
      rcases t.2.2.2.2 r s hr0 hs0 with h | h
      · exact ⟨s, hr'.trans h, hs', s, by simp, hs0⟩
      · exact ⟨r, hr', hs'.trans h, r, by simp, hr0⟩)
    (eq_univ_of_forall fun t => by
      obtain ⟨p, hp⟩ := exists_ne_zero_of_mem_chainPoints t.2
      exact mem_iUnion.2 ⟨p, p, by simp, hp⟩)
    fun p => by
      have := hO p
      have := hO' p
      exact isHomotopyEquivOn_of_contractibleSpace f fun _ h => h
  obtain ⟨g⟩ := nonempty_homeomorph_chainPoints (P := P)
  have hu : (⋃ p ∈ (Finset.univ : Finset P), U p) = univ := by simpa using hcover
  exact ⟨(((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ Y)).symm.toHomotopyEquiv.trans
    e₁.symm).trans (e₂.trans g.symm.toHomotopyEquiv)⟩

end OrderComplex

end StratifyingPoset

end TopComb
