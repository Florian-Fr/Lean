module

public import TopComb.Trisp.CyclesBoundaries
public import TopComb.Trisp.OfComplex
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.FieldTheory.Finiteness

/-!
# Chapter 3, Section 1: Betti numbers of finite abstract simplicial complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 3.1, pp. 37–39: Lemma 3.1, Remark 3.2,
Definition 3.3 and Lemma 3.4.

A chain is a finite family of finite sets, and `familyBoundary` is the boundary operator on such
families: a nonempty set belongs to the boundary of a family if and only if it is obtained from an
odd number of members of the family by deleting one element. The chains of a complex `K` in
dimension `n` are the families in `simplexFamilies K n`. The empty set does not count as a simplex,
so the boundary of a family of vertices is empty; this is the convention for `∂₀`.
-/

@[expose] public section

open TopComb TopComb.GluingData Module

open scoped symmDiff

namespace CombinatorialAlgebraicTopology

variable {α : Type*} [DecidableEq α]

/-- The boundary operator of p. 38 on finite families of finite sets: the family of the nonempty
sets that are obtained from an odd number of members of the family by deleting one element. -/
def familyBoundary (F : Finset (Finset α)) : Finset (Finset α) :=
  (F.biUnion fun s => s.image s.erase).filter fun t =>
    t.Nonempty ∧ Odd (F.filter fun s => ∃ v ∈ s, s.erase v = t).card

/-- The set `Cₙ(K)` of p. 37: the finite families of `n`-simplices of a complex. -/
def simplexFamilies (K : PreAbstractSimplicialComplex α) (n : ℕ) : Set (Finset (Finset α)) :=
  {F | ∀ s ∈ F, s ∈ K ∧ s.card = n + 1}

/-- The description of the boundary operator on p. 38: a nonempty set belongs to the boundary of a
family if and only if it can be obtained from an odd number of members of the family by deleting one
of their elements. -/
theorem mem_familyBoundary {F : Finset (Finset α)} {t : Finset α} :
    t ∈ familyBoundary F ↔
      t.Nonempty ∧ Odd (F.filter fun s => ∃ v ∈ s, s.erase v = t).card := by
  refine Finset.mem_filter.trans (and_iff_right_of_imp fun h => ?_)
  obtain ⟨s, hs⟩ := Finset.card_pos.1 h.2.pos
  obtain ⟨hs', v, hv, rfl⟩ := Finset.mem_filter.1 hs
  exact Finset.mem_biUnion.2 ⟨s, hs', Finset.mem_image_of_mem _ hv⟩

private theorem card_filter_symmDiff {β : Type*} [DecidableEq β] (p : β → Prop) [DecidablePred p]
    (A B : Finset β) : ((A ∆ B).filter p).card + 2 * ((A ∩ B).filter p).card =
      (A.filter p).card + (B.filter p).card := by
  have h : ∀ C : Finset β, C ⊆ A ∪ B → (C.filter p).card =
      ∑ x ∈ A ∪ B, if x ∈ C ∧ p x then 1 else 0 := fun C hC => by
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hC h.1, h⟩, fun h => h.2⟩
  rw [h _ Finset.symmDiff_subset_union, h _ (Finset.inter_subset_left.trans
    Finset.subset_union_left), h _ Finset.subset_union_left, h _ Finset.subset_union_right,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> by_cases hp : p x <;>
    simp [Finset.mem_symmDiff, hA, hB, hp]

private theorem familyBoundary_symmDiff (A B : Finset (Finset α)) :
    familyBoundary (A ∆ B) = familyBoundary A ∆ familyBoundary B := by
  ext t
  rw [Finset.mem_symmDiff, mem_familyBoundary, mem_familyBoundary, mem_familyBoundary]
  have h := card_filter_symmDiff (fun s : Finset α => ∃ v ∈ s, s.erase v = t) A B
  have h' : Odd ((A ∆ B).filter fun s => ∃ v ∈ s, s.erase v = t).card ↔
      ¬ (Odd (A.filter fun s => ∃ v ∈ s, s.erase v = t).card ↔
        Odd (B.filter fun s => ∃ v ∈ s, s.erase v = t).card) := by
    simp only [Nat.odd_iff]
    omega
  rw [h']
  tauto

/-- **The boundary operator** (pp. 37–38): the boundary of a single simplex with at least two
vertices is the set of the subsets that are obtained by deleting one of its elements; the boundary
of a family is the sum of the boundaries of its members for the exclusive or, that is, the boundary
of the empty family is empty and the operator is compatible with the exclusive or. The boundary of
an `(n + 1)`-chain of a complex is an `n`-chain, and the boundary of every `0`-chain is empty. -/
theorem section_3_1_boundary :
    (∀ s : Finset α, 2 ≤ s.card → familyBoundary {s} = s.image s.erase) ∧
    familyBoundary (∅ : Finset (Finset α)) = ∅ ∧
    (∀ A B : Finset (Finset α),
      familyBoundary (A ∆ B) = familyBoundary A ∆ familyBoundary B) ∧
    ∀ K : PreAbstractSimplicialComplex α,
      (∀ n, ∀ F ∈ simplexFamilies K (n + 1), familyBoundary F ∈ simplexFamilies K n) ∧
      ∀ F ∈ simplexFamilies K 0, familyBoundary F = ∅ := by
  refine ⟨fun s hs => ?_, ?_, familyBoundary_symmDiff, fun K => ⟨fun n F hF t ht => ?_,
    fun F hF => ?_⟩⟩
  · ext t
    rw [mem_familyBoundary, Finset.mem_image]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨u, hu⟩ := Finset.card_pos.1 h.pos
      obtain ⟨hu, h'⟩ := Finset.mem_filter.1 hu
      rwa [Finset.mem_singleton.1 hu] at h'
    · rintro ⟨v, hv, rfl⟩
      refine ⟨Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hv]; omega), ?_⟩
      rw [Finset.filter_true_of_mem fun u hu => ⟨v, by rw [Finset.mem_singleton.1 hu]; exact
        ⟨hv, rfl⟩⟩, Finset.card_singleton]
      exact odd_one
  · ext t
    simp [mem_familyBoundary]
  · obtain ⟨h0, h⟩ := mem_familyBoundary.1 ht
    obtain ⟨u, hu⟩ := Finset.card_pos.1 h.pos
    obtain ⟨hu', v, hv, rfl⟩ := Finset.mem_filter.1 hu
    obtain ⟨hK, hc⟩ := hF u hu'
    exact ⟨(K.isRelLowerSet_faces hK).2 (Finset.erase_subset _ _) h0, by
      rw [Finset.card_erase_of_mem hv, hc, Nat.add_sub_cancel]⟩
  · refine Finset.eq_empty_of_forall_notMem fun t ht => ?_
    obtain ⟨h0, h⟩ := mem_familyBoundary.1 ht
    obtain ⟨u, hu⟩ := Finset.card_pos.1 h.pos
    obtain ⟨hu', v, hv, rfl⟩ := Finset.mem_filter.1 hu
    have := (hF u hu').2
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv] at h0
    omega

/-- **Lemma 3.1** (p. 38): a family of subsets of a finite set `S` that contains the empty set and
is closed under the exclusive or has `2 ^ d` members, for some `d ≤ |S|`. -/
theorem lemma_3_1 {S : Type*} [Fintype S] [DecidableEq S] (F : Finset (Finset S)) (h0 : ∅ ∈ F)
    (h : ∀ A ∈ F, ∀ B ∈ F, A ∆ B ∈ F) : ∃ d ≤ Fintype.card S, F.card = 2 ^ d := by
  let G : AddSubgroup (AsBoolRing (Finset S)) :=
    { carrier := {x | ofBoolRing x ∈ F}
      add_mem' := fun {a b} ha hb => h _ ha _ hb
      zero_mem' := h0
      neg_mem' := fun {a} ha => ha }
  have h1 : Nat.card G = F.card := by
    rw [← Nat.card_eq_finsetCard F]
    exact Nat.card_congr (Equiv.refl _)
  have h2 : Nat.card (AsBoolRing (Finset S)) = 2 ^ Fintype.card S := by
    rw [← Fintype.card_finset, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ofBoolRing
  have h3 := G.card_addSubgroup_dvd_card
  rw [h1, h2] at h3
  exact (Nat.dvd_prime_pow Nat.prime_two).1 h3

/-- **Remark 3.2** (p. 38): the subsets of a finite set `S` are identified with the vectors over the
field with two elements whose coordinates are indexed by `S`. The exclusive or becomes the sum, the
families that contain the empty set and are closed under the exclusive or become the linear
subspaces, and a family that becomes a subspace of dimension `d` has `2 ^ d` members. -/
theorem remark_3_2 (S : Type*) [Fintype S] [DecidableEq S] :
    ∃ χ : Finset S ≃ (S → ZMod 2), (∀ A x, χ A x = if x ∈ A then 1 else 0) ∧
      (∀ A B, χ (A ∆ B) = χ A + χ B) ∧
      (∀ F : Finset (Finset S), (∅ ∈ F ∧ ∀ A ∈ F, ∀ B ∈ F, A ∆ B ∈ F) ↔
        ∃ W : Submodule (ZMod 2) (S → ZMod 2), (W : Set (S → ZMod 2)) = χ '' F) ∧
      ∀ (F : Finset (Finset S)) (W : Submodule (ZMod 2) (S → ZMod 2)),
        (W : Set (S → ZMod 2)) = χ '' F → F.card = 2 ^ finrank (ZMod 2) W := by
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  let χ : Finset S ≃ (S → ZMod 2) :=
    { toFun := fun A x => if x ∈ A then 1 else 0
      invFun := fun f => Finset.univ.filter fun x => f x = 1
      left_inv := fun A => by
        ext x
        simp
      right_inv := fun f => funext fun x => by
        rcases hz (f x) with h | h <;> simp [h] }
  have hχ : ∀ A x, χ A x = if x ∈ A then 1 else 0 := fun _ _ => rfl
  have hadd : ∀ A B, χ (A ∆ B) = χ A + χ B := fun A B => funext fun x => by
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [Pi.add_apply, hχ, hχ, hχ]
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [Finset.mem_symmDiff, hA, hB, h2]
  have h0 : χ ∅ = 0 := funext fun x => by simp [hχ]
  refine ⟨χ, hχ, hadd, fun F => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨W, hW⟩ => ⟨?_, fun A hA B hB => ?_⟩⟩,
    fun F W hW => ?_⟩
  · refine ⟨{ carrier := χ '' F, add_mem' := ?_, zero_mem' := ⟨∅, h1, h0⟩, smul_mem' := ?_ }, rfl⟩
    · rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      exact ⟨A ∆ B, h2 A hA B hB, hadd A B⟩
    · rintro c _ ⟨A, hA, rfl⟩
      rcases hz c with rfl | rfl
      · exact ⟨∅, h1, by rw [h0, zero_smul]⟩
      · exact ⟨A, hA, by rw [one_smul]⟩
  · have h : χ ∅ ∈ (W : Set (S → ZMod 2)) := by rw [h0]; exact W.zero_mem
    rwa [hW, χ.injective.mem_set_image] at h
  · have h : χ (A ∆ B) ∈ (W : Set (S → ZMod 2)) := by
      rw [hadd]
      refine W.add_mem ?_ ?_ <;> rw [← SetLike.mem_coe, hW] <;> exact ⟨_, ‹_›, rfl⟩
    rwa [hW, χ.injective.mem_set_image] at h
  · have h1 : Nat.card W = F.card := by
      change Nat.card (W : Set (S → ZMod 2)) = _
      rw [hW, Nat.card_image_of_injective χ.injective]
      simp
    rw [← h1, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-- The vertices of the face of an ordered simplex opposite to the vertex `i`: the `i`-th vertex is
removed. -/
theorem orderedVertices_face {V : Type*} [LinearOrder V] (K : AbstractSimplicialComplex V) {n : ℕ}
    (x : (orderedGluing K).Simplex (n + 1)) (i : Fin (n + 2)) :
    orderedVertices (face (SimplexCategory.δ i) x) =
      (orderedVertices x).erase (orderedVertex x i) := by
  refine Finset.coe_injective ?_
  have h : Set.range (SimplexCategory.δ i).toOrderHom = Set.univ \ {i} := by
    rw [← Set.compl_eq_univ_sdiff]
    exact Fin.range_succAbove i
  rw [coe_orderedVertices, orderedVertex_face, Set.range_comp, Finset.coe_erase,
    coe_orderedVertices, h, Set.image_sdiff (strictMono_orderedVertex x).injective,
    Set.image_univ, Set.image_singleton]

section Betti

variable {V : Type} [LinearOrder V] (K : AbstractSimplicialComplex V)

/-- The family of the vertex sets of the simplices in the support of a chain modulo two. -/
private noncomputable def chainFamily (n : ℕ) (c : (orderedGluing K).Simplex n →₀ ZMod 2) :
    Finset (Finset V) := c.support.image orderedVertices

private theorem orderedVertices_injective (n : ℕ) :
    Function.Injective (orderedVertices : (orderedGluing K).Simplex n → Finset V) := fun x y h =>
  (orderedSimplexEquiv (isOrderedComplex_of_linearOrder K) n).injective (Subtype.ext (by
    rwa [orderedSimplexEquiv_apply_coe, orderedSimplexEquiv_apply_coe]))

private theorem exists_orderedVertices_eq {n : ℕ} {s : Finset V} (hs : s ∈ K)
    (hc : s.card = n + 1) : ∃ x : (orderedGluing K).Simplex n, orderedVertices x = s := by
  refine ⟨(orderedSimplexEquiv (isOrderedComplex_of_linearOrder K) n).symm ⟨s, hs, hc⟩, ?_⟩
  rw [← orderedSimplexEquiv_apply_coe (isOrderedComplex_of_linearOrder K),
    Equiv.apply_symm_apply]

private theorem chainFamily_injective (n : ℕ) : Function.Injective (chainFamily K n) := by
  have hz : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
  intro c d h
  have h' := Finset.image_injective (orderedVertices_injective K n) h
  refine Finsupp.ext fun x => hz _ _ ?_
  rw [← Finsupp.mem_support_iff, ← Finsupp.mem_support_iff, h']

private theorem mem_chainFamily {n : ℕ} (c : (orderedGluing K).Simplex n →₀ ZMod 2)
    (x : (orderedGluing K).Simplex n) : orderedVertices x ∈ chainFamily K n c ↔ c x ≠ 0 := by
  rw [chainFamily, (orderedVertices_injective K n).mem_finset_image, Finsupp.mem_support_iff]

private theorem range_chainFamily (n : ℕ) : Set.range (chainFamily K n) =
    simplexFamilies K.toPreAbstractSimplicialComplex n := by
  ext F
  constructor
  · rintro ⟨c, rfl⟩ s hs
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨orderedVertices_mem x, card_orderedVertices x⟩
  · intro hF
    classical
    let e : F → (orderedGluing K).Simplex n := fun s =>
      (exists_orderedVertices_eq K (hF s.1 s.2).1 (hF s.1 s.2).2).choose
    have he : ∀ s, orderedVertices (e s) = s.1 := fun s =>
      (exists_orderedVertices_eq K (hF s.1 s.2).1 (hF s.1 s.2).2).choose_spec
    refine ⟨Finsupp.indicator (F.attach.image e) fun _ _ => 1, ?_⟩
    ext s
    constructor
    · intro hs
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finsupp.support_indicator_subset _ _ hx)
      rw [he]
      exact u.2
    · intro hs
      have h1 : e ⟨s, hs⟩ ∈ F.attach.image e := Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
      rw [show s = _ from (he ⟨s, hs⟩).symm, mem_chainFamily, Finsupp.indicator_of_mem h1]
      exact one_ne_zero

private theorem chainFamily_boundary (n : ℕ) (c : (orderedGluing K).Simplex (n + 1) →₀ ZMod 2) :
    chainFamily K n ((orderedGluing K).boundary (ZMod 2) n c) =
      familyBoundary (chainFamily K (n + 1) c) := by
  classical
  have h1 : chainFamily K n ((orderedGluing K).boundary (ZMod 2) n c) ∈
      simplexFamilies K.toPreAbstractSimplicialComplex n := by
    rw [← range_chainFamily]
    exact ⟨_, rfl⟩
  have h2 : familyBoundary (chainFamily K (n + 1) c) ∈
      simplexFamilies K.toPreAbstractSimplicialComplex n := by
    refine (section_3_1_boundary.2.2.2 _).1 n _ ?_
    rw [← range_chainFamily]
    exact ⟨_, rfl⟩
  suffices h : ∀ x : (orderedGluing K).Simplex n,
      orderedVertices x ∈ chainFamily K n ((orderedGluing K).boundary (ZMod 2) n c) ↔
        orderedVertices x ∈ familyBoundary (chainFamily K (n + 1) c) by
    ext s
    constructor
    · intro hs
      obtain ⟨x, rfl⟩ := exists_orderedVertices_eq K (h1 s hs).1 (h1 s hs).2
      exact (h x).1 hs
    · intro hs
      obtain ⟨x, rfl⟩ := exists_orderedVertices_eq K (h2 s hs).1 (h2 s hs).2
      exact (h x).2 hs
  intro x
  have hx : (orderedVertices x).Nonempty := Finset.card_pos.1 (by simp)
  rw [mem_chainFamily, mem_familyBoundary, and_iff_right hx]
  -- the coefficient of `x` is the number of the simplices of the chain that have `x` as a face
  have h3 : ∀ y : (orderedGluing K).Simplex (n + 1),
      ((orderedGluing K).boundary (ZMod 2) n (Finsupp.single y 1)) x =
        if ∃ v ∈ orderedVertices y, (orderedVertices y).erase v = orderedVertices x
          then 1 else 0 := by
    intro y
    have hx' : ∀ i : Fin (n + 2), Finsupp.single (face (SimplexCategory.δ i) y) (1 : ZMod 2) x =
        if (orderedVertices y).erase (orderedVertex y i) = orderedVertices x then 1 else 0 := by
      intro i
      rw [Finsupp.single_apply, ← orderedVertices_face]
      simp only [(orderedVertices_injective K n).eq_iff]
    have hs : ∀ (i : ℕ) (a : ZMod 2), (-1 : ℤ) ^ i • a = a := fun i a => by
      rcases neg_one_pow_eq_or ℤ i with h | h <;> rw [h]
      · exact one_smul _ _
      · rw [neg_one_smul]
        exact ZMod.neg_eq_self_mod_two a
    rw [boundary_single, Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, hs, hx']
    split_ifs with h
    · obtain ⟨v, hv, h⟩ := h
      obtain ⟨i, rfl⟩ : v ∈ Set.range (orderedVertex y) := by
        rw [← coe_orderedVertices]
        exact hv
      rw [Finset.sum_eq_single i, ite_eq_left h]
      · intro j _ hj
        refine ite_eq_right fun h' => hj ?_
        have hm : ∀ j, orderedVertex y j ∈ orderedVertices y := fun j => by
          rw [← Finset.mem_coe, coe_orderedVertices]
          exact ⟨j, rfl⟩
        exact (strictMono_orderedVertex y).injective
          (Finset.erase_injOn _ (hm j) (hm i) (h'.trans h.symm))
      · exact fun h => absurd (Finset.mem_univ i) h
    · refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h' => h ⟨_, ?_, h'⟩
      rw [← Finset.mem_coe, coe_orderedVertices]
      exact ⟨i, rfl⟩
  have hz : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have h4 : ((orderedGluing K).boundary (ZMod 2) n c) x =
      ((c.support.filter fun y => ∃ v ∈ orderedVertices y,
        (orderedVertices y).erase v = orderedVertices x).card : ZMod 2) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hz _ (Finsupp.mem_support_iff.1 hy), h3]
    split_ifs <;> simp
  rw [h4, Ne, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd, Nat.not_even_iff_odd, chainFamily,
    Finset.filter_image, Finset.card_image_of_injective _ (orderedVertices_injective K _)]

/-- **Definition 3.3** (p. 39): the image of `∂ₙ₊₁` and the kernel of `∂ₙ` in the family of all sets
of `n`-simplices of a finite complex have `2 ^ i` and `2 ^ m` members with `i ≤ m`, and the Betti
number `m - i` is the dimension of the `n`-th homology with coefficients in the field with two
elements. All elements of the finite type `V` are vertices of the complex. The order of the vertices
is used only for the description by homology. -/
theorem definition_3_3 [Finite V] (n : ℕ) : ∃ i m : ℕ,
    Nat.card (familyBoundary '' simplexFamilies K.toPreAbstractSimplicialComplex (n + 1)) =
      2 ^ i ∧
    Nat.card {F ∈ simplexFamilies K.toPreAbstractSimplicialComplex n | familyBoundary F = ∅} =
      2 ^ m ∧
    i ≤ m ∧ m - i = finrank (ZMod 2) ((orderedGluing K).homologyModule (ZMod 2) n) := by
  have hf : ∀ n, Finite ((orderedGluing K).Simplex n) := fun n =>
    Finite.of_injective _ (orderedVertices_injective K n)
  have hB : familyBoundary '' simplexFamilies K.toPreAbstractSimplicialComplex (n + 1) =
      chainFamily K n '' ((orderedGluing K).chainBoundaries (ZMod 2) n) := by
    rw [← range_chainFamily, ← Set.range_comp]
    ext F
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, ⟨c, rfl⟩, chainFamily_boundary K n c⟩
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, (chainFamily_boundary K n c).symm⟩
  have hZ : {F ∈ simplexFamilies K.toPreAbstractSimplicialComplex n | familyBoundary F = ∅} =
      chainFamily K n '' ((orderedGluing K).chainCycles (ZMod 2) n) := by
    ext F
    rw [← range_chainFamily]
    constructor
    · rintro ⟨⟨c, rfl⟩, hc⟩
      refine ⟨c, ?_, rfl⟩
      cases n with
      | zero => trivial
      | succ n =>
        refine chainFamily_injective K n ?_
        rw [chainFamily_boundary, hc]
        rfl
    · rintro ⟨c, hc, rfl⟩
      refine ⟨⟨c, rfl⟩, ?_⟩
      cases n with
      | zero =>
        refine (section_3_1_boundary.2.2.2 K.toPreAbstractSimplicialComplex).2 _ ?_
        rw [← range_chainFamily]
        exact ⟨c, rfl⟩
      | succ n =>
        have hc' : (orderedGluing K).boundary (ZMod 2) n c = 0 := hc
        rw [← chainFamily_boundary, hc']
        rfl
  have h := (orderedGluing K).finrank_homologyModule_add (ZMod 2) n
  refine ⟨finrank (ZMod 2) ((orderedGluing K).chainBoundaries (ZMod 2) n),
    finrank (ZMod 2) ((orderedGluing K).chainCycles (ZMod 2) n), ?_, ?_, by omega, by omega⟩
  · rw [hB, Nat.card_image_of_injective (chainFamily_injective K n)]
    exact (Module.natCard_eq_pow_finrank (K := ZMod 2)
      (V := (orderedGluing K).chainBoundaries (ZMod 2) n)).trans (by rw [Nat.card_zmod])
  · rw [hZ, Nat.card_image_of_injective (chainFamily_injective K n)]
    exact (Module.natCard_eq_pow_finrank (K := ZMod 2)
      (V := (orderedGluing K).chainCycles (ZMod 2) n)).trans (by rw [Nat.card_zmod])

end Betti

/-- **Lemma 3.4** (p. 39): the boundary of the boundary of a family is empty. This holds for every
finite family of finite sets, in particular for the `(n + 1)`-chains of a complex, for all `n`. -/
theorem lemma_3_4 (F : Finset (Finset α)) : familyBoundary (familyBoundary F) = ∅ := by
  obtain ⟨-, h0, hadd, -⟩ := section_3_1_boundary (α := α)
  induction F using Finset.induction_on with
  | empty => rw [h0, h0]
  | insert s F hs ih =>
    have h : insert s F = {s} ∆ F := by
      ext x
      rw [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases hx : x = s
      · subst hx
        simp [hs]
      · simp [hx]
    rw [h, hadd, hadd, ih, ← Finset.bot_eq_empty, symmDiff_bot]
    refine Finset.eq_empty_of_forall_notMem fun t ht => ?_
    obtain ⟨ht0, ht⟩ := mem_familyBoundary.1 ht
    -- the members of the boundary of `s` that contain `t` as a face correspond to `s \ t`
    have hB : ∀ u, u ∈ familyBoundary {s} ↔ u.Nonempty ∧ ∃ v ∈ s, s.erase v = u := fun u => by
      rw [mem_familyBoundary]
      refine and_congr_right fun _ => ?_
      by_cases hu : ∃ v ∈ s, s.erase v = u
      · simp [Finset.filter_singleton, hu]
      · simp [Finset.filter_singleton, hu]
    have hE : (familyBoundary {s}).filter (fun u => ∃ v ∈ u, u.erase v = t) =
        if t ⊆ s ∧ s.card = t.card + 2 then (s \ t).image s.erase else ∅ := by
      ext u
      rw [Finset.mem_filter, hB]
      constructor
      · rintro ⟨⟨-, v, hv, rfl⟩, w, hw, rfl⟩
        have h1 := Finset.card_erase_of_mem hw
        have h2 := Finset.card_erase_of_mem hv
        have h3 : 0 < (s.erase v).card := Finset.card_pos.2 ⟨w, hw⟩
        rw [ite_eq_left ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), by omega⟩]
        exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hv, fun h =>
          Finset.notMem_erase v s (Finset.mem_of_mem_erase h)⟩)
      · intro hu
        split_ifs at hu with hc
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
          obtain ⟨hv, hv'⟩ := Finset.mem_sdiff.1 hv
          have h1 : t ⊆ s.erase v := fun x hx => Finset.mem_erase.2 ⟨fun h => hv' (h ▸ hx), hc.1 hx⟩
          have h2 := Finset.card_erase_of_mem hv
          have h3 : ((s.erase v) \ t).card = 1 := by
            rw [Finset.card_sdiff_of_subset h1]
            omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h3
          have hw' : w ∈ s.erase v \ t := hw ▸ Finset.mem_singleton_self w
          refine ⟨⟨ht0.mono h1, v, hv, rfl⟩, w, (Finset.mem_sdiff.1 hw').1, ?_⟩
          rw [Finset.erase_eq, ← hw, Finset.sdiff_sdiff_eq_self h1]
        · exact absurd hu (Finset.notMem_empty _)
    rw [hE] at ht
    split_ifs at ht with hc
    · rw [Finset.card_image_of_injOn fun v hv w hw h => Finset.erase_injOn s
        (Finset.mem_sdiff.1 hv).1 (Finset.mem_sdiff.1 hw).1 h, Finset.card_sdiff_of_subset hc.1,
        hc.2, Nat.add_sub_cancel_left] at ht
      exact absurd ht (by decide)
    · simp at ht

end CombinatorialAlgebraicTopology
