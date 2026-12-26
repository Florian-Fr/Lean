module

public import TopComb.CoxeterCatalan.AbsolutePoset
public import TopComb.CoxeterCatalan.BraidReflections
public import TopComb.CoxeterCatalan.ClusterRoots

/-!
# Noncrossing partitions and cluster complexes of the dihedral groups

* `TopComb.CoxeterCatalan.card_isReflection`: the number of the reflections of a finite Coxeter
  group is the length of the longest element.
* `TopComb.CoxeterCatalan.length_multiclusterWord_one_eq_card`: the cluster complex has one vertex
  for every reflection and one for every simple reflection.

Let `cs` be a finite Coxeter system with two simple reflections `s i`, `s j`, and let `m = M i j`.

* `TopComb.CoxeterCatalan.card_Iic_pair`: **there are `m + 2` noncrossing partitions.**
* `TopComb.CoxeterCatalan.nonempty_homeomorph_circle_pair`: **the cluster complex is a circle with
  `m + 2` vertices.**

## References

* D. Armstrong, *Generalized noncrossing partitions and combinatorics of Coxeter groups*, Mem. Amer.
  Math. Soc. 202 (2009), no. 949.
-/

@[expose] public section

open Module Submodule Set CoxeterSystem TauCeti PreAbstractSimplicialComplex
open scoped RealInnerProductSpace NNReal

namespace TopComb.CoxeterCatalan

open AffineArrangement

variable {B G : Type*} [Group G] {M : CoxeterMatrix B} {cs : CoxeterSystem M G} [Finite G]
  {ω : List B} {w₀ : G}

/-- **The number of the reflections** of a finite Coxeter group is the length of the longest
element. -/
theorem card_isReflection (cs : CoxeterSystem M G) [Finite B] (hw : cs.IsLongest w₀) :
    Nat.card {t : G // cs.IsReflection t} = cs.length w₀ := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  obtain ⟨ρ, e, h⟩ := exists_isOrthogonalRep cs
  have hω : (Finset.univ.toList : List B).Nodup := Finset.nodup_toList _
  have hω' : ∀ i : B, i ∈ (Finset.univ.toList : List B) := by simp
  have h₁ : ∀ t : {t : G // cs.IsReflection t}, ∃ a, ρ t.1 = vrefl (sortingRoot cs e
      Finset.univ.toList w₀ a) := fun t => by
    obtain ⟨v, hv, hvt⟩ := h.isReflection_iff.1 t.2
    rcases h.mem_or_neg_mem_of_mem_roots hv with h₁ | h₁
    · obtain ⟨a, ha⟩ := h.exists_sortingRoot_eq hω hω' hw hv h₁
      exact ⟨a, by rw [ha, hvt]⟩
    · obtain ⟨a, ha⟩ := h.exists_sortingRoot_eq hω hω' hw (neg_mem_roots hv) h₁
      exact ⟨a, by rw [ha, vrefl_neg, hvt]⟩
  choose f hf using h₁
  have hbij : Function.Bijective f := by
    refine ⟨fun t u htu => Subtype.ext (h.injective (by rw [hf, hf, htu])), fun a => ?_⟩
    obtain ⟨hr, hP⟩ := h.sortingRoot_mem hω hω' hw a
    obtain ⟨t, ht⟩ := hr.2
    refine ⟨⟨t, h.isReflection_iff.2 ⟨_, hr, ht.symm⟩⟩, h.sortingRoot_injective hω hω' hw ?_⟩
    obtain ⟨hr', hP'⟩ := h.sortingRoot_mem hω hω' hw (f ⟨t, h.isReflection_iff.2 ⟨_, hr, ht.symm⟩⟩)
    exact h.eq_of_vrefl_eq hr' hP' hr hP (by rw [← hf]; exact ht)
  rw [Nat.card_eq_of_bijective f hbij, Nat.card_eq_fintype_card, Fintype.card_fin,
    length_sortingWord hω']

/-- **The number of the vertices** of the cluster complex is the number of the reflections plus the
number of the simple reflections. -/
theorem length_multiclusterWord_one_eq_card (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω)
    (hw : cs.IsLongest w₀) : (multiclusterWord cs 1 ω w₀).length =
      Nat.card {t : G // cs.IsReflection t} + Nat.card B := by
  have : Finite B := AbsolutePoset.finite_of_forall_mem hω'
  rw [length_multiclusterWord hω hω', card_isReflection cs hw, one_mul]

section Pair

variable {i j : B} (hij : i ≠ j) (hB : ∀ k, k = i ∨ k = j)
include hij hB

omit [Finite G] in
theorem card_eq_two : Nat.card B = 2 := by
  have h₁ := length_eq_natCard (ω := [i, j]) (by simpa using hij) (by simpa using hB)
  exact h₁.symm

omit [Finite G] hij in
/-- The length of the longest element of a dihedral group. -/
theorem length_isLongest_pair (hw : cs.IsLongest w₀) : cs.length w₀ = M i j := by
  rw [cs.length_eq_orderOf_of_isLeftDescent_pair (i := i) (i' := j) ?_ (hw.isLeftDescent i)
    (hw.isLeftDescent j), cs.orderOf_simple_mul_simple]
  have h₁ : ({i, j} : Set B) = Set.univ := Set.eq_univ_of_forall hB
  rw [h₁, cs.parabolic_univ]
  trivial

omit [Finite G] in
/-- **The cluster complex of a dihedral group** with `2 m` elements is a circle with `m + 2`
vertices. -/
theorem nonempty_homeomorph_circle_pair (hw : cs.IsLongest w₀) :
    (multiclusterWord cs 1 [i, j] w₀).length = M i j + 2 ∧
      Nonempty (Nerve.Poly (clusterComplex cs [i, j] w₀) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have h₁ : [i, j].Nodup := by simpa using hij
  have h₂ : ∀ k, k ∈ [i, j] := by simpa using hB
  refine ⟨?_, nonempty_homeomorph_sphere_multiclusterComplex h₁ h₂
    (by rw [card_eq_two hij hB]) hw⟩
  rw [length_multiclusterWord h₁ h₂, length_isLongest_pair hB hw, card_eq_two hij hB]

/-- **The noncrossing partitions of a dihedral group** with `2 m` elements: there are `m + 2`, the
identity, the Coxeter element and the reflections. -/
theorem card_Iic_pair (cs : CoxeterSystem M G) :
    Nat.card (Iic (AbsolutePoset.of cs (cs.simple i * cs.simple j))) = M i j + 2 := by
  classical
  have h₁ : [i, j].Nodup := by simpa using hij
  have h₂ : ∀ k, k ∈ [i, j] := by simpa using hB
  have : Finite B := AbsolutePoset.finite_of_forall_mem h₂
  let _ : Fintype B := Fintype.ofFinite B
  obtain ⟨w₀, hw⟩ := Coxeter.exists_isLongest cs
  obtain ⟨ρ, e, h⟩ := exists_isOrthogonalRep cs
  have hc : cs.wordProd [i, j] = cs.simple i * cs.simple j := by
    rw [cs.wordProd_cons, cs.wordProd_singleton]
  have hrank : reflectionLength cs (cs.simple i * cs.simple j) = 2 := by
    rw [← hc, AbsolutePoset.reflectionLength_wordProd h₁ h₂]
    exact card_eq_two hij hB
  have ht : ∀ t, cs.IsReflection t → reflectionLength cs t = 1 := fun t ht => by
    obtain ⟨v, hv, hvt⟩ := h.isReflection_iff.1 ht
    rw [reflectionLength, h.setWordLength_eq, ← hvt, movedRank_vrefl (ne_zero_of_mem_roots hv)]
  have hle : ∀ t, cs.IsReflection t →
      AbsolutePoset.of cs t ≤ AbsolutePoset.of cs (cs.simple i * cs.simple j) := fun t ht => by
    obtain ⟨v, hv, hvt⟩ := h.isReflection_iff.1 ht
    rw [AbsolutePoset.le_iff_absLE h, ← hc]
    change AbsLE (ρ t) (ρ (cs.wordProd [i, j]))
    rw [← hvt]
    exact (h.isCoxeterElement_wordProd h₁ h₂).absLE_vrefl hv
  -- the elements below the Coxeter element
  have hset : Iic (AbsolutePoset.of cs (cs.simple i * cs.simple j)) =
      insert (AbsolutePoset.of cs 1) (insert (AbsolutePoset.of cs (cs.simple i * cs.simple j))
        (AbsolutePoset.of cs '' {t | cs.IsReflection t})) := by
    ext u
    constructor
    · intro hu
      have h₃ := AbsolutePoset.le_iff.1 (show u ≤ _ from hu)
      change reflectionLength cs (AbsolutePoset.val u) + _ =
        reflectionLength cs (cs.simple i * cs.simple j) at h₃
      rw [hrank] at h₃
      have h₄ : reflectionLength cs (AbsolutePoset.val u) = 0 ∨
          reflectionLength cs (AbsolutePoset.val u) = 1 ∨
            reflectionLength cs (AbsolutePoset.val u) = 2 := by omega
      rcases h₄ with h₄ | h₄ | h₄
      · exact Or.inl ((reflectionLength_eq_zero_iff cs).1 h₄)
      · refine Or.inr (Or.inr ⟨AbsolutePoset.val u, ?_, rfl⟩)
        obtain ⟨l, hl, hn⟩ := Monoid.exists_isWordOver_length_eq_setWordLength
          (mem_closure_isReflection cs (AbsolutePoset.val u))
        obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 (hn.trans h₄)
        have h₅ := hl.2
        rw [List.prod_singleton] at h₅
        exact h₅ ▸ hl.1 t (by simp)
      · refine Or.inr (Or.inl ?_)
        have h₅ : reflectionLength cs ((AbsolutePoset.val u)⁻¹ * (cs.simple i * cs.simple j)) =
            0 := by
          change reflectionLength cs (AbsolutePoset.val u) + reflectionLength cs
            ((AbsolutePoset.val u)⁻¹ * (cs.simple i * cs.simple j)) = 2 at h₃
          omega
        exact AbsolutePoset.val.injective
          (inv_mul_eq_one.1 ((reflectionLength_eq_zero_iff cs).1 h₅))
    · rintro (rfl | rfl | ⟨t, ht', rfl⟩)
      · exact (bot_le : (⊥ : AbsolutePoset cs) ≤ _)
      · exact mem_Iic.2 le_rfl
      · exact hle t ht'
  have hcard : (AbsolutePoset.of cs '' {t | cs.IsReflection t}).ncard = M i j := by
    rw [ncard_image_of_injective _ (AbsolutePoset.of cs).injective,
      ← length_isLongest_pair hB hw, ← card_isReflection cs hw]
    rfl
  have hfin : (AbsolutePoset.of cs '' {t | cs.IsReflection t}).Finite :=
    (Set.toFinite {t | cs.IsReflection t}).image _
  have h0 : reflectionLength cs 1 = 0 := (reflectionLength_eq_zero_iff cs).2 rfl
  change (Iic (AbsolutePoset.of cs (cs.simple i * cs.simple j))).ncard = _
  rw [hset, ncard_insert_of_notMem ?_ (hfin.insert _), ncard_insert_of_notMem ?_ hfin, hcard]
  · rintro ⟨t, ht', h₃⟩
    have h₄ : t = cs.simple i * cs.simple j := h₃
    have h₅ := ht t ht'
    rw [h₄, hrank] at h₅
    exact absurd h₅ (by norm_num)
  · rintro (h₃ | ⟨t, ht', h₃⟩)
    · have h₄ : 1 = cs.simple i * cs.simple j := h₃
      rw [← h₄, h0] at hrank
      exact absurd hrank (by norm_num)
    · have h₄ : t = 1 := h₃
      have h₅ := ht t ht'
      rw [h₄, h0] at h₅
      exact absurd h₅ (by norm_num)

end Pair

end TopComb.CoxeterCatalan
