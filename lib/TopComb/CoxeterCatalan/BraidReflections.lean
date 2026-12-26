module

public import TopComb.CoxeterCatalan.AlignedInversions

/-!
# The braid reflections of a Coxeter element

Let `cs` be a finite Coxeter system with simple reflections `s i`, and let `ω` be a word with every
simple reflection once. For every reflection `t` there is an element of the Artin group that belongs
to `t` and to the Coxeter element of `ω`. If `u` is a prefix of the `ω`-sorting word of the longest
element and `t = u (s j) u⁻¹` for the next letter `j`, then it is the conjugate of the generator
`σ j` by the positive lift of `u`. These elements are the generators of the dual braid monoid.

* `TopComb.CoxeterCatalan.IsOrthogonalRep.IsLift`: the relation between a reflection `t` and this
  element of the Artin group. It is defined for all elements `u` such that the inversions of `u` and
  of `u (s j)` are aligned for the bilinear form of the Coxeter element, and for all sublists of the
  simple reflections.
* `TopComb.CoxeterCatalan.IsOrthogonalRep.IsLift.unique`: **the element does not depend on `u`.**
* `TopComb.CoxeterCatalan.IsOrthogonalRep.exists_isLift`: it exists.
* `TopComb.CoxeterCatalan.IsOrthogonalRep.IsLift.rotate`: the conjugation by the first letter.
* `TopComb.CoxeterCatalan.IsOrthogonalRep.IsLift.of_sublist`: **the restriction to a parabolic
  subgroup.**

## References

* D. Bessis, *The dual braid monoid*, Ann. Sci. École Norm. Sup. 36 (2003), 647–683.
* N. Reading, *Clusters, Coxeter-sortable elements and noncrossing partitions*, Trans. Amer. Math.
  Soc. 359 (2007), 5931–5958.
-/

@[expose] public section

open Module Submodule Set CoxeterSystem TauCeti
open scoped RealInnerProductSpace NNReal

namespace TopComb.CoxeterCatalan

open AffineArrangement ArtinGroups

variable {B G : Type*} [Group G] {M : CoxeterMatrix B} {cs : CoxeterSystem M G}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {e : B → V}

namespace IsOrthogonalRep

variable (cs ρ e) in
/-- **The braid reflection** of a reflection `t` for a list `κ` of simple reflections: the element
`a` of the Artin group is the conjugate of a generator `σ j` by the positive lift of an element `u`
of the parabolic subgroup, where `t = u (s j) u⁻¹` is longer than `u`, and `u` and `u (s j)` are
aligned. -/
def IsLift (κ : List B) (t : G) (a : ArtinGroup M) : Prop :=
  ∃ u ∈ cs.parabolic {i | i ∈ κ}, ∃ j, ρ u (e j) ∈ posCone (κ.map e) ∧
    t = u * cs.simple j * u⁻¹ ∧ a = posLift cs u * ArtinGroup.gen M j * (posLift cs u)⁻¹ ∧
      IsAligned ρ e κ u ∧ IsAligned ρ e κ (u * cs.simple j)

variable (h : IsOrthogonalRep cs ρ e)
include h

theorem map_conj (u : G) (j : B) : ρ (u * cs.simple j * u⁻¹) = vrefl (ρ u (e j)) := by
  rw [map_mul, map_mul, map_inv, h.map_simple, vrefl_map]

variable [Finite G] [FiniteDimensional ℝ V] {t u : G} {i j : B} {a b : ArtinGroup M} {κ ω : List B}
  {β γ : V}

omit [Finite G] in
/-- Two positive roots with the same reflection are equal. -/
theorem eq_of_vrefl_eq (hβ : β ∈ roots ρ.range) (hβP : β ∈ span ℝ≥0 (range e))
    (hγ : γ ∈ roots ρ.range) (hγP : γ ∈ span ℝ≥0 (range e)) (h₁ : vrefl β = vrefl γ) :
    β = γ := by
  have h₂ : β ∈ ℝ ∙ γ := by
    rw [← movedSpace_vrefl (ne_zero_of_mem_roots hγ), ← h₁,
      movedSpace_vrefl (ne_zero_of_mem_roots hβ)]
    exact mem_span_singleton_self β
  obtain ⟨c, hc⟩ := mem_span_singleton.1 h₂
  rcases eq_or_eq_neg_of_smul hβ.1 hγ.1 hc.symm with h₃ | h₃
  · exact h₃
  · exact (ne_zero_of_mem_roots hγ (h.eq_zero_of_neg_mem hγP (h₃ ▸ hβP))).elim

omit [Finite G] [FiniteDimensional ℝ V] in
/-- The positive root of a braid reflection. -/
theorem IsLift.exists_root (ha : IsLift cs ρ e κ t a) :
    ∃ β ∈ roots ρ.range, β ∈ posCone (κ.map e) ∧ ρ t = vrefl β := by
  obtain ⟨u, -, j, hj, rfl, -⟩ := ha
  exact ⟨_, h.mem_roots u j, hj, h.map_conj u j⟩

omit [Finite G] in
/-- **The braid reflections of the simple reflections** are the generators. -/
theorem IsLift.eq_gen (ha : IsLift cs ρ e κ (cs.simple i) a) : a = ArtinGroup.gen M i := by
  obtain ⟨u, -, j, hj, ht, rfl, -⟩ := ha
  have h₁ : ρ u (e j) = e i := h.eq_of_vrefl_eq (h.mem_roots u j) (posCone_map_le _ hj)
    (h.mem_roots_basis i) (subset_span (mem_range_self i)) (by
      rw [← h.map_conj, ← ht, h.map_simple])
  have h₂ := h.posLift_conj_eq (u := 1) (w := u) (i := i) (j := j) (by simp)
    (by rw [map_one, one_apply, h₁])
  rw [← h₂, posLift_one, one_mul, inv_one, mul_one]

omit h [Finite G] [FiniteDimensional ℝ V] in
theorem parabolic_rotate (i : B) (κ : List B) :
    cs.parabolic {j | j ∈ κ ++ [i]} = cs.parabolic {j | j ∈ i :: κ} := by
  congr 1
  ext j
  simp [or_comm]

/-- **The conjugation by the first letter** maps the braid reflections for `i :: κ` to those for
`κ ++ [i]`. -/
theorem IsLift.rotate (hκ : (i :: κ).Nodup) (ha : IsLift cs ρ e (i :: κ) t a)
    (ht : t ≠ cs.simple i) : IsLift cs ρ e (κ ++ [i]) (cs.simple i * t * cs.simple i)
      ((ArtinGroup.gen M i)⁻¹ * a * ArtinGroup.gen M i) := by
  obtain ⟨u, hu, j, hj, rfl, rfl, hu₁, hu₂⟩ := ha
  obtain ⟨h₁, h₂, -, -, h₅⟩ := h.coxForm_cons hκ
  have hr := h.mem_roots u j
  have hP := posCone_map_le _ hj
  have hne : ρ u (e j) ≠ e i := fun h₃ => ht (h.injective (by rw [h.map_conj, h₃, h.map_simple]))
  by_cases hi : cs.IsLeftDescent u i
  · have hi₂ : cs.IsLeftDescent (u * cs.simple j) i := by
      rw [← h.mem_inversionSet_simple_iff, h.mem_inversionSet_mul_simple_iff hP
        (h.mem_roots_basis i) (subset_span (mem_range_self i))]
      exact Or.inr (h.mem_inversionSet_simple_iff.2 hi)
    have h₃ : ρ (cs.simple i * u) (e j) = vrefl (e i) (ρ u (e j)) := by
      rw [map_mul, mul_apply, h.map_simple]
    have hl := cs.isLeftDescent_iff.1 hi
    have h₄ := posLift_mul cs (u := cs.simple i) (v := cs.simple i * u)
      (by rw [cs.simple_mul_simple_cancel_left, cs.length_simple]; omega)
    rw [cs.simple_mul_simple_cancel_left, posLift_simple] at h₄
    refine ⟨cs.simple i * u, ?_, j, ?_, ?_, ?_, hu₁.rotate_of_isLeftDescent h hκ hi, ?_⟩
    · rw [parabolic_rotate]
      exact mul_mem (cs.simple_mem_parabolic List.mem_cons_self) hu
    · rw [posCone_map_rotate, h₃]
      exact (h₁ _ hr hj hne).2
    · rw [mul_inv_rev, cs.inv_simple]
      simp only [mul_assoc]
    · rw [h₄]
      group
    · rw [mul_assoc]
      exact hu₂.rotate_of_isLeftDescent h hκ hi₂
  · -- the first letter commutes with the reflection
    have hi₂ : ¬cs.IsLeftDescent (u * cs.simple j) i := by
      rw [← h.mem_inversionSet_simple_iff, h.mem_inversionSet_mul_simple_iff hP
        (h.mem_roots_basis i) (subset_span (mem_range_self i)), h.mem_inversionSet_simple_iff]
      exact fun h₃ => h₃.elim (fun h₃ => hne h₃.symm) hi
    have hβ : vrefl (e i) (ρ u (e j)) = ρ u (e j) := hu₂.vrefl_eq h hκ hi₂
      ((h.mem_inversionSet_mul_simple_iff hP hr hP).2 (Or.inl rfl)) hj
    have h₃ : cs.simple i * (u * cs.simple j * u⁻¹) * cs.simple i = u * cs.simple j * u⁻¹ := by
      refine h.injective ?_
      rw [map_mul, map_mul, h.map_simple, h.map_conj]
      nth_rw 2 [← vrefl_inv (e i)]
      rw [← vrefl_map, hβ]
    have h₄ := h.posLift_conj_eq (u := u) (w := cs.simple i * u) (i := j) (j := j)
      (h.length_eq_of_inversionSet_subset fun γ hγ => by
        rw [h.mem_inversionSet_simple_mul_iff hi hγ.1 hγ.2.1,
          hu₁.vrefl_eq h hκ hi hγ (h.mem_posCone_of_mem_inversionSet hκ hu hγ)]
        exact Or.inr hγ) (by rw [map_mul, mul_apply, h.map_simple, hβ])
    have h₅ := posLift_mul cs (u := cs.simple i) (v := u)
      (by rw [cs.not_isLeftDescent_iff.1 hi, cs.length_simple, add_comm])
    rw [posLift_simple] at h₅
    rw [h₃]
    refine ⟨u, parabolic_rotate (cs := cs) i κ ▸ hu, j, posCone_map_rotate (e := e) i κ ▸ hj, rfl,
      ?_, hu₁.rotate_of_not_isLeftDescent h hκ hi, hu₂.rotate_of_not_isLeftDescent h hκ hi₂⟩
    nth_rw 1 [h₄]
    rw [h₅]
    group

/-- **The braid reflection of a reflection is unique.** -/
theorem IsLift.unique (hκ : κ.Nodup) (ha : IsLift cs ρ e κ t a) (hb : IsLift cs ρ e κ t b) :
    a = b := by
  have : Finite ρ.range := Set.finite_range ρ
  obtain ⟨x, hx⟩ := h.exists_inner_eq_one
  obtain ⟨hxr, hs⟩ := h.isSimpleList_of_nodup hx hκ
  obtain ⟨β, hβ, hβP, ht⟩ := ha.exists_root h
  refine hs.rotation_induction (P := fun l v => ∀ (κ : List B), κ.Nodup → κ.map e = l →
    ∀ (t : G) (a b), v ∈ roots ρ.range → ρ t = vrefl v → IsLift cs ρ e κ t a → IsLift cs ρ e κ t b →
      a = b) ?_ ?_ hβP (ne_zero_of_mem_roots hβ) κ hκ rfl t a b hβ ht ha hb
  · rintro α l v hs hv - h₁ (_ | ⟨i, κ⟩) hκ he t a b hvr ht ha hb
    · cases he
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 he
    have hvi : v = e i := by
      by_contra hne
      exact (hs.coxForm_head_nonpos hxr hvr hv hne).not_gt h₁
    obtain rfl : t = cs.simple i := h.injective (by rw [ht, hvi, h.map_simple])
    rw [ha.eq_gen h, hb.eq_gen h]
  · rintro α l v hs hv - h₁ hv' ih (_ | ⟨i, κ⟩) hκ he t a b hvr ht ha hb
    · cases he
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 he
    have hvi : v ≠ e i := fun h₂ => by
      rw [h₂, hs.coxForm_self (h.mem_roots_basis i) (mem_posCone_of_mem List.mem_cons_self)] at h₁
      norm_num at h₁
    have hti : t ≠ cs.simple i := fun h₂ => hvi (h.eq_of_vrefl_eq hvr
      (posCone_map_le (i :: κ) hv) (h.mem_roots_basis i) (subset_span (mem_range_self i))
      (by rw [← ht, h₂, h.map_simple]))
    have h₃ := ih (κ ++ [i]) ((List.perm_append_singleton i κ).nodup_iff.2 hκ) (by simp) _ _ _
      (apply_mem_roots (h.mem_roots_basis i).2 hvr) (by
        rw [map_mul, map_mul, ht, h.map_simple, vrefl_map, vrefl_inv])
      (ha.rotate h hκ hti) (hb.rotate h hκ hti)
    exact mul_left_cancel (mul_right_cancel h₃)

/-- **The braid reflections exist** for the word of all simple reflections. -/
theorem exists_isLift (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω) (ht : cs.IsReflection t) :
    ∃ a, IsLift cs ρ e ω t a := by
  obtain ⟨w₀, hw⟩ := Coxeter.exists_isLongest cs
  obtain ⟨β, hβ, hβP, htβ⟩ : ∃ β ∈ roots ρ.range, β ∈ span ℝ≥0 (range e) ∧ ρ t = vrefl β := by
    obtain ⟨v, hv, hvt⟩ := h.isReflection_iff.1 ht
    rcases h.mem_or_neg_mem_of_mem_roots hv with h₁ | h₁
    · exact ⟨v, hv, h₁, hvt.symm⟩
    · exact ⟨-v, neg_mem_roots hv, h₁, by rw [vrefl_neg, hvt]⟩
  have hred := isReduced_sortingWord (cs := cs) hω' w₀
  have hmem := (h.mem_rootSeq_sortingWord_iff hω hω' hw).2 ⟨hβ, hβP⟩
  -- the prefixes of the sorting word are aligned
  have halign : ∀ σ₁ σ₂, sortingWord cs ω w₀ = σ₁ ++ σ₂ → IsAligned ρ e ω (cs.wordProd σ₁) := by
    intro σ₁ σ₂ hσ γ hγ _ δ hδ hδP hδγ
    have h₁ := h.pairwise_rootSeq_sortingWord hω hω' hw
    have h₂ := (h.mem_rootSeq_sortingWord_iff hω hω' hw).2 ⟨hδ, posCone_map_le _ hδP⟩
    have hred' : cs.IsReduced σ₁ := by
      have := hred.take σ₁.length
      rwa [hσ, List.take_left] at this
    rw [hσ, rootSeq_append h.map_simple] at h₁ h₂
    exact (List.pairwise_append.1 h₁).2.2 γ (h.mem_rootSeq_of_mem_inversionSet hω hω' hγ) δ
      ((List.mem_append.1 h₂).resolve_left fun h₃ =>
        hδγ (h.mem_inversionSet_of_mem_rootSeq hred' h₃))
  obtain ⟨n, hn, hn'⟩ := List.getElem_of_mem hmem
  have hn₁ : n < (sortingWord cs ω w₀).length := by simpa using hn
  set σ := sortingWord cs ω w₀ with hσ
  have hsplit : σ = σ.take n ++ σ[n] :: σ.drop (n + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have hroot : ρ (cs.wordProd (σ.take n)) (e σ[n]) = β := by
    rw [← hn']
    have h₁ : rootSeq e σ = rootSeq e (σ.take n) ++
        (rootSeq e (σ[n] :: σ.drop (n + 1))).map (ρ (cs.wordProd (σ.take n))) := by
      rw [← rootSeq_append h.map_simple, ← hsplit]
    have h₂ : (rootSeq e (σ.take n)).length = n := by
      rw [length_rootSeq, List.length_take, min_eq_left hn₁.le]
    have h₃ : (rootSeq e σ)[n]? = some (ρ (cs.wordProd (σ.take n)) (e σ[n])) := by
      rw [h₁, List.getElem?_append_right h₂.le, h₂, Nat.sub_self]
      rfl
    rw [List.getElem?_eq_getElem hn] at h₃
    exact (Option.some.inj h₃).symm
  refine ⟨_, cs.wordProd (σ.take n), ?_, σ[n], ?_, ?_, rfl, halign _ _ hsplit, ?_⟩
  · have h₁ : {i | i ∈ ω} = Set.univ := Set.eq_univ_of_forall hω'
    rw [h₁, cs.parabolic_univ]
    trivial
  · rw [hroot, posCone_map hω']
    exact hβP
  · exact h.injective (by rw [h.map_conj, hroot, htβ])
  · have h₁ := halign (σ.take n ++ [σ[n]]) (σ.drop (n + 1)) (by
      rw [List.append_assoc, List.singleton_append, ← hsplit])
    rwa [cs.wordProd_append, cs.wordProd_singleton] at h₁

/-- A reflection at a root of the span of `κ` is in the parabolic subgroup of `κ`. -/
theorem mem_parabolic_of_mem_posCone (hκ : κ.Nodup) (hβ : β ∈ roots ρ.range)
    (hβP : β ∈ posCone (κ.map e)) (ht : ρ t = vrefl β) : t ∈ cs.parabolic {i | i ∈ κ} := by
  have : Finite ρ.range := Set.finite_range ρ
  obtain ⟨x, hx⟩ := h.exists_inner_eq_one
  obtain ⟨hxr, hs⟩ := h.isSimpleList_of_nodup hx hκ
  refine hs.rotation_induction (P := fun l v => ∀ (κ : List B), κ.Nodup → κ.map e = l →
    ∀ t : G, v ∈ roots ρ.range → ρ t = vrefl v → t ∈ cs.parabolic {i | i ∈ κ}) ?_ ?_ hβP
    (ne_zero_of_mem_roots hβ) κ hκ rfl t hβ ht
  · rintro α l v hs hv - h₁ (_ | ⟨i, κ⟩) hκ he t hvr ht
    · cases he
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 he
    have hvi : v = e i := by
      by_contra hne
      exact (hs.coxForm_head_nonpos hxr hvr hv hne).not_gt h₁
    obtain rfl : t = cs.simple i := h.injective (by rw [ht, hvi, h.map_simple])
    exact cs.simple_mem_parabolic List.mem_cons_self
  · rintro α l v hs hv - h₁ hv' ih (_ | ⟨i, κ⟩) hκ he t hvr ht
    · cases he
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 he
    have h₃ := ih (κ ++ [i]) ((List.perm_append_singleton i κ).nodup_iff.2 hκ) (by simp)
      (cs.simple i * t * cs.simple i) (apply_mem_roots (h.mem_roots_basis i).2 hvr) (by
        rw [map_mul, map_mul, ht, h.map_simple, vrefl_map, vrefl_inv])
    rw [parabolic_rotate] at h₃
    have h₄ := cs.simple_mem_parabolic (J := {j | j ∈ i :: κ}) (i := i) List.mem_cons_self
    have h₅ := mul_mem (mul_mem h₄ h₃) h₄
    simpa [mul_assoc] using h₅

/-- The inversions of a product `x v`, where `x` is in the parabolic subgroup of `κ` and `v` has no
left descents in `κ`. -/
theorem mem_inversionSet_mul_iff (hκ : κ.Nodup) {x v : G} (hx : x ∈ cs.parabolic {i | i ∈ κ})
    (hv : ∀ i ∈ κ, ¬cs.IsLeftDescent v i) (hβ : β ∈ roots ρ.range) (hβP : β ∈ posCone (κ.map e)) :
    β ∈ inversionSet ρ e (x * v) ↔ β ∈ inversionSet ρ e x := by
  have h₁ : ∀ γ ∈ posCone (κ.map e), ρ v⁻¹ γ ∈ span ℝ≥0 (range e) := by
    intro γ hγ
    induction hγ using span_induction with
    | mem γ hγ =>
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hγ
      exact h.mem_of_not_isRightDescent _ _ (mt cs.isRightDescent_inv_iff.1 (hv i hi))
    | zero => rw [map_zero]; exact zero_mem _
    | add γ δ _ _ hγ hδ => rw [map_add]; exact add_mem hγ hδ
    | smul a γ _ hγ =>
      change ρ v⁻¹ ((a : ℝ) • γ) ∈ _
      rw [map_smul]
      exact smul_mem _ a hγ
  have h₂ : ρ (x * v)⁻¹ β = ρ v⁻¹ (ρ x⁻¹ β) := by rw [mul_inv_rev, map_mul, mul_apply]
  have hr := apply_mem_roots' (ρ := ρ) x⁻¹ hβ
  have hsp := h.apply_mem_span (inv_mem hx) (posCone_le_span hβP)
  have hP := posCone_map_le (e := e) κ hβP
  constructor
  · intro h₃
    refine ⟨hβ, hP, (h.mem_or_neg_mem_of_mem_roots hr).resolve_left fun h₄ => ?_⟩
    have h₅ := h₁ _ (h.mem_posCone_of_mem_span hκ hr h₄ hsp)
    rw [← h₂] at h₅
    exact ne_zero_of_mem_roots (apply_mem_roots' _ hβ) (h.eq_zero_of_neg_mem h₅ h₃.2.2)
  · intro h₃
    refine ⟨hβ, hP, ?_⟩
    rw [h₂, ← map_neg]
    exact h₁ _ (h.mem_posCone_of_mem_span hκ (neg_mem_roots hr) h₃.2.2 (neg_mem hsp))

/-- **Restriction to a parabolic subgroup.** If the root of a reflection is in the span of a sublist
`κ` of `ω`, then the braid reflection for `ω` is the one for `κ`. -/
theorem IsLift.of_sublist (hω : ω.Nodup) (hκ : κ.Sublist ω) (ha : IsLift cs ρ e ω t a)
    (hβ : β ∈ roots ρ.range) (hβP : β ∈ posCone (κ.map e)) (ht : ρ t = vrefl β) :
    IsLift cs ρ e κ t a := by
  obtain ⟨u, hu, j, hj, rfl, rfl, hu₁, hu₂⟩ := ha
  obtain ⟨x₀, hx₀⟩ := h.exists_inner_eq_one
  obtain ⟨-, hs⟩ := h.isSimpleList_of_nodup hx₀ hω
  have hκ' := hω.sublist hκ
  have hsκ := hs.of_sublist (hκ.map e)
  have hr := h.mem_roots u j
  have hP := posCone_map_le _ hj
  obtain rfl : ρ u (e j) = β := h.eq_of_vrefl_eq hr hP hβ (posCone_map_le _ hβP)
    (by rw [← h.map_conj, ht])
  obtain ⟨⟨x, v⟩, ⟨hx, hv, huv⟩, -⟩ := cs.existsUnique_mem_parabolic_mul {i | i ∈ κ} u
  dsimp only at hx hv huv
  -- the restriction of aligned elements
  have halign : ∀ y ∈ cs.parabolic {i | i ∈ κ}, IsAligned ρ e ω (y * v) → IsAligned ρ e κ y := by
    intro y hy hyv γ hγ hγP δ hδ hδP hδγ
    have hle : ∀ γ ∈ posCone (κ.map e), γ ∈ posCone (ω.map e) := fun γ hγ =>
      posCone_mono (fun u hu => mem_posCone_of_mem ((hκ.map e).subset hu)) hγ
    have h₁ := hyv γ ((h.mem_inversionSet_mul_iff hκ' hy hv hγ.1 hγP).2 hγ) (hle _ hγP) δ hδ
      (hle _ hδP) (mt (h.mem_inversionSet_mul_iff hκ' hy hv hδ hδP).1 hδγ)
    have hγM := hsκ.mem_movedSpace_of_mem_posCone hγP
    have hδM := hsκ.mem_movedSpace_of_mem_posCone hδP
    have h₂ := hs.absLE_of_sublist (hκ.map e)
    rwa [h₂.coxForm_eq hγM hδM, h₂.coxForm_eq hδM hγM]
  set s := u * cs.simple j * u⁻¹ with hs'
  have hsm : s ∈ cs.parabolic {i | i ∈ κ} := h.mem_parabolic_of_mem_posCone hκ' hβ hβP ht
  have hsx : s * x ∈ cs.parabolic {i | i ∈ κ} := mul_mem hsm hx
  have hsu : u * cs.simple j = s * x * v := by
    rw [mul_assoc, ← huv, hs']
    group
  -- the inversions of `s x` are those of `x` and the root of `s`
  have hinv : ∀ γ ∈ roots ρ.range, γ ∈ posCone (κ.map e) →
      (γ ∈ inversionSet ρ e (s * x) ↔ γ = ρ u (e j) ∨ γ ∈ inversionSet ρ e x) := by
    intro γ hγ hγP
    rw [← h.mem_inversionSet_mul_iff hκ' hsx hv hγ hγP, ← hsu,
      h.mem_inversionSet_mul_simple_iff hP hγ (posCone_map_le _ hγP), huv,
      h.mem_inversionSet_mul_iff hκ' hx hv hγ hγP]
  have hlen := h.length_eq_of_inversionSet_subset (u := x) (w := s * x) fun γ hγ =>
    (hinv γ hγ.1 (h.mem_posCone_of_mem_inversionSet hκ' hx hγ)).2 (Or.inr hγ)
  have hne : x⁻¹ * (s * x) ≠ 1 := fun h₁ => by
    have h₂ : ρ s = 1 := by
      have : s = 1 := by
        have := congrArg (fun y => x * y * x⁻¹) h₁
        simpa [mul_assoc] using this
      rw [this, map_one]
    rw [ht] at h₂
    have h₃ := congrArg movedRank h₂
    rw [movedRank_vrefl (ne_zero_of_mem_roots hβ), movedRank_one] at h₃
    exact one_ne_zero h₃
  obtain ⟨k, hk⟩ := cs.exists_leftDescent_of_ne_one hne
  have hkP : ρ x (e k) ∈ span ℝ≥0 (range e) := by
    rw [h.apply_mem_iff]
    intro h₁
    have h₂ := cs.isRightDescent_iff.1 h₁
    have h₃ := cs.isLeftDescent_iff.1 hk
    have h₄ := cs.length_mul_le (x * cs.simple k) (cs.simple k * (x⁻¹ * (s * x)))
    rw [mul_assoc x, cs.simple_mul_simple_cancel_left, mul_inv_cancel_left] at h₄
    omega
  have hkI : ρ x (e k) ∈ inversionSet ρ e (s * x) := by
    refine ⟨h.mem_roots x k, hkP, ?_⟩
    have h₁ := (h.mem_inversionSet_simple_iff.2 hk).2.2
    rwa [← mul_apply, ← map_mul, show (s * x)⁻¹ * x = (x⁻¹ * (s * x))⁻¹ by group]
  have hkx : ρ x (e k) ∉ inversionSet ρ e x := fun h₁ => by
    have h₂ := h₁.2.2
    rw [← mul_apply, ← map_mul, inv_mul_cancel, map_one, one_apply] at h₂
    exact h.linearIndependent.ne_zero k
      (h.eq_zero_of_neg_mem (subset_span (mem_range_self k)) h₂)
  have hkβ : ρ x (e k) = ρ u (e j) := ((hinv _ (h.mem_roots x k)
    (h.mem_posCone_of_mem_inversionSet hκ' hsx hkI)).1 hkI).resolve_right hkx
  have hsk : s = x * cs.simple k * x⁻¹ := h.injective (by
    rw [ht, h.map_conj, hkβ])
  refine ⟨x, hx, k, hkβ ▸ hβP, hsk, ?_, halign x hx (huv ▸ hu₁), ?_⟩
  · refine (h.posLift_conj_eq ?_ hkβ).symm
    rw [huv, cs.length_mul_of_forall_not_isLeftDescent hx hv, inv_mul_cancel_left]
  · have h₁ : x * cs.simple k = s * x := by
      rw [hsk]
      group
    rw [h₁]
    exact halign _ hsx (hsu ▸ hu₂)

end IsOrthogonalRep

end TopComb.CoxeterCatalan
