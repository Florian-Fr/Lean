module

public import TopComb.HomPlus.ArcComplex

/-!
# The choice of the vertex representatives of arcs

Let `S` be a proper subset of the vertices of `C_m`, and let `V ⊆ S` contain at most one vertex of
each arc of `S` and no isolated vertex. The class of the cochain `σ_V^S` in the cohomology of the
complex of the cells of `Hom₊(C_m, K_n)` with support `S` depends, up to a sign, only on the arcs
that contain the elements of `V`.

* `JoinComplex.exists_cohomologous_arcRoot`: `[σ_V^S] = ± [σ_{V'}^S]`, where `V'` is the set of the
  first vertices of these arcs. The sign does not depend on the coefficients.
* `JoinComplex.cohomologous_arcRoot_of_add_self`: the classes are equal if `x + x = 0` for all
  coefficients `x`.
* `JoinComplex.cohomologous_zero_of_not_injOn`: the class of `σ_V^S` is zero if two elements of `V`
  belong to the same arc of `S`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.3.2, p. 357.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

variable {m : ℕ} [NeZero m] {n : ℕ} {S V Q : Finset (Fin m)} {ω : Fin n} {v : Fin m}

/-- Signs do not change the elements `x` with `x + x = 0`. -/
theorem neg_one_pow_smul_of_add_self {M : Type*} [AddCommGroup M] (hM : ∀ x : M, x + x = 0) (s : ℕ)
    (x : M) : (-1 : ℤ) ^ s • x = x := by
  rcases neg_one_pow_eq_or ℤ s with h | h
  · rw [h, one_smul]
  · rw [h, neg_smul, one_smul, neg_eq_iff_add_eq_zero, hM]

/-- One representative `v` of an arc can be replaced by the first vertex of the arc. -/
theorem exists_cohomologous_insert_arcRoot (hm : 2 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n)
    (hS : S ≠ univ) (hv : v ∈ S) (hQ : ∀ u ∈ Q, u - 1 ∈ S ∨ u + 1 ∈ S)
    (hQv : ∀ u ∈ Q, arcRoot S u ≠ arcRoot S v) :
    ∃ s : ℕ, ∀ (M : Type) [AddCommGroup M] (x : M),
      Cohomologous (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω (insert v Q) x)
        ((-1 : ℤ) ^ s • arcCochain (cyclePlus m (Fin n)) S ω (insert (arcRoot S v) Q) x) := by
  refine arc_induction hS (P := fun v => (∀ u ∈ Q, arcRoot S u ≠ arcRoot S v) →
    ∃ s : ℕ, ∀ (M : Type) [AddCommGroup M] (x : M),
      Cohomologous (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω (insert v Q) x)
        ((-1 : ℤ) ^ s • arcCochain (cyclePlus m (Fin n)) S ω (insert (arcRoot S v) Q) x))
    (fun v _ hv' _ => ⟨0, fun M _ x => ?_⟩) (fun v hv hv' ih hQv => ?_) hv hQv
  · rw [arcRoot_of_notMem hv', pow_zero, one_smul]
    exact .refl _
  · have hr : arcRoot S v = arcRoot S (v - 1) := arcRoot_of_mem hS hv'
    obtain ⟨s, hs⟩ := ih fun u hu => hr ▸ hQv u hu
    refine ⟨moveExponent n S Q v + s, fun M _ x => ?_⟩
    have h₁ := cohomologous_arcCochain_sub_one hm hn hω hv hv' (fun h => hQv v h rfl)
      (fun h => hQv _ h hr.symm) hQ x
    refine h₁.trans ?_
    rw [pow_add, mul_smul, hr]
    exact (hs M x).zsmul _

/-- **The choice of the representatives**: the class of `σ_V^S` is, up to a sign, the class for the
first vertices of the arcs that contain the elements of `V`. -/
theorem exists_cohomologous_arcRoot (hm : 2 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n)
    (hS : S ≠ univ) (hV : V ⊆ S) (hV' : ∀ v ∈ V, v - 1 ∈ S ∨ v + 1 ∈ S)
    (hinj : Set.InjOn (arcRoot S) V) :
    ∃ s : ℕ, ∀ (M : Type) [AddCommGroup M] (x : M),
      Cohomologous (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω V x)
        ((-1 : ℤ) ^ s • arcCochain (cyclePlus m (Fin n)) S ω (V.image (arcRoot S)) x) := by
  have key : ∀ (A B : Finset (Fin m)), A ⊆ leftEnds S → B ⊆ S →
      (∀ v ∈ B, v - 1 ∈ S ∨ v + 1 ∈ S) → Set.InjOn (arcRoot S) B →
      (∀ u ∈ A, ∀ v ∈ B, u ≠ arcRoot S v) →
      ∃ s : ℕ, ∀ (M : Type) [AddCommGroup M] (x : M),
        Cohomologous (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω (B ∪ A) x)
          ((-1 : ℤ) ^ s •
            arcCochain (cyclePlus m (Fin n)) S ω (B.image (arcRoot S) ∪ A) x) := by
    intro A B
    induction B using Finset.induction_on generalizing A with
    | empty =>
      intro _ _ _ _ _
      refine ⟨0, fun M _ x => ?_⟩
      rw [image_empty, pow_zero, one_smul]
      exact .refl _
    | insert v B hvB ih =>
      intro hA hB hB' hinj hAB
      have hvS : v ∈ S := hB (mem_insert_self _ _)
      have hr : arcRoot S v ∈ leftEnds S :=
        arcRoot_mem_leftEnds hS hvS (hB' v (mem_insert_self _ _))
      have hQ : ∀ u ∈ B ∪ A, u - 1 ∈ S ∨ u + 1 ∈ S := fun u hu => by
        rcases mem_union.1 hu with hu | hu
        · exact hB' u (mem_insert_of_mem hu)
        · exact Or.inr (mem_leftEnds.1 (hA hu)).2.2
      have hQv : ∀ u ∈ B ∪ A, arcRoot S u ≠ arcRoot S v := fun u hu h => by
        rcases mem_union.1 hu with hu | hu
        · exact hvB (hinj (mem_insert_of_mem hu) (mem_insert_self _ _) h ▸ hu)
        · rw [arcRoot_of_mem_leftEnds (hA hu)] at h
          exact hAB u hu v (mem_insert_self _ _) h
      obtain ⟨s, hs⟩ := exists_cohomologous_insert_arcRoot hm hn hω hS hvS hQ hQv
      obtain ⟨t, ht⟩ := ih (insert (arcRoot S v) A) (insert_subset hr hA)
        ((subset_insert _ _).trans hB) (fun u hu => hB' u (mem_insert_of_mem hu))
        (hinj.mono (coe_subset.2 (subset_insert _ _))) fun u hu w hw => by
          rcases mem_insert.1 hu with rfl | hu
          · exact fun h => hvB (hinj (mem_insert_self _ _) (mem_insert_of_mem hw) h ▸ hw)
          · exact hAB u hu w (mem_insert_of_mem hw)
      refine ⟨s + t, fun M _ x => ?_⟩
      have h₁ := hs M x
      have h₂ := (ht M x).zsmul ((-1 : ℤ) ^ s)
      rw [union_insert, smul_smul, ← pow_add, union_insert] at h₂
      rw [insert_union, image_insert, insert_union]
      exact h₁.trans h₂
  have h := key ∅ V (empty_subset _) hV hV' hinj fun u hu => (notMem_empty u hu).elim
  rwa [union_empty, union_empty] at h

/-- For coefficients with `x + x = 0` the class of `σ_V^S` depends only on the arcs that contain the
elements of `V`. -/
theorem cohomologous_arcRoot_of_add_self (hm : 2 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n)
    (hS : S ≠ univ) (hV : V ⊆ S) (hV' : ∀ v ∈ V, v - 1 ∈ S ∨ v + 1 ∈ S)
    (hinj : Set.InjOn (arcRoot S) V) {M : Type} [AddCommGroup M] (hM : ∀ x : M, x + x = 0) (x : M) :
    Cohomologous (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω V x)
      (arcCochain (cyclePlus m (Fin n)) S ω (V.image (arcRoot S)) x) := by
  obtain ⟨s, hs⟩ := exists_cohomologous_arcRoot hm hn hω hS hV hV' hinj
  have h := hs M x
  rwa [← map_zsmul, neg_one_pow_smul_of_add_self hM] at h

/-- The step for `cohomologous_zero_of_not_injOn`: the class of `σ_{Q ∪ v}^S` is zero, or `v` can be
replaced by the first vertex of its arc, and this vertex does not belong to `Q`. -/
theorem cohomologous_zero_or_insert_arcRoot (hm : 2 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n)
    (hS : S ≠ univ) (hv : v ∈ S) (hQ : ∀ u ∈ Q, u - 1 ∈ S ∨ u + 1 ∈ S) (hvQ : v ∉ Q) :
    (∀ (M : Type) [AddCommGroup M] (x : M), Cohomologous (cyclePlus m (Fin n)) S
      (arcCochain (cyclePlus m (Fin n)) S ω (insert v Q) x) 0) ∨
    arcRoot S v ∉ Q ∧ ∃ s : ℕ, ∀ (M : Type) [AddCommGroup M] (x : M),
      Cohomologous (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω (insert v Q) x)
        ((-1 : ℤ) ^ s • arcCochain (cyclePlus m (Fin n)) S ω (insert (arcRoot S v) Q) x) := by
  refine arc_induction hS (P := fun v => v ∉ Q →
    (∀ (M : Type) [AddCommGroup M] (x : M), Cohomologous (cyclePlus m (Fin n)) S
      (arcCochain (cyclePlus m (Fin n)) S ω (insert v Q) x) 0) ∨
    arcRoot S v ∉ Q ∧ ∃ s : ℕ, ∀ (M : Type) [AddCommGroup M] (x : M),
      Cohomologous (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω (insert v Q) x)
        ((-1 : ℤ) ^ s • arcCochain (cyclePlus m (Fin n)) S ω (insert (arcRoot S v) Q) x))
    (fun v _ hv' hvQ => ?_) (fun v hv hv' ih hvQ => ?_) hv hvQ
  · rw [arcRoot_of_notMem hv']
    refine Or.inr ⟨hvQ, 0, fun M _ x => ?_⟩
    rw [pow_zero, one_smul]
    exact .refl _
  · by_cases h : v - 1 ∈ Q
    · refine Or.inl fun M _ x => ?_
      rw [arcCochain_eq_zero hm hn (mem_insert_self v Q) (mem_insert_of_mem h)]
      exact .refl _
    · rw [arcRoot_of_mem hS hv']
      have h₁ : ∀ (M : Type) [AddCommGroup M] (x : M), _ := fun M _ x =>
        cohomologous_arcCochain_sub_one (M := M) hm hn hω hv hv' hvQ h hQ x
      rcases ih h with h₂ | ⟨hr, s, hs⟩
      · refine Or.inl fun M _ x => (h₁ M x).trans ?_
        have h₃ := (h₂ M x).zsmul ((-1 : ℤ) ^ moveExponent n S Q v)
        rwa [smul_zero] at h₃
      · refine Or.inr ⟨hr, moveExponent n S Q v + s, fun M _ x => (h₁ M x).trans ?_⟩
        rw [pow_add, mul_smul]
        exact (hs M x).zsmul _

/-- **Two representatives of one arc**: if two elements of `V` belong to the same arc of `S`, then
the class of `σ_V^S` is zero. -/
theorem cohomologous_zero_of_not_injOn (hm : 2 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n)
    (hS : S ≠ univ) (hV : V ⊆ S) (hV' : ∀ v ∈ V, v - 1 ∈ S ∨ v + 1 ∈ S)
    (hinj : ¬ Set.InjOn (arcRoot S) V) (M : Type) [AddCommGroup M] (x : M) :
    Cohomologous (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω V x) 0 := by
  have key : ∀ (B A : Finset (Fin m)), A ⊆ leftEnds S → B ⊆ S →
      (∀ v ∈ B, v - 1 ∈ S ∨ v + 1 ∈ S) →
      (¬ Set.InjOn (arcRoot S) B ∨ ∃ v ∈ B, v ∉ A ∧ arcRoot S v ∈ A) → Disjoint B A →
      ∀ (M : Type) [AddCommGroup M] (x : M), Cohomologous (cyclePlus m (Fin n)) S
        (arcCochain (cyclePlus m (Fin n)) S ω (B ∪ A) x) 0 := by
    intro B
    induction B using Finset.induction_on with
    | empty =>
      rintro A _ _ _ (h | ⟨v, hv, _⟩)
      · exact (h (by simp)).elim
      · exact (notMem_empty v hv).elim
    | insert v B hvB ih =>
      intro A hA hB hB' h hd M _ x
      have hvS : v ∈ S := hB (mem_insert_self _ _)
      have hr : arcRoot S v ∈ leftEnds S :=
        arcRoot_mem_leftEnds hS hvS (hB' v (mem_insert_self _ _))
      have hvA : v ∉ A := disjoint_left.1 hd (mem_insert_self _ _)
      have hQ : ∀ u ∈ B ∪ A, u - 1 ∈ S ∨ u + 1 ∈ S := fun u hu => by
        rcases mem_union.1 hu with hu | hu
        · exact hB' u (mem_insert_of_mem hu)
        · exact Or.inr (mem_leftEnds.1 (hA hu)).2.2
      rw [insert_union]
      rcases cohomologous_zero_or_insert_arcRoot hm hn hω hS hvS hQ fun h =>
        (mem_union.1 h).elim hvB hvA with h₁ | ⟨hrQ, s, hs⟩
      · exact h₁ M x
      · refine (hs M x).trans ?_
        have hrB : arcRoot S v ∉ B := fun h => hrQ (mem_union_left _ h)
        have hrA : arcRoot S v ∉ A := fun h => hrQ (mem_union_right _ h)
        have h₂ := ih (insert (arcRoot S v) A) (insert_subset hr hA)
          ((subset_insert _ _).trans hB) (fun u hu => hB' u (mem_insert_of_mem hu)) ?_
          (disjoint_insert_right.2 ⟨hrB, hd.mono_left (subset_insert _ _)⟩) M x
        · rw [union_insert] at h₂
          have h₃ := h₂.zsmul ((-1 : ℤ) ^ s)
          rwa [smul_zero] at h₃
        · -- the elements of `B` in the arc of `v`, or in an arc of `A`
          have hout : ∀ u ∈ B, u ∉ insert (arcRoot S v) A := fun u hu hu' => by
            rcases mem_insert.1 hu' with h' | h'
            · exact hrB (h' ▸ hu)
            · exact disjoint_left.1 hd (mem_insert_of_mem hu) h'
          rcases h with h | ⟨u, hu, -, hu'⟩
          · by_cases h' : ∃ u ∈ B, arcRoot S u = arcRoot S v
            · obtain ⟨u, hu, hu'⟩ := h'
              exact Or.inr ⟨u, hu, hout u hu, hu' ▸ mem_insert_self _ _⟩
            · refine Or.inl fun hB₁ => h fun a ha b hb hab => ?_
              rcases mem_insert.1 (mem_coe.1 ha) with ha₁ | ha₁ <;>
                rcases mem_insert.1 (mem_coe.1 hb) with hb₁ | hb₁
              · rw [ha₁, hb₁]
              · exact (h' ⟨b, hb₁, by rw [← hab, ha₁]⟩).elim
              · exact (h' ⟨a, ha₁, by rw [hab, hb₁]⟩).elim
              · exact hB₁ ha₁ hb₁ hab
          · rcases mem_insert.1 hu with rfl | hu
            · exact (hrA hu').elim
            · exact Or.inr ⟨u, hu, hout u hu, mem_insert_of_mem hu'⟩
  have h := key V ∅ (empty_subset _) hV hV' (Or.inl hinj) (disjoint_empty_right _) M x
  rwa [union_empty] at h

end TopComb.JoinComplex
