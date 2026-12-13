module

public import IntersectionPatterns.CyclicPolytopes
public import IntersectionPatterns.Kriz

/-!
# Example 4.9: cyclic intervals

Example 4.9 of arXiv:1607.01003: the complex `K` whose facets are the cyclic intervals
`{i, i + 1, …, i + t - 1}` of `t` vertices of `Δ_N` has `χ(KG²(K, Δ_N)) = N + 1 - t`. The paper
obtains the lower bound from an embedding of `K ≅ B^{t-2} × S¹` into `ℝ^{t-1}` (for `N` odd). For
even `t` the lower bound follows here from Theorem 5.3 instead: every cyclic interval of `t`
vertices is a face of the cyclic `t`-polytope `C_t(N + 1)`, so `K ⊆ ∂C_t(N + 1)`, and a coloring of
the missing faces of `K` colors those of `∂C_t(N + 1)`. The upper bound is the greedy coloring of
Remark 4.10, with a cyclic interval as the large face. Kříž's width of the missing faces is
`ω(K, 2) = N + 1 - 2t` for `2t ≤ N + 1` (`example_4_9_kriz`): two disjoint cyclic intervals cover
`2t` vertices, and every face has at most `t` vertices.
-/

@[expose] public section

noncomputable section

open Finset TopComb TopComb.Polytope Fin.NatCast

namespace IntersectionPatterns

variable {N : ℕ}

/-- The cyclic interval `{a, a + 1, …, a + t - 1}` of vertices of `Δ_N` (indices modulo `N + 1`). -/
def cycInterval (N t : ℕ) (a : Fin (N + 1)) : Finset (Fin (N + 1)) :=
  (range t).image fun k => a + (Nat.cast k : Fin (N + 1))

/-- The complex `K` of Example 4.9 of arXiv:1607.01003: its faces are the nonempty subsets of the
cyclic intervals of `t` vertices. -/
def cycIntervals (N t : ℕ) : Cx N where
  faces := {σ | σ.Nonempty ∧ ∃ a, σ ⊆ cycInterval N t a}
  nonempty_of_mem _ h := h.1
  down_closed _ hσ _ hτσ hτ := ⟨hτ, hσ.2.imp fun _ h => hτσ.trans h⟩

/-- A cyclic interval of `t ≤ N + 1` vertices has `t` elements. -/
theorem card_cycInterval {t : ℕ} (ht : t ≤ N + 1) (a : Fin (N + 1)) :
    (cycInterval N t a).card = t := by
  unfold cycInterval
  rw [card_image_of_injOn, card_range]
  intro k hk l hl hkl
  have h := congrArg Fin.val (add_left_cancel hkl)
  simp only [Fin.val_natCast] at h
  rw [Nat.mod_eq_of_lt (by have := mem_range.mp hk; omega),
    Nat.mod_eq_of_lt (by have := mem_range.mp hl; omega)] at h
  exact h

theorem cycInterval_mem_cycIntervals {t : ℕ} (ht : 1 ≤ t) (a : Fin (N + 1)) :
    cycInterval N t a ∈ (cycIntervals N t).faces :=
  ⟨⟨a + (Nat.cast 0 : Fin (N + 1)), mem_image.mpr ⟨0, mem_range.mpr ht, rfl⟩⟩, a, subset_rfl⟩

/-- For even `t = 2m ≤ N`, the complex of cyclic `t`-intervals is a subcomplex of the boundary of
the cyclic `t`-polytope on the same vertices. -/
theorem cycIntervals_subset_cyclicPolytope {m : ℕ} (hm : 1 ≤ m) (ht : 2 * m ≤ N) :
    (cycIntervals N (2 * m)).faces ⊆ (boundaryCx (cyclicPolytope N (2 * m))).faces := by
  rintro σ ⟨hne, a, hσ⟩
  have hI := (isExactFace_cyclicPts_interval strictMono_natCast_val hm ht a).mem_boundaryCx
    (cycInterval_mem_cycIntervals (by omega) a).1
  exact (boundaryCx _).down_closed _ hI σ hσ hne

/-- The upper bound of Example 4.9 of arXiv:1607.01003 (the greedy coloring of Remark 4.10): for
`t ≤ N + 1`, `χ(KG²(K, Δ_N)) ≤ N + 1 - t`. -/
theorem example_4_9_le {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ N + 1) :
    familyChromatic 2 ((cycIntervals N t).minNonfaces (Cx.full N)) ≤ N + 1 - t :=
  familyChromatic_le (familyColorable_minNonfaces_of_face _ le_rfl
    (cycInterval_mem_cycIntervals ht1 0) (by rw [card_cycInterval ht]; omega))

/-- The lower bound of Example 4.9 of arXiv:1607.01003 for even `t = 2m ≤ N`:
`χ(KG²(K, Δ_N)) ≥ N + 1 - t`, from Theorem 5.3 for the boundary of the cyclic `t`-polytope. -/
theorem example_4_9_ge {m : ℕ} (hm : 1 ≤ m) (ht : 2 * m ≤ N) :
    N + 1 - 2 * m ≤ familyChromatic 2 ((cycIntervals N (2 * m)).minNonfaces (Cx.full N)) := by
  rw [← theorem_5_3_polytope (cyclicPolytope_simplicial (N := N) (2 * m))
    (cyclicPolytope_interior_nonempty ht)]
  exact Cx.familyChromatic_minNonfaces_anti le_rfl (cycIntervals_subset_cyclicPolytope hm ht)

/-- **Example 4.9 of arXiv:1607.01003**, chromatic part, for even `t = 2m` with `t ≤ N`: the
complex `K` of cyclic `t`-intervals on the vertices of `Δ_N` has `χ(KG²(K, Δ_N)) = N + 1 - t`. -/
theorem example_4_9 {m : ℕ} (hm : 1 ≤ m) (ht : 2 * m ≤ N) :
    familyChromatic 2 ((cycIntervals N (2 * m)).minNonfaces (Cx.full N)) = N + 1 - 2 * m :=
  le_antisymm (example_4_9_le (by omega) (by omega)) (example_4_9_ge hm ht)

/-- A face of `cycIntervals N t` has at most `t` vertices. -/
theorem card_le_of_mem_cycIntervals {t : ℕ} {σ : Finset (Fin (N + 1))}
    (hσ : σ ∈ (cycIntervals N t).faces) : σ.card ≤ t := by
  obtain ⟨-, a, hsub⟩ := hσ
  exact (card_le_card hsub).trans (card_image_le.trans (card_range t).le)

/-- A set of vertices containing no missing face of `cycIntervals N t` has at most `t`
elements. -/
theorem card_le_of_forall_not_subset {t : ℕ} {M : Finset (Fin (N + 1))}
    (hM : ∀ σ ∈ (cycIntervals N t).minNonfaces (Cx.full N), ¬ σ ⊆ M) : M.card ≤ t := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · simp
  by_cases hface : M ∈ (cycIntervals N t).faces
  · exact card_le_of_mem_cycIntervals hface
  · obtain ⟨τ, hτ, hτM⟩ := Cx.exists_minNonfaces_subset (L := Cx.full N) hne hface
    exact absurd hτM (hM τ hτ)

/-- The cyclic intervals of `t` vertices starting at `0` and at `t` are disjoint if
`2t ≤ N + 1`. -/
theorem disjoint_cycInterval {t : ℕ} (ht : 2 * t ≤ N + 1) :
    Disjoint (cycInterval N t 0) (cycInterval N t (Nat.cast t)) := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
  obtain ⟨l, hl, hkl⟩ := mem_image.mp hx'
  have hk := mem_range.mp hk
  have hl := mem_range.mp hl
  have h := congrArg Fin.val hkl
  simp only [Fin.val_add, Fin.val_natCast, zero_add] at h
  rw [Nat.mod_eq_of_lt (a := t) (by omega), Nat.mod_eq_of_lt (a := l) (by omega),
    Nat.mod_eq_of_lt (a := t + l) (by omega), Nat.mod_eq_of_lt (a := k) (by omega)] at h
  omega

/-- **Kříž's bound in Example 4.9 of arXiv:1607.01003**: for `2t ≤ N + 1`, the missing faces of
the complex `K` of cyclic `t`-intervals have Kříž's width `ω(K, 2) = N + 1 - 2t`. -/
theorem example_4_9_kriz {t : ℕ} (ht : 2 * t ≤ N + 1) :
    krizWidth 2 ((cycIntervals N t).minNonfaces (Cx.full N)) = N + 1 - 2 * t := by
  have hle : krizWidth 2 ((cycIntervals N t).minNonfaces (Cx.full N)) ≤ N + 1 := by
    unfold krizWidth
    simp only [Fintype.card_fin]
    exact Nat.sub_le _ _
  apply le_antisymm
  · let σ : Fin 2 → Finset (Fin (N + 1)) := ![cycInterval N t 0, cycInterval N t (Nat.cast t)]
    have hσ : ∀ i, σ i = ∅ ∨ σ i ∈ (cycIntervals N t).faces := by
      intro i
      rcases Nat.eq_zero_or_pos t with h0 | h1
      · left
        subst h0
        fin_cases i <;> simp [σ, cycInterval]
      · right
        fin_cases i
        · exact cycInterval_mem_cycIntervals h1 _
        · exact cycInterval_mem_cycIntervals h1 _
    have hd : ∀ i j, i ≠ j → Disjoint (σ i) (σ j) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact disjoint_cycInterval ht
      · exact (disjoint_cycInterval ht).symm
      · exact absurd rfl hij
    have h := sum_card_le_of_faces (cycIntervals N t) hσ hd
    have hsum : ∑ i, #(σ i) = 2 * t := by
      simp [σ, Fin.sum_univ_two, card_cycInterval (show t ≤ N + 1 by omega)]
      ring
    omega
  · have hmax : maxKrizUnion 2 ((cycIntervals N t).minNonfaces (Cx.full N)) ≤ 2 * t := by
      unfold maxKrizUnion
      classical
      refine Finset.sup_le fun M hM => ?_
      have hM' := (mem_filter.mp hM).2
      calc _ ≤ ∑ i, (M i).card := by
            convert card_biUnion_le (s := (univ : Finset (Fin 2))) (t := M)
        _ ≤ ∑ _i : Fin 2, t :=
            sum_le_sum fun i _ => card_le_of_forall_not_subset (hM' i)
        _ = 2 * t := by simp
    unfold krizWidth
    simp only [Fintype.card_fin]
    omega

end IntersectionPatterns
