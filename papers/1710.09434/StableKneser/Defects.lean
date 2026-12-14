import TopComb.Kneser.Defect
import TopComb.Kneser.ColorabilityDefect

/-!
# Topological and combinatorial colorability defects

The paragraph after Theorem 4.6 of arXiv:1710.09434: `tcd² - cd²` can be arbitrarily large. The
paper uses a triangulated `d`-ball `K` on `n` vertices with missing faces `F`: since `K` embeds
into `ℝ^d`, `tcd²(F) ≥ n - (d + 1)`, while `cd²(F) = n - 2(d + 1)` because `K` has two disjoint
facets. `tcd_two_sub_cd_two` proves both for every complex of dimension at most `d` with two
disjoint faces of size `d + 1` and a continuous map to `ℝ^d` that separates disjoint faces.
`exists_tcd_two_sub_cd_two` gives such a complex for every `d ≥ 1`: two disjoint `d`-simplices
placed apart in `ℝ^d`, where the gap is `d + 1`.
-/

noncomputable section

open TopComb Finset

namespace StableKneser

/-- The paragraph after Theorem 4.6 of arXiv:1710.09434: a complex of dimension at most `d` on
`N + 1` vertices with missing faces `F`, two disjoint faces of size `d + 1` and a continuous map to
`ℝ^d` mapping disjoint faces to disjoint sets has `tcd²(F) ≥ N + 1 - (d + 1)` and
`cd²(F) = N + 1 - 2(d + 1)`. -/
theorem tcd_two_sub_cd_two {N d : ℕ} {F : Set (Finset (Fin (N + 1)))} (hF : ∅ ∉ F)
    (hdim : ∀ σ : Finset (Fin (N + 1)), (∀ υ ∈ F, ¬ υ ⊆ σ) → σ.card ≤ d + 1)
    (σ τ : Finset (Fin (N + 1))) (hσ : ∀ υ ∈ F, ¬ υ ⊆ σ) (hτ : ∀ υ ∈ F, ¬ υ ⊆ τ)
    (hστ : Disjoint σ τ) (hcard : σ.card = d + 1 ∧ τ.card = d + 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Cx.ofMissing F).space)
    (hae : ∀ σ' τ', σ' ∈ (Cx.ofMissing F).faces → τ' ∈ (Cx.ofMissing F).faces →
      Disjoint σ' τ' → Disjoint (f '' face σ') (f '' face τ')) :
    TcdWitness 2 F (N + 1 - (d + 1)) ∧ colorabilityDefect 2 F = N + 1 - 2 * (d + 1) := by
  classical
  have h2 : 2 * (d + 1) ≤ N + 1 := by
    have := card_union_of_disjoint hστ
    have := card_le_univ (σ ∪ τ)
    simp only [Fintype.card_fin] at this
    omega
  refine ⟨⟨N, d, le_refl _, f, by omega, by rwa [liftFamily_refl], ?_⟩, ?_⟩
  · rw [liftFamily_refl]
    rintro ρ hρ hdisj ⟨y, hy⟩
    exact Set.disjoint_left.1 (hae _ _ (hρ 0) (hρ 1) (hdisj 0 1 (by decide))) (hy 0) (hy 1)
  · have hmax : maxAvoidingCardOn 2 univ F = 2 * (d + 1) := by
      apply le_antisymm
      · obtain ⟨A, hA, heq⟩ := exists_avoidingTupleOn_max 2 univ hF
        rw [← heq, Fin.sum_univ_two]
        have := hdim _ (hA.2.2 0)
        have := hdim _ (hA.2.2 1)
        omega
      · have hA : AvoidingTupleOn 2 univ F ![σ, τ] := by
          refine ⟨fun _ => subset_univ _, ?_, ?_⟩
          · intro i j hij
            fin_cases i <;> fin_cases j
            · exact absurd rfl hij
            · exact hστ
            · exact hστ.symm
            · exact absurd rfl hij
          · intro i
            fin_cases i
            · exact hσ
            · exact hτ
        have := hA.sum_card_le_max
        rw [Fin.sum_univ_two] at this
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
        omega
    have := maxAvoidingCardOn_add_defect 2 (univ : Finset (Fin (N + 1))) F
    rw [hmax, card_univ, Fintype.card_fin] at this
    change colorabilityDefectOn 2 univ F = _
    omega

/-! ### Two disjoint simplices -/

section TwoSimplices

variable {d : ℕ}

/-- The pairs joining the first `d + 1` vertices to the last `d + 1`: the missing faces of two
disjoint `d`-simplices. -/
def crossPairs (d : ℕ) : Set (Finset (Fin (2 * d + 1 + 1))) :=
  {e | ∃ a b : Fin (2 * d + 1 + 1), a.val < d + 1 ∧ d + 1 ≤ b.val ∧ e = {a, b}}

/-- The sum of the coordinates on the last `d + 1` vertices. -/
def highMass (x : Fin (2 * d + 1 + 1) → ℝ) : ℝ :=
  ∑ v ∈ univ.filter (fun v : Fin (2 * d + 1 + 1) => d + 1 ≤ v.val), x v

/-- The first simplex goes to the standard simplex of `ℝ^d`, the second to its translate by
`3 e₁`. -/
def twoSimplexMap (d : ℕ) (x : Fin (2 * d + 1 + 1) → ℝ) : Fin d → ℝ := fun j =>
  x ⟨j.val + 1, by omega⟩ + x ⟨d + 2 + j.val, by omega⟩ +
    if j.val = 0 then 3 * highMass x else 0

private theorem continuous_twoSimplexMap : Continuous (twoSimplexMap d) := by
  refine continuous_pi fun j => ?_
  unfold twoSimplexMap highMass
  split_ifs <;> fun_prop

private theorem subset_low_or_high {σ : Finset (Fin (2 * d + 1 + 1))}
    (hσ : ∀ υ ∈ crossPairs d, ¬ υ ⊆ σ) :
    (∀ v ∈ σ, v.val < d + 1) ∨ ∀ v ∈ σ, d + 1 ≤ v.val := by
  by_contra h
  push Not at h
  obtain ⟨⟨b, hb, hb'⟩, ⟨a, ha, ha'⟩⟩ := h
  refine hσ {a, b} ⟨a, b, ha', hb', rfl⟩ ?_
  intro v hv
  rcases mem_insert.1 hv with rfl | hv
  · exact ha
  · rw [mem_singleton.1 hv]; exact hb

private theorem card_le_of_avoid {σ : Finset (Fin (2 * d + 1 + 1))}
    (hσ : ∀ υ ∈ crossPairs d, ¬ υ ⊆ σ) : σ.card ≤ d + 1 := by
  rcases subset_low_or_high hσ with h | h
  · calc σ.card ≤ (range (d + 1)).card :=
          card_le_card_of_injOn (fun v => v.val) (fun v hv => mem_range.2 (h v hv))
            (fun a _ b _ hab => Fin.ext hab)
      _ = d + 1 := card_range _
  · calc σ.card ≤ (range (d + 1)).card :=
          card_le_card_of_injOn (fun v => v.val - (d + 1))
            (fun v _ => mem_range.2 (show v.val - (d + 1) < d + 1 by have := v.2; omega))
            (fun a ha b hb hab => by
              have := h a ha; have := h b hb
              have hab' : a.val - (d + 1) = b.val - (d + 1) := hab
              exact Fin.ext (by omega))
      _ = d + 1 := card_range _

private theorem eq_of_eq_off {x x' : Fin (2 * d + 1 + 1) → ℝ} (hx : x ∈ Simplex (2 * d + 1))
    (hx' : x' ∈ Simplex (2 * d + 1)) (w : Fin (2 * d + 1 + 1)) (h : ∀ v, v ≠ w → x v = x' v) :
    x = x' := by
  funext v
  by_cases hv : v = w
  · subst hv
    have h1 := add_sum_erase univ x (mem_univ v)
    have h2 := add_sum_erase univ x' (mem_univ v)
    rw [hx.2] at h1
    rw [hx'.2] at h2
    have : ∑ u ∈ univ.erase v, x u = ∑ u ∈ univ.erase v, x' u :=
      sum_congr rfl fun u hu => h u (ne_of_mem_erase hu)
    linarith
  · exact h v hv

private theorem highMass_of_low {x : Fin (2 * d + 1 + 1) → ℝ} (h : ∀ v, d + 1 ≤ v.val → x v = 0) :
    highMass x = 0 :=
  sum_eq_zero fun v hv => h v (mem_filter.1 hv).2

private theorem highMass_of_high {x : Fin (2 * d + 1 + 1) → ℝ} (hx : x ∈ Simplex (2 * d + 1))
    (h : ∀ v, v.val < d + 1 → x v = 0) : highMass x = 1 := by
  rw [← hx.2, highMass, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · rfl
  · exact (h v (by omega)).symm

private theorem twoSimplexMap_disjoint (hd : 1 ≤ d) {σ τ : Finset (Fin (2 * d + 1 + 1))}
    (hσ : σ ∈ (Cx.ofMissing (crossPairs d)).faces) (hτ : τ ∈ (Cx.ofMissing (crossPairs d)).faces)
    (hστ : Disjoint σ τ) : Disjoint (twoSimplexMap d '' face σ) (twoSimplexMap d '' face τ) := by
  rw [Set.disjoint_left]
  rintro y ⟨x, ⟨hx, hxs⟩, rfl⟩ ⟨x', ⟨hx', hx's⟩, hxx⟩
  have hzero : ∀ {z : Fin (2 * d + 1 + 1) → ℝ} {ρ : Finset _}, supp z ⊆ ρ → ∀ v, v ∉ ρ →
      z v = 0 := fun hz v hv => by
    by_contra h; exact hv (hz (mem_supp.2 h))
  -- the side of a point of a face
  have side : ∀ {z : Fin (2 * d + 1 + 1) → ℝ} {ρ : Finset _},
      ρ ∈ (Cx.ofMissing (crossPairs d)).faces → supp z ⊆ ρ →
      (∀ v, d + 1 ≤ v.val → z v = 0) ∨ ∀ v, v.val < d + 1 → z v = 0 := by
    intro z ρ hρ hz
    rcases subset_low_or_high (Cx.mem_ofMissing.1 hρ).2 with h | h
    · exact Or.inl fun v hv => hzero hz v fun hm => by have := h v hm; omega
    · exact Or.inr fun v hv => hzero hz v fun hm => by have := h v hm; omega
  have hcoord : ∀ j : Fin d, twoSimplexMap d x' j = twoSimplexMap d x j := fun j =>
    congrFun hxx j
  have hd0 : 0 < d := hd
  -- equal points of disjoint faces are impossible
  have hne : x ≠ x' := by
    rintro rfl
    have : ∀ v, x v = 0 := fun v => by
      by_contra h
      have hv := mem_supp.2 h
      exact disjoint_left.1 hστ (hxs hv) (hx's hv)
    have h1 := hx.2
    rw [sum_eq_zero fun v _ => this v] at h1
    norm_num at h1
  rcases side hσ hxs with hl | hh <;> rcases side hτ hx's with hl' | hh'
  · apply hne
    refine eq_of_eq_off hx hx' ⟨0, by omega⟩ fun v hv => ?_
    by_cases hlow : v.val < d + 1
    · have hv1 : 1 ≤ v.val := by
        by_contra h; exact hv (Fin.ext (by show v.val = _; simp only; omega))
      have := hcoord ⟨v.val - 1, by omega⟩
      simp only [twoSimplexMap, highMass_of_low hl, highMass_of_low hl',
        hl ⟨d + 2 + (v.val - 1), by omega⟩ (by simp; omega),
        hl' ⟨d + 2 + (v.val - 1), by omega⟩ (by simp; omega)] at this
      have hvv : (⟨v.val - 1 + 1, by omega⟩ : Fin (2 * d + 1 + 1)) = v := Fin.ext (by simp; omega)
      rw [hvv] at this
      linarith
    · rw [hl v (by omega), hl' v (by omega)]
  · have := hcoord ⟨0, hd0⟩
    simp only [twoSimplexMap, highMass_of_low hl, highMass_of_high hx' hh', ↓reduceIte,
      hl ⟨d + 2 + 0, by omega⟩ (by simp), hh' ⟨0 + 1, by omega⟩ (by simp; omega)] at this
    have := Simplex_le_one hx ⟨0 + 1, by omega⟩
    have := hx'.1 ⟨d + 2 + 0, by omega⟩
    linarith
  · have := hcoord ⟨0, hd0⟩
    simp only [twoSimplexMap, highMass_of_low hl', highMass_of_high hx hh, ↓reduceIte,
      hl' ⟨d + 2 + 0, by omega⟩ (by simp), hh ⟨0 + 1, by omega⟩ (by simp; omega)] at this
    have := Simplex_le_one hx' ⟨0 + 1, by omega⟩
    have := hx.1 ⟨d + 2 + 0, by omega⟩
    linarith
  · apply hne
    refine eq_of_eq_off hx hx' ⟨d + 1, by omega⟩ fun v hv => ?_
    by_cases hlow : v.val < d + 1
    · rw [hh v hlow, hh' v hlow]
    · have hv1 : d + 2 ≤ v.val := by
        by_contra h; exact hv (Fin.ext (by show v.val = _; simp only; omega))
      have := hcoord ⟨v.val - (d + 2), by omega⟩
      simp only [twoSimplexMap, highMass_of_high hx hh, highMass_of_high hx' hh',
        hh ⟨v.val - (d + 2) + 1, by omega⟩ (by simp; omega),
        hh' ⟨v.val - (d + 2) + 1, by omega⟩ (by simp; omega)] at this
      have hvv : (⟨d + 2 + (v.val - (d + 2)), by omega⟩ : Fin (2 * d + 1 + 1)) = v :=
        Fin.ext (by simp; omega)
      rw [hvv] at this
      linarith

/-- `tcd² - cd²` is arbitrarily large (the paragraph after Theorem 4.6 of arXiv:1710.09434): for
every `d ≥ 1` the missing faces of two disjoint `d`-simplices on `2(d + 1)` vertices have a
topological-defect witness `d + 1` and colorability defect `0`. -/
theorem exists_tcd_two_sub_cd_two (hd : 1 ≤ d) :
    ∃ F : Set (Finset (Fin (2 * d + 1 + 1))),
      ∅ ∉ F ∧ TcdWitness 2 F (d + 1) ∧ colorabilityDefect 2 F = 0 := by
  classical
  have hF : ∅ ∉ crossPairs d := by
    rintro ⟨a, b, -, -, h⟩
    exact absurd (h ▸ mem_insert_self a {b}) (notMem_empty a)
  let σ : Finset (Fin (2 * d + 1 + 1)) := univ.filter fun v => v.val < d + 1
  let τ : Finset (Fin (2 * d + 1 + 1)) := univ.filter fun v => ¬ v.val < d + 1
  have havoid : ∀ ρ : Finset (Fin (2 * d + 1 + 1)),
      ((∀ v ∈ ρ, v.val < d + 1) ∨ ∀ v ∈ ρ, d + 1 ≤ v.val) → ∀ υ ∈ crossPairs d, ¬ υ ⊆ ρ := by
    rintro ρ hρ υ ⟨a, b, ha, hb, rfl⟩ hsub
    have ha' := hsub (mem_insert_self a {b})
    have hb' := hsub (mem_insert_of_mem (mem_singleton_self b))
    rcases hρ with h | h
    · have := h b hb'; omega
    · have := h a ha'; omega
  have hσ := havoid σ (Or.inl fun v hv => (mem_filter.1 hv).2)
  have hτ := havoid τ (Or.inr fun v hv => by have := (mem_filter.1 hv).2; omega)
  have hστ : Disjoint σ τ := disjoint_filter_filter_not _ _ _
  have hcσ := card_le_of_avoid hσ
  have hcτ := card_le_of_avoid hτ
  have hsum : σ.card + τ.card = 2 * d + 1 + 1 := by
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  obtain ⟨hw, hcd⟩ := tcd_two_sub_cd_two hF (fun ρ hρ => card_le_of_avoid hρ) σ τ hσ hτ hστ
    ⟨by omega, by omega⟩ (twoSimplexMap d) continuous_twoSimplexMap.continuousOn
    fun _ _ h1 h2 h12 => twoSimplexMap_disjoint hd h1 h2 h12
  refine ⟨crossPairs d, hF, hw.mono (by omega), by rw [hcd]; omega⟩

end TwoSimplices

end StableKneser
