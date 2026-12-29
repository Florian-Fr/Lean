module

public import TopComb.HyperplaneSections.UpperBound
public import TopComb.Planar.DeltaWyeConnectivity

/-!
# Gaps of polytopes with highly connected graphs

* `TopComb.HyperplaneSections.le_cutNumber_of_isVertexConnected`: if the graph is `k`-connected and
  the level separates two vertices, then the cut number is at least `k`.
* `TopComb.HyperplaneSections.mem_sectionGaps_of_isVertexConnected`: **if the graph of a polytope is
  `k`-connected and no face has exactly `r < k` vertices, then `r` is a gap**.

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Proposition 3.1.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.HyperplaneSections

/-- In a `k`-connected graph a level that separates two vertices has a cut number of at least `k`:
the vertices on the level and one suitable end of each crossing edge separate the graph. -/
theorem le_cutNumber_of_isVertexConnected {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) {f : V → ℝ} {c : ℝ} (h1 : ∃ v, f v < c) (h2 : ∃ v, c < f v) :
    k ≤ cutNumber G f c := by
  classical
  by_cases h : ∃ a b, f a < c ∧ c < f b ∧ ¬ G.Adj a b
  · obtain ⟨a, b, ha, hb, hab⟩ := h
    by_contra! hk
    let R : Set (V × V) := {p | G.Adj p.1 p.2 ∧ f p.1 < c ∧ c < f p.2}
    let π : V × V → V := fun p => if p.1 = a then p.2 else p.1
    let T : Set V := {v | f v = c} ∪ π '' R
    have hT : T.encard < k := by
      rw [(toFinite T).encard_eq_coe_toFinset_card, ← ncard_eq_toFinset_card T]
      have h3 : T.ncard ≤ cutNumber G f c :=
        (ncard_union_le _ _).trans (Nat.add_le_add_left (ncard_image_le (toFinite R)) _)
      exact_mod_cast h3.trans_lt hk
    have haT : a ∉ T := by
      rintro (h | ⟨p, hp, h⟩)
      · exact ha.ne h
      · by_cases hpa : p.1 = a
        · simp only [π, hpa, ite_true] at h
          exact lt_asymm ha (h ▸ hp.2.2)
        · simp only [π, hpa, ite_false] at h
    have hbT : b ∉ T := by
      rintro (h | ⟨p, hp, h⟩)
      · exact hb.ne' h
      · by_cases hpa : p.1 = a
        · simp only [π, hpa, ite_true] at h
          exact hab (hpa ▸ h ▸ hp.1)
        · simp only [π, hpa, ite_false] at h
          exact lt_asymm hb (h ▸ hp.2.1)
    have key := mem_or_mem_of_isVertexConnected hG hT (X := {v | f v < c} \ T) ⟨a, ha, haT⟩
      disjoint_sdiff_left (fun x hx y hxy => ?_) b
    · exact key.elim (fun h => lt_asymm hb h.1) hbT
    · by_cases hyT : y ∈ T
      · exact Or.inr hyT
      rcases lt_trichotomy (f y) c with hy | hy | hy
      · exact Or.inl ⟨hy, hyT⟩
      · exact Or.inr (Or.inl hy)
      · have hR : (x, y) ∈ R := ⟨hxy, hx.1, hy⟩
        by_cases hxa : x = a
        · exact absurd (Or.inr ⟨_, hR, by simp [π, hxa]⟩) hyT
        · exact absurd (Or.inr ⟨_, hR, by simp [π, hxa]⟩) hx.2
  · -- all pairs of vertices on different sides are adjacent
    push Not at h
    have h3 : cutNumber G f c = cutNumber ⊤ f c := by
      rw [cutNumber, cutNumber]
      congr 2
      ext p
      exact ⟨fun hp => ⟨hp.1.ne, hp.2⟩, fun hp => ⟨h _ _ hp.2.1 hp.2.2, hp.2⟩⟩
    have h4 : k + 1 ≤ Nat.card V := by
      have := (SimpleGraph.isVertexConnected_iff.1 hG).1
      rw [ENat.card_eq_coe_natCard] at this
      exact_mod_cast this
    have h5 := ncard_lt_add_ncard_gt_add_ncard_eq f c
    have h6 : 1 ≤ {v | f v < c}.ncard :=
      Nat.one_le_iff_ne_zero.2 (ncard_ne_zero_of_mem h1.choose_spec)
    have h7 : 1 ≤ {v | c < f v}.ncard :=
      Nat.one_le_iff_ne_zero.2 (ncard_ne_zero_of_mem h2.choose_spec)
    rw [h3, cutNumber_top]
    nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **Gaps of polytopes with highly connected graphs** (arXiv:2412.12419, Proposition 3.1): let the
graph of `P` be `k`-connected, and let `0 < r < k` such that no face of `P` has exactly `r`
vertices. Then `r` is a gap of `P`. -/
theorem mem_sectionGaps_of_isVertexConnected (hP : IsPolytope P) {k r : ℕ}
    (hG : (graph P).IsVertexConnected k) (hr : 0 < r) (hrk : r < k)
    (hF : ∀ F, IsFace P F → (F.extremePoints ℝ).ncard ≠ r) : r ∈ sectionGaps P := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  refine ⟨hr, ?_, fun h => ?_⟩
  · -- a hyperplane that separates two vertices
    have h4 : 1 < Nat.card (P.extremePoints ℝ) := by
      have := (SimpleGraph.isVertexConnected_iff.1 hG).1
      rw [ENat.card_eq_coe_natCard] at this
      have : k + 1 ≤ Nat.card (P.extremePoints ℝ) := by exact_mod_cast this
      omega
    have := Finite.one_lt_card_iff_nontrivial.1 h4
    obtain ⟨u, v, huv⟩ := exists_pair_ne (P.extremePoints ℝ)
    obtain ⟨l, hl⟩ := geometric_hahn_banach_point_point (Subtype.coe_ne_coe.2 huv)
    obtain ⟨c, hc1, hc2⟩ := exists_between hl
    have h5 := le_cutNumber_of_isVertexConnected hG (f := fun v => l v) ⟨u, hc1⟩ ⟨v, hc2⟩
    have h6 : cutNumber (graph P) (fun v => l v) c ∈ sectionVertexNumbers P :=
      (mem_sectionVertexNumbers_iff' hP).2 ⟨by omega, l.toLinearMap, c, fun h0 => by
        have h7 (x : E) : l x = 0 := LinearMap.congr_fun h0 x
        rw [h7, h7] at hl
        exact lt_irrefl _ hl, rfl⟩
    refine (hrk.le.trans h5).trans (le_csSup ⟨Nat.card (P.extremePoints ℝ) +
      Nat.card (P.extremePoints ℝ × P.extremePoints ℝ), ?_⟩ h6)
    rintro m hm
    obtain ⟨-, l, c, -, rfl⟩ := (mem_sectionVertexNumbers_iff' hP).1 hm
    exact Nat.add_le_add (ncard_le_card _) (ncard_le_card _)
  · obtain ⟨-, l, c, -, h⟩ := (mem_sectionVertexNumbers_iff' hP).1 h
    -- a supporting hyperplane meets `P` in a face
    have key (l : E →ₗ[ℝ] ℝ) (c : ℝ) (h : cutNumber (graph P) (fun v => l v) c = r) :
        ∃ v : P.extremePoints ℝ, c < l v := by
      by_contra! h1
      have h2 : P ⊆ {x | l x ≤ c} := by
        refine hP.convexHull_extremePoints.subset.trans ?_
        exact convexHull_min (fun v hv => h1 ⟨v, hv⟩) (convex_halfSpace_le l.isLinear c)
      refine hF {x ∈ P | l x = c} ?_ ((ncard_extremePoints_section hP l c).trans h)
      have h3 := isFace_setOf_eq_zero (P := P) (functionalSub l.toContinuousLinearMap c)
        fun x hx => by simpa using h2 hx
      simpa [sub_eq_zero] using h3
    obtain ⟨v, hv⟩ := key (-l) (-c) (by simpa using (cutNumber_neg (graph P) _ c).trans h)
    have := le_cutNumber_of_isVertexConnected hG (f := fun v => l v) ⟨v, by simpa using hv⟩
      (key l c h)
    omega

end TopComb.HyperplaneSections
