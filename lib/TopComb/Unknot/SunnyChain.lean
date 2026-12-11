module

public import TopComb.Unknot.WedgeLemma

@[expose] public section

/-!
# Sunny chains: the step-by-step form of a linear sunny collapse sequence

`TopComb.IsSunnySeq` is indexed: it fixes the length `N` and the dependent
family of simplices `c k` in advance. Lemma 23 builds its collapse stage by stage, each stage a
concatenation of many sub-collapses, so it is easier to produce a chain of single steps.

* `TopComb.LinStep Y Y'`: `Y = Y' ∪ conv c` with `conv c` a non-vertical simplex, and
  `conv c ∩ Y'` is exactly the union of the facets of `conv c` through `c 0` (the step, facets
  and cell fields of `IsSunnySeq`).
* `TopComb.SunnyRemoval Y Y'`: no removed point lies strictly below a point of `Y`.
* `TopComb.SunnyStep Q Y Y'`: both, and `Y'` is a finite union of non-vertical simplices over `Q`.
* `TopComb.SunnyChain Q`: the reflexive–transitive closure of `SunnyStep Q`.

## Main results

* `TopComb.LinStep.union_right`: a step stays a step after adding a set meeting `Y` only in `Y'`.
* `TopComb.SunnyChain.exists_isSunnySeq`: a chain is a linear sunny collapse sequence.
* `TopComb.collapses_column_of_sunnyChain`: **Lemma 20 from a sunny chain** (`collapses_column`
  with a chain as input).
-/

noncomputable section

open Set

namespace TopComb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **One linear collapse step** `Y ↘ Y'`: `Y = Y' ∪ conv c`, where `conv c`
is a non-vertical simplex of dimension `d + 1`, its facets through `c 0` lie in `Y'`, and no
other point of `conv c` does. -/
def LinStep (Y Y' : Set (F × ℝ)) : Prop :=
  ∃ (d : ℕ) (c : Fin (d + 2) → F × ℝ), Y = Y' ∪ convexHull ℝ (range c) ∧
    AffineIndependent ℝ (fun i => (c i).1) ∧
    (∀ w ∈ modelSimplex (d + 1), (∃ l : Fin (d + 1), w l.succ = 0) →
      simplexBaryMap c w ∈ Y') ∧
    (∀ w ∈ modelSimplex (d + 1), simplexBaryMap c w ∈ Y' → ∃ l : Fin (d + 1), w l.succ = 0)

/-- **Sunniness of a removal** `Y ↘ Y'`: no removed point lies strictly below a point of `Y`. -/
def SunnyRemoval (Y Y' : Set (F × ℝ)) : Prop :=
  ∀ q ∈ Y, q ∉ Y' → ∀ p ∈ Y, p.1 = q.1 → p.2 ≤ q.2

/-- **One sunny step** over `Q`: a linear step, sunny, ending in a finite union of non-vertical
simplices over `Q`. -/
def SunnyStep (Q : Set F) (Y Y' : Set (F × ℝ)) : Prop :=
  LinStep Y Y' ∧ SunnyRemoval Y Y' ∧ IsNonverticalPoly Q Y'

/-- **A sunny chain** `Y ↘ … ↘ Y'` over `Q`. -/
def SunnyChain (Q : Set F) : Set (F × ℝ) → Set (F × ℝ) → Prop :=
  Relation.ReflTransGen (SunnyStep Q)

theorem LinStep.subset {Y Y' : Set (F × ℝ)} (h : LinStep Y Y') : Y' ⊆ Y := by
  obtain ⟨d, c, rfl, -⟩ := h
  exact subset_union_left

theorem LinStep.simplex_subset {Y Y' : Set (F × ℝ)} (h : LinStep Y Y') :
    ∃ (d : ℕ) (c : Fin (d + 2) → F × ℝ), convexHull ℝ (range c) ⊆ Y := by
  obtain ⟨d, c, rfl, -⟩ := h
  exact ⟨d, c, subset_union_right⟩

/-- Adding a set `W` that meets `Y` only inside `Y'` preserves a linear step. -/
theorem LinStep.union_right {Y Y' W : Set (F × ℝ)} (h : LinStep Y Y') (hW : W ∩ Y ⊆ Y') :
    LinStep (Y ∪ W) (Y' ∪ W) := by
  obtain ⟨d, c, rfl, hind, hfac, hcell⟩ := h
  refine ⟨d, c, by rw [union_right_comm], hind, fun w hw hl => Or.inl (hfac w hw hl),
    fun w hw hmem => ?_⟩
  rcases hmem with hmem | hmem
  · exact hcell w hw hmem
  · refine hcell w hw (hW ⟨hmem, Or.inr ?_⟩)
    rw [← simplexBaryMap_image_modelSimplex]
    exact ⟨w, hw, rfl⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Sunniness of a removal after adding a set `W` that lies nowhere strictly above a removed
point. -/
theorem SunnyRemoval.union_right {Y Y' W : Set (F × ℝ)} (h : SunnyRemoval Y Y')
    (hW : ∀ q ∈ Y, q ∉ Y' → ∀ p ∈ W, p.1 = q.1 → p.2 ≤ q.2) :
    SunnyRemoval (Y ∪ W) (Y' ∪ W) := by
  rintro q (hq | hq) hq' p hp hpq
  · rcases hp with hp | hp
    · exact h q hq (fun h' => hq' (Or.inl h')) p hp hpq
    · exact hW q hq (fun h' => hq' (Or.inl h')) p hp hpq
  · exact absurd (Or.inr hq) hq'

namespace SunnyChain

variable {Q : Set F}

theorem subset {Y Y' : Set (F × ℝ)} (h : SunnyChain Q Y Y') : Y' ⊆ Y := by
  induction h with
  | refl => exact subset_rfl
  | tail _ h ih => exact h.1.subset.trans ih

theorem trans {Y Y' Y'' : Set (F × ℝ)} (h : SunnyChain Q Y Y') (h' : SunnyChain Q Y' Y'') :
    SunnyChain Q Y Y'' :=
  Relation.ReflTransGen.trans h h'

theorem single {Y Y' : Set (F × ℝ)} (h : SunnyStep Q Y Y') : SunnyChain Q Y Y' :=
  Relation.ReflTransGen.single h

/-- **A sunny chain is a linear sunny collapse sequence**, through finite unions of
non-vertical simplices (after the first set). -/
theorem exists_isSunnySeq {X Y : Set (F × ℝ)} (h : SunnyChain Q X Y) :
    ∃ (N : ℕ) (Ys : ℕ → Set (F × ℝ)) (dim : ℕ → ℕ) (c : ∀ k, Fin (dim k + 2) → F × ℝ),
      IsSunnySeq N Ys dim c ∧ Ys 0 = X ∧ Ys N = Y ∧
        ∀ k ≤ N, 0 < k → IsNonverticalPoly Q (Ys k) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨0, fun _ => Y, fun _ => 0, fun _ _ => 0,
      ⟨fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _),
        fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _),
        fun k hk => absurd hk (Nat.not_lt_zero _)⟩, rfl, rfl, fun k hk hpos => by omega⟩
  | @head X X' hstep _ ih =>
    obtain ⟨N, Ys, dim, c, hseq, h0, hN, hpoly⟩ := ih
    obtain ⟨⟨d, c₀, hX, hind, hfac, hcell⟩, hsunny, hX'⟩ := hstep
    let Ys' : ℕ → Set (F × ℝ) := fun k => Nat.casesOn k X Ys
    let dim' : ℕ → ℕ := fun k => Nat.casesOn k d dim
    let c' : ∀ k, Fin (dim' k + 2) → F × ℝ := fun k =>
      match k with
      | 0 => c₀
      | k + 1 => c k
    refine ⟨N + 1, Ys', dim', c', ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, hN, ?_⟩
    · rintro (_ | k) hk
      · simpa [Ys', c', h0] using hX
      · exact hseq.step k (by omega)
    · rintro (_ | k) hk
      · exact hind
      · exact hseq.nonvertical k (by omega)
    · rintro (_ | k) hk
      · intro w hw hl
        simpa [Ys', h0] using hfac w hw hl
      · exact hseq.facets k (by omega)
    · rintro (_ | k) hk
      · intro q hq hq' p hp hpq
        exact hsunny q hq (by simpa [Ys', h0] using hq') p hp hpq
      · exact hseq.sunny k (by omega)
    · rintro (_ | k) hk
      · intro w hw hmem
        exact hcell w hw (by simpa [Ys', h0] using hmem)
      · exact hseq.cell k (by omega)
    · rintro (_ | k) hk hpos
      · omega
      · rcases k with _ | k
        · simpa [Ys', h0] using hX'
        · exact hpoly (k + 1) (by omega) (by omega)

end SunnyChain

/-- **Zeeman's Lemma 20 from a sunny chain.** Let `Q = conv e` be a simplex and
`P = Q × [lo, top]`. If `X ⊆ P` lies strictly above the base, is a finite union of non-vertical
simplices over `Q`, and has a sunny chain to a point, then `P ↘ X`. -/
theorem collapses_column_of_sunnyChain [FiniteDimensional ℝ F] {n : ℕ} {e : Fin (n + 1) → F}
    (he : AffineIndependent ℝ e) {lo top : ℝ} {X : Set (F × ℝ)}
    (hXlo : ∀ q ∈ X, lo < q.2) (hXtop : ∀ q ∈ X, q.2 ≤ top)
    (hX : IsNonverticalPoly (convexHull ℝ (range e)) X) {pt : F × ℝ}
    (h : SunnyChain (convexHull ℝ (range e)) X {pt}) :
    Collapses {q | q.1 ∈ convexHull ℝ (range e) ∧ lo ≤ q.2 ∧ q.2 ≤ top} X := by
  obtain ⟨N, Ys, dim, c, hseq, h0, hN, hpoly⟩ := h.exists_isSunnySeq
  refine collapses_column he hXlo hXtop hseq h0 hN fun k hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rwa [h0]
  · exact hpoly k hk hpos

end TopComb
