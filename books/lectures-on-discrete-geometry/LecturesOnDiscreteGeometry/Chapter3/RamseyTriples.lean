module

public import TopComb.ConvexPosition.ConvexPolygons

/-!
# Chapter 3: The Erdős–Szekeres theorem by Ramsey's theorem for triples

J. Matoušek, *Lectures on Discrete Geometry*, Section 3.1, p. 32 (remark of M. Tarsi).

The points of a set are numbered in an arbitrary way, and a triple `i < j < k` of numbers is colored
according to the turn from `x i` via `x j` to `x k`. The turn is given by the sign of the signed
area `signedArea (x i) (x j) (x k)`, which is positive for a left turn.
-/

public section

open Finset TopComb.Incidences TopComb.ConvexPosition

namespace LecturesOnDiscreteGeometry

/-- **Homogeneous sequences** (p. 32). Let `x 0, …, x (n - 1)` be points in the plane, `n ≥ 3`, such
that all triples `x i, x j, x k` with `i < j < k` make a left turn, or all make a right turn. Then
the points are different and convex independent. -/
theorem page_32_homogeneous {n : ℕ} (hn : 3 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hx : (∀ i j k, i < j → j < k → 0 < signedArea (x i) (x j) (x k)) ∨
      ∀ i j k, i < j → j < k → signedArea (x i) (x j) (x k) < 0) :
    Function.Injective x ∧ ConvexIndependent ℝ x := by
  suffices h : ConvexIndependent ℝ x from ⟨h.injective, h⟩
  rcases hx with hx | hx
  · have hp : IsConvexPolygon x := fun i j k hij hjk => hx i j k hij hjk
    exact hp.convexIndependent hn
  · have hp : IsConvexPolygon fun i => x (Fin.rev i) := by
      intro i j k hij hjk
      have h1 := hx _ _ _ (Fin.rev_lt_rev.2 hjk) (Fin.rev_lt_rev.2 hij)
      rw [signedArea_reverse] at h1
      exact neg_lt_zero.1 h1
    have h1 := (hp.convexIndependent hn).comp_embedding Fin.revPerm.toEmbedding
    simpa [Function.comp_def] using h1

/-- **The Erdős–Szekeres theorem by Ramsey's theorem for triples** (p. 32, the proof of Tarsi). Let
`N` be a number as in Ramsey's theorem for triples and two colors: every coloring of the
three-element subsets of an `N`-element set has a set of `max k 3` elements all of whose
three-element subsets have the same color. Then every set of `N` points in general position in the
plane contains a convex independent set of `k` points. Such numbers `N` exist by
`page_29_ramsey`. -/
theorem page_32_ramsey_triples {k N : ℕ}
    (hN : ∀ c : {T : Finset (Fin N) // #T = 3} → Fin 2, ∃ Y : Finset (Fin N), #Y = max k 3 ∧
      ∃ i : Fin 2, ∀ T : {T : Finset (Fin N) // #T = 3}, T.1 ⊆ Y → c T = i)
    {X : Finset (EuclideanSpace ℝ (Fin 2))}
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (h : #X = N) :
    ∃ Y ⊆ X, #Y = k ∧ ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin 2)) := by
  classical
  -- the points are numbered in an arbitrary way
  let e : Fin N ↪ EuclideanSpace ℝ (Fin 2) :=
    (X.equivFinOfCardEq h).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have heX (i) : e i ∈ X := ((X.equivFinOfCardEq h).symm i).2
  -- the left turns have the first color
  obtain ⟨Y, hY, c, hc⟩ := hN fun T => if 0 < signedArea (e (T.1.orderEmbOfFin T.2 0))
    (e (T.1.orderEmbOfFin T.2 1)) (e (T.1.orderEmbOfFin T.2 2)) then 0 else 1
  let f := Y.orderEmbOfFin hY
  have hturn : ∀ i j r, i < j → j < r →
      (if 0 < signedArea (e (f i)) (e (f j)) (e (f r)) then (0 : Fin 2) else 1) = c := by
    intro i j r hij hjr
    have hfij := f.strictMono hij
    have hfjr := f.strictMono hjr
    have hT : #({f i, f j, f r} : Finset (Fin N)) = 3 :=
      card_eq_three.2 ⟨_, _, _, hfij.ne, (hfij.trans hfjr).ne, hfjr.ne, rfl⟩
    have hmono : StrictMono ![f i, f j, f r] := by
      rw [Fin.strictMono_iff_lt_succ]
      intro a
      fin_cases a
      · exact hfij
      · exact hfjr
    have h1 : ![f i, f j, f r] = ({f i, f j, f r} : Finset (Fin N)).orderEmbOfFin hT :=
      orderEmbOfFin_unique hT (fun a => by fin_cases a <;> simp) hmono
    have h2 := hc ⟨{f i, f j, f r}, hT⟩ (by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> exact orderEmbOfFin_mem _ _ _)
    rw [← h1] at h2
    exact h2
  obtain ⟨hinj, hind⟩ := page_32_homogeneous (n := max k 3) (le_max_right _ _)
    (x := fun i => e (f i)) (by
      by_cases hc0 : c = 0
      · refine Or.inl fun i j r hij hjr => ?_
        by_contra h1
        have h2 := hturn i j r hij hjr
        rw [ite_eq_right h1, hc0] at h2
        exact one_ne_zero h2
      · refine Or.inr fun i j r hij hjr => ?_
        have h2 : ¬ 0 < signedArea (e (f i)) (e (f j)) (e (f r)) := fun h1 => hc0 (by
          rw [← hturn i j r hij hjr, ite_eq_left h1])
        have hij' : e (f i) ≠ e (f j) := fun h => hij.ne (f.injective (e.injective h))
        have hir' : e (f i) ≠ e (f r) := fun h =>
          (hij.trans hjr).ne (f.injective (e.injective h))
        have hjr' : e (f j) ≠ e (f r) := fun h => hjr.ne (f.injective (e.injective h))
        exact lt_of_le_of_ne (not_lt.1 h2) (signedArea_ne_zero hij'
          (hX _ (heX _) _ (heX _) _ (heX _) hij' hir' hjr')))
  -- `k` of the points
  let g : Fin k ↪ Fin (max k 3) := Fin.castLEEmb (le_max_left _ _)
  refine ⟨univ.image fun i => e (f (g i)), image_subset_iff.2 fun i _ => heX _, ?_, ?_⟩
  · rw [card_image_of_injective univ (f := fun i => e (f (g i))) (hinj.comp g.injective),
      card_univ, Fintype.card_fin]
  · have h1 := (hind.comp_embedding g).range
    refine h1.mono fun z hz => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hz)
    exact ⟨i, rfl⟩

end LecturesOnDiscreteGeometry
