module

public import TopComb.ConvexPosition.Holes
public import TopComb.ConvexPosition.InnerPoints
import TopComb.ConvexPosition.OpenCups

/-!
# Large holes in almost convex sets

A finite set `X` of points in the plane is `k`-almost convex if no triangle with vertices in `X` has
more than `k` points of `X` in its interior. Every sufficiently large `k`-almost convex set without
three points on a line contains an `m`-hole, that is, the vertices of a convex polygon with `m`
vertices that contains no other point of `X`.

More generally, let `t` be a vertex of the convex hull of `X` and `P ⊆ X` a sufficiently large set
of other points such that no triangle formed by `t` and two points of `P` contains more than `k`
points of `X` in its interior. Then `X` has an `m`-hole that contains `t`. If the points are
described by their direction from `t` and the inverse of their distance from a line through `t`,
then this is the statement on cups without points above them in
`TopComb.ConvexPosition.exists_open_cup`.

## Main results

* `TopComb.ConvexPosition.IsAlmostConvex`: `k`-almost convex sets.
* `TopComb.ConvexPosition.exists_isHole_of_innerCount_le`: holes at a vertex of the convex hull.
* `TopComb.ConvexPosition.IsAlmostConvex.exists_isHole`: **the theorem of Károlyi, Pach and Tóth
  (`k = 1`) and of Valtr (every `k`)**.

## References

* Gy. Károlyi, J. Pach, G. Tóth, *A modular version of the Erdős–Szekeres theorem*, Studia Sci.
  Math. Hungar. 38 (2001), 245–259.
* P. Valtr, *A sufficient condition for the existence of large empty convex polygons*, Discrete
  Comput. Geom. 28 (2002), 671–682.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.2.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Incidences

namespace TopComb.ConvexPosition

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A finite set `X` of points in the plane is **`k`-almost convex** if no triangle with vertices in
`X` contains more than `k` points of `X` in its interior. -/
def IsAlmostConvex (k : ℕ) (X : Finset ℝ²) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, {w | w ∈ X ∧ w ∈ interior (convexHull ℝ {x, y, z})}.ncard ≤ k

theorem IsAlmostConvex.mono {k l : ℕ} {X : Finset ℝ²} (h : IsAlmostConvex k X) (hkl : k ≤ l) :
    IsAlmostConvex l X :=
  fun x hx y hy z hz => (h x hx y hy z hz).trans hkl

/-- **Holes at a vertex of the convex hull.** For all `n` and `m` there is a number `N` with the
following property. Let `X` be a finite set of points in the plane, no three on a line, and let all
points of `X` other than `t ∈ X` lie strictly on one side of a line through `t`. Let `P` be a set of
at least `N` other points of `X` such that every triangle formed by `t` and two points of `P` has at
most `n` inner points. Then `X` has a hole that consists of `t` and `m + 1` further points. -/
theorem exists_isHole_of_innerCount_le (n m : ℕ) [DecidableEq ℝ²] :
    ∃ N : ℕ, ∀ (X P : Finset ℝ²) (t : ℝ²) (a b : ℝ),
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) →
      t ∈ X → (∀ x ∈ X, x ≠ t → 0 < a * (x 0 - t 0) + b * (x 1 - t 1)) →
      P ⊆ X → t ∉ P → N ≤ #P → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → innerCount X {t, x, y} ≤ n) →
      ∃ Y ⊆ X, t ∈ Y ∧ #Y = m + 2 ∧ IsHole (X : Set ℝ²) Y := by
  classical
  obtain ⟨N, hN⟩ := exists_open_cup n (m + 1)
  refine ⟨N, fun X P t a b hX ht h hPX htP hPN hn => ?_⟩
  -- the points as a function of their direction
  have hinj := injOn_direction ht hX h
  have hXt : ((X.erase t : Finset ℝ²) : Set ℝ²) = {x | x ∈ X ∧ x ≠ t} := by
    ext x
    simp [and_comm]
  rw [← hXt] at hinj
  let e : ℝ → ℝ² := Function.invFunOn (direction a b t) (X.erase t : Finset ℝ²)
  have he {x} (hx : x ∈ X.erase t) : e (direction a b t x) = x := hinj.leftInvOn_invFunOn hx
  let g : ℝ → ℝ := fun s => (a * (e s 0 - t 0) + b * (e s 1 - t 1))⁻¹
  have hg {x} (hx : x ∈ X.erase t) :
      g (direction a b t x) = (a * (x 0 - t 0) + b * (x 1 - t 1))⁻¹ := by
    simp only [g, he hx]
  have hpos {x} (hx : x ∈ X.erase t) := h x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
  have hlt {x y} (hx : x ∈ X.erase t) (hy : y ∈ X.erase t) := direction_lt_iff (hpos hx) (hpos hy)
  have hleft {x y z} (hx : x ∈ X.erase t) (hy : y ∈ X.erase t) (hz : z ∈ X.erase t) :=
    isLeftTurn_direction_iff (hpos hx) (hpos hy) (hpos hz) (hg hx) (hg hy) (hg hz)
  have hright {x y z} (hx : x ∈ X.erase t) (hy : y ∈ X.erase t) (hz : z ∈ X.erase t) :=
    isLeftTurn_neg_direction_iff (hpos hx) (hpos hy) (hpos hz) (hg hx) (hg hy) (hg hz)
  have hmem {s : ℝ} (hs : s ∈ (X.erase t).image (direction a b t)) :
      e s ∈ X.erase t ∧ direction a b t (e s) = s := by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hs
    rw [he hx]
    exact ⟨hx, rfl⟩
  have hPt : P ⊆ X.erase t := fun x hx => mem_erase.2 ⟨fun h => htP (h ▸ hx), hPX hx⟩
  -- the inner points of a triangle at `t` are the points above a chord
  have hsum (x y z : ℝ²) : signedArea t x z + signedArea x y z + signedArea y t z =
      signedArea t x y := by
    unfold signedArea
    ring
  obtain ⟨T, hTP, hTN⟩ := exists_subset_card_eq hPN
  have hTS : #(T.image (direction a b t)) = N := by
    rw [card_image_of_injOn (hinj.mono (coe_subset.2 (hTP.trans hPt))), hTN]
  obtain ⟨q, hq, hqS, hqo⟩ := hN g ((X.erase t).image (direction a b t))
    (by
      simp only [mem_image, forall_exists_index, and_imp]
      rintro _ x hx rfl _ y hy rfl _ z hz rfl hxy hyz h0
      have h1 : x ≠ y := fun h0 => hxy.ne (by rw [h0])
      have h2 : y ≠ z := fun h0 => hyz.ne (by rw [h0])
      have h3 : x ≠ z := fun h0 => (hxy.trans hyz).ne (by rw [h0])
      rcases (signedArea_ne_zero h1 (hX x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) z
        (mem_of_mem_erase hz) h1 h3 h2)).lt_or_gt with h4 | h4
      · have h5 := (hright hx hy hz).2 h4
        unfold IsLeftTurn at h5
        linarith
      · exact ((hleft hx hy hz).2 h4).ne h0)
    ((T.image (direction a b t)).orderEmbOfFin hTS) (OrderEmbedding.strictMono _)
    (fun i => image_subset_image (hTP.trans hPt) (orderEmbOfFin_mem _ hTS i))
    (fun i j hij => by
      obtain ⟨x, hx, hxi⟩ := mem_image.1 (orderEmbOfFin_mem _ hTS i)
      obtain ⟨y, hy, hyj⟩ := mem_image.1 (orderEmbOfFin_mem _ hTS j)
      have hxy := ((T.image (direction a b t)).orderEmbOfFin hTS).strictMono hij
      rw [← hxi, ← hyj] at hxy ⊢
      have hx' := hPt (hTP hx)
      have hy' := hPt (hTP hy)
      refine le_trans ?_ (hn x (hTP hx) y (hTP hy) fun h0 => hxy.ne (by rw [h0]))
      rw [innerCount_eq, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn e (fun s hs => ?_) (fun s hs s' hs' hss => ?_)
        (finite_toSet _)
      · obtain ⟨hs, h1, h2, h3⟩ := hs
        obtain ⟨hz, hzs⟩ := hmem hs
        rw [← hzs] at h1 h2 h3
        have a1 := (hlt hx' hz).1 h1
        have a2 := (hlt hz hy').1 h2
        have a3 := (hright hx' hz hy').1 h3
        rw [signedArea_swap_right] at a3
        rw [signedArea_rotate y] at a2
        refine mem_coe.2 (mem_filter.2 ⟨mem_of_mem_erase hz, ?_, ?_⟩)
        · rw [coe_insert, coe_insert, coe_singleton]
          refine mem_convexHull_of_signedArea ?_ a1.le (by linarith) a2.le
          linarith [hsum x y (e s)]
        · simp only [mem_coe, mem_insert, mem_singleton, not_or]
          refine ⟨ne_of_mem_erase hz, fun h0 => ?_, fun h0 => ?_⟩
          · rw [h0] at h1
            exact h1.false
          · rw [h0] at h2
            exact h2.false
      · rw [← (hmem hs.1).2, ← (hmem hs'.1).2, hss])
  -- the vertices of the hole
  have hQ (i) := (hmem (hqS i)).1
  have hQd (i) := (hmem (hqS i)).2
  have hQt {i j} (hij : i < j) : 0 < signedArea t (e (q i)) (e (q j)) := by
    rw [← hlt (hQ i) (hQ j), hQd, hQd]
    exact hq hij
  have hp : IsConvexPolygon (Fin.cons t (e ∘ q) : Fin (m + 2) → ℝ²) := by
    intro i j k hij hjk
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hjk)
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
    have hjk := Fin.succ_lt_succ_iff.1 hjk
    refine Fin.cases (fun _ => ?_) (fun i hij => ?_) i hij
    · simpa using hQt hjk
    have hij := Fin.succ_lt_succ_iff.1 hij
    simp only [Fin.cons_succ, Function.comp]
    rw [← hleft (hQ i) (hQ j) (hQ k), hQd, hQd, hQd]
    exact hqo i k (hij.trans hjk) _ (hqS j) (hq hij) (hq hjk)
  have hpX (i) : (Fin.cons t (e ∘ q) : Fin (m + 2) → ℝ²) i ∈ X := by
    refine Fin.cases ht (fun i => ?_) i
    exact mem_of_mem_erase (hQ i)
  have hzero : innerCount X (univ.image (Fin.cons t (e ∘ q) : Fin (m + 2) → ℝ²)) = 0 := by
    rw [innerCount_eq_sum hX hp hpX, sum_eq_zero_iff]
    intro i _
    simp only [Fin.cons_zero, Fin.cons_succ, Function.comp]
    rw [innerCount_eq_zero_iff]
    intro z hz hzT
    by_contra hzY
    simp only [mem_insert, mem_singleton, not_or] at hzY
    rw [coe_insert, coe_insert, coe_singleton] at hzT
    have hlti : i.castSucc < i.succ := Fin.castSucc_lt_succ
    obtain ⟨a1, a2, a3⟩ := signedArea_pos_of_mem_convexHull hX ht (mem_of_mem_erase (hQ _))
      (mem_of_mem_erase (hQ _)) hz (hQt hlti) hzY.1 hzY.2.1 hzY.2.2 hzT
    have hz' : z ∈ X.erase t := mem_erase.2 ⟨hzY.1, hz⟩
    have b1 := (hlt (hQ _) hz').2 a1
    rw [← signedArea_rotate] at a3
    have b2 := (hlt hz' (hQ _)).2 a3
    have b3 := hqo _ _ hlti _ (mem_image_of_mem _ hz') (by rwa [hQd] at b1) (by rwa [hQd] at b2)
    rw [← hQd i.castSucc, ← hQd i.succ, hleft (hQ _) hz' (hQ _), signedArea_swap_right] at b3
    linarith
  refine ⟨_, image_subset_iff.2 fun i _ => hpX i, mem_image.2 ⟨0, mem_univ _, rfl⟩, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h1 : univ.image (Fin.cons t (e ∘ q) : Fin 2 → ℝ²) = {t, e (q 0)} := by
        ext x
        simp [Fin.exists_fin_two, eq_comm]
      rw [h1, card_pair (ne_of_mem_erase (hQ 0)).symm]
    · exact hp.card_image (by omega)
  · have h1 : ConvexIndependent ℝ
        ((↑) : univ.image (Fin.cons t (e ∘ q) : Fin (m + 2) → ℝ²) → ℝ²) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact convexIndependent_of_card_le_two (card_image_le.trans (by simp))
      · exact hp.convexIndependent_image (by omega)
    exact .of_forall_mem (coe_subset.2 (image_subset_iff.2 fun i _ => hpX i)) h1
      (innerCount_eq_zero_iff.1 hzero)

/-- **Large holes in almost convex sets** (Gy. Károlyi, J. Pach, G. Tóth, *A modular version of the
Erdős–Szekeres theorem*, 2001, for `k = 1`; P. Valtr, *A sufficient condition for the existence of
large empty convex polygons*, 2002). For all `k` and `m` every sufficiently large finite `k`-almost
convex set in the plane, no three points on a line, has an `m`-hole. J. Matoušek, *Lectures on
Discrete Geometry*, Section 3.2. -/
theorem IsAlmostConvex.exists_isHole (k m : ℕ) :
    ∃ N : ℕ, ∀ X : Finset ℝ², N ≤ #X →
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) →
      IsAlmostConvex k X → ∃ Y ⊆ X, #Y = m ∧ IsHole (X : Set ℝ²) Y := by
  classical
  obtain ⟨N, hN⟩ := exists_isHole_of_innerCount_le k m
  refine ⟨N + 1, fun X hXN hX hk => ?_⟩
  obtain ⟨t, ht, a, b, h⟩ := exists_forall_pos (card_pos.1 (by omega : 0 < #X))
  obtain ⟨Y, hYX, -, hYc, hY⟩ := hN X (X.erase t) t a b hX ht h (erase_subset _ _)
    (notMem_erase _ _) (by rw [card_erase_of_mem ht]; omega) fun x hx y hy _ => by
      have hx := mem_of_mem_erase hx
      have hy := mem_of_mem_erase hy
      refine le_trans ?_ (hk t ht x hx y hy)
      rw [innerCount_eq, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun z hz => ?_) (X.finite_toSet.subset fun z hz => hz.1)
      obtain ⟨hz, hz', hz''⟩ := mem_filter.1 (mem_coe.1 hz)
      have h1 := mem_interior_of_mem_convexHull (Y := {t, x, y}) hX
        (by simp [insert_subset_iff, ht, hx, hy]) hz hz'' hz'
      rw [coe_insert, coe_insert, coe_singleton] at h1
      exact ⟨hz, h1⟩
  obtain ⟨Z, hZ, hZm⟩ := exists_subset_card_eq (by omega : m ≤ #Y)
  exact ⟨Z, hZ.trans hYX, hZm, hY.mono (coe_subset.2 hZ)⟩

end TopComb.ConvexPosition
