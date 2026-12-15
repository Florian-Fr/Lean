module

public import EuclideanRips.LinkCycle
public import EuclideanRips.Crossing

/-!
# Rays from a vertex meet an even number of link edges

Section 6 of arXiv:1602.04131. Let `R(X)` be a planar Rips complex at scale `1` that is a
2-dimensional normal pseudomanifold, `v ∈ X`, and let `u ≠ 0` be a direction whose line through
`v` meets no other point of `X`. Each triangle of `R(X)` not containing `v` does not contain `v`
in its convex hull, so the ray from `v` in direction `u` meets an even number of its sides
(`even_card_rayMeets_sides`). Every edge of `R(X)` not containing `v` lies in two triangles, and
in a triangle with `v` exactly when it is an edge of the link of `v`. Counting the pairs (edge met
by the ray, triangle without `v` containing it) twice shows that the ray meets an even number of
edges of the link of `v` (`even_card_linkEdges_rayMeets`).
-/

@[expose] public section

noncomputable section

open Finset
open TopComb.Pseudomanifold (IsNormalPseudomanifold)

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace EuclideanRips

/-- A convex combination of three points at distance less than `1` from `x` is at distance less
than `1` from `x`. -/
theorem dist_combo_lt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x A B C : E}
    (hA : dist A x < 1) (hB : dist B x < 1) (hC : dist C x < 1) {p q r : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (h : p + q + r = 1) : dist (p • A + q • B + r • C) x < 1 := by
  have := (convex_ball x 1).sum_mem (t := Finset.univ) (w := ![p, q, r]) (z := ![A, B, C])
    (fun i _ => by fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, h])
    (fun i _ => by fin_cases i <;> simpa [Metric.mem_ball])
  simpa [Fin.sum_univ_three, Metric.mem_ball] using this

/-- The ray from `v` in direction `u` meets the convex hull of `e`. -/
def RayMeets (v u : E2) (e : Finset E2) : Prop :=
  ∃ s : ℝ, 0 < s ∧ v + s • u ∈ convexHull ℝ (e : Set E2)

theorem mem_segment_sub_iff {v x a b : E2} :
    x ∈ segment ℝ (a - v) (b - v) ↔ v + x ∈ segment ℝ a b := by
  have h := mem_segment_translate ℝ v (x := x) (b := a - v) (c := b - v)
  rwa [add_sub_cancel, add_sub_cancel, Iff.comm] at h

theorem rayMeets_pair {v u a b : E2} :
    RayMeets v u {a, b} ↔ ∃ s : ℝ, 0 < s ∧ s • u ∈ segment ℝ (a - v) (b - v) := by
  simp only [RayMeets, coe_pair, convexHull_pair, mem_segment_sub_iff]

theorem eq_or_eq_of_pair_eq {α : Type*} [DecidableEq α] {x y z w : α}
    (h : ({x, y} : Finset α) = {z, w}) (hzw : z ≠ w) : (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  have hz : z ∈ ({x, y} : Finset α) := h ▸ mem_insert_self _ _
  have hw : w ∈ ({x, y} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at hz hw
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all

variable {X : Finset E2} {v u : E2}

open Classical in
/-- The triangles of `R(X)` not containing `v`. -/
def trianglesOff (X : Finset E2) (v : E2) : Finset (Finset E2) :=
  X.powerset.filter fun t => t ∈ Rips X 1 ∧ t.card = 3 ∧ v ∉ t

open Classical in
/-- The edges of `R(X)` not containing `v` met by the ray from `v` in direction `u`. -/
def edgesMet (X : Finset E2) (v u : E2) : Finset (Finset E2) :=
  X.powerset.filter fun e => e ∈ Rips X 1 ∧ e.card = 2 ∧ v ∉ e ∧ RayMeets v u e

theorem mem_edgesMet {e : Finset E2} :
    e ∈ edgesMet X v u ↔ e ∈ Rips X 1 ∧ e.card = 2 ∧ v ∉ e ∧ RayMeets v u e := by
  classical
  simp only [edgesMet, mem_filter, mem_powerset, and_iff_right_iff_imp]
  exact fun h => h.1.2.1

theorem mem_trianglesOff {t : Finset E2} :
    t ∈ trianglesOff X v ↔ t ∈ Rips X 1 ∧ t.card = 3 ∧ v ∉ t := by
  classical
  simp only [trianglesOff, mem_filter, mem_powerset, and_iff_right_iff_imp]
  exact fun h => h.1.2.1

variable (hX : IsNormalPseudomanifold (Rips X 1) 2) (hv : v ∈ X)
include hX hv

/-- The ray from `v` meets an even number of sides of a triangle of `R(X)` not containing `v`,
if its line meets no other point of `X`. -/
theorem even_card_rayMeets_sides (hu : u ≠ 0) (hgen : ∀ x ∈ X, x ≠ v → cross u (x - v) ≠ 0)
    {t : Finset E2} (ht : t ∈ trianglesOff X v) :
    Even ((edgesMet X v u).filter (· ⊆ t)).card := by
  classical
  obtain ⟨htR, hcard, hvt⟩ := mem_trianglesOff.1 ht
  obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := card_eq_three.1 hcard
  have hR := (mem_Rips_iff one_pos).1 htR
  have hA : A ∈ X := hR.2.1 (by simp)
  have hB : B ∈ X := hR.2.1 (by simp)
  have hC : C ∈ X := hR.2.1 (by simp)
  simp only [mem_insert, mem_singleton, not_or] at hvt
  have hset : (edgesMet X v u).filter (· ⊆ {A, B, C}) =
      ({{A, B}, {B, C}, {C, A}} : Finset (Finset E2)).filter (RayMeets v u) := by
    ext e
    simp only [mem_filter, mem_edgesMet, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨-, he2, -, hM⟩, hsub⟩
      refine ⟨?_, hM⟩
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 he2
      have hx : x ∈ ({A, B, C} : Finset E2) := hsub (by simp)
      have hy : y ∈ ({A, B, C} : Finset E2) := hsub (by simp)
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp_all [pair_comm]
    · rintro ⟨he, hM⟩
      have hsub : e ⊆ {A, B, C} := by
        rcases he with rfl | rfl | rfl <;> intro x <;> simp only [mem_insert, mem_singleton] <;>
          tauto
      refine ⟨⟨mem_Rips_of_subset htR hsub (by rcases he with rfl | rfl | rfl <;> simp), ?_,
        fun h => ?_, hM⟩, hsub⟩
      · rcases he with rfl | rfl | rfl
        · exact card_pair hAB
        · exact card_pair hBC
        · exact card_pair hAC.symm
      · have := hsub h
        simp only [mem_insert, mem_singleton] at this
        tauto
  have hne : ∀ {x y z : E2}, x ≠ y → x ≠ z → ({x, y} : Finset E2) ≠ {y, z} := by
    intro x y z hxy hxz h
    have : x ∈ ({y, z} : Finset E2) := h ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at this
    tauto
  rw [hset, card_filter, sum_insert, sum_insert, sum_singleton, ← add_assoc,
    even_ite_add_ite_add_ite, rayMeets_pair, rayMeets_pair, rayMeets_pair]
  · have hg := fun x (hx : x ∈ X) (hxv : x ≠ v) => hgen x hx hxv
    refine rayMeets_triangle_iff hu (hg A hA (Ne.symm hvt.1)) (hg B hB (Ne.symm hvt.2.1))
      (hg C hC (Ne.symm hvt.2.2)) fun p q r hp hq hr hpqr h => ?_
    have hv' : p • A + q • B + r • C = v := by
      have e : p • A + q • B + r • C - v = p • (A - v) + q • (B - v) + r • (C - v) := by
        conv_lhs => rw [show v = (p + q + r) • v by rw [hpqr, one_smul]]
        simp only [smul_sub, add_smul]
        abel
      rw [h] at e
      exact sub_eq_zero.1 e
    have hd : ∀ x ∈ ({A, B, C} : Finset E2), dist v x < 1 := fun x hx => by
      rw [← hv']
      exact dist_combo_lt_one (hR.2.2 A (by simp) x hx) (hR.2.2 B (by simp) x hx)
        (hR.2.2 C (by simp) x hx) hp hq hr hpqr
    exact not_adjacent_triangle hX hA hB hC hv hAB hAC hBC hvt.1 hvt.2.1 hvt.2.2
      (hR.2.2 A (by simp) B (by simp)) (hR.2.2 B (by simp) C (by simp))
      (hR.2.2 A (by simp) C (by simp)) (hd A (by simp)) (hd B (by simp)) (hd C (by simp))
  · simp only [mem_singleton]
    exact hne hBC hAB.symm
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hne hAB hAC, fun h => hne hAC.symm hBC.symm h.symm⟩

open Classical in
/-- An edge `{a, b}` of `R(X)` not containing `v` lies in two triangles, one of which contains
`v` exactly when `{v, a, b}` is a face. -/
theorem card_trianglesOff_superset_add {a b : E2} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
    (hab' : dist a b < 1) (hva : v ≠ a) (hvb : v ≠ b) :
    ((trianglesOff X v).filter (({a, b} : Finset E2) ⊆ ·)).card +
      (if insert v {a, b} ∈ Rips X 1 then 1 else 0) = 2 := by
  classical
  have hset : (trianglesOff X v).filter (({a, b} : Finset E2) ⊆ ·) =
      ((commonNbrs X a b).erase v).image (fun c => insert c {a, b}) := by
    ext t
    have hinc := Set.ext_iff.1 (incidentFacets_pair ha hb hab hab') t
    simp only [PreAbstractSimplicialComplex.mem_incidentFacets_iff, Set.mem_image, mem_coe]
      at hinc
    simp only [mem_filter, mem_trianglesOff, mem_image, mem_erase]
    constructor
    · rintro ⟨⟨htR, hcard, hvt⟩, hsub⟩
      obtain ⟨c, hc, rfl⟩ := hinc.1 ⟨htR, hsub, hcard⟩
      exact ⟨c, ⟨fun h => hvt (h ▸ mem_insert_self _ _), hc⟩, rfl⟩
    · rintro ⟨c, ⟨hcv, hc⟩, rfl⟩
      obtain ⟨htR, hsub, hcard⟩ := hinc.2 ⟨c, hc, rfl⟩
      refine ⟨⟨htR, hcard, ?_⟩, hsub⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm hcv, hva, hvb⟩
  have hinj : Set.InjOn (fun c => insert c ({a, b} : Finset E2))
      ((commonNbrs X a b).erase v : Set E2) := by
    intro c hc d hd hcd
    simp only [mem_coe, mem_erase, mem_commonNbrs] at hc hd
    have : c ∈ insert d ({a, b} : Finset E2) := by
      simp only at hcd
      rw [← hcd]
      exact mem_insert_self _ _
    simpa [hc.2.2.1, hc.2.2.2.1] using this
  have hiff : insert v {a, b} ∈ Rips X 1 ↔ v ∈ commonNbrs X a b := by
    rw [mem_commonNbrs]
    constructor
    · intro h
      have hR := (mem_Rips_iff one_pos).1 h
      exact ⟨hv, hva, hvb, hR.2.2 v (by simp) a (by simp), hR.2.2 v (by simp) b (by simp)⟩
    · rintro ⟨-, -, -, h1, h2⟩
      exact insert_mem_Rips (pair_mem_Rips_one.2 ⟨ha, hb, hab'⟩) hv (by simp [h1, h2])
  rw [hset, card_image_of_injOn hinj, card_erase_eq_ite, card_commonNbrs hX ha hb hab hab']
  by_cases h : v ∈ commonNbrs X a b
  · simp [h, hiff.2 h]
  · simp [h, mt hiff.1 h]

open Classical in
/-- Section 6 of arXiv:1602.04131: a ray from `v` whose line meets no other point of `X` meets an
even number of edges `{a, b}` of the link of `v`. -/
theorem even_card_linkEdges_rayMeets (hu : u ≠ 0)
    (hgen : ∀ x ∈ X, x ≠ v → cross u (x - v) ≠ 0) :
    Even ((edgesMet X v u).filter fun e => insert v e ∈ Rips X 1).card := by
  have hdc : ∑ t ∈ trianglesOff X v, ((edgesMet X v u).filter (· ⊆ t)).card =
      ∑ e ∈ edgesMet X v u, ((trianglesOff X v).filter (e ⊆ ·)).card := by
    simp only [card_filter]
    exact sum_comm
  have hsum : ∑ e ∈ edgesMet X v u, ((trianglesOff X v).filter (e ⊆ ·)).card +
      ((edgesMet X v u).filter fun e => insert v e ∈ Rips X 1).card =
        2 * (edgesMet X v u).card := by
    rw [card_filter, ← sum_add_distrib, card_eq_sum_ones, mul_sum, mul_one]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨heR, he2, hve, -⟩ := mem_edgesMet.1 he
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he2
    have hR := (mem_Rips_iff one_pos).1 heR
    simp only [mem_insert, mem_singleton, not_or] at hve
    exact card_trianglesOff_superset_add hX hv (hR.2.1 (by simp)) (hR.2.1 (by simp)) hab
      (hR.2.2 a (by simp) b (by simp)) hve.1 hve.2
  have heven : Even (∑ e ∈ edgesMet X v u, ((trianglesOff X v).filter (e ⊆ ·)).card) := by
    rw [← hdc]
    exact even_sum _ fun t ht => even_card_rayMeets_sides hX hv hu hgen ht
  have h2 : Even (2 * (edgesMet X v u).card) := even_two_mul _
  rw [← hsum, Nat.even_add] at h2
  exact h2.1 heven

end EuclideanRips
