module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.DenselyOrdered
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# The theorem of Erdős and Szekeres on points in convex position

* `TopComb.Incidences.exists_mono_or_mono`: **cups and caps**, combinatorial form. Let `T` and `T'`
  be two properties of triples `x < y < z` in a linear order that are transitive
  (`TopComb.Incidences.TripleTransitive`), and let every triple of a finite set `X` have one of
  them. If `X` has more than `C(a + b, a)` elements, then `X` contains `a + 2` elements all of whose
  triples have the property `T`, or `b + 2` elements all of whose triples have the property `T'`.
* `TopComb.Incidences.exists_cup_or_cap`: for a function `h` on a set `X` of more than `C(a + b, a)`
  real numbers, such that no three points of the graph are collinear, the graph contains `a + 2`
  points on a strictly convex or `b + 2` points on a strictly concave curve.
* `TopComb.Incidences.erdos_szekeres`: **the theorem of P. Erdős and G. Szekeres**: among
  `C(2 n - 4, n - 2) + 1` points in the plane, no three on a line, there are `n` points in convex
  position.

## References

* P. Erdős, G. Szekeres, *A combinatorial problem in geometry*, Compositio Math. 2 (1935), 463–470.
-/

noncomputable section

open Finset

namespace TopComb.Incidences

/-! ### Transitive properties of triples -/

section Triples

variable {α : Type*} [LinearOrder α]

/-- A property `T` of triples `x < y < z` is *transitive* if it holds for `w < x < z` and for
`w < y < z` whenever it holds for the triples of consecutive elements of `w < x < y < z`. -/
def TripleTransitive (T : α → α → α → Prop) : Prop :=
  ∀ w x y z, w < x → x < y → y < z → T w x y → T x y z → T w x z ∧ T w y z

/-- All triples `x < y < z` of elements of `S` have the property `T`. -/
def TripleMono (T : α → α → α → Prop) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → T x y z

theorem tripleMono_of_card_le_two (T : α → α → α → Prop) {S : Finset α} (h : #S ≤ 2) :
    TripleMono T S := fun x hx y hy z hz hxy hyz => by
  have h1 : #({x, y, z} : Finset α) = 3 :=
    card_eq_three.2 ⟨x, y, z, hxy.ne, (hxy.trans hyz).ne, hyz.ne, rfl⟩
  have h2 : ({x, y, z} : Finset α) ⊆ S := by
    simp [insert_subset_iff, hx, hy, hz]
  have := card_le_card h2
  omega

/-- Extension of a set by a larger element. -/
theorem TripleMono.insert_max {T : α → α → α → Prop} (hT : TripleTransitive T) {S : Finset α}
    (hS : TripleMono T S) {p q r : α} (hp : p ∈ S) (hq : q ∈ S) (hpm : ∀ x ∈ S, x ≤ p)
    (hqp : q < p) (hqm : ∀ x ∈ S, x < p → x ≤ q) (hpr : p < r) (h : T q p r) :
    TripleMono T (insert r S) := by
  have h1 (x) (hx : x ∈ S) (hxp : x < p) : T x p r := by
    rcases (hqm x hx hxp).eq_or_lt with rfl | hxq
    · exact h
    · exact (hT x q p r hxq hqp hpr (hS x hx q hq p hp hxq hqp) h).2
  have h2 (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hxy : x < y) : T x y r := by
    rcases (hpm y hy).eq_or_lt with rfl | hyp
    · exact h1 x hx hxy
    · exact (hT x y p r hxy hyp hpr (hS x hx y hy p hp hxy hyp) (h1 y hy hyp)).1
  intro x hx y hy z hz hxy hyz
  have hlt {x y : α} (hx : x ∈ insert r S) (hy : y ∈ insert r S) (hxy : x < y) : x ∈ S := by
    rcases mem_insert.1 hx with rfl | hx
    · rcases mem_insert.1 hy with rfl | hy
      · exact (lt_irrefl _ hxy).elim
      · exact absurd (hxy.trans_le (hpm y hy)) hpr.not_gt
    · exact hx
  have hx' := hlt hx hy hxy
  have hy' := hlt hy hz hyz
  rcases mem_insert.1 hz with rfl | hz
  · exact h2 x hx' y hy' hxy
  · exact hS x hx' y hy' z hz hxy hyz

/-- Extension of a set by a smaller element. -/
theorem TripleMono.insert_min {T : α → α → α → Prop} (hT : TripleTransitive T) {S : Finset α}
    (hS : TripleMono T S) {p q r : α} (hp : p ∈ S) (hr : r ∈ S) (hpm : ∀ x ∈ S, p ≤ x)
    (hpr : p < r) (hrm : ∀ x ∈ S, p < x → r ≤ x) (hqp : q < p) (h : T q p r) :
    TripleMono T (insert q S) := by
  have h1 (x) (hx : x ∈ S) (hpx : p < x) : T q p x := by
    rcases (hrm x hx hpx).eq_or_lt with rfl | hrx
    · exact h
    · exact (hT q p r x hqp hpr hrx h (hS p hp r hr x hx hpr hrx)).1
  have h2 (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hxy : x < y) : T q x y := by
    rcases (hpm x hx).eq_or_lt with rfl | hpx
    · exact h1 y hy hxy
    · exact (hT q p x y hqp hpx hxy (h1 x hx hpx) (hS p hp x hx y hy hpx hxy)).2
  intro x hx y hy z hz hxy hyz
  have hlt {x y : α} (hx : x ∈ insert q S) (hy : y ∈ insert q S) (hxy : x < y) : y ∈ S := by
    rcases mem_insert.1 hy with rfl | hy
    · rcases mem_insert.1 hx with rfl | hx
      · exact (lt_irrefl _ hxy).elim
      · exact absurd ((hpm x hx).trans_lt hxy) hqp.not_gt
    · exact hy
  have hy' := hlt hx hy hxy
  have hz' := hlt hy hz hyz
  rcases mem_insert.1 hx with rfl | hx
  · exact h2 y hy' z hz' hyz
  · exact hS x hx y hy' z hz' hxy hyz

/-- **Cups and caps** (P. Erdős, G. Szekeres, *A combinatorial problem in geometry*, 1935),
combinatorial form. Let `T` and `T'` be transitive properties of triples such that every triple
`x < y < z` in `X` has one of them. If `X` has more than `C(a + b, a)` elements, then there are
`a + 2` elements of `X` all of whose triples have the property `T`, or `b + 2` elements of `X` all
of whose triples have the property `T'`. -/
theorem exists_mono_or_mono {T T' : α → α → α → Prop} (hT : TripleTransitive T)
    (hT' : TripleTransitive T') (a b : ℕ) (X : Finset α)
    (h : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x < y → y < z → T x y z ∨ T' x y z)
    (hX : (a + b).choose a < #X) :
    (∃ S ⊆ X, #S = a + 2 ∧ TripleMono T S) ∨ ∃ S ⊆ X, #S = b + 2 ∧ TripleMono T' S := by
  induction a generalizing b X with
  | zero =>
    left
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (n := 2) (s := X) (by
      simp at hX
      omega)
    exact ⟨S, hS, hc, tripleMono_of_card_le_two T hc.le⟩
  | succ a iha =>
    induction b generalizing X with
    | zero =>
      right
      obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (n := 2) (s := X) (by
      simp at hX
      omega)
      exact ⟨S, hS, hc, tripleMono_of_card_le_two T' hc.le⟩
    | succ b ihb =>
      classical
      -- the largest elements of the sets of `a + 2` elements with the property `T`
      set E : Finset α :=
        {p ∈ X | ∃ S ⊆ X, #S = a + 2 ∧ TripleMono T S ∧ p ∈ S ∧ ∀ x ∈ S, x ≤ p} with hE
      have hsplit := card_filter_add_card_filter_not (s := X)
        (fun p => ∃ S ⊆ X, #S = a + 2 ∧ TripleMono T S ∧ p ∈ S ∧ ∀ x ∈ S, x ≤ p)
      have hbin : (a + 1 + (b + 1)).choose (a + 1) =
          (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
        rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 by ring, Nat.choose_succ_succ,
          show a + 1 + b = a + (b + 1) by ring]
      have hsub {Y : Finset α} (hY : Y ⊆ X) : ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, x < y → y < z →
          T x y z ∨ T' x y z :=
        fun x hx y hy z hz => h x (hY hx) y (hY hy) z (hY hz)
      by_cases hcase : (a + (b + 1)).choose a <
          #{p ∈ X | ¬ ∃ S ⊆ X, #S = a + 2 ∧ TripleMono T S ∧ p ∈ S ∧ ∀ x ∈ S, x ≤ p}
      · rcases iha (b + 1) _ (hsub (filter_subset _ _)) hcase with ⟨S, hS, hc, hm⟩ | ⟨S, hS, hc, hm⟩
        · -- the largest element of `S` lies in `E`
          have hne : S.Nonempty := card_pos.1 (by omega)
          exact ((mem_filter.1 (hS (S.max'_mem hne))).2 ⟨S, hS.trans (filter_subset _ _), hc, hm,
            S.max'_mem hne, fun x hx => S.le_max' x hx⟩).elim
        · exact Or.inr ⟨S, hS.trans (filter_subset _ _), hc, hm⟩
      · have hEc : (a + 1 + b).choose (a + 1) < #E := by
          rw [hE]
          omega
        rcases ihb E (hsub (filter_subset _ _)) hEc with ⟨S, hS, hc, hm⟩ | ⟨S', hS', hc', hm'⟩
        · exact Or.inl ⟨S, hS.trans (filter_subset _ _), hc, hm⟩
        have hne' : S'.Nonempty := card_pos.1 (by omega)
        set p := S'.min' hne' with hp
        have hpS' : p ∈ S' := S'.min'_mem hne'
        obtain ⟨hpX, S, hS, hc, hm, hpS, hpm⟩ := mem_filter.1 (hS' hpS')
        have hne : (S.erase p).Nonempty := card_pos.1 (by rw [card_erase_of_mem hpS]; omega)
        have hne'' : (S'.erase p).Nonempty := card_pos.1 (by rw [card_erase_of_mem hpS']; omega)
        set q := (S.erase p).max' hne with hq
        set r := (S'.erase p).min' hne'' with hr
        have hqS := mem_erase.1 ((S.erase p).max'_mem hne)
        have hrS := mem_erase.1 ((S'.erase p).min'_mem hne'')
        rw [← hq] at hqS
        rw [← hr] at hrS
        have hqp : q < p := lt_of_le_of_ne (hpm q hqS.2) hqS.1
        have hpr : p < r := lt_of_le_of_ne (S'.min'_le r hrS.2) hrS.1.symm
        have hrX : r ∈ X := filter_subset _ _ (hS' hrS.2)
        rcases h q (hS hqS.2) p hpX r hrX hqp hpr with h1 | h1
        · refine Or.inl ⟨insert r S, insert_subset hrX hS, ?_, hm.insert_max hT hpS hqS.2 hpm hqp
            (fun x hx hxp => le_max' _ _ (mem_erase.2 ⟨hxp.ne, hx⟩)) hpr h1⟩
          rw [card_insert_of_notMem fun h => (hpm r h).not_gt hpr, hc]
        · refine Or.inr ⟨insert q S', insert_subset (hS hqS.2) (hS'.trans (filter_subset _ _)), ?_,
            hm'.insert_min hT' hpS' hrS.2 (fun x hx => S'.min'_le x hx) hpr
              (fun x hx hpx => min'_le _ _ (mem_erase.2 ⟨hpx.ne', hx⟩)) hqp h1⟩
          rw [card_insert_of_notMem fun h => (S'.min'_le q h).not_gt hqp, hc']

end Triples

/-! ### Points in the plane -/

/-- The points of the graph of `h` over `x < y < z` make a left turn: the slope increases. -/
def IsLeftTurn (h : ℝ → ℝ) (x y z : ℝ) : Prop :=
  (h y - h x) * (z - y) < (h z - h y) * (y - x)

theorem tripleTransitive_isLeftTurn (h : ℝ → ℝ) : TripleTransitive (IsLeftTurn h) := by
  intro w x y z hwx hxy hyz h1 h2
  unfold IsLeftTurn at *
  have a1 : 0 < x - w := sub_pos.2 hwx
  have a2 : 0 < y - x := sub_pos.2 hxy
  have a3 : 0 < z - y := sub_pos.2 hyz
  -- the slopes
  set s1 := (h x - h w) / (x - w) with hs1
  set s2 := (h y - h x) / (y - x) with hs2
  set s3 := (h z - h y) / (z - y) with hs3
  have e1 : h x - h w = s1 * (x - w) := (div_mul_cancel₀ _ a1.ne').symm
  have e2 : h y - h x = s2 * (y - x) := (div_mul_cancel₀ _ a2.ne').symm
  have e3 : h z - h y = s3 * (z - y) := (div_mul_cancel₀ _ a3.ne').symm
  have h12 : s1 < s2 := by
    rw [hs1, hs2, div_lt_div_iff₀ a1 a2]
    linarith
  have h23 : s2 < s3 := by
    rw [hs2, hs3, div_lt_div_iff₀ a2 a3]
    linarith
  have h13 := h12.trans h23
  constructor
  · have : h z - h x = s2 * (y - x) + s3 * (z - y) := by linarith
    rw [this, e1]
    nlinarith [mul_pos a1 a2, mul_pos a1 a3, mul_pos (mul_pos a1 a2) (sub_pos.2 h12),
      mul_pos (mul_pos a1 a3) (sub_pos.2 h13)]
  · have : h y - h w = s1 * (x - w) + s2 * (y - x) := by linarith
    rw [this, e3]
    nlinarith [mul_pos (mul_pos a1 a3) (sub_pos.2 h13), mul_pos (mul_pos a2 a3) (sub_pos.2 h23)]

/-- **A supporting line.** If all triples of `S` make left turns, then for `t ∈ S` some line through
the point over `t` lies strictly below all other points over `S`. -/
theorem TripleMono.exists_slope {h : ℝ → ℝ} {S : Finset ℝ} (hS : TripleMono (IsLeftTurn h) S)
    {t : ℝ} (ht : t ∈ S) : ∃ m : ℝ, ∀ s ∈ S, s ≠ t → m * (s - t) < h s - h t := by
  -- a slope between the slopes to the left and to the right
  obtain ⟨m, hm1, hm2⟩ := Finset.exists_between'
    ({s ∈ S | s < t}.image fun s => (h t - h s) / (t - s))
    ({s ∈ S | t < s}.image fun s => (h s - h t) / (s - t)) (by
      intro x hx y hy
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
      obtain ⟨hsS, hst⟩ := mem_filter.1 hs
      obtain ⟨huS, htu⟩ := mem_filter.1 hu
      rw [div_lt_div_iff₀ (sub_pos.2 hst) (sub_pos.2 htu)]
      exact hS s hsS t ht u huS hst htu)
  refine ⟨m, fun s hs hst => ?_⟩
  rcases hst.lt_or_gt with hst | hst
  · have h1 := hm1 _ (mem_image_of_mem _ (mem_filter.2 ⟨hs, hst⟩))
    rw [div_lt_iff₀ (sub_pos.2 hst)] at h1
    linarith
  · have h1 := hm2 _ (mem_image_of_mem _ (mem_filter.2 ⟨hs, hst⟩))
    rwa [lt_div_iff₀ (sub_pos.2 hst)] at h1

/-- **Cups and caps** (P. Erdős, G. Szekeres, *A combinatorial problem in geometry*, 1935). Let `h`
be a function on a set `X` of more than `C(a + b, a)` real numbers such that no three points of the
graph are collinear. Then `X` contains `a + 2` numbers over which the slopes of `h` increase
strictly, or `b + 2` numbers over which the slopes decrease strictly. -/
theorem exists_cup_or_cap (h : ℝ → ℝ) (a b : ℕ) (X : Finset ℝ)
    (hne : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x < y → y < z →
      (h y - h x) * (z - y) ≠ (h z - h y) * (y - x))
    (hX : (a + b).choose a < #X) :
    (∃ S ⊆ X, #S = a + 2 ∧ TripleMono (IsLeftTurn h) S) ∨
      ∃ S ⊆ X, #S = b + 2 ∧ TripleMono (IsLeftTurn fun x => -h x) S := by
  refine exists_mono_or_mono (tripleTransitive_isLeftTurn h) (tripleTransitive_isLeftTurn _) a b X
    (fun x hx y hy z hz hxy hyz => ?_) hX
  rcases (hne x hx y hy z hz hxy hyz).lt_or_gt with h1 | h1
  · exact Or.inl h1
  · right
    unfold IsLeftTurn
    linarith

/-- A set of points is in convex position if for every point some linear functional attains its
strict minimum over the set there. -/
theorem convexIndependent_of_forall_exists_lt {E : Type*} [AddCommGroup E] [Module ℝ E] {Y : Set E}
    (h : ∀ y ∈ Y, ∃ f : E →ₗ[ℝ] ℝ, ∀ x ∈ Y, x ≠ y → f y < f x) :
    ConvexIndependent ℝ ((↑) : Y → E) := by
  rw [convexIndependent_set_iff_notMem_convexHull_sdiff]
  intro y hy hmem
  obtain ⟨f, hf⟩ := h y hy
  have h1 : convexHull ℝ (Y \ {y}) ⊆ {x | f y < f x} :=
    convexHull_min (fun x hx => hf x hx.1 hx.2) (convex_halfSpace_gt f.isLinear _)
  exact lt_irrefl (f y) (h1 hmem)

/-- For finitely many points of the plane some functional `x ↦ x 0 + c x 1` has different values. -/
theorem exists_injOn_add_mul (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ c : ℝ, Set.InjOn (fun x : EuclideanSpace ℝ (Fin 2) => x 0 + c * x 1) X := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
    ((X ×ˢ X).image fun p => -(p.1 0 - p.2 0) / (p.1 1 - p.2 1))
  refine ⟨c, fun x hx y hy hxy => ?_⟩
  dsimp only at hxy
  by_cases h1 : x 1 = y 1
  · rw [h1] at hxy
    have h0 : x 0 = y 0 := by linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · refine (hc (mem_image.2 ⟨(x, y), mem_product.2 ⟨hx, hy⟩, ?_⟩)).elim
    rw [div_eq_iff (sub_ne_zero.2 h1)]
    linarith

/-- **The theorem of Erdős and Szekeres** (*A combinatorial problem in geometry*, 1935). Let `X` be
a finite set of points in the plane, no three of them on a line. If `n ≥ 2` and `X` has more than
`C(2 n - 4, n - 2)` points, then `n` of them are in convex position. -/
theorem erdos_szekeres {n : ℕ} (hn : 2 ≤ n) (X : Finset (EuclideanSpace ℝ (Fin 2)))
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (hc : (2 * n - 4).choose (n - 2) < #X) :
    ∃ Y ⊆ X, #Y = n ∧ ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin 2)) := by
  classical
  obtain ⟨c, hcX⟩ := exists_injOn_add_mul X
  -- the coordinates `f` and `g`
  let g : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun x := x 1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun x := x 0 + c * x 1
      map_add' x y := by simp only [PiLp.add_apply]; ring
      map_smul' r x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hfX : Set.InjOn f X := hcX
  have hext {x y : EuclideanSpace ℝ (Fin 2)} (h1 : f x = f y) (h2 : g x = g y) : x = y := by
    have h2' : x 1 = y 1 := h2
    have h1' : x 0 + c * x 1 = y 0 + c * y 1 := h1
    rw [h2'] at h1'
    ext i
    fin_cases i
    · exact add_right_cancel h1'
    · exact h2'
  let e : ℝ → EuclideanSpace ℝ (Fin 2) := Function.invFunOn f X
  have he {x} (hx : x ∈ X) : e (f x) = x := hfX.leftInvOn_invFunOn hx
  let h : ℝ → ℝ := fun t => g (e t)
  have hh {x} (hx : x ∈ X) : h (f x) = g x := by simp only [h, he hx]
  -- three points of the graph are not collinear
  have hne : ∀ x ∈ X.image f, ∀ y ∈ X.image f, ∀ z ∈ X.image f, x < y → y < z →
      (h y - h x) * (z - y) ≠ (h z - h y) * (y - x) := by
    intro x' hx' y' hy' z' hz' hxy hyz heq
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hy'
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hz'
    rw [hh hx, hh hy, hh hz] at heq
    refine hX x hx y hy z hz (fun h => hxy.ne (congrArg f h))
      (fun h => (hxy.trans hyz).ne (congrArg f h)) (fun h => hyz.ne (congrArg f h)) ?_
    rw [collinear_iff_of_mem (p₀ := x) (by simp)]
    have hzx : f z - f x ≠ 0 := (sub_pos.2 (hxy.trans hyz)).ne'
    refine ⟨z - x, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, vadd_eq_add]
    refine ⟨⟨0, by simp⟩, ⟨(f y - f x) / (f z - f x), hext ?_ ?_⟩, ⟨1, by simp⟩⟩
    · rw [map_add, map_smul, map_sub, smul_eq_mul, div_mul_cancel₀ _ hzx, sub_add_cancel]
    · rw [map_add, map_smul, map_sub, smul_eq_mul]
      field_simp
      linarith
  have hcard : (n - 2 + (n - 2)).choose (n - 2) < #(X.image f) := by
    rw [card_image_of_injOn hfX, show n - 2 + (n - 2) = 2 * n - 4 by omega]
    exact hc
  -- a set with supporting functionals is in convex position
  have key (S : Finset ℝ) (hS : S ⊆ X.image f) (hSn : #S = n - 2 + 2) (a : ℝ)
      (hm : TripleMono (IsLeftTurn fun t => a * h t) S) :
      ∃ Y ⊆ X, #Y = n ∧ ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin 2)) := by
    have hsub : S.image e ⊆ X := by
      intro x hx'
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hx'
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (hS ht)
      rwa [he hx]
    have hfe {t} (ht : t ∈ S) : f (e t) = t := by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (hS ht)
      rw [he hx]
    refine ⟨S.image e, hsub, ?_, ?_⟩
    · rw [card_image_of_injOn fun s hs t ht hst => by rw [← hfe hs, hst, hfe ht], hSn]
      omega
    · refine convexIndependent_of_forall_exists_lt fun y hy => ?_
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hy
      obtain ⟨m, hm⟩ := hm.exists_slope ht
      refine ⟨a • g - m • f, fun x hx hxy => ?_⟩
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
      have h1 := hm s hs fun h => hxy (by rw [h])
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hfe ht, hfe hs]
      simp only [h] at h1
      linarith
  rcases exists_cup_or_cap h (n - 2) (n - 2) _ hne hcard with ⟨S, hS, hSn, hm⟩ | ⟨S, hS, hSn, hm⟩
  · exact key S hS hSn 1 (by simpa using hm)
  · exact key S hS hSn (-1) (by simpa using hm)

end TopComb.Incidences
