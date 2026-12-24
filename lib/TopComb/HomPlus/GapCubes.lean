module

public import TopComb.HomPlus.ArcReduction

/-!
# Cube complexes of selections of points on a circle

The complex `Φ_{m,n,g}` has as vertices the selections of `m` of `n` points on a circle with
pairwise distance at least `g`. A cube of higher dimension is given by `m` sets with one point or
with two neighbouring points, again with pairwise distance at least `g`. For `g = 3` these
collections of sets are the collections of the gaps of the full arc pictures.

* `JoinComplex.forwardDist x y`: the length of the path from `x` to `y` in the positive direction,
  in `{1, …, n}`.
* `JoinComplex.IsCircularCube g C`: the condition that the collection `C` of sets is a cube. The
  distances are lengths of gaps along the circle, so that for a collection with one set the gap that
  leads around the circle is taken into account. `JoinComplex.isCircularCube_iff_circularDist`: for
  at least two sets this is the condition on the pairwise distances.
* `JoinComplex.CircularCube m n g`, `JoinComplex.cubeDim`, `JoinComplex.IsCubeFacet`,
  `JoinComplex.cubeBoundary`: the cubes of `Φ_{m,n,g}`, their dimensions, the facets, and the
  boundary without signs.
* `JoinComplex.gapCube S`, `JoinComplex.fullArcCubeEquiv`: the collection of the gaps of `S`, and
  the bijection from the full arc pictures with `t` arcs onto the cubes of `Φ_{t,m,3}`.
* `JoinComplex.exists_isEnlargement_iff`: the enlargements of arc pictures correspond to the facets.
* `JoinComplex.cubeChainsEquiv`, `JoinComplex.cubeChainsEquiv_cubeBoundary`: with coefficients in a
  module with `x + x = 0` the complex of the full arc pictures with `t` arcs is isomorphic to the
  chain complex of `Φ_{t,m,3}`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.4.1 with
  Definition 20.13 and Proposition 20.14, pp. 358–359.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

/-! ### Distances on the circle -/

section Distance

variable {n : ℕ} [NeZero n] {x y e z w : Fin n} {a b : Finset (Fin n)}
  {C D : Finset (Finset (Fin n))} {g : ℕ}

/-- The length of the path on the circle with `n` points that leads from `x` to `y` in the positive
direction. It is `n` for `y = x`. -/
def forwardDist (x y : Fin n) : ℕ := if y = x then n else (y - x).val

/-- The distance of two points on the circle with `n` points. -/
def circularDist (x y : Fin n) : ℕ := min (y - x).val (x - y).val

omit [NeZero n] in
theorem forwardDist_self (x : Fin n) : forwardDist x x = n := ite_eq_left rfl

omit [NeZero n] in
theorem forwardDist_of_ne (h : y ≠ x) : forwardDist x y = (y - x).val := ite_eq_right h

omit [NeZero n] in
theorem forwardDist_le (x y : Fin n) : forwardDist x y ≤ n := by
  by_cases h : y = x
  · rw [h, forwardDist_self]
  · rw [forwardDist_of_ne h]
    exact (y - x).isLt.le

theorem forwardDist_eq_add_one (hn : 2 ≤ n) (h : y ≠ x + 1) :
    forwardDist x y = forwardDist (x + 1) y + 1 := by
  have h₁ : y - (x + 1) = y - x - 1 := by rw [sub_add_eq_sub_sub]
  by_cases hxy : y = x
  · subst hxy
    rw [forwardDist_self, forwardDist_of_ne h, h₁, sub_self, val_zero_sub_one hn]
    omega
  · rw [forwardDist_of_ne hxy, forwardDist_of_ne h, h₁, val_sub_one' hn]
    have h₂ : (y - x).val ≠ 0 := fun h => hxy (sub_eq_zero.1 (Fin.ext (by rw [h]; simp)))
    rw [ite_eq_right h₂]
    omega

theorem forwardDist_add_one (hn : 2 ≤ n) (x : Fin n) : forwardDist x (x + 1) = 1 := by
  rw [forwardDist_of_ne (fin_add_one_ne hn x), add_sub_cancel_left]
  have := val_add_one' hn 0
  rw [zero_add] at this
  rw [this, ite_eq_right (by simp; omega)]
  simp

theorem forwardDist_add_two (hn : 3 ≤ n) (x : Fin n) : forwardDist x (x + 1 + 1) = 2 := by
  rw [forwardDist_eq_add_one (by omega) (fin_add_one_ne (by omega) _), forwardDist_add_one (by
    omega)]

theorem three_le_forwardDist_iff (hn : 3 ≤ n) :
    3 ≤ forwardDist x y ↔ y ≠ x + 1 ∧ y ≠ x + 1 + 1 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩ <;> rintro rfl
    · rw [forwardDist_add_one (by omega)] at h
      omega
    · rw [forwardDist_add_two hn] at h
      omega
  · rintro ⟨h₁, h₂⟩
    rw [forwardDist_eq_add_one (by omega) h₁, forwardDist_eq_add_one (by omega) h₂]
    have : 0 < forwardDist (x + 1 + 1) y := by
      by_cases h : y = x + 1 + 1
      · exact absurd h h₂
      · rw [forwardDist_of_ne h]
        exact Nat.pos_of_ne_zero fun h' => h (sub_eq_zero.1 (Fin.ext (by rw [h']; simp)))
    omega

/-! ### Cubes -/

/-- The set `a` consists of the point `x = e` or of two neighbouring points `x` and `e = x + 1`. -/
def IsBlock (a : Finset (Fin n)) (x e : Fin n) : Prop :=
  (e = x ∨ (e = x + 1 ∧ e ≠ x)) ∧ a = {x, e}

theorem IsBlock.first_mem (h : IsBlock a x e) : x ∈ a := by rw [h.2]; exact mem_insert_self _ _

theorem IsBlock.last_mem (h : IsBlock a x e) : e ∈ a := by
  rw [h.2]
  exact mem_insert_of_mem (mem_singleton_self _)

theorem IsBlock.eq_or_eq (h : IsBlock a x e) (hy : y ∈ a) : y = x ∨ y = e := by
  rw [h.2] at hy
  exact (mem_insert.1 hy).imp_right mem_singleton.1

/-- **The cubes of `Φ_{m,n,g}`**: a collection `C` of disjoint sets with one point or with two
neighbouring points of the circle with `n` points is a cube if the path from the last point of each
set to the next point of a set in `C` has at least the length `g`. -/
def IsCircularCube (g : ℕ) (C : Finset (Finset (Fin n))) : Prop :=
  (∀ a ∈ C, ∀ b ∈ C, ∀ y ∈ a, y ∈ b → a = b) ∧
    ∀ a ∈ C, ∃ x e, IsBlock a x e ∧ ∀ b ∈ C, ∀ y ∈ b, g ≤ forwardDist e y

/-- **The condition on the pairwise distances.** For a collection with at least two sets and `g ≥ 1`
the condition for a cube is that the sets have one point or two neighbouring points and that the
distance of two points in different sets is at least `g`. -/
theorem isCircularCube_iff_circularDist (hn : 2 ≤ n) (hg : 1 ≤ g) (hC : 2 ≤ #C) :
    IsCircularCube g C ↔ (∀ a ∈ C, ∃ x e, IsBlock a x e) ∧
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ∀ y ∈ a, ∀ z ∈ b, g ≤ circularDist y z := by
  constructor
  · rintro ⟨hdisj, h⟩
    refine ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨x, e, hx, -⟩ := h a ha
      exact ⟨x, e, hx⟩
    have key : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ∀ y ∈ a, ∀ z ∈ b, g ≤ (z - y).val := by
      intro a ha b hb hab y hy z hz
      have hzy : z ≠ y := fun h => hab (hdisj a ha b hb y hy (h ▸ hz))
      rw [← forwardDist_of_ne hzy]
      obtain ⟨x, e, hx, h'⟩ := h a ha
      rcases hx.eq_or_eq hy with rfl | rfl
      · rcases hx.1 with h₁ | ⟨h₁, -⟩
        · exact h₁ ▸ h' b hb z hz
        · have hze : z ≠ y + 1 := fun h => hab (hdisj a ha b hb e hx.last_mem (by rwa [h₁, ← h]))
          rw [forwardDist_eq_add_one hn hze, ← h₁]
          exact (h' b hb z hz).trans (Nat.le_succ _)
      · exact h' b hb z hz
    exact fun a ha b hb hab y hy z hz =>
      le_min (key a ha b hb hab y hy z hz) (key b hb a ha hab.symm z hz y hy)
  · rintro ⟨h, hdist⟩
    have hdisj : ∀ a ∈ C, ∀ b ∈ C, ∀ y ∈ a, y ∈ b → a = b := fun a ha b hb y hy hy' => by
      by_contra hab
      have := hdist a ha b hb hab y hy y hy'
      rw [circularDist, sub_self, min_self] at this
      simp at this
      omega
    refine ⟨hdisj, fun a ha => ?_⟩
    obtain ⟨x, e, hx⟩ := h a ha
    refine ⟨x, e, hx, fun b hb y hy => ?_⟩
    have hne : ∀ b ∈ C, a ≠ b → ∀ y ∈ b, g ≤ (y - e).val := fun b hb hab y hy =>
      (hdist a ha b hb hab e hx.last_mem y hy).trans (min_le_left _ _)
    by_cases hab : a = b
    · subst hab
      obtain ⟨c, hc, hca⟩ := exists_mem_ne hC a
      obtain ⟨z, _, hz⟩ := h c hc
      have h₁ := hne c hc hca.symm z hz.first_mem
      have h₂ := (z - e).isLt
      by_cases hye : y = e
      · rw [hye, forwardDist_self]
        omega
      · have hyx := (hx.eq_or_eq hy).resolve_right hye
        have he := (hx.1.resolve_left fun h => hye (hyx.trans h.symm)).1
        have h₃ := forwardDist_eq_add_one (x := x) (y := x) hn (fin_add_one_ne hn x).symm
        rw [forwardDist_self] at h₃
        rw [hyx, he]
        omega
    · have hye : y ≠ e := fun h => hab (hdisj a ha b hb e hx.last_mem (h ▸ hy))
      rw [forwardDist_of_ne hye]
      exact hne b hb hab y hy

/-- The dimension of a cube: the number of the sets with two points. -/
def cubeDim (C : Finset (Finset (Fin n))) : ℕ := #{a ∈ C | #a = 2}

/-- The cube `D` is a facet of the cube `C`: a set with two points is replaced by one of its points.
-/
def IsCubeFacet (D C : Finset (Finset (Fin n))) : Prop :=
  ∃ a ∈ C, ∃ y w, y ≠ w ∧ a = {y, w} ∧ D = insert {y} (C.erase a)

/-- Facets of cubes are cubes, with the same number of sets and with the dimension one less. -/
theorem IsCubeFacet.isCircularCube (hn : 2 ≤ n) (h : IsCubeFacet D C) (hC : IsCircularCube g C) :
    IsCircularCube g D ∧ #D = #C ∧ cubeDim D + 1 = cubeDim C := by
  obtain ⟨a, ha, y, w, hyw, hay, rfl⟩ := h
  have hya : y ∈ a := hay ▸ mem_insert_self _ _
  have hnot : ({y} : Finset (Fin n)) ∉ C.erase a := fun h =>
    ne_of_mem_erase h (hC.1 _ (mem_of_mem_erase h) a ha y (mem_singleton_self y) hya)
  have hsub : ∀ b ∈ insert {y} (C.erase a), ∃ c ∈ C, b ⊆ c ∧ (b = {y} → c = a) ∧
      (b ≠ {y} → c = b ∧ b ≠ a) := fun b hb => by
    by_cases hb' : b = {y}
    · exact ⟨a, ha, by rw [hb']; exact singleton_subset_iff.2 hya, fun _ => rfl, fun h => (h
        hb').elim⟩
    · have := (mem_insert.1 hb).resolve_left hb'
      exact ⟨b, mem_of_mem_erase this, subset_rfl, fun h => (hb' h).elim,
        fun _ => ⟨rfl, ne_of_mem_erase this⟩⟩
  refine ⟨⟨fun b hb b' hb' z hz hz' => ?_, fun b hb => ?_⟩, ?_, ?_⟩
  · obtain ⟨c, hc, hbc, h₁, h₂⟩ := hsub b hb
    obtain ⟨c', hc', hbc', h₁', h₂'⟩ := hsub b' hb'
    have hcc := hC.1 c hc c' hc' z (hbc hz) (hbc' hz')
    by_cases h₃ : b = {y} <;> by_cases h₄ : b' = {y}
    · rw [h₃, h₄]
    · exact ((h₂' h₄).2 ((h₂' h₄).1.symm.trans (hcc.symm.trans (h₁ h₃)))).elim
    · exact ((h₂ h₃).2 ((h₂ h₃).1.symm.trans (hcc.trans (h₁' h₄)))).elim
    · rw [← (h₂ h₃).1, ← (h₂' h₄).1, hcc]
  · obtain ⟨c, hc, hbc, h₁, h₂⟩ := hsub b hb
    obtain ⟨x, e, hx, hd⟩ := hC.2 c hc
    have hd' : ∀ b' ∈ insert {y} (C.erase a), ∀ z ∈ b', g ≤ forwardDist e z := fun b' hb' z hz => by
      obtain ⟨c', hc', hbc', -, -⟩ := hsub b' hb'
      exact hd c' hc' z (hbc' hz)
    by_cases h₃ : b = {y}
    · obtain rfl := h₁ h₃
      refine ⟨y, y, ⟨Or.inl rfl, by rw [h₃, pair_eq_singleton]⟩, fun b' hb' z hz => ?_⟩
      rcases hx.eq_or_eq hya with h₄ | h₄
      · rcases hx.1 with h₅ | ⟨h₅, h₆⟩
        · rw [h₄, ← h₅]
          exact hd' b' hb' z hz
        · have hz' : z ≠ y + 1 := by
            rw [h₄, ← h₅]
            rintro rfl
            obtain ⟨c', hc', hbc', h₁', h₂'⟩ := hsub b' hb'
            have h₇ := hC.1 c' hc' c hc z (hbc' hz) hx.last_mem
            by_cases h₈ : b' = {y}
            · rw [h₈, mem_singleton] at hz
              exact h₆ (hz.trans h₄)
            · exact (h₂' h₈).2 ((h₂' h₈).1.symm.trans h₇)
          rw [forwardDist_eq_add_one hn hz', h₄, ← h₅]
          exact (hd' b' hb' z hz).trans (Nat.le_succ _)
      · rw [h₄]
        exact hd' b' hb' z hz
    · rw [← (h₂ h₃).1]
      exact ⟨x, e, hx, hd'⟩
  · rw [card_insert_of_notMem hnot, card_erase_add_one ha]
  · have ha2 : #a = 2 := by rw [hay, card_pair hyw]
    rw [cubeDim, cubeDim, filter_insert, ite_eq_right (by rw [card_singleton]; omega), filter_erase,
      card_erase_add_one (mem_filter.2 ⟨ha, ha2⟩)]

variable (n g) in
/-- The set of the cubes of `Φ_{m,n,g}`. -/
abbrev CircularCube (m : ℕ) : Type :=
  {C : Finset (Finset (Fin n)) // IsCircularCube g C ∧ #C = m}

variable {m : ℕ} (M : Type*) [AddCommGroup M]

open scoped Classical in
/-- **The boundary of the chains of `Φ_{m,n,g}`** without signs. A chain is given by its
coefficients, and the coefficient of the boundary at `D` is the sum of the coefficients of the cubes
with the facet `D`. -/
def cubeBoundary : (CircularCube n g m → M) →+ (CircularCube n g m → M) where
  toFun c D := ∑ C, if IsCubeFacet D.1 C.1 then c C else 0
  map_zero' := by
    funext D
    simp
  map_add' c c' := by
    funext D
    rw [Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun C _ => ?_
    split_ifs
    · rfl
    · rw [add_zero]

end Distance

/-! ### The gaps of full arc pictures -/

section Gaps

variable {m : ℕ} [NeZero m] {S : Finset (Fin m)} {C D : Finset (Finset (Fin m))}
  {a : Finset (Fin m)} {x y e w : Fin m} {t : ℕ}

/-- The gap that begins with the vertex `x`, for a set `S` with gaps of at most two vertices. -/
def gapOf (S : Finset (Fin m)) (x : Fin m) : Finset (Fin m) := if x + 1 ∈ S then {x} else {x, x + 1}

/-- The collection of the gaps of `S`. -/
def gapCube (S : Finset (Fin m)) : Finset (Finset (Fin m)) := (gapStarts S).image (gapOf S)

/-- The vertices that belong to no set of the collection `C`. -/
def cubeVerts (C : Finset (Finset (Fin m))) : Finset (Fin m) := (C.biUnion id)ᶜ

omit [NeZero m] in
theorem notMem_cubeVerts : y ∉ cubeVerts C ↔ ∃ a ∈ C, y ∈ a := by
  rw [cubeVerts, mem_compl, not_not, mem_biUnion]
  rfl

/-- The first and the last vertex of a gap. -/
theorem exists_isBlock_gapOf (hm : 3 ≤ m) (hS : IsSpread S) (hx : x ∈ gapStarts S) :
    ∃ e, IsBlock (gapOf S x) x e ∧ e ∉ S ∧ e + 1 ∈ S ∧ e + 1 + 1 ∈ S := by
  obtain ⟨hx, -⟩ := mem_gapStarts.1 hx
  have key : ∀ e, e ∉ S → e + 1 ∈ S → e + 1 + 1 ∈ S := fun e he _ =>
    hS.add_one_mem (by rwa [add_sub_cancel_right])
  by_cases h : x + 1 ∈ S
  · exact ⟨x, ⟨Or.inl rfl, by rw [gapOf, ite_eq_left h, pair_eq_singleton]⟩, hx, h, key x hx h⟩
  · have h' : x + 1 + 1 ∈ S := hS.add_one_mem (by rwa [add_sub_cancel_right])
    exact ⟨x + 1, ⟨Or.inr ⟨rfl, fin_add_one_ne (by omega) x⟩, by rw [gapOf, ite_eq_right h]⟩, h, h',
      key _ h h'⟩

theorem notMem_of_mem_gapOf (hx : x ∈ gapStarts S) (hy : y ∈ gapOf S x) : y ∉ S := by
  obtain ⟨hx, -⟩ := mem_gapStarts.1 hx
  by_cases h : x + 1 ∈ S
  · rw [gapOf, ite_eq_left h, mem_singleton] at hy
    rwa [hy]
  · rw [gapOf, ite_eq_right h, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    exacts [hx, h]

/-- The gaps are disjoint. -/
theorem eq_of_mem_gapOf (hx : x ∈ gapStarts S) (hw : w ∈ gapStarts S) (hy : y ∈ gapOf S x)
    (hy' : y ∈ gapOf S w) : x = w := by
  have key : ∀ {x}, x ∈ gapStarts S → y ∈ gapOf S x → (y = x ∧ y - 1 ∈ S) ∨ (y = x + 1 ∧ y - 1 ∉
      S) := by
    intro x hx hy
    obtain ⟨hx₁, hx₂⟩ := mem_gapStarts.1 hx
    have : y = x ∨ y = x + 1 := by
      rw [gapOf] at hy
      split_ifs at hy
      · exact Or.inl (mem_singleton.1 hy)
      · exact (mem_insert.1 hy).imp_right mem_singleton.1
    rcases this with rfl | rfl
    · exact Or.inl ⟨rfl, hx₂⟩
    · exact Or.inr ⟨rfl, by rwa [add_sub_cancel_right]⟩
  rcases key hx hy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases key hw hy' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · rw [← h₁, h₃]
  · exact absurd h₂ h₄
  · exact absurd h₄ h₂
  · exact add_right_cancel (h₁.symm.trans h₃)

/-- **The gaps form a cube** of `Φ_{t,m,3}`. -/
theorem isCircularCube_gapCube (hm : 3 ≤ m) (hS : IsSpread S) :
    IsCircularCube 3 (gapCube S) ∧ #(gapCube S) = #(gapStarts S) ∧ cubeVerts (gapCube S) = S := by
  refine ⟨⟨fun a ha b hb y hy hy' => ?_, fun a ha => ?_⟩, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hb
    rw [eq_of_mem_gapOf hx hw hy hy']
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨e, he, -, h₁, h₂⟩ := exists_isBlock_gapOf hm hS hx
    refine ⟨x, e, he, fun b hb y hy => (three_le_forwardDist_iff hm).2 ?_⟩
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hb
    have hyS := notMem_of_mem_gapOf hw hy
    exact ⟨fun h => hyS (h ▸ h₁), fun h => hyS (h ▸ h₂)⟩
  · refine card_image_of_injOn fun x hx w hw h => ?_
    obtain ⟨e, he, -⟩ := exists_isBlock_gapOf hm hS (mem_coe.1 hx)
    exact eq_of_mem_gapOf (mem_coe.1 hx) (mem_coe.1 hw) he.first_mem (h ▸ he.first_mem)
  · ext y
    refine not_iff_not.1 (notMem_cubeVerts.trans ⟨?_, fun hy => ?_⟩)
    · rintro ⟨a, ha, hy⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      exact notMem_of_mem_gapOf hx hy
    · by_cases h : y - 1 ∈ S
      · have hy' : y ∈ gapStarts S := mem_gapStarts.2 ⟨hy, h⟩
        obtain ⟨e, he, -⟩ := exists_isBlock_gapOf hm hS hy'
        exact ⟨_, mem_image_of_mem _ hy', he.first_mem⟩
      · have hy' : y - 1 ∈ gapStarts S :=
          mem_gapStarts.2 ⟨h, hS.sub_one_mem (by rwa [sub_add_cancel])⟩
        refine ⟨_, mem_image_of_mem _ hy', ?_⟩
        rw [gapOf, sub_add_cancel, ite_eq_right hy]
        exact mem_insert_of_mem (mem_singleton_self _)

/-- **Every cube of `Φ_{t,m,3}`, `t > 0`, is the collection of the gaps** of the set of the vertices
that belong to none of its sets. -/
theorem gapCube_cubeVerts (hm : 3 ≤ m) (hC : IsCircularCube 3 C) :
    IsSpread (cubeVerts C) ∧ gapCube (cubeVerts C) = C := by
  have hfar : ∀ a ∈ C, ∀ x e, IsBlock a x e → (∀ b ∈ C, ∀ y ∈ b, 3 ≤ forwardDist e y) →
      e + 1 ∈ cubeVerts C ∧ e + 1 + 1 ∈ cubeVerts C := by
    intro a ha x e _ h
    constructor <;> by_contra h' <;> obtain ⟨b, hb, hy⟩ := notMem_cubeVerts.1 h'
    · exact ((three_le_forwardDist_iff hm).1 (h b hb _ hy)).1 rfl
    · exact ((three_le_forwardDist_iff hm).1 (h b hb _ hy)).2 rfl
  have hstart : ∀ a ∈ C, ∀ x e, IsBlock a x e → x - 1 ∈ cubeVerts C := by
    intro a ha x e hx
    by_contra h'
    obtain ⟨b, hb, hy⟩ := notMem_cubeVerts.1 h'
    obtain ⟨x', e', hx', h⟩ := hC.2 b hb
    rcases hx'.eq_or_eq hy with h₁ | h₁
    · rcases hx'.1 with h₂ | ⟨h₂, -⟩
      · refine ((three_le_forwardDist_iff hm).1 (h a ha x hx.first_mem)).1 ?_
        rw [h₂, ← h₁, sub_add_cancel]
      · have h₃ : e' = x := by rw [h₂, ← h₁, sub_add_cancel]
        obtain rfl := hC.1 a ha b hb x hx.first_mem (h₃ ▸ hx'.last_mem)
        rcases hx.eq_or_eq hy with h₄ | h₄
        · exact fin_sub_one_ne (by omega) x h₄
        · rcases hx.1 with h₅ | ⟨h₅, -⟩
          · exact fin_sub_one_ne (by omega) x (h₄.trans h₅)
          · exact fin_sub_one_ne_add_one hm x (h₄.trans h₅)
    · refine ((three_le_forwardDist_iff hm).1 (h a ha x hx.first_mem)).1 ?_
      rw [← h₁, sub_add_cancel]
  have hgap : ∀ a ∈ C, ∀ x e, IsBlock a x e → (∀ b ∈ C, ∀ y ∈ b, 3 ≤ forwardDist e y) →
      x ∈ gapStarts (cubeVerts C) ∧ gapOf (cubeVerts C) x = a := by
    intro a ha x e hx h
    refine ⟨mem_gapStarts.2 ⟨notMem_cubeVerts.2 ⟨a, ha, hx.first_mem⟩, hstart a ha x e hx⟩, ?_⟩
    rcases hx.1 with h₁ | ⟨h₁, -⟩
    · rw [gapOf, ite_eq_left (h₁ ▸ (hfar a ha x e hx h).1), hx.2, h₁, pair_eq_singleton]
    · rw [gapOf, ite_eq_right (notMem_cubeVerts.2 ⟨a, ha, h₁ ▸ hx.last_mem⟩), hx.2, h₁]
  refine ⟨fun y => ?_, ?_⟩
  · by_contra h
    rw [not_or] at h
    obtain ⟨a, ha, hy⟩ := notMem_cubeVerts.1 h.1
    obtain ⟨x, e, hx, h'⟩ := hC.2 a ha
    obtain ⟨h₁, h₂⟩ := hfar a ha x e hx h'
    have h₃ : y - 1 ≠ e := fun h₃ => h.2 (by rwa [← h₃, sub_add_cancel] at h₂)
    have h₄ := (hx.eq_or_eq hy).resolve_right h₃
    rcases hx.1 with h₅ | ⟨h₅, -⟩
    · exact h₃ (h₄.trans h₅.symm)
    · rw [h₅, ← h₄, sub_add_cancel] at h₁
      exact h.2 h₁
  · ext a
    constructor
    · intro ha
      obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
      obtain ⟨hy₁, hy₂⟩ := mem_gapStarts.1 hy
      obtain ⟨b, hb, hyb⟩ := notMem_cubeVerts.1 hy₁
      obtain ⟨x, e, hx, h'⟩ := hC.2 b hb
      have hyx : y = x := (hx.eq_or_eq hyb).elim id fun h₁ => by
        rcases hx.1 with h₂ | ⟨h₂, -⟩
        · exact h₁.trans h₂
        · exfalso
          rw [h₁, h₂, add_sub_cancel_right] at hy₂
          exact notMem_cubeVerts.2 ⟨b, hb, hx.first_mem⟩ hy₂
      rw [hyx, (hgap b hb x e hx h').2]
      exact hb
    · intro ha
      obtain ⟨x, e, hx, h'⟩ := hC.2 a ha
      obtain ⟨h₁, h₂⟩ := hgap a ha x e hx h'
      exact mem_image.2 ⟨x, h₁, h₂⟩

/-- The number of the vertices outside the sets of a cube. -/
theorem card_cubeVerts {g : ℕ} (hC : IsCircularCube g C) : #(cubeVerts C) + #C + cubeDim C = m := by
  have h₁ : #(C.biUnion id) = ∑ a ∈ C, #a := card_biUnion fun a ha b hb hab =>
    disjoint_left.2 fun y hy hy' => hab (hC.1 a ha b hb y hy hy')
  have h₂ : ∑ a ∈ C, #a = #C + cubeDim C := by
    rw [cubeDim, card_filter, card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨x, e, hx, -⟩ := hC.2 a ha
    by_cases h : e = x
    · rw [hx.2, h, pair_eq_singleton, card_singleton]
      rfl
    · rw [hx.2, card_pair (Ne.symm h)]
      rfl
  have h₃ := card_add_card_compl (C.biUnion id)
  rw [Fintype.card_fin, h₁, h₂] at h₃
  rw [cubeVerts]
  omega

/-- The vertices outside the sets of a facet. -/
theorem cubeVerts_facet {g : ℕ} (hC : IsCircularCube g C) (ha : a ∈ C) (hyw : y ≠ w)
    (hay : a = {y, w}) : cubeVerts (insert {y} (C.erase a)) = insert w (cubeVerts C) := by
  have hya : y ∈ a := hay ▸ mem_insert_self _ _
  have hwa : w ∈ a := hay ▸ mem_insert_of_mem (mem_singleton_self _)
  ext z
  rw [← not_iff_not, notMem_cubeVerts, mem_insert, not_or, notMem_cubeVerts]
  constructor
  · rintro ⟨b, hb, hz⟩
    rcases mem_insert.1 hb with rfl | hb
    · rw [mem_singleton.1 hz]
      exact ⟨hyw, a, ha, hya⟩
    · refine ⟨?_, b, mem_of_mem_erase hb, hz⟩
      rintro rfl
      exact ne_of_mem_erase hb (hC.1 b (mem_of_mem_erase hb) a ha z hz hwa)
  · rintro ⟨hzw, b, hb, hz⟩
    by_cases hba : b = a
    · rw [hba, hay, mem_insert, mem_singleton, or_iff_left hzw] at hz
      exact ⟨{y}, mem_insert_self _ _, mem_singleton.2 hz⟩
    · exact ⟨b, mem_insert_of_mem (mem_erase.2 ⟨hba, hb⟩), hz⟩

/-- **The enlargements of full arc pictures are the facets of the cubes.** -/
theorem exists_isEnlargement_iff (hm : 3 ≤ m) {i j : ArcPicture m} (hi : i.IsFull) (hj : j.IsFull) :
    (∃ w, IsEnlargement j i w) ↔ IsCubeFacet (gapCube j.verts) (gapCube i.verts) := by
  obtain ⟨hV, hT⟩ := ArcPicture.isFull_iff.1 hi
  obtain ⟨hV', hT'⟩ := ArcPicture.isFull_iff.1 hj
  obtain ⟨hcube, -, hverts⟩ := isCircularCube_gapCube hm hT
  obtain ⟨-, -, hverts'⟩ := isCircularCube_gapCube hm hT'
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨a, ha, hwa⟩ := notMem_cubeVerts.1 (hverts.symm ▸ hw.1 : w ∉ cubeVerts (gapCube i.verts))
    have hnot := hw.not_both hi
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨hx₁, hx₂⟩ := mem_gapStarts.1 hx
    obtain ⟨y, hyw, hay⟩ : ∃ y, y ≠ w ∧ gapOf i.verts x = {y, w} := by
      by_cases h : x + 1 ∈ i.verts
      · rw [gapOf, ite_eq_left h, mem_singleton] at hwa
        subst hwa
        exact (hnot ⟨hx₂, h⟩).elim
      · rw [gapOf, ite_eq_right h] at hwa ⊢
        rcases mem_insert.1 hwa with rfl | hwa
        · exact ⟨w + 1, fin_add_one_ne (by omega) w, pair_comm _ _⟩
        · rw [mem_singleton] at hwa
          subst hwa
          exact ⟨x, (fin_add_one_ne (by omega) x).symm, rfl⟩
    refine ⟨_, ha, y, w, hyw, hay, ?_⟩
    have hf : IsCubeFacet (insert {y} ((gapCube i.verts).erase (gapOf i.verts x)))
      (gapCube i.verts) := ⟨_, ha, y, w, hyw, hay, rfl⟩
    rw [← (gapCube_cubeVerts hm (hf.isCircularCube (by omega) hcube).1).2,
      cubeVerts_facet hcube ha hyw hay, hverts, hw.2.1]
  · rintro ⟨a, ha, y, w, hyw, hay, h⟩
    have h₁ := cubeVerts_facet hcube ha hyw hay
    rw [← h, hverts, hverts'] at h₁
    have hw : w ∉ i.verts := by
      rw [← hverts]
      exact notMem_cubeVerts.2 ⟨a, ha, hay ▸ mem_insert_of_mem (mem_singleton_self _)⟩
    have hS : insert w i.verts ≠ univ := h₁ ▸ j.ne_univ
    have key : IsEnlargement (i.add w hS) i w := by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      have hw' : w ∈ gapOf i.verts x := hay ▸ mem_insert_of_mem (mem_singleton_self _)
      have hx1 : x + 1 ∉ i.verts := fun h' => by
        rw [gapOf, ite_eq_left h'] at hay
        have := congrArg card hay
        rw [card_singleton, card_pair hyw] at this
        omega
      rw [gapOf, ite_eq_right hx1, mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl
      · exact (arcIncidence_add_right (n := 3) hm le_rfl hS hw hx1).1
      · have hx2 : x + 1 + 1 ∈ i.reps := by
          rw [hV, mem_leftEnds, add_sub_cancel_right]
          have h₂ : x + 1 + 1 ∈ i.verts :=
            hT.add_one_mem (by rw [add_sub_cancel_right]; exact (mem_gapStarts.1 hx).1)
          exact ⟨h₂, hx1, hT.add_one_mem (by rwa [add_sub_cancel_right])⟩
        exact (arcIncidence_add_left (n := 3) hm le_rfl hS hw
          (by rw [add_sub_cancel_right]; exact (mem_gapStarts.1 hx).1) hx2).1
    have hij : i.add w hS = j := by
      refine ArcPicture.ext_iff'.2 ⟨h₁.symm, ?_⟩
      have h₂ := (ArcPicture.isFull_iff.1 (key.isFull hi)).1
      rw [h₂, hV']
      exact congrArg leftEnds h₁.symm
    exact ⟨w, hij ▸ key⟩

variable (m t) in
/-- **The full arc pictures with `t` arcs and the cubes of `Φ_{t,m,3}`**, for `t > 0`. An arc
picture corresponds to the collection of its gaps. -/
def fullArcCubeEquiv (hm : 3 ≤ m) (h0 : 0 < t) :
    {i : ArcPicture m // i.IsFull ∧ #i.reps = t} ≃ CircularCube m 3 t where
  toFun i := ⟨gapCube i.1.verts, by
    have h := isCircularCube_gapCube hm (ArcPicture.isFull_iff.1 i.2.1).2
    exact ⟨h.1, by rw [h.2.1, i.2.1.card_gapStarts, i.2.2]⟩⟩
  invFun C :=
    have hS := gapCube_cubeVerts hm C.2.1
    have hne : cubeVerts C.1 ≠ univ := fun h => by
      obtain ⟨a, ha⟩ := card_pos.1 (C.2.2 ▸ h0)
      obtain ⟨x, _, hx, -⟩ := C.2.1.2 a ha
      exact notMem_cubeVerts.2 ⟨a, ha, hx.first_mem⟩ (h ▸ mem_univ x)
    have hfull : ArcPicture.IsFull (⟨(cubeVerts C.1, leftEnds (cubeVerts C.1)), hS.1.nonempty, hne,
      subset_rfl⟩ : ArcPicture m) := ArcPicture.isFull_iff.2 ⟨rfl, hS.1⟩
    ⟨⟨(cubeVerts C.1, leftEnds (cubeVerts C.1)), hS.1.nonempty, hne, subset_rfl⟩, hfull, by
      rw [← hfull.card_gapStarts, ← (isCircularCube_gapCube hm hS.1).2.1]
      exact (congrArg card hS.2).trans C.2.2⟩
  left_inv i := by
    obtain ⟨h₁, h₂⟩ := ArcPicture.isFull_iff.1 i.2.1
    have h₃ := (isCircularCube_gapCube hm h₂).2.2
    exact Subtype.ext (ArcPicture.ext_iff'.2 ⟨h₃, (congrArg leftEnds h₃).trans h₁.symm⟩)
  right_inv C := Subtype.ext (gapCube_cubeVerts hm C.2.1).2

theorem fullArcCubeEquiv_apply (hm : 3 ≤ m) (h0 : 0 < t)
    (i : {i : ArcPicture m // i.IsFull ∧ #i.reps = t}) :
    (fullArcCubeEquiv m t hm h0 i).1 = gapCube i.1.verts := rfl

/-- The dimension of the cube of a full arc picture with `t` arcs. -/
theorem card_verts_add_cubeDim (hm : 3 ≤ m) (h0 : 0 < t)
    (i : {i : ArcPicture m // i.IsFull ∧ #i.reps = t}) :
    #i.1.verts + t + cubeDim (fullArcCubeEquiv m t hm h0 i).1 = m := by
  have h₁ := isCircularCube_gapCube hm (ArcPicture.isFull_iff.1 i.2.1).2
  have h₂ := card_cubeVerts h₁.1
  rw [h₁.2.2, h₁.2.1, i.2.1.card_gapStarts, i.2.2] at h₂
  exact h₂

end Gaps

/-! ### The isomorphism of complexes -/

section Chains

variable {m : ℕ} [NeZero m] {n : ℕ} {R : Type} [CommRing R] {M : ModuleCat.{0} R} {t p k : ℕ}

variable (m t R M) in
/-- The chains of `Φ_{t,m,3}` of dimension `k` with coefficients in `M`. -/
def cubeChains (k : ℕ) : Submodule R (CircularCube m 3 t → M) where
  carrier := {c | ∀ C, cubeDim C.1 ≠ k → c C = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' h h' := fun C hC => by rw [Pi.add_apply, h C hC, h' C hC, add_zero]
  smul_mem' r c h := fun C hC => by rw [Pi.smul_apply, h C hC, smul_zero]

/-- The boundary maps chains of dimension `k + 1` to chains of dimension `k`. -/
theorem cubeBoundary_mem_cubeChains (hm : 2 ≤ m) {c : CircularCube m 3 t → M}
    (hc : c ∈ cubeChains m R M t (k + 1)) : cubeBoundary M c ∈ cubeChains m R M t k := by
  classical
  intro D hD
  change (∑ C : CircularCube m 3 t, if IsCubeFacet D.1 C.1 then c C else 0) = 0
  refine sum_eq_zero fun C _ => ?_
  split_ifs with h
  · refine hc C fun h' => hD ?_
    have := (h.isCircularCube hm C.2.1).2.2
    omega
  · rfl

open scoped Classical in
variable (R M) in
/-- The function on the arc pictures that belongs to a chain of `Φ_{t,m,3}`. -/
def ofCubeChain (hm : 3 ≤ m) (h0 : 0 < t) : (CircularCube m 3 t → M) →ₗ[R] (ArcPicture m → M) where
  toFun c i := if h : i.IsFull ∧ #i.reps = t then c (fullArcCubeEquiv m t hm h0 ⟨i, h⟩) else 0
  map_add' c c' := by
    funext i
    rw [Pi.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' r c := by
    funext i
    rw [Pi.smul_apply]
    split_ifs
    · rfl
    · rw [smul_zero]

theorem ofCubeChain_of_mem (hm : 3 ≤ m) (h0 : 0 < t) (c : CircularCube m 3 t → M)
    (i : {i : ArcPicture m // i.IsFull ∧ #i.reps = t}) :
    ofCubeChain R M hm h0 c i.1 = c (fullArcCubeEquiv m t hm h0 i) := dite_eq_left i.2

theorem ofCubeChain_of_not (hm : 3 ≤ m) (h0 : 0 < t) (c : CircularCube m 3 t → M) {i : ArcPicture m}
    (hi : ¬ (i.IsFull ∧ #i.reps = t)) : ofCubeChain R M hm h0 c i = 0 := dite_eq_right hi

theorem ofCubeChain_mem (hm : 3 ≤ m) (h0 : 0 < t) (h : p + 1 + t + k = m)
    {c : CircularCube m 3 t → M} (hc : c ∈ cubeChains m R M t k) :
    ofCubeChain R M hm h0 c ∈ arcCochains n R M (ArcPicture.IsFull (m := m)) p (t * (n - 2)) := by
  constructor
  · intro i hi
    by_cases h' : i.IsFull ∧ #i.reps = t
    · rw [ofCubeChain_of_mem hm h0 c ⟨i, h'⟩]
      refine hc _ fun h'' => hi ⟨?_, by rw [h'.2]⟩
      have : #i.verts + t + _ = m := card_verts_add_cubeDim hm h0 ⟨i, h'⟩
      omega
    · exact ofCubeChain_of_not hm h0 c h'
  · exact fun i hi => ofCubeChain_of_not hm h0 c fun h => hi h.1

/-- The boundary of the chains corresponds to the coboundary on the functions on the arc pictures.
-/
theorem ofCubeChain_cubeBoundary (hm : 3 ≤ m) (hn : 3 ≤ n) (h0 : 0 < t) (hM : ∀ x : M, x + x = 0)
    (h : p + 1 + t + (k + 1) = m) {c : CircularCube m 3 t → M}
    (hc : c ∈ cubeChains m R M t (k + 1)) :
    ofCubeChain R M hm h0 (cubeBoundary M c) = arcD m n M (ofCubeChain R M hm h0 c) := by
  classical
  have hmem := arcD_mem_arcCochains isUpClosed_isFull (ofCubeChain_mem (n := n) hm h0 h hc)
  have hneg : ∀ (s : ℕ) (x : M), (-1 : ℤ) ^ s • x = x := fun s x => by
    rcases neg_one_pow_eq_or ℤ s with h | h <;> rw [h]
    · exact one_smul _ _
    · rw [neg_smul, one_smul, neg_eq_iff_add_eq_zero, hM]
  funext j
  by_cases hj : j.IsFull ∧ #j.reps = t
  swap
  · rw [ofCubeChain_of_not hm h0 _ hj]
    symm
    by_cases hjf : j.IsFull
    · exact hmem.1 j fun h' => hj ⟨hjf, card_reps_eq hn h'.2⟩
    · exact hmem.2 j hjf
  rw [ofCubeChain_of_mem hm h0 _ ⟨j, hj⟩, arcD_apply]
  change (∑ C, if IsCubeFacet (gapCube j.verts) C.1 then c C else 0) = _
  rw [← (fullArcCubeEquiv m t hm h0).sum_comp, ← sum_filter_of_ne (s := univ)
    (p := fun i : ArcPicture m => i.IsFull ∧ #i.reps = t) fun i _ hi => by
      by_contra h'
      exact hi (by rw [ofCubeChain_of_not hm h0 c h', smul_zero]),
    sum_subtype (univ.filter fun i : ArcPicture m => i.IsFull ∧ #i.reps = t)
      (p := fun i : ArcPicture m => i.IsFull ∧ #i.reps = t) fun i => by
        rw [mem_filter, and_iff_right (mem_univ i)]]
  refine sum_congr rfl fun i _ => ?_
  rw [ofCubeChain_of_mem, fullArcCubeEquiv_apply]
  by_cases hf : ∃ w, IsEnlargement j i.1 w
  · rw [ite_eq_left ((exists_isEnlargement_iff hm i.2.1 hj.1).1 hf)]
    obtain ⟨w, hw⟩ := hf
    rw [arcIncidence_eq hw, hneg]
  · rw [ite_eq_right fun h' => hf ((exists_isEnlargement_iff hm i.2.1 hj.1).2 h'),
      arcIncidence_eq_zero (not_exists.1 hf), zero_smul]

variable (n R M) in
/-- The chains of `Φ_{t,m,3}` of dimension `k` and the functions on the full arc pictures with `t`
arcs and `p + 1 = m - t - k` vertices. -/
def cubeChainsEquiv (hm : 3 ≤ m) (hn : 3 ≤ n) (h0 : 0 < t) (h : p + 1 + t + k = m) :
    cubeChains m R M t k ≃ₗ[R]
      arcCochains n R M (ArcPicture.IsFull (m := m)) p (t * (n - 2)) where
  toLinearMap := (ofCubeChain R M hm h0).restrict fun _ hc => ofCubeChain_mem hm h0 h hc
  invFun f := ⟨fun C => f.1 ((fullArcCubeEquiv m t hm h0).symm C).1, fun C hC => f.2.1 _ fun h' =>
      hC (by
    have := card_verts_add_cubeDim hm h0 ((fullArcCubeEquiv m t hm h0).symm C)
    rw [Equiv.apply_symm_apply] at this
    omega)⟩
  left_inv c := Subtype.ext (funext fun C =>
    (ofCubeChain_of_mem (R := R) hm h0 c.1 ((fullArcCubeEquiv m t hm h0).symm C)).trans
      (congrArg c.1 (Equiv.apply_symm_apply _ _)))
  right_inv f := Subtype.ext (funext fun i => by
    by_cases hi : i.IsFull ∧ #i.reps = t
    · refine (ofCubeChain_of_mem (R := R) hm h0 _ ⟨i, hi⟩).trans ?_
      exact congrArg (fun i => f.1 i.1) (Equiv.symm_apply_apply (fullArcCubeEquiv m t hm h0) ⟨i,
          hi⟩)
    · refine (ofCubeChain_of_not (R := R) hm h0 _ hi).trans (Eq.symm ?_)
      by_cases hif : i.IsFull
      · exact f.2.1 i fun h' => hi ⟨hif, card_reps_eq hn h'.2⟩
      · exact f.2.2 i hif)

/-- **The chain complex of `Φ_{t,m,3}` and the complex of the full arc pictures** with `t > 0` arcs,
with coefficients in a module `M` with `x + x = 0` for all `x`: the boundary of the chains
corresponds to the coboundary on the functions on the arc pictures. -/
theorem cubeChainsEquiv_cubeBoundary (hm : 3 ≤ m) (hn : 3 ≤ n) (h0 : 0 < t)
    (hM : ∀ x : M, x + x = 0) (h : p + 1 + t + (k + 1) = m) (h' : p + 1 + 1 + t + k = m)
    (c : cubeChains m R M t (k + 1)) :
    cubeChainsEquiv n R M hm hn h0 h' ⟨_, cubeBoundary_mem_cubeChains (by omega) c.2⟩ =
      arcCochainsD R M p (t * (n - 2)) isUpClosed_isFull (cubeChainsEquiv n R M hm hn h0 h c) :=
  Subtype.ext (ofCubeChain_cubeBoundary hm hn h0 hM h c.2)

end Chains

end TopComb.JoinComplex
