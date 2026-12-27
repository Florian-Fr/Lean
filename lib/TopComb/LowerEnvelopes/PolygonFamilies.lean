module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Lower envelopes of polygons in space: inner vertices and deletion

A family of polygons in space, none of them vertical, is given by affine functions `f i` on convex
polygons in the plane, where the polygon with the index `i` is defined by the inequalities
`wall i e ≥ 0`. The lines `wall i e = 0` are the walls. An inner vertex of the lower envelope is a
point `x` of the plane that lies on no wall such that the gradients of the lowest functions at `x`
do not lie on a line. From an inner vertex `x` edges of the projected envelope start in finitely
many directions `u`. The pairs `(x, u)` are called germs here.

Every point of the plane is counted once, however many polygons meet above it. No assumption of
general position is needed: a germ is lost by the deletion of at most two polygons, except that it
is lost by the deletion of three polygons if there are exactly three polygons through the vertex.
This follows from `TopComb.LowerEnvelopes.forall_mem_eq_of_three_deletions`.

## Main definitions

* `TopComb.LowerEnvelopes.PolygonFamily ι κ`: families of polygons with sides indexed by `κ`.
* `TopComb.LowerEnvelopes.PolygonFamily.lowest S x`: the lowest polygons of the subfamily `S`
  above `x`.
* `TopComb.LowerEnvelopes.PolygonFamily.germs S`: the pairs of an inner vertex and the direction of
  an edge that starts there.
* `TopComb.LowerEnvelopes.PolygonFamily.germsAbove S h`: the germs of the family without `h` for
  which `h` is the only polygon below the vertex.

## Main results

* `TopComb.LowerEnvelopes.PolygonFamily.card_mul_ncard_germs_add_le`: the inequality for the
  deletion of one polygon.

## References

* B. Tagansky, *A new technique for analyzing substructures in arrangements of piecewise linear
  surfaces*, Discrete Comput. Geom. 16 (1996), 455–479.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.5.
-/

@[expose] public section

open Finset

namespace TopComb.LowerEnvelopes

/-! ### Linear forms on the plane -/

private theorem apply_eq (χ : ℝ × ℝ →ₗ[ℝ] ℝ) (v : ℝ × ℝ) :
    χ v = v.1 * χ (1, 0) + v.2 * χ (0, 1) := by
  conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The zeros of a linear form on the plane that is not zero are the multiples of one vector. -/
theorem exists_eq_smul_of_apply_eq_zero {χ : ℝ × ℝ →ₗ[ℝ] ℝ} (hχ : χ ≠ 0) {u d : ℝ × ℝ} (hu : u ≠ 0)
    (h : χ u = 0) (h' : χ d = 0) : ∃ c : ℝ, d = c • u := by
  rw [apply_eq] at h h'
  set p := χ (1, 0) with hp
  set q := χ (0, 1) with hq
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hpq
    simp only [not_or, not_not] at hpq
    refine hχ (LinearMap.ext fun v => ?_)
    rw [apply_eq, ← hp, ← hq, hpq.1, hpq.2]
    simp
  have hdet : u.1 * d.2 = u.2 * d.1 := by
    rcases hpq with hpq | hpq
    · refine mul_left_cancel₀ hpq ?_
      linear_combination d.2 * h - u.2 * h'
    · refine mul_left_cancel₀ hpq ?_
      linear_combination u.1 * h' - d.1 * h
  by_cases h1 : u.1 = 0
  · have h2 : u.2 ≠ 0 := fun h2 => hu (Prod.ext h1 h2)
    refine ⟨d.2 / u.2, Prod.ext ?_ ?_⟩
    · rw [h1, zero_mul] at hdet
      simp [h1, (mul_eq_zero.1 hdet.symm).resolve_left h2]
    · simp [h2]
  · refine ⟨d.1 / u.1, Prod.ext ?_ ?_⟩
    · simp [h1]
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith

/-- Two linear forms that agree in two directions are equal, or the directions are parallel. -/
theorem eq_or_exists_eq_smul {p q : ℝ × ℝ →ₗ[ℝ] ℝ} {u d : ℝ × ℝ} (hu : u ≠ 0) (h : p u = q u)
    (h' : p d = q d) : p = q ∨ ∃ c : ℝ, d = c • u := by
  by_cases hpq : p = q
  · exact Or.inl hpq
  · exact Or.inr (exists_eq_smul_of_apply_eq_zero (sub_ne_zero.2 hpq) hu
      (by simp [h]) (by simp [h']))

/-! ### Edges of the lower envelope at a point -/

variable {ι κ : Type*} {p : ι → ℝ × ℝ →ₗ[ℝ] ℝ} {P : Set ι} {u : ℝ × ℝ}

/-- The linear forms `p i`, `i ∈ P`, do not lie on a line: for every direction two of them have
different values. -/
def Spread (p : ι → ℝ × ℝ →ₗ[ℝ] ℝ) (P : Set ι) : Prop :=
  ∀ d : ℝ × ℝ, d ≠ 0 → ∃ i ∈ P, ∃ j ∈ P, p i d ≠ p j d

/-- In the direction `u` the smallest value of the linear forms `p i`, `i ∈ P`, belongs to at least
two different forms. -/
def HasTie (p : ι → ℝ × ℝ →ₗ[ℝ] ℝ) (P : Set ι) (u : ℝ × ℝ) : Prop :=
  ∃ i ∈ P, ∃ j ∈ P, p i ≠ p j ∧ p i u = p j u ∧ ∀ k ∈ P, p i u ≤ p k u

/-- If the deletion of `a` destroys a tie, then every other form with the smallest value is equal to
a single form different from `p a`. -/
private theorem of_not_hasTie_sdiff {a : ι} (h : HasTie p P u) (ha : ¬ HasTie p (P \ {a}) u) :
    (a ∈ P ∧ ∀ k ∈ P, p a u ≤ p k u) ∧ (∃ j ∈ P, p j u = p a u ∧ p j ≠ p a) ∧
      ∀ i ∈ P, i ≠ a → p i u = p a u → p i ≠ p a ∧ ∀ j ∈ P, j ≠ a → p j u = p a u → p j = p i := by
  obtain ⟨i, hi, j, hj, hij, h1, h2⟩ := h
  have key : ∀ k ∈ P, k ≠ a → ∀ m ∈ P, m ≠ a → p k u = p i u → p m u = p i u → p m = p k := by
    intro k hk hka m hm hma h3 h4
    by_contra h5
    exact ha ⟨m, ⟨hm, hma⟩, k, ⟨hk, hka⟩, h5, h4.trans h3.symm, fun l hl => h4 ▸ h2 l hl.1⟩
  have haij : a = i ∨ a = j := by
    by_contra h3
    simp only [not_or] at h3
    exact hij (key j hj (Ne.symm h3.2) i hi (Ne.symm h3.1) h1.symm rfl)
  have hau : p a u = p i u := by
    rcases haij with rfl | rfl
    exacts [rfl, h1.symm]
  have hne : ∃ j ∈ P, j ≠ a ∧ p j u = p a u ∧ p j ≠ p a := by
    rcases haij with rfl | rfl
    · exact ⟨j, hj, fun h => hij (h ▸ rfl), h1.symm, hij.symm⟩
    · exact ⟨i, hi, fun h => hij (h ▸ rfl), h1, hij⟩
  obtain ⟨m, hm, hma, hmu, hmp⟩ := hne
  refine ⟨⟨by rcases haij with rfl | rfl <;> assumption, fun k hk => hau ▸ h2 k hk⟩,
    ⟨m, hm, hmu, hmp⟩, fun k hk hka hku => ⟨?_, fun l hl hla hlu =>
      key k hk hka l hl hla (hku.trans hau) (hlu.trans hau)⟩⟩
  rw [key m hm hma k hk hka (hmu.trans hau) (hku.trans hau)]
  exact hmp

/-- **Edges that are destroyed by three deletions.** Let linear forms `p i`, `i ∈ P`, on the plane
be given that do not lie on a line, and let the smallest value in the direction `u` belong to two
different forms. If the deletion of each of three elements of `P` destroys one of these properties,
then `P` consists of these three elements. -/
theorem forall_mem_eq_of_three_deletions (hu : u ≠ 0) (hP : Spread p P) (hT : HasTie p P u)
    {a b c : ι} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : ¬ (Spread p (P \ {a}) ∧ HasTie p (P \ {a}) u))
    (h2 : ¬ (Spread p (P \ {b}) ∧ HasTie p (P \ {b}) u))
    (h3 : ¬ (Spread p (P \ {c}) ∧ HasTie p (P \ {c}) u)) : ∀ d ∈ P, d = a ∨ d = b ∨ d = c := by
  intro d hd
  by_contra hd'
  simp only [not_or] at hd'
  obtain ⟨hda, hdb, hdc⟩ := hd'
  have hspread : ∀ {x}, ¬ Spread p (P \ {x}) →
      ∃ v : ℝ × ℝ, v ≠ 0 ∧ ∀ i ∈ P, i ≠ x → ∀ j ∈ P, j ≠ x → p i v = p j v := by
    intro x hx
    simp only [Spread, not_forall, not_exists, not_and, not_not] at hx
    obtain ⟨v, hv, h⟩ := hx
    exact ⟨v, hv, fun i hi hix j hj hjx => h i ⟨hi, hix⟩ j ⟨hj, hjx⟩⟩
  -- two ties destroyed
  have two : ∀ {a b c : ι}, a ∈ P → b ∈ P → c ∈ P → a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b →
      d ≠ c → ¬ HasTie p (P \ {a}) u → ¬ HasTie p (P \ {b}) u →
      ¬ (Spread p (P \ {c}) ∧ HasTie p (P \ {c}) u) → False := by
    intro a b c ha hb hc hab hac hbc hda hdb hdc h1 h2 h3
    obtain ⟨⟨-, ha1⟩, -, ha3⟩ := of_not_hasTie_sdiff hT h1
    obtain ⟨⟨-, hb1⟩, -, hb3⟩ := of_not_hasTie_sdiff hT h2
    have hu' : p b u = p a u := le_antisymm (hb1 a ha) (ha1 b hb)
    have h4 := (ha3 b hb hab.symm hu').1
    have h5 : ∀ m ∈ P, m ≠ a → m ≠ b → p m u ≠ p a u := by
      intro m hm hma hmb hmu
      have h6 := (ha3 b hb hab.symm hu').2 m hm hma hmu
      have h7 := (hb3 a ha hab hu'.symm).2 m hm hmb (hmu.trans hu'.symm)
      exact h4 (h6.symm.trans h7)
    have h6 : ¬ Spread p (P \ {c}) := fun h => h3 ⟨h, a, ⟨ha, hac⟩, b, ⟨hb, hbc⟩, h4.symm,
      hu'.symm, fun k hk => ha1 k hk.1⟩
    obtain ⟨v, hv, h7⟩ := hspread h6
    rcases eq_or_exists_eq_smul hv (h7 b hb hbc a ha hac) hu' with h8 | ⟨r, rfl⟩
    · exact h4 h8
    · refine h5 d hd hda hdb ?_
      rw [map_smul, map_smul, h7 d hd hdc a ha hac]
  -- one tie destroyed
  have one : ∀ {a b c : ι}, a ∈ P → b ∈ P → c ∈ P → a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b →
      d ≠ c → ¬ HasTie p (P \ {a}) u → ¬ Spread p (P \ {b}) → ¬ Spread p (P \ {c}) → False := by
    intro a b c ha hb hc hab hac hbc hda hdb hdc h1 h2 h3
    obtain ⟨-, -, ha3⟩ := of_not_hasTie_sdiff hT h1
    obtain ⟨v, hv, h4⟩ := hspread h2
    obtain ⟨w, hw, h5⟩ := hspread h3
    rcases eq_or_exists_eq_smul hv (h4 a ha hab d hd hdb) (h5 a ha hac d hd hdc) with h6 | ⟨r, rfl⟩
    · exact (ha3 d hd hda (by rw [h6])).1 h6.symm
    · have hr : r ≠ 0 := fun h => hw (by simp [h])
      obtain ⟨i, hi, j, hj, h6⟩ := hP v hv
      have h7 : ∀ i ∈ P, p i v = p a v := by
        intro i hi
        by_cases hib : i = b
        · have h8 := h5 b hb hbc a ha hac
          rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h8
          exact hib ▸ mul_left_cancel₀ hr h8
        · exact h4 i hi hib a ha hab
      exact h6 ((h7 i hi).trans (h7 j hj).symm)
  by_cases ta : HasTie p (P \ {a}) u
  · have sa : ¬ Spread p (P \ {a}) := fun h => h1 ⟨h, ta⟩
    by_cases tb : HasTie p (P \ {b}) u
    · have sb : ¬ Spread p (P \ {b}) := fun h => h2 ⟨h, tb⟩
      by_cases tc : HasTie p (P \ {c}) u
      · have sc : ¬ Spread p (P \ {c}) := fun h => h3 ⟨h, tc⟩
        -- all forms are equal
        have key : ∀ {x y m : ι}, ¬ Spread p (P \ {x}) → ¬ Spread p (P \ {y}) → x ≠ y →
            m ∈ P → m ≠ x → m ≠ y → d ≠ x → d ≠ y → p m = p d := by
          intro x y m hx hy hxy hm hmx hmy hdx hdy
          obtain ⟨v, hv, h4⟩ := hspread hx
          obtain ⟨w, hw, h5⟩ := hspread hy
          rcases eq_or_exists_eq_smul hv (h4 m hm hmx d hd hdx) (h5 m hm hmy d hd hdy)
            with h6 | ⟨r, rfl⟩
          · exact h6
          · exfalso
            have hr : r ≠ 0 := fun h => hw (by simp [h])
            obtain ⟨i, hi, j, hj, h6⟩ := hP v hv
            have h7 : ∀ i ∈ P, p i v = p d v := by
              intro i hi
              by_cases hix : i = x
              · have h8 := h5 i hi (hix ▸ hxy) d hd hdy
                rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h8
                exact mul_left_cancel₀ hr h8
              · exact h4 i hi hix d hd hdx
            exact h6 ((h7 i hi).trans (h7 j hj).symm)
        have h7 : ∀ i ∈ P, p i = p d := by
          intro i hi
          by_cases hia : i = a
          · exact key sb sc hbc hi (hia ▸ hab) (hia ▸ hac) hdb hdc
          · by_cases hib : i = b
            · exact key sa sc hac hi hia (hib ▸ hbc) hda hdc
            · exact key sa sb hab hi hia hib hda hdb
        obtain ⟨i, hi, j, hj, h8, -⟩ := hT
        exact h8 ((h7 i hi).trans (h7 j hj).symm)
      · exact one hc ha hb hac.symm hbc.symm hab hdc hda hdb tc sa sb
    · by_cases tc : HasTie p (P \ {c}) u
      · have sc : ¬ Spread p (P \ {c}) := fun h => h3 ⟨h, tc⟩
        exact one hb ha hc hab.symm hbc hac hdb hda hdc tb sa sc
      · exact two hb hc ha hbc hab.symm hac.symm hdb hdc hda tb tc h1
  · by_cases tb : HasTie p (P \ {b}) u
    · have sb : ¬ Spread p (P \ {b}) := fun h => h2 ⟨h, tb⟩
      by_cases tc : HasTie p (P \ {c}) u
      · exact one ha hb hc hab hac hbc hda hdb hdc ta sb fun h => h3 ⟨h, tc⟩
      · exact two ha hc hb hac hab hbc.symm hda hdc hdb ta tc h2
    · exact two ha hb hc hab hac hbc hda hdb hdc ta tb h3

/-! ### Families of polygons -/

/-- **A family of polygons in space** that are not vertical: the graphs of affine functions `f i` on
the bounded sets of the plane that are defined by the inequalities `wall i e ≥ 0`. -/
structure PolygonFamily (ι κ : Type*) where
  /-- The affine functions whose graphs contain the polygons. -/
  f : ι → ℝ × ℝ →ᵃ[ℝ] ℝ
  /-- The affine functions that define the projections of the polygons. -/
  wall : ι → κ → ℝ × ℝ →ᵃ[ℝ] ℝ
  /-- The walls are lines. -/
  linear_wall_ne_zero : ∀ i e, (wall i e).linear ≠ 0
  /-- The projections are bounded. -/
  isBounded_dom : ∀ i, Bornology.IsBounded {x | ∀ e, 0 ≤ wall i e x}

namespace PolygonFamily

variable (F : PolygonFamily ι κ) (S : Finset ι)

/-- The projection of the polygon with the index `i`. -/
def dom (i : ι) : Set (ℝ × ℝ) := {x | ∀ e, 0 ≤ F.wall i e x}

/-- The linear part of the function `f i`. -/
def slope (i : ι) : ℝ × ℝ →ₗ[ℝ] ℝ := (F.f i).linear

/-- The indices of the lowest polygons of the subfamily `S` above the point `x`. -/
def lowest (x : ℝ × ℝ) : Set ι :=
  {i | i ∈ S ∧ x ∈ F.dom i ∧ ∀ j ∈ S, x ∈ F.dom j → F.f i x ≤ F.f j x}

/-- The point `x` lies on no wall of the polygons in `S`. -/
def OffWalls (x : ℝ × ℝ) : Prop := ∀ i ∈ S, ∀ e, F.wall i e x ≠ 0

/-- **The germs of the edges at the inner vertices** of the lower envelope of the polygons in `S`:
the pairs `(x, u)` of an inner vertex `x` and a direction `u` in which the smallest value belongs to
at least two different functions. -/
def germs : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {g | ‖g.2‖ = 1 ∧ F.OffWalls S g.1 ∧ Spread F.slope (F.lowest S g.1) ∧
    HasTie F.slope (F.lowest S g.1) g.2}

/-- **The germs of level one** with the polygon `h` below: the germs of the family without `h` such
that `h` passes strictly below the vertex. -/
def germsAbove [DecidableEq ι] (h : ι) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {g | g ∈ F.germs (S.erase h) ∧ F.OffWalls S g.1 ∧ F.lowest S g.1 = {h}}

theorem f_add (i : ι) (x v : ℝ × ℝ) : F.f i (x + v) = F.f i x + F.slope i v := by
  rw [add_comm x v, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, slope]
  exact add_comm _ _

variable {F S}

theorem eq_of_mem_lowest {x : ℝ × ℝ} {i j : ι} (hi : i ∈ F.lowest S x) (hj : j ∈ F.lowest S x) :
    F.f i x = F.f j x :=
  le_antisymm (hi.2.2 j hj.1 hj.2.1) (hj.2.2 i hi.1 hi.2.1)

theorem finite_lowest (x : ℝ × ℝ) : (F.lowest S x).Finite :=
  S.finite_toSet.subset fun _ h => h.1

theorem exists_mem_lowest {x : ℝ × ℝ} {i : ι} (hi : i ∈ S) (hx : x ∈ F.dom i) :
    ∃ j, j ∈ F.lowest S x := by
  classical
  obtain ⟨j, hj, hmin⟩ := (S.filter fun j => x ∈ F.dom j).exists_min_image (fun j => F.f j x)
    ⟨i, mem_filter.2 ⟨hi, hx⟩⟩
  exact ⟨j, (mem_filter.1 hj).1, (mem_filter.1 hj).2, fun k hk hxk =>
    hmin k (mem_filter.2 ⟨hk, hxk⟩)⟩

/-- An inner vertex is determined by the set of the lowest polygons. -/
theorem eq_of_lowest_eq {x y : ℝ × ℝ} (hx : Spread F.slope (F.lowest S x))
    (h : F.lowest S x = F.lowest S y) : x = y := by
  by_contra hxy
  obtain ⟨i, hi, j, hj, hij⟩ := hx (y - x) (sub_ne_zero.2 (Ne.symm hxy))
  refine hij ?_
  have h1 := eq_of_mem_lowest hi hj
  have h2 := eq_of_mem_lowest (h ▸ hi) (h ▸ hj)
  have h3 := F.f_add i x (y - x)
  have h4 := F.f_add j x (y - x)
  rw [add_sub_cancel] at h3 h4
  linarith

/-- The unit vectors on which two different linear forms agree are `u` and `-u`. -/
theorem eq_or_eq_neg_of_apply_eq {q r : ℝ × ℝ →ₗ[ℝ] ℝ} (hqr : q ≠ r) {u v : ℝ × ℝ} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (h : q u = r u) (h' : q v = r v) : v = u ∨ v = -u := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  obtain ⟨c, rfl⟩ := (eq_or_exists_eq_smul hu0 h h').resolve_left hqr
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at hv
  rcases eq_or_eq_neg_of_abs_eq hv with rfl | rfl
  · exact Or.inl (one_smul _ _)
  · exact Or.inr (by simp)

theorem finite_germs : (F.germs S).Finite := by
  have h1 : (Prod.fst '' F.germs S).Finite := by
    refine Set.Finite.of_finite_image (f := F.lowest S)
      (S.finite_toSet.finite_subsets.subset ?_) ?_
    · rintro _ ⟨_, ⟨g, -, rfl⟩, rfl⟩
      exact fun i hi => hi.1
    · rintro _ ⟨g, hg, rfl⟩ y - h
      exact eq_of_lowest_eq hg.2.2.1 h
  have h2 : (Prod.snd '' F.germs S).Finite := by
    refine ((S ×ˢ S).finite_toSet.biUnion (t := fun q => {u | ‖u‖ = 1 ∧ F.slope q.1 ≠ F.slope q.2 ∧
      F.slope q.1 u = F.slope q.2 u}) fun q _ => ?_).subset ?_
    · rcases Set.eq_empty_or_nonempty {u | ‖u‖ = 1 ∧ F.slope q.1 ≠ F.slope q.2 ∧
        F.slope q.1 u = F.slope q.2 u} with h | ⟨u, hu, hq, hu'⟩
      · rw [h]
        exact Set.finite_empty
      · refine (Set.toFinite {u, -u}).subset fun v hv => ?_
        exact eq_or_eq_neg_of_apply_eq hq hu hv.1 hu' hv.2.2
    · rintro _ ⟨g, ⟨hg, -, -, i, hi, j, hj, h3, h4, -⟩, rfl⟩
      exact Set.mem_biUnion (x := (i, j)) (by simpa using ⟨hi.1, hj.1⟩) ⟨hg, h3, h4⟩
  exact (h1.prod h2).subset fun g hg => ⟨⟨g, hg, rfl⟩, ⟨g, hg, rfl⟩⟩

theorem finite_germsAbove [DecidableEq ι] (h : ι) : (F.germsAbove S h).Finite :=
  finite_germs.subset fun _ hg => hg.1

/-! ### Deletion of a polygon -/

theorem OffWalls.mono {T : Finset ι} {x : ℝ × ℝ} (h : F.OffWalls S x) (hT : T ⊆ S) :
    F.OffWalls T x := fun i hi e => h i (hT hi) e

variable [DecidableEq ι]

/-- The lowest polygons after the deletion of `h`, if another one of the lowest polygons
remains. -/
theorem lowest_erase {x : ℝ × ℝ} {h j : ι} (hj : j ∈ F.lowest S x) (hjh : j ≠ h) :
    F.lowest (S.erase h) x = F.lowest S x \ {h} := by
  ext i
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h1, h1'⟩ := mem_erase.1 h1
    exact ⟨⟨h1', h2, fun k hk hxk => (h3 j (mem_erase.2 ⟨hjh, hj.1⟩) hj.2.1).trans
      (hj.2.2 k hk hxk)⟩, h1⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨mem_erase.2 ⟨h4, h1⟩, h2, fun k hk hxk => h3 k (mem_of_mem_erase hk) hxk⟩

private theorem exists_mem_lowest_ne {x : ℝ × ℝ} (hx : Spread F.slope (F.lowest S x)) (h : ι) :
    ∃ j ∈ F.lowest S x, j ≠ h := by
  obtain ⟨i, hi, j, hj, hij⟩ := hx (1, 0) (by simp)
  by_cases hih : i = h
  · exact ⟨j, hj, fun hjh => hij (by rw [hih, hjh])⟩
  · exact ⟨i, hi, hih⟩

/-- A germ is lost by the deletion of at most three polygons, and by the deletion of at most two
polygons unless there are exactly three polygons through the vertex. -/
theorem ncard_lost_germs_le {g : (ℝ × ℝ) × (ℝ × ℝ)} (hg : g ∈ F.germs S) :
    {h | h ∈ S ∧ g ∉ F.germs (S.erase h)}.ncard ≤ 3 ∧
      ((F.lowest S g.1).ncard ≠ 3 → {h | h ∈ S ∧ g ∉ F.germs (S.erase h)}.ncard ≤ 2) := by
  obtain ⟨hu, hw, hP, hT⟩ := hg
  have hu0 : g.2 ≠ 0 := fun h => by simp [h] at hu
  set L : Set ι := {h | h ∈ S ∧ g ∉ F.germs (S.erase h)} with hL
  have hLfin : L.Finite := S.finite_toSet.subset fun _ h => h.1
  have h1 : ∀ h ∈ L, h ∈ F.lowest S g.1 ∧ ¬ (Spread F.slope (F.lowest S g.1 \ {h}) ∧
      HasTie F.slope (F.lowest S g.1 \ {h}) g.2) := by
    rintro h ⟨hS, hh⟩
    obtain ⟨j, hj, hjh⟩ := exists_mem_lowest_ne hP h
    have h2 : ¬ (Spread F.slope (F.lowest S g.1 \ {h}) ∧
        HasTie F.slope (F.lowest S g.1 \ {h}) g.2) := by
      rw [← lowest_erase hj hjh]
      exact fun h3 => hh ⟨hu, hw.mono (erase_subset _ _), h3⟩
    refine ⟨?_, h2⟩
    by_contra h3
    rw [Set.sdiff_singleton_eq_self h3] at h2
    exact h2 ⟨hP, hT⟩
  -- three deletions determine the lowest polygons
  have h2 : 2 < L.ncard → ∃ a b c, F.lowest S g.1 = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    intro h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard hLfin).1 h
    refine ⟨a, b, c, Set.Subset.antisymm (fun d hd => ?_) ?_, hab, hac, hbc⟩
    · exact forall_mem_eq_of_three_deletions hu0 hP hT (h1 a ha).1 (h1 b hb).1 (h1 c hc).1 hab hac
        hbc (h1 a ha).2 (h1 b hb).2 (h1 c hc).2 d hd
    · rintro d (rfl | rfl | rfl)
      exacts [(h1 _ ha).1, (h1 _ hb).1, (h1 _ hc).1]
  have h3 : 2 < L.ncard → (F.lowest S g.1).ncard = 3 := by
    intro h
    obtain ⟨a, b, c, h4, hab, hac, hbc⟩ := h2 h
    rw [h4]
    exact Set.ncard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  constructor
  · by_contra h
    have h4 := Set.ncard_le_ncard (fun h hh => (h1 h hh).1 : L ⊆ F.lowest S g.1) (finite_lowest _)
    rw [h3 (by omega)] at h4
    omega
  · intro h
    by_contra h4
    exact h (h3 (by omega))

/-- **The deletion of one polygon.** For a family of `m` polygons, `m` times the number of germs
plus the number of germs of level one is at most the sum of the numbers of the germs after the
deletion of one polygon, plus twice the number of germs, plus the number of germs at vertices with
exactly three polygons. -/
theorem card_mul_ncard_germs_add_le :
    #S * (F.germs S).ncard + ∑ h ∈ S, (F.germsAbove S h).ncard ≤
      ∑ h ∈ S, (F.germs (S.erase h)).ncard + 2 * (F.germs S).ncard +
        {g ∈ F.germs S | (F.lowest S g.1).ncard = 3}.ncard := by
  classical
  have hfin : (F.germs S).Finite := finite_germs
  set G := hfin.toFinset with hG
  have hGc : (F.germs S).ncard = #G := Set.ncard_eq_toFinset_card _ hfin
  have hthree : {g ∈ F.germs S | (F.lowest S g.1).ncard = 3}.ncard =
      #{g ∈ G | (F.lowest S g.1).ncard = 3} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext g
    simp [hG]
  -- the germs that remain and the germs of level one
  have h1 : ∀ h ∈ S, #{g ∈ G | g ∈ F.germs (S.erase h)} + (F.germsAbove S h).ncard ≤
      (F.germs (S.erase h)).ncard := by
    intro h _
    rw [← Set.ncard_coe_finset, ← Set.ncard_union_eq ?_ (Finset.finite_toSet _)
      (finite_germsAbove h)]
    · refine Set.ncard_le_ncard ?_ finite_germs
      rintro g (hg | hg)
      · exact (mem_filter.1 hg).2
      · exact hg.1
    · refine Set.disjoint_left.2 fun g hg hg' => ?_
      have h2 := (hfin.mem_toFinset.1 (mem_filter.1 hg).1).2.2.1
      obtain ⟨j, hj, hjh⟩ := exists_mem_lowest_ne h2 h
      rw [hg'.2.2] at hj
      exact hjh hj
  have h2 : ∑ h ∈ S, #{g ∈ G | g ∈ F.germs (S.erase h)} =
      ∑ g ∈ G, #{h ∈ S | g ∈ F.germs (S.erase h)} := by
    simp only [card_filter]
    exact sum_comm
  have h3 : ∀ g ∈ G, #S ≤ #{h ∈ S | g ∈ F.germs (S.erase h)} + 2 +
      if (F.lowest S g.1).ncard = 3 then 1 else 0 := by
    intro g hg
    have h4 := ncard_lost_germs_le (hfin.mem_toFinset.1 hg)
    have h5 : {h | h ∈ S ∧ g ∉ F.germs (S.erase h)}.ncard =
        #{h ∈ S | ¬ g ∈ F.germs (S.erase h)} := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext h
      simp
    rw [h5] at h4
    have h6 := card_filter_add_card_filter_not (s := S) fun h => g ∈ F.germs (S.erase h)
    split_ifs with h7
    · have := h4.1
      omega
    · have := h4.2 h7
      omega
  have h4 := sum_le_sum h3
  rw [sum_const, sum_add_distrib, sum_add_distrib, sum_const, ← h2, smul_eq_mul, smul_eq_mul,
    ← card_filter] at h4
  have h5 := sum_le_sum h1
  rw [sum_add_distrib] at h5
  rw [hthree, hGc]
  linarith [mul_comm #S #G, mul_comm 2 #G]

end PolygonFamily

end TopComb.LowerEnvelopes
