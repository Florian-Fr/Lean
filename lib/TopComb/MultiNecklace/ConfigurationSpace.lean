module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# The space of labelled divisions of a cube

Cutting the unit interval at `m` places gives `m + 1` intervals, whose lengths form a point of the
simplex `Δ_m`. So a point `t` of `∏ i, Δ_{m i}` describes a division of the cube `[0, 1]^ι` by `m i`
hyperplanes perpendicular to `e_i`, for all `i`. The boxes of the division are indexed by
`j : ∀ i, Fin (m i + 1)`; the box `j` has the side lengths `t i (j i)`. It is degenerate if one of
them is `0`.

* `ConfigurationSpace m G`: the space `Ω(m; G)` of Definition 1 of arXiv:math/0610800
  (M. de Longueville, R. T. Živaljević, *Splitting multidimensional necklaces*): divisions together
  with a labelling of the boxes by elements of `G`. It is the quotient of the disjoint union of
  copies of `∏ i, Δ_{m i}`, one for each labelling, in which the labels of degenerate boxes are
  forgotten.
* `ConfigurationSpace.mk_eq_mk`: when two labelled divisions define the same point.
* The space is Hausdorff, and compact if `G` is finite.
* An action of a group on `G` gives an action on `Ω(m; G)` by homeomorphisms. The action of a group
  `G` on `Ω(m; G)` is free (`ConfigurationSpace.eq_one_of_smul_eq`).
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb.MultiNecklace

variable {ι : Type*} {m : ι → ℕ} {G : Type*}

/-- The product of simplices `∏ i, Δ_{m i}`: the space of all divisions of the cube `[0, 1]^ι` by
`m i` hyperplanes perpendicular to `e_i`, for all `i`. The number `t i a` is the length of the
interval with the number `a` in direction `i`. -/
def divisions (m : ι → ℕ) : Set (∀ i, Fin (m i + 1) → ℝ) :=
  {t | ∀ i, (∀ a, 0 ≤ t i a) ∧ ∑ a, t i a = 1}

theorem mem_divisions {t : ∀ i, Fin (m i + 1) → ℝ} :
    t ∈ divisions m ↔ ∀ i, (∀ a, 0 ≤ t i a) ∧ ∑ a, t i a = 1 :=
  Iff.rfl

theorem isCompact_divisions (m : ι → ℕ) : IsCompact (divisions m) := by
  refine (isCompact_univ_pi fun i => isCompact_univ_pi fun _ : Fin (m i + 1) =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ fun t ht i _ a _ =>
      ⟨(ht i).1 a, (ht i).2 ▸ Finset.single_le_sum (fun b _ => (ht i).1 b) (Finset.mem_univ a)⟩
  simp only [divisions, ofPred_forall, ofPred_and]
  refine isClosed_iInter fun i => (isClosed_iInter fun a => ?_).inter ?_
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_eq (by fun_prop) continuous_const

theorem convex_divisions (m : ι → ℕ) : Convex ℝ (divisions m) := by
  intro t ht s hs a b ha hb hab i
  refine ⟨fun c => ?_, ?_⟩
  · have := (ht i).1 c
    have := (hs i).1 c
    change 0 ≤ a * t i c + b * s i c
    positivity
  · change ∑ c, (a * t i c + b * s i c) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (ht i).2, (hs i).2, mul_one,
      mul_one, hab]

instance : CompactSpace (divisions m) :=
  isCompact_iff_compactSpace.1 (isCompact_divisions m)

/-- Every division has a box that is not degenerate. -/
theorem exists_forall_ne_zero {t : ∀ i, Fin (m i + 1) → ℝ} (ht : t ∈ divisions m) :
    ∃ j : ∀ i, Fin (m i + 1), ∀ i, t i (j i) ≠ 0 := by
  have h : ∀ i, ∃ a, t i a ≠ 0 := fun i => by
    by_contra! h
    have := (mem_divisions.1 ht i).2
    simp [h] at this
  choose j hj using h
  exact ⟨j, hj⟩

variable (m G) in
/-- Two labelled divisions are equivalent if the divisions are equal and the labels differ only on
degenerate boxes. -/
def configurationSetoid : Setoid (Σ _ : (∀ i, Fin (m i + 1)) → G, divisions m) where
  r x y := x.2 = y.2 ∧ ∀ j, x.1 j ≠ y.1 j → ∃ i, x.2.1 i (j i) = 0
  iseqv :=
    { refl := fun _ => ⟨rfl, fun _ h => absurd rfl h⟩
      symm := fun h => ⟨h.1.symm, fun j hj => h.1 ▸ h.2 j hj.symm⟩
      trans := fun {x y z} h h' => ⟨h.1.trans h'.1, fun j hj => by
        by_cases hxy : x.1 j = y.1 j
        · rw [h.1]
          exact h'.2 j (hxy ▸ hj)
        · exact h.2 j hxy⟩ }

variable (m G) in
/-- The configuration space `Ω(m; G)` (Definition 1 of arXiv:math/0610800): the divisions of the
cube `[0, 1]^ι` by `m i` hyperplanes perpendicular to `e_i`, for all `i`, together with a labelling
of the boxes by elements of `G`; the labels of degenerate boxes are forgotten. -/
def ConfigurationSpace : Type _ :=
  Quotient (configurationSetoid m G)

namespace ConfigurationSpace

instance : TopologicalSpace (ConfigurationSpace m G) :=
  inferInstanceAs (TopologicalSpace (Quotient (configurationSetoid m G)))

/-- The point of the configuration space given by a labelling `ω` of the boxes and a division
`t`. -/
def mk (ω : (∀ i, Fin (m i + 1)) → G) (t : divisions m) : ConfigurationSpace m G :=
  Quotient.mk (configurationSetoid m G) ⟨ω, t⟩

theorem mk_eq_mk {ω ν : (∀ i, Fin (m i + 1)) → G} {t s : divisions m} :
    mk ω t = mk ν s ↔ t = s ∧ ∀ j, ω j ≠ ν j → ∃ i, t.1 i (j i) = 0 :=
  Quotient.eq (r := configurationSetoid m G)

theorem exists_mk (x : ConfigurationSpace m G) : ∃ ω t, mk ω t = x := by
  obtain ⟨⟨ω, t⟩, rfl⟩ := Quotient.exists_rep x
  exact ⟨ω, t, rfl⟩

theorem continuous_mk (ω : (∀ i, Fin (m i + 1)) → G) : Continuous (mk (m := m) ω) :=
  continuous_quotient_mk'.comp continuous_sigmaMk

theorem mk_injective (ω : (∀ i, Fin (m i + 1)) → G) : Function.Injective (mk (m := m) ω) :=
  fun _ _ h => (mk_eq_mk.1 h).1

/-- A function on the configuration space is continuous if it is continuous on every cell. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : ConfigurationSpace m G → Y} :
    Continuous f ↔ ∀ ω, Continuous fun t => f (mk ω t) := by
  refine ⟨fun h ω => h.comp (continuous_mk ω), fun h => ?_⟩
  exact isQuotientMap_quotient_mk'.continuous_iff.2 (continuous_sigma h)

instance [Finite ι] [Finite G] : CompactSpace (ConfigurationSpace m G) :=
  inferInstanceAs (CompactSpace (Quotient (configurationSetoid m G)))

instance [Nonempty G] : Nonempty (ConfigurationSpace m G) :=
  ⟨mk (fun _ => Classical.arbitrary G) ⟨fun _ => Pi.single 0 1, fun _ =>
    ⟨fun a => by
      by_cases h : a = 0 <;> simp [h], by simp⟩⟩⟩

section Hausdorff

variable [Fintype ι]

open Classical in
/-- The division together with the volumes of the boxes, listed by label. -/
def coordinates : ConfigurationSpace m G →
    (∀ i, Fin (m i + 1) → ℝ) × ((∀ i, Fin (m i + 1)) → G → ℝ) :=
  Quotient.lift (fun x => (x.2.1, fun j g => if x.1 j = g then ∏ i, x.2.1 i (j i) else 0)) <| by
    rintro ⟨ω, t⟩ ⟨ν, s⟩ ⟨h, h'⟩
    obtain rfl : t = s := h
    refine Prod.ext rfl (funext fun j => funext fun g => ?_)
    by_cases hj : ω j = ν j
    · simp only [hj]
    · obtain ⟨i, hi⟩ := h' j hj
      have h0 : ∏ i, t.1 i (j i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      simp only [h0, ite_self]

theorem continuous_coordinates : Continuous (coordinates (m := m) (G := G)) := by
  classical
  refine continuous_iff.2 fun ω => ?_
  refine continuous_subtype_val.prodMk (continuous_pi fun j => continuous_pi fun g => ?_)
  by_cases h : ω j = g
  · simp only [h, ↓reduceIte]
    exact continuous_finsetProd _ fun i _ =>
      (continuous_apply (j i)).comp ((continuous_apply i).comp continuous_subtype_val)
  · simp only [h, ↓reduceIte]
    exact continuous_const

theorem coordinates_injective : Function.Injective (coordinates (m := m) (G := G)) := by
  classical
  intro x y h
  obtain ⟨ω, t, rfl⟩ := exists_mk x
  obtain ⟨ν, s, rfl⟩ := exists_mk y
  refine mk_eq_mk.2 ⟨Subtype.ext (congrArg Prod.fst h), fun j hj => ?_⟩
  have h2 : (if ω j = ω j then ∏ i, t.1 i (j i) else 0) =
      if ν j = ω j then ∏ i, s.1 i (j i) else 0 := congrFun (congrFun (congrArg Prod.snd h) j) (ω j)
  rw [ite_eq_left rfl, ite_eq_right hj.symm] at h2
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h2
  exact ⟨i, hi⟩

instance : T2Space (ConfigurationSpace m G) :=
  T2Space.of_injective_continuous coordinates_injective continuous_coordinates

end Hausdorff

section Action

variable {H : Type*} [Monoid H] [MulAction H G]

/-- An action on the labels gives an action on the labelled divisions. -/
instance : MulAction H (ConfigurationSpace m G) where
  smul h := Quotient.map (fun x => ⟨fun j => h • x.1 j, x.2⟩) fun _ _ hx =>
    ⟨hx.1, fun j hj => hx.2 j fun h' => hj (congrArg (h • ·) h')⟩
  one_smul x := by
    obtain ⟨ω, t, rfl⟩ := exists_mk x
    change mk (fun j => (1 : H) • ω j) t = _
    simp only [one_smul]
  mul_smul g h x := by
    obtain ⟨ω, t, rfl⟩ := exists_mk x
    change mk (fun j => (g * h) • ω j) t = mk (fun j => g • h • ω j) t
    simp only [mul_smul]

theorem smul_mk (h : H) (ω : (∀ i, Fin (m i + 1)) → G) (t : divisions m) :
    h • mk ω t = mk (h • ω) t :=
  rfl

instance : ContinuousConstSMul H (ConfigurationSpace m G) where
  continuous_const_smul h := continuous_iff.2 fun ω => continuous_mk (h • ω)

/-- If `h` fixes a labelled division, then it fixes a label. -/
theorem exists_smul_eq_of_smul_eq {h : H} {x : ConfigurationSpace m G} (hx : h • x = x) :
    ∃ a : G, h • a = a := by
  obtain ⟨ω, t, rfl⟩ := exists_mk x
  rw [smul_mk, mk_eq_mk] at hx
  obtain ⟨j, hj⟩ := exists_forall_ne_zero t.2
  by_contra! hne
  obtain ⟨i, hi⟩ := hx.2 j (hne _)
  exact hj i hi

/-- The action of a group `G` on the space of divisions labelled by `G` is free. -/
theorem eq_one_of_smul_eq {G : Type*} [Group G] {g : G} {x : ConfigurationSpace m G}
    (hx : g • x = x) : g = 1 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_of_smul_eq hx
  exact mul_eq_right.1 ha

end Action

end ConfigurationSpace

end TopComb.MultiNecklace
