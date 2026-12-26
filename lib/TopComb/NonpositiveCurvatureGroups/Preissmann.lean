module

public import TopComb.NonpositiveCurvatureGroups.MinimalDisplacement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Solvable
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Group.Unbundled.Int

/-!
# Preissmann's theorem

Let a group `G` act by isometries on a metric space `E` such that for every `x` there is an `r > 0`
with `d(x, g x) ≥ r` for all `g ≠ 1`; so the action is free, with discrete orbits.

* `isCyclic_stabilizer_range`: the elements that map a line to itself form a cyclic group, and they
  act on the line by translations.
* `stabilizer_range_eq_centralizer`, `isCyclic_centralizer`: if `E` is a CAT(0) space of curvature
  at most `κ < 0` and `a` has an axis, then the elements that map the axis to itself are the
  elements that commute with `a`; they form an infinite cyclic group
  (`nonempty_centralizer_mulEquiv_int`).
* If moreover every nontrivial element of `G` has an axis, then two commuting elements lie in a
  cyclic subgroup (`exists_mem_zpowers_of_commute`), and every solvable subgroup of `G` is cyclic
  (`isCyclic_of_isSolvable`).

For the fundamental group of a compact space of curvature at most `κ < 0` this gives
**Preissmann's theorem** (`exists_mem_zpowers_of_commute_fundamentalGroup`) and its consequence that
the nontrivial abelian subgroups are infinite cyclic (`nonempty_mulEquiv_int_of_commute`). The same
is true for the nontrivial solvable subgroups (`nonempty_mulEquiv_int_of_isSolvable`), a result of
W. Byers for Riemannian manifolds. The fundamental group has unique roots
(`hasUniqueRoots_fundamentalGroup`).

## References

* A. Preissmann, *Quelques propriétés globales des espaces de Riemann* (1943).
* W. Byers, *On a theorem of Preissmann* (1970).
* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Theorem 9.3.3 and
  Corollary 9.3.4.
-/

@[expose] public section

open Set TauCeti Metric TopComb.LengthSpaces TopComb.MetricCoverings TopComb.FlatQuadrangles
open MulAction
open scoped Pointwise

namespace TopComb.NonpositiveCurvatureGroups

/-! ### Groups -/

section Algebra

variable {G : Type*} [Group G]

/-- The elements of a cyclic subgroup commute. -/
theorem commute_of_mem_of_isCyclic {K : Subgroup G} (hK : IsCyclic K) {a b : G} (ha : a ∈ K)
    (hb : b ∈ K) : Commute a b := by
  obtain ⟨g, hg⟩ := hK.exists_generator
  obtain ⟨m, hm⟩ := hg ⟨a, ha⟩
  obtain ⟨n, hn⟩ := hg ⟨b, hb⟩
  have h := congrArg Subtype.val ((Commute.refl g).zpow_zpow m n).eq
  simp only at hm hn
  rwa [hm, hn] at h

/-- A nontrivial solvable group contains an element `a ≠ 1` that commutes with all its conjugates:
take `a` in the last nontrivial group of the derived series. -/
theorem exists_ne_one_forall_commute_conj [Group.IsSolvable G] [Nontrivial G] :
    ∃ a : G, a ≠ 1 ∧ ∀ h : G, Commute a (h * a * h⁻¹) := by
  classical
  have hs := Group.IsSolvable.solvable (G := G)
  have hn := Nat.find_spec hs
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hs = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    rw [h0, Subgroup.derivedSeries_zero] at hn
    exact top_ne_bot hn
  have h1 := Nat.find_min hs (m := m) (by lia)
  obtain ⟨a, ha, ha1⟩ := (Subgroup.derivedSeries G m).bot_or_exists_ne_one.resolve_left h1
  refine ⟨a, ha1, fun h => ?_⟩
  have h2 := Subgroup.commutator_mem_commutator ha
    ((Subgroup.derivedSeries_normal G m).conj_mem a ha h)
  rw [← Subgroup.derivedSeries_succ, ← hm, hn, Subgroup.mem_bot] at h2
  exact commutatorElement_eq_one_iff_commute.1 h2

end Algebra

/-! ### Lines -/

section Lines

variable {G E : Type*} [Group G] [MetricSpace E] [MulAction G E] [IsIsometricSMul G E]
  (hd : ∀ x : E, ∃ r > 0, ∀ g : G, g ≠ 1 → r ≤ dist x (g • x)) {γ : ℝ → E}

include hd

omit [IsIsometricSMul G E] in
theorem eq_one_of_exists_smul_eq {g : G} {x : E} (h : g • x = x) : g = 1 := by
  obtain ⟨r, hr, h1⟩ := hd x
  by_contra hg
  have := h1 g hg
  rw [h, dist_self] at this
  linarith

/-- **An element of a group with a free action that maps a line to itself is a translation of the
line.** -/
theorem exists_smul_eq_add_of_mem_stabilizer (hγ : Isometry γ) {b : G}
    (hb : b ∈ stabilizer G (range γ)) : ∃ c, ∀ t, b • γ t = γ (t + c) := by
  have h (t : ℝ) : ∃ s, γ s = b • γ t := by
    have := smul_mem_smul_set (a := b) (mem_range_self (f := γ) t)
    rwa [mem_stabilizer_iff.1 hb] at this
  choose f hf using h
  have hdist (s t : ℝ) : |f s - f t| = |s - t| := by
    rw [← Real.dist_eq, ← hγ.dist_eq, hf, hf, dist_smul, hγ.dist_eq, Real.dist_eq]
  have h1 := hdist 1 0
  rw [sub_zero, abs_one] at h1
  refine ⟨f 0, fun t => ?_⟩
  rw [← hf]
  congr 1
  have h0 := hdist t 0
  have h2 := hdist t 1
  rw [sub_zero] at h0
  rcases eq_or_eq_neg_of_abs_eq h1 with h1 | h1
  · rcases abs_eq_abs.1 h0 with h0 | h0
    · linarith
    · have h3 : f t - f 1 = -t - 1 := by linarith
      rw [h3] at h2
      rcases abs_eq_abs.1 h2 with h2 | h2 <;> linarith
  · -- a reflection has a fixed point
    have h4 := hdist (f 0 / 2) 0
    have h5 := hdist (f 0 / 2) 1
    have h6 : f (f 0 / 2) = f 0 / 2 := by
      rw [sub_zero] at h4
      rcases abs_eq_abs.1 h4 with h4 | h4
      · have h7 : f (f 0 / 2) - f 1 = f 0 / 2 + 1 := by linarith
        rw [h7] at h5
        rcases abs_eq_abs.1 h5 with h5 | h5 <;> linarith
      · linarith
    have hb1 : b = 1 := eq_one_of_exists_smul_eq hd (x := γ (f 0 / 2)) (by rw [← hf, h6])
    have h7 (t : ℝ) : f t = t := hγ.injective (by rw [hf, hb1, one_smul])
    rw [h7, h7] at h1
    linarith

/-- **The stabilizer of a line is cyclic** for a free action by isometries with discrete orbits. -/
theorem isCyclic_stabilizer_range (hγ : Isometry γ) : IsCyclic (stabilizer G (range γ)) := by
  choose c hc using fun b : stabilizer G (range γ) =>
    exists_smul_eq_add_of_mem_stabilizer hd hγ b.2
  let φ : Additive (stabilizer G (range γ)) →+ ℝ := AddMonoidHom.mk' (fun b => c b.toMul)
    fun a b => by
      refine hγ.injective ?_
      have h1 := hc (a.toMul * b.toMul) 0
      rw [Subgroup.coe_mul, mul_smul, hc b.toMul, hc a.toMul, zero_add, zero_add] at h1
      rw [toMul_add, ← h1, add_comm]
  have hφ (b : Additive (stabilizer G (range γ))) : |φ b| = dist (γ 0) ((b.toMul : G) • γ 0) := by
    rw [hc, hγ.dist_eq, zero_add, Real.dist_eq, zero_sub, abs_neg]
    rfl
  obtain ⟨r, hr, h⟩ := hd (γ 0)
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun b hb => by
    by_contra hne
    have h1 := h b.toMul fun h2 => hne (Additive.toMul.injective (Subtype.ext h2))
    rw [← hφ, hb, abs_zero] at h1
    linarith
  have hcyc : IsAddCyclic φ.range := by
    refine φ.range.dense_or_isCyclic.resolve_left fun hdense => ?_
    obtain ⟨_, ⟨b, rfl⟩, h1⟩ := hdense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hr)
    have h2 := h b.toMul fun h2 => by
      have : b = 0 := Additive.toMul.injective (Subtype.ext h2)
      rw [this, map_zero] at h1
      exact lt_irrefl _ h1.1
    rw [← hφ, abs_of_pos h1.1] at h2
    exact h1.2.not_ge h2
  have : IsAddCyclic (Additive (stabilizer G (range γ))) :=
    isAddCyclic_of_injective φ.rangeRestrict (AddMonoidHom.rangeRestrict_injective_iff.2 hinj)
  exact isAddCyclic_additive_iff.1 this

omit hd [IsIsometricSMul G E] in
/-- An element with an axis maps the axis to itself. -/
theorem mem_stabilizer_range_of_isAxis {g : G} {l : ℝ} (hγ : IsAxis (g • · : E → E) l γ) :
    g ∈ stabilizer G (range γ) := by
  rw [mem_stabilizer_iff]
  ext x
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t + l, (hγ.apply_eq t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨γ (t - l), mem_range_self _, (hγ.apply_eq _).trans (by rw [sub_add_cancel])⟩

omit hd [IsIsometricSMul G E] in
/-- An axis of an element of finite order has translation length `0`. -/
theorem not_isOfFinOrder_of_isAxis {g : G} {l : ℝ} (hl : l ≠ 0) (hγ : IsAxis (g • · : E → E) l γ) :
    ¬ IsOfFinOrder g := fun h => by
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h1 := (hγ.iterate n).apply_eq 0
  have h2 : γ 0 = γ (0 + n * l) := by rwa [smul_iterate, hgn, funext (one_smul G)] at h1
  replace h2 := hγ.isometry.injective h2
  have h3 : (n : ℝ) * l ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hn.ne') hl
  exact h3 (by linarith)

end Lines

/-! ### Curvature bounded above by a negative number -/

section Negative

variable {G E : Type*} [Group G] [MetricSpace E] [MulAction G E] [IsIsometricSMul G E]
  [IsCATZeroSpace E] {κ : ℝ} (hκ : κ < 0) [CurvatureLE κ E]
  (hd : ∀ x : E, ∃ r > 0, ∀ g : G, g ≠ 1 → r ≤ dist x (g • x)) {γ : ℝ → E} {l : ℝ} {a : G}

include hκ

/-- In curvature at most `κ < 0`, the elements that commute with `a` map every axis of `a` to
itself. -/
theorem mem_stabilizer_range_of_commute (hl : l ≠ 0) (hγ : IsAxis (a • · : E → E) l γ) {b : G}
    (h : Commute a b) : b ∈ stabilizer G (range γ) := by
  obtain ⟨c, hc⟩ := hγ.exists_translation_of_commute hκ (isometry_smul E a) hl (isometry_smul E b)
    fun x => by rw [smul_smul, smul_smul, h.eq]
  exact mem_stabilizer_range_of_isAxis hc

include hd

/-- **The centralizer of an element with an axis is the stabilizer of the axis**, for a free action
by isometries with discrete orbits on a CAT(0) space of curvature at most `κ < 0`. -/
theorem stabilizer_range_eq_centralizer (hl : l ≠ 0) (hγ : IsAxis (a • · : E → E) l γ) :
    stabilizer G (range γ) = Subgroup.centralizer {a} := by
  ext b
  rw [Subgroup.mem_centralizer_singleton_iff]
  refine ⟨fun hb => ?_, fun hb => mem_stabilizer_range_of_commute hκ hl hγ hb.symm⟩
  exact commute_of_mem_of_isCyclic (isCyclic_stabilizer_range hd hγ.isometry) hb
    (mem_stabilizer_range_of_isAxis hγ)

/-- **The centralizer of an element with an axis is cyclic.** -/
theorem isCyclic_centralizer (hl : l ≠ 0) (hγ : IsAxis (a • · : E → E) l γ) :
    IsCyclic (Subgroup.centralizer {a}) :=
  stabilizer_range_eq_centralizer hκ hd hl hγ ▸ isCyclic_stabilizer_range hd hγ.isometry

/-- **The centralizer of an element with an axis is infinite cyclic.** -/
theorem nonempty_centralizer_mulEquiv_int (hl : l ≠ 0) (hγ : IsAxis (a • · : E → E) l γ) :
    Nonempty (Subgroup.centralizer {a} ≃* Multiplicative ℤ) := by
  have := isCyclic_centralizer hκ hd hl hγ
  have : Infinite (Subgroup.centralizer {a}) := by
    refine .of_injective (fun n : ℤ => (⟨a, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ :
      Subgroup.centralizer {a}) ^ n) (injective_zpow_iff_not_isOfFinOrder.2 fun h => ?_)
    exact not_isOfFinOrder_of_isAxis hl hγ (Submonoid.isOfFinOrder_coe.2 h)
  exact ⟨intCyclicMulEquiv.symm⟩

variable (hax : ∀ g : G, g ≠ 1 → ∃ l ≠ 0, ∃ γ, IsAxis (g • · : E → E) l γ)

include hax

/-- **Preissmann's theorem for groups of isometries**: let `G` act freely by isometries with
discrete orbits on a CAT(0) space of curvature at most `κ < 0`, such that every nontrivial element
has an axis. Then two commuting elements of `G` belong to a cyclic subgroup. -/
theorem exists_mem_zpowers_of_commute {b : G} (h : Commute a b) :
    ∃ c, a ∈ Subgroup.zpowers c ∧ b ∈ Subgroup.zpowers c := by
  by_cases ha : a = 1
  · exact ⟨b, ha ▸ one_mem _, Subgroup.mem_zpowers b⟩
  obtain ⟨l, hl, γ, hγ⟩ := hax a ha
  obtain ⟨c, hc⟩ := (isCyclic_centralizer hκ hd hl hγ).exists_generator
  have key {x : G} (hx : Commute x a) : x ∈ Subgroup.zpowers (c : G) := by
    obtain ⟨n, hn⟩ := hc ⟨x, Subgroup.mem_centralizer_singleton_iff.2 hx⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  exact ⟨c, key (Commute.refl a), key h.symm⟩

/-- **Solvable subgroups are cyclic**: let `G` act freely by isometries with discrete orbits on a
CAT(0) space of curvature at most `κ < 0`, such that every nontrivial element has an axis. Then
every solvable subgroup of `G` is cyclic. Compare W. Byers, *On a theorem of Preissmann* (1970). -/
theorem isCyclic_of_isSolvable (H : Subgroup G) [Group.IsSolvable H] : IsCyclic H := by
  rcases subsingleton_or_nontrivial H with h | h
  · infer_instance
  obtain ⟨a, ha, hcomm⟩ := exists_ne_one_forall_commute_conj (G := H)
  obtain ⟨l, hl, γ, hγ⟩ := hax a fun h => ha (Subtype.ext h)
  have := isCyclic_stabilizer_range hd hγ.isometry
  refine Subgroup.isCyclic_of_le (H' := stabilizer G (range γ)) fun h hh => ?_
  -- `h` maps the axis of `a` to an axis of `h a h⁻¹`, which is mapped to itself by `a`
  have h1 : IsAxis ((h * a * h⁻¹) • · : E → E) l (fun t => h • γ t) :=
    ⟨(isometry_smul E h).comp hγ.isometry, fun t => by
      rw [smul_smul, inv_mul_cancel_right, mul_smul, ← hγ.apply_eq]⟩
  have hc : Commute (a : G) (h * a * h⁻¹) := congrArg Subtype.val (hcomm ⟨h, hh⟩).eq
  obtain ⟨c, hc⟩ := h1.exists_translation_of_commute hκ (isometry_smul E _) hl
    (isometry_smul E (a : G)) fun x => by rw [smul_smul, smul_smul, hc.eq]
  -- so the image of the axis is an axis of `a`, and it is the same line
  have key {σ : ℝ → E} (hσ : IsAxis ((a : G) • · : E → E) l σ) : range σ = range γ := by
    obtain ⟨s, hs⟩ := hσ.exists_eq_comp_add hκ (isometry_smul E _) hl hγ
    rw [funext hs]
    exact (Equiv.addRight s).surjective.range_comp γ
  rw [mem_stabilizer_iff, ← image_smul, ← range_comp]
  rcases abs_eq_abs.1 (hc.abs_eq_abs (isometry_smul E _) hγ) with rfl | rfl
  · exact key hc
  · have h2 := key (neg_neg l ▸ hc.comp_neg)
    rw [← h2]
    exact ((Equiv.neg ℝ).surjective.range_comp fun t => h • γ t).symm

/-- **Unique roots**: let `G` act freely by isometries with discrete orbits on a CAT(0) space of
curvature at most `κ < 0`, such that every nontrivial element has an axis. Then `a ^ n = b ^ n` with
`n ≠ 0` implies `a = b`. -/
theorem hasUniqueRoots_of_isAxis : HasUniqueRoots G where
  pow_left_injective n hn := fun a b hab => by
    simp only at hab
    by_cases h1 : a ^ n = 1
    · have key {x : G} (hx : x ^ n = 1) : x = 1 := by
        by_contra hne
        obtain ⟨l, hl, γ, hγ⟩ := hax x hne
        exact not_isOfFinOrder_of_isAxis hl hγ
          (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, hx⟩)
      exact (key h1).trans (key (hab.symm.trans h1)).symm
    · obtain ⟨l, hl, γ, hγ⟩ := hax _ h1
      obtain ⟨e⟩ := nonempty_centralizer_mulEquiv_int hκ hd hl hγ
      have ha : a ∈ Subgroup.centralizer {a ^ n} :=
        Subgroup.mem_centralizer_singleton_iff.2 (Commute.self_pow a n)
      have hb : b ∈ Subgroup.centralizer {a ^ n} :=
        Subgroup.mem_centralizer_singleton_iff.2 (hab ▸ Commute.self_pow b n)
      have h2 : e ⟨a, ha⟩ ^ n = e ⟨b, hb⟩ ^ n := by
        rw [← map_pow, ← map_pow]
        exact congrArg e (Subtype.ext hab)
      exact congrArg Subtype.val (e.injective (pow_left_injective hn h2))

end Negative

/-! ### Compact spaces -/

section Compact

variable {X : Type*} [MetricSpace X] [IsLengthSpace X] [CompactSpace X] {κ : ℝ} (hκ : κ < 0)
  [CurvatureLE κ X] {x₀ : X}

include hκ

private theorem fundamentalGroup_aux [SemilocallySimplyConnectedSpace X] :
    IsCATZeroSpace (UniversalCover x₀) ∧ CurvatureLE κ (UniversalCover x₀) ∧
      ∀ g : FundamentalGroup X x₀, g ≠ 1 →
        ∃ l ≠ 0, ∃ γ, IsAxis (g • · : UniversalCover x₀ → UniversalCover x₀) l γ :=
  ⟨isCATZeroSpace_universalCover hκ.le x₀, curvatureLE_universalCover x₀ κ, fun _ hg =>
    let ⟨l, hl, h⟩ := exists_isAxis_fundamentalGroup hκ.le hg
    ⟨l, hl.ne', h⟩⟩

/-- **Preissmann's theorem** (*Quelques propriétés globales des espaces de Riemann*, 1943; D.
Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 9.3.3): let `X` be a compact
length space of curvature at most `κ < 0`. Two commuting elements of the fundamental group belong to
a cyclic subgroup. -/
theorem exists_mem_zpowers_of_commute_fundamentalGroup {a b : FundamentalGroup X x₀}
    (h : Commute a b) : ∃ c, a ∈ Subgroup.zpowers c ∧ b ∈ Subgroup.zpowers c := by
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  obtain ⟨_, _, h1⟩ := fundamentalGroup_aux hκ (x₀ := x₀)
  exact exists_mem_zpowers_of_commute hκ exists_pos_forall_le_dist_smul_universalCover h1 h

/-- **Centralizers are infinite cyclic** in the fundamental group of a compact length space of
curvature at most `κ < 0`. -/
theorem nonempty_centralizer_mulEquiv_int_fundamentalGroup {a : FundamentalGroup X x₀}
    (ha : a ≠ 1) : Nonempty (Subgroup.centralizer {a} ≃* Multiplicative ℤ) := by
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  obtain ⟨_, _, h1⟩ := fundamentalGroup_aux hκ (x₀ := x₀)
  obtain ⟨l, hl, γ, hγ⟩ := h1 a ha
  exact nonempty_centralizer_mulEquiv_int hκ exists_pos_forall_le_dist_smul_universalCover hl hγ

/-- **Solvable subgroups are infinite cyclic**: let `X` be a compact length space of curvature at
most `κ < 0`. Every nontrivial solvable subgroup of the fundamental group is isomorphic to `ℤ`.
Compare W. Byers, *On a theorem of Preissmann* (1970). -/
theorem nonempty_mulEquiv_int_of_isSolvable (H : Subgroup (FundamentalGroup X x₀))
    [Group.IsSolvable H] (hH : H ≠ ⊥) : Nonempty (H ≃* Multiplicative ℤ) := by
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  obtain ⟨_, _, h1⟩ := fundamentalGroup_aux hκ (x₀ := x₀)
  have := isCyclic_of_isSolvable hκ exists_pos_forall_le_dist_smul_universalCover h1 H
  have : Infinite H := not_finite_iff_infinite.1 fun _ =>
    hH (subgroup_fundamentalGroup_eq_bot hκ.le H)
  exact ⟨intCyclicMulEquiv.symm⟩

/-- **Abelian subgroups are infinite cyclic** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Corollary 9.3.4): let `X` be a compact length space of curvature at most `κ < 0`.
Every nontrivial abelian subgroup of the fundamental group is isomorphic to `ℤ`. -/
theorem nonempty_mulEquiv_int_of_commute (H : Subgroup (FundamentalGroup X x₀))
    (hcomm : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) (hH : H ≠ ⊥) :
    Nonempty (H ≃* Multiplicative ℤ) :=
  have : Group.IsSolvable H := Group.isSolvable_of_comm fun a b =>
    Subtype.ext (hcomm a a.2 b b.2)
  nonempty_mulEquiv_int_of_isSolvable hκ H hH

/-- **Unique roots**: in the fundamental group of a compact length space of curvature at most
`κ < 0` the equation `a ^ n = b ^ n` with `n ≠ 0` implies `a = b`. For `κ = 0` this fails for the flat
Klein bottle. -/
theorem hasUniqueRoots_fundamentalGroup : HasUniqueRoots (FundamentalGroup X x₀) := by
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  obtain ⟨_, _, h1⟩ := fundamentalGroup_aux hκ (x₀ := x₀)
  exact hasUniqueRoots_of_isAxis hκ exists_pos_forall_le_dist_smul_universalCover h1

end Compact

end TopComb.NonpositiveCurvatureGroups
