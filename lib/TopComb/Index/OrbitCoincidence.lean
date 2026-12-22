module

public import TopComb.Index.SeparatedRanks
public import Mathlib.Data.ZMod.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Fintype.Card

/-!
# Coincidences on a finite group orbit

Cohen and Connett, *A coincidence theorem related to the Borsuk–Ulam theorem*
(1974), Theorem 1, gives two equal values in an orbit of a cyclic group of
prime order. The extension to every nontrivial finite group is proved here.

An injective tuple of points in real coordinate space has a preferred label,
the index of its lexicographically least point. Count the distinct prefixes
of each length strictly less than the dimension. Near a given tuple these
numbers can only increase. If their sum stays constant, the equalities of
prefixes persist and the preferred label is locally constant on this level.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function

namespace TopComb.OrbitCoincidence

/-- A configuration indexed by the elements of a group. -/
abbrev Configuration (G : Type) (n : ℕ) := {y : G → Fin n → ℝ // Injective y}

variable {G : Type} [Group G] {n : ℕ}

instance : MulAction G (Configuration G n) where
  smul g y := ⟨fun a => y.val (g⁻¹ * a), y.property.comp (Equiv.mulLeft g⁻¹).injective⟩
  one_smul y := by
    apply Subtype.ext
    change (fun a => y.val ((1 : G)⁻¹ * a)) = _
    simp
  mul_smul g h y := by
    apply Subtype.ext
    change (fun a => y.val ((g * h)⁻¹ * a)) = fun a => y.val (h⁻¹ * (g⁻¹ * a))
    simp [mul_assoc]

theorem smul_apply (g : G) (y : Configuration G n) (a : G) :
    (g • y).val a = y.val (g⁻¹ * a) := rfl

instance : ContinuousConstSMul G (Configuration G n) where
  continuous_const_smul g := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun a => (continuous_apply (g⁻¹ * a)).comp continuous_subtype_val

variable [Fintype G]

/-- The coordinates strictly preceding index `j`. -/
def initial (y : Configuration G n) (j : Fin n) (a : G) : {i // i < j} → ℝ :=
  fun i => y.val a i.val

/-- The number of distinct prefixes before coordinate `j`. -/
def count (y : Configuration G n) (j : Fin n) : ℕ :=
  Nat.card (range (initial y j))

/-- The sum of the numbers of distinct proper nonempty prefixes, with one
subtracted for each length. The empty prefix contributes zero. -/
def rank (y : Configuration G n) : ℕ := ∑ j, (count y j - 1)

private theorem count_pos (y : Configuration G n) (j : Fin n) : 0 < count y j := by
  let : Nonempty (range (initial y j)) := ⟨rangeFactorization (initial y j) 1⟩
  exact Nat.card_pos

omit [Fintype G] in
private theorem count_zero {d : ℕ} (y : Configuration G (d + 1)) :
    count y 0 = 1 := by
  have hh : initial y 0 = fun _ => initial y 0 1 := by
    funext a i
    exact (Fin.not_lt_zero _ i.property).elim
  unfold count
  rw [hh, range_const]
  exact Nat.card_unique

theorem rank_le (y : Configuration G n) :
    rank y ≤ (n - 1) * (Fintype.card G - 1) := by
  cases n with
  | zero => simp [rank]
  | succ d =>
    unfold rank
    rw [Fin.sum_univ_succ, count_zero, Nat.sub_self, zero_add, Nat.add_sub_cancel]
    calc
      _ ≤ ∑ _ : Fin d, (Fintype.card G - 1) := by
        apply Finset.sum_le_sum
        intro j _
        apply Nat.sub_le_sub_right
        rw [← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_surjective (rangeFactorization (initial y j.succ))
          rangeFactorization_surjective
      _ = _ := by simp

omit [Fintype G] in
theorem rank_smul (g : G) (y : Configuration G n) : rank (g • y) = rank y := by
  apply Finset.sum_congr rfl
  intro j _
  have hr : range (initial (g • y) j) = range (initial y j) :=
    (Equiv.mulLeft g⁻¹).surjective.range_comp (initial y j)
  simp only [count, hr]

theorem exists_first (y : Configuration G n) :
    ∃ a : G, ∀ b : G, toLex (y.val a) ≤ toLex (y.val b) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ (fun a => toLex (y.val a))
    Finset.univ_nonempty
  exact ⟨a, fun b => ha b (Finset.mem_univ _)⟩

/-- The index of the first point in lexicographic order. -/
def first (y : Configuration G n) : G := (exists_first y).choose

theorem first_le (y : Configuration G n) (b : G) :
    toLex (y.val (first y)) ≤ toLex (y.val b) :=
  (exists_first y).choose_spec b

private theorem eq_first (y : Configuration G n) (a : G)
    (ha : ∀ b, toLex (y.val a) ≤ toLex (y.val b)) : a = first y :=
  y.property (toLex_inj.mp ((ha _).antisymm (first_le y _)))

theorem first_smul (g : G) (y : Configuration G n) : first (g • y) = g * first y := by
  symm
  apply eq_first
  intro b
  rw [smul_apply, smul_apply, inv_mul_cancel_left]
  exact first_le _ _

private theorem refinement {α β : Type} [Finite α] {u v : α → β}
    (h : ∀ a b, v a = v b → u a = u b) :
    Nat.card (range u) ≤ Nat.card (range v) ∧
    (Nat.card (range u) = Nat.card (range v) → ∀ a b, u a = u b → v a = v b) := by
  let p := rangeFactorization u
  let q := rangeFactorization v
  have hq : Surjective q := rangeFactorization_surjective
  let f := p ∘ surjInv hq
  have hf (a : α) : f (q a) = p a := by
    apply Subtype.ext
    exact h _ _ (congrArg Subtype.val (rightInverse_surjInv hq (q a)))
  have hs : Surjective f := by
    intro b
    obtain ⟨a, rfl⟩ := (show Surjective p from rangeFactorization_surjective) b
    exact ⟨q a, hf _⟩
  refine ⟨Nat.card_le_card_of_surjective f hs, ?_⟩
  let : Fintype (range u) := Fintype.ofFinite _
  let : Fintype (range v) := Fintype.ofFinite _
  intro he a b hab
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at he
  have hi := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hs, he.symm⟩).1
  have heq : q a = q b := hi (by rw [hf, hf]; exact Subtype.ext hab)
  exact congrArg Subtype.val heq

omit [Group G] in
/-- Near a configuration, all its strict coordinate inequalities persist. -/
private theorem eventually_lt (y : Configuration G n) :
    ∀ᶠ z in 𝓝 y, ∀ (a b : G) (j : Fin n), y.val a j < y.val b j → z.val a j < z.val b j := by
  have hc (a : G) (j : Fin n) : Continuous fun z : Configuration G n => z.val a j :=
    (continuous_apply j).comp ((continuous_apply a).comp continuous_subtype_val)
  refine eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun j => ?_
  by_cases h : y.val a j < y.val b j
  · exact ((hc a j).continuousAt.eventually_lt (hc b j).continuousAt h).mono fun _ hl _ => hl
  · exact Eventually.of_forall fun _ hp => (h hp).elim

/-- Near a configuration, ties in prefixes persist on its rank level. -/
theorem eventually_initial (y : Configuration G n) :
    ∀ᶠ z in 𝓝 y, rank z = rank y → ∀ (j : Fin n) (a b : G),
      initial y j a = initial y j b → initial z j a = initial z j b := by
  filter_upwards [eventually_lt y] with z hz
  intro h
  have href (j : Fin n) : ∀ a b, initial z j a = initial z j b → initial y j a = initial y j b := by
    intro a b hab
    funext i
    have he : z.val a i.val = z.val b i.val := congrFun hab i
    exact le_antisymm (le_of_not_gt fun ht => (hz b a i.val ht).ne he.symm)
      (le_of_not_gt fun ht => (hz a b i.val ht).ne he)
  have hle (j : Fin n) (_hj : j ∈ Finset.univ) : count y j - 1 ≤ count z j - 1 :=
    Nat.sub_le_sub_right (refinement (href j)).1 _
  intro j
  have he := (Finset.sum_eq_sum_iff_of_le hle).mp h.symm j (Finset.mem_univ j)
  have heq : count y j = count z j := by
    have := count_pos y j
    have := count_pos z j
    omega
  exact (refinement (href j)).2 heq

/-- The preferred label is locally constant on each rank level. -/
theorem eventually_first (y : Configuration G n) :
    ∀ᶠ z in 𝓝 y, rank z = rank y → first z = first y := by
  filter_upwards [eventually_lt y, eventually_initial y] with z hz hp
  intro h
  symm
  apply eq_first
  intro b
  rcases (first_le y b).eq_or_lt with he | hl
  · rw [y.property (toLex_inj.mp he)]
  · obtain ⟨j, hj, ht⟩ := hl
    have hh : initial y j (first y) = initial y j b := funext fun i => hj _ i.property
    apply le_of_lt
    exact ⟨j, fun i hi => congrFun (hp h j _ _ hh) ⟨i, hi⟩, hz _ _ _ ht⟩

/-- A genus bound for the translation action on ordered configurations. -/
theorem genusLE_configuration :
    GroupGenus.GenusLE G (Configuration G n) ((n - 1) * (Fintype.card G - 1) + 1) :=
  GroupGenus.genusLE_of_separatedRanks rank first (fun y => Nat.lt_succ_of_le (rank_le y))
    rank_smul first_smul eventually_first

theorem gIndex_configuration_le :
    GIndex.gIndex G (Configuration G n) ≤
      ((n - 1) * (Fintype.card G - 1) : ℕ) :=
  GroupGenus.genus_le_succ_iff_gIndex_le.mp
    (GroupGenus.genus_le_iff.mpr genusLE_configuration)

/-- For any nontrivial finite group acting on a sufficiently connected
space, a map to real coordinate space identifies two entries in some
orbit tuple. No separation or normality assumption on the domain is used. -/
theorem exists_coincidence (G : Type) [Group G] [Fintype G] [Nontrivial G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : TopologicalSpace.IsConnBelow ((n - 1) * (Fintype.card G - 1) + 1) X)
    (f : X → Fin n → ℝ) (hf : Continuous f) :
    ∃ x : X, ∃ g : G, g ≠ 1 ∧ f x = f (g • x) := by
  by_contra h
  have hinj (x : X) : Injective (fun a : G => f (a⁻¹ • x)) := by
    intro a b hab
    by_contra hne
    apply h
    refine ⟨a⁻¹ • x, b⁻¹ * a, mt inv_mul_eq_one.mp (Ne.symm hne), ?_⟩
    rw [mul_smul, smul_inv_smul]
    exact hab
  let F : EquivariantMap G X (Configuration G n) :=
    ⟨⟨fun x => ⟨_, hinj x⟩, Continuous.subtype_mk
      (continuous_pi fun a => hf.comp (continuous_const_smul a⁻¹)) hinj⟩, by
        intro g x
        apply Subtype.ext
        funext a
        change f (a⁻¹ • g • x) = f ((g⁻¹ * a)⁻¹ • x)
        rw [mul_inv_rev, inv_inv, mul_smul]⟩
  exact (GIndex.natCast_lt_gIndex_of_isConnBelow (G := G) hX).not_ge
    ((GIndex.gIndex_mono F).trans gIndex_configuration_le)

/-- Cohen and Connett (1974), Theorem 1, for the additive group of prime
order. For a free action the points in the conclusion are distinct. The
argument also applies when the action is not free and in dimensions zero
and one. -/
theorem cohen_connett_theorem_1 {p : ℕ} [Fact p.Prime] {X : Type*}
    [TopologicalSpace X] [AddAction (ZMod p) X] [ContinuousConstVAdd (ZMod p) X]
    (hX : TopologicalSpace.IsConnBelow ((n - 1) * (p - 1) + 1) X)
    (f : X → Fin n → ℝ) (hf : Continuous f) :
    ∃ x : X, ∃ g : ZMod p, g ≠ 0 ∧ f x = f (g +ᵥ x) := by
  let : ContinuousConstSMul (Multiplicative (ZMod p)) X :=
    ⟨fun g => continuous_const_vadd g.toAdd⟩
  have hc : TopologicalSpace.IsConnBelow
      ((n - 1) * (Fintype.card (Multiplicative (ZMod p)) - 1) + 1) X := by
    rwa [Fintype.card_multiplicative, ZMod.card]
  obtain ⟨x, g, hg, he⟩ := exists_coincidence (Multiplicative (ZMod p)) hc f hf
  exact ⟨x, g.toAdd, hg, he⟩

end TopComb.OrbitCoincidence
