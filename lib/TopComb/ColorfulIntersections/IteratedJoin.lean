module

public import TopComb.Connectivity.SpaceJoin
public import TopComb.Index.Conn
public import TopComb.Index.QuotientJoinIndex
public import TopComb.Spaces.QuotientJoinTopology
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# The iterated join of finitely many spaces

For spaces `X 0, …, X m` the space `IteratedJoin X` is the join
`X 0 ∗ (X 1 ∗ (⋯ ∗ X m))`, formed with the quotient topology (`QuotientJoin`). Every point `z`
has weights `IteratedJoin.weight z i ≥ 0` with sum `1` and points `IteratedJoin.coord z i : X i`;
the point `coord z i` matters only if `weight z i ≠ 0`. The spaces are arbitrary.

* `IteratedJoin.weight_nonneg`, `IteratedJoin.sum_weight`: the weights are nonnegative with sum `1`.
* `IteratedJoin.continuous_weight`, `IteratedJoin.continuous_weight_smul`: the weights are
  continuous, and so is `z ↦ weight z i • g (coord z i)` for every continuous map `g` from `X i`
  to a real topological vector space.
* If a monoid `G` acts on all `X i`, it acts on `IteratedJoin X`, by continuous maps if it does so
  on all `X i`. The weights are invariant (`IteratedJoin.weight_smul`), and
  `coord (g • z) i = g • coord z i` if `weight z i ≠ 0` (`IteratedJoin.coord_smul`). For maps
  into a module this is `IteratedJoin.weight_smul_coord_smul`.
* `isConnBelow_iteratedJoin`, `connGE_iteratedJoin`: the connectivity of the iterated join,
  `conn (X 0 ∗ ⋯ ∗ X m) + 2 ≥ ∑ i, (conn (X i) + 2)`, after Proposition 4.4.3 of J. Matoušek,
  *Using the Borsuk–Ulam Theorem*.
-/

@[expose] public section

noncomputable section

open Topology TopologicalSpace unitInterval

universe u

namespace TopComb

namespace QuotientJoin

variable {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Monoid G] [MulAction G X]
  [MulAction G Y]

/-- The diagonal action on the join of two spaces is by continuous maps. -/
instance instContinuousConstSMul [ContinuousConstSMul G X] [ContinuousConstSMul G Y] :
    ContinuousConstSMul G (QuotientJoin X Y) where
  continuous_const_smul g := isQuotientMap_mk.continuous_iff.2 <| by
    change Continuous fun p : X × Y × I => mk (g • p.1, g • p.2.1, p.2.2)
    exact continuous_mk.comp (by fun_prop)

end QuotientJoin

/-- The iterated join `X 0 ∗ (X 1 ∗ (⋯ ∗ X m))` as an object of the category of spaces. -/
def iteratedJoinTop : (m : ℕ) → (X : Fin (m + 1) → Type u) → [∀ i, TopologicalSpace (X i)] →
    TopCat.{u}
  | 0, X, _ => TopCat.of (X 0)
  | m + 1, X, _ => TopCat.of (QuotientJoin (X 0) (iteratedJoinTop m fun i => X i.succ))

/-- The iterated join `X 0 ∗ (X 1 ∗ (⋯ ∗ X m))` of the spaces `X 0, …, X m`. -/
def IteratedJoin {m : ℕ} (X : Fin (m + 1) → Type u) [∀ i, TopologicalSpace (X i)] : Type u :=
  iteratedJoinTop m X

instance {m : ℕ} (X : Fin (m + 1) → Type u) [∀ i, TopologicalSpace (X i)] :
    TopologicalSpace (IteratedJoin X) :=
  inferInstanceAs (TopologicalSpace (iteratedJoinTop m X))

/-- The action of a monoid on the iterated join of spaces on which it acts. -/
@[instance_reducible]
def iteratedJoinAction (G : Type*) [Monoid G] : (m : ℕ) → (X : Fin (m + 1) → Type u) →
    [∀ i, TopologicalSpace (X i)] → [∀ i, MulAction G (X i)] → MulAction G (iteratedJoinTop m X)
  | 0, X, _, _ => inferInstanceAs (MulAction G (X 0))
  | m + 1, X, _, _ =>
    letI := iteratedJoinAction G m fun i => X i.succ
    inferInstanceAs (MulAction G (QuotientJoin (X 0) (iteratedJoinTop m fun i => X i.succ)))

instance {G : Type*} [Monoid G] {m : ℕ} (X : Fin (m + 1) → Type u) [∀ i, TopologicalSpace (X i)]
    [∀ i, MulAction G (X i)] : MulAction G (IteratedJoin X) :=
  iteratedJoinAction G m X

namespace IteratedJoin

variable {m : ℕ}

/-- The point `t x + (1 - t) z` of the iterated join, for `x` in the first space and `z` in the
iterated join of the others. -/
def cons {X : Fin (m + 2) → Type u} [∀ i, TopologicalSpace (X i)]
    (p : X 0 × IteratedJoin (fun i : Fin (m + 1) => X i.succ) × I) : IteratedJoin X :=
  QuotientJoin.mk p

theorem isQuotientMap_cons {X : Fin (m + 2) → Type u} [∀ i, TopologicalSpace (X i)] :
    IsQuotientMap (cons (X := X)) :=
  QuotientJoin.isQuotientMap_mk

theorem exists_cons {X : Fin (m + 2) → Type u} [∀ i, TopologicalSpace (X i)]
    (z : IteratedJoin X) : ∃ p, cons p = z :=
  QuotientJoin.exists_mk z

theorem eq_of_cons_eq {X : Fin (m + 2) → Type u} [∀ i, TopologicalSpace (X i)]
    {p p' : X 0 × IteratedJoin (fun i : Fin (m + 1) => X i.succ) × I} (h : cons p = cons p') :
    p.2.2 = p'.2.2 ∧ (p.2.2 ≠ 0 → p.1 = p'.1) ∧ (p.2.2 ≠ 1 → p.2.1 = p'.2.1) :=
  QuotientJoin.eq_of_mk_eq h

theorem smul_cons {G : Type*} [Monoid G] {X : Fin (m + 2) → Type u} [∀ i, TopologicalSpace (X i)]
    [∀ i, MulAction G (X i)] (g : G)
    (p : X 0 × IteratedJoin (fun i : Fin (m + 1) => X i.succ) × I) :
    g • cons p = cons (g • p.1, g • p.2.1, p.2.2) :=
  rfl

/-- The weight of the space `X i` at a point of the iterated join. -/
def weight : {m : ℕ} → {X : Fin (m + 1) → Type u} → [∀ i, TopologicalSpace (X i)] →
    IteratedJoin X → Fin (m + 1) → ℝ
  | 0, _, _, _ => fun _ => 1
  | _ + 1, _, _, z =>
    Fin.cons ((Classical.choose (exists_cons z)).2.2 : ℝ) fun i =>
      (1 - ((Classical.choose (exists_cons z)).2.2 : ℝ)) *
        weight (Classical.choose (exists_cons z)).2.1 i

/-- The point of `X i` at a point of the iterated join. If the weight of `X i` is `0`, it is an
arbitrary point. -/
def coord : {m : ℕ} → {X : Fin (m + 1) → Type u} → [∀ i, TopologicalSpace (X i)] →
    IteratedJoin X → (i : Fin (m + 1)) → X i
  | 0, _, _, z => Fin.cons z fun i => i.elim0
  | _ + 1, _, _, z =>
    Fin.cons (Classical.choose (exists_cons z)).1 fun i =>
      coord (Classical.choose (exists_cons z)).2.1 i

section Basic

variable {X : Fin (m + 2) → Type u} [∀ i, TopologicalSpace (X i)]

theorem weight_cons_zero (p : X 0 × IteratedJoin (fun i : Fin (m + 1) => X i.succ) × I) :
    weight (cons p) 0 = p.2.2 := by
  rw [weight, Fin.cons_zero, (eq_of_cons_eq (Classical.choose_spec (exists_cons (cons p)))).1]

theorem weight_cons_succ (p : X 0 × IteratedJoin (fun i : Fin (m + 1) => X i.succ) × I)
    (i : Fin (m + 1)) : weight (cons p) i.succ = (1 - (p.2.2 : ℝ)) * weight p.2.1 i := by
  obtain ⟨h₁, -, h₂⟩ := eq_of_cons_eq (Classical.choose_spec (exists_cons (cons p)))
  rw [weight, Fin.cons_succ, h₁]
  by_cases h : p.2.2 = 1
  · simp [h]
  · rw [h₂ (h₁ ▸ h)]

theorem coord_cons_zero (p : X 0 × IteratedJoin (fun i : Fin (m + 1) => X i.succ) × I)
    (h : p.2.2 ≠ 0) : coord (cons p) 0 = p.1 := by
  obtain ⟨h₁, h₂, -⟩ := eq_of_cons_eq (Classical.choose_spec (exists_cons (cons p)))
  have h₃ := h₂ (by rw [h₁]; exact h)
  rw [coord, Fin.cons_zero, h₃]

theorem coord_cons_succ (p : X 0 × IteratedJoin (fun i : Fin (m + 1) => X i.succ) × I)
    (h : p.2.2 ≠ 1) (i : Fin (m + 1)) : coord (cons p) i.succ = coord p.2.1 i := by
  obtain ⟨h₁, -, h₂⟩ := eq_of_cons_eq (Classical.choose_spec (exists_cons (cons p)))
  have h₃ := h₂ (by rw [h₁]; exact h)
  rw [coord, Fin.cons_succ, h₃]

end Basic

variable {X : Fin (m + 1) → Type u} [∀ i, TopologicalSpace (X i)]

theorem weight_nonneg (z : IteratedJoin X) (i : Fin (m + 1)) : 0 ≤ weight z i := by
  induction m with
  | zero => exact zero_le_one
  | succ m ih =>
    obtain ⟨p, rfl⟩ := exists_cons z
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [weight_cons_zero]
      exact p.2.2.2.1
    · rw [weight_cons_succ]
      exact mul_nonneg (sub_nonneg.2 p.2.2.2.2) (ih _ i)

/-- The weights of a point of the iterated join have sum `1`. -/
theorem sum_weight (z : IteratedJoin X) : ∑ i, weight z i = 1 := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    obtain ⟨p, rfl⟩ := exists_cons z
    rw [Fin.sum_univ_succ, weight_cons_zero]
    simp only [weight_cons_succ]
    rw [← Finset.mul_sum, ih, mul_one, add_sub_cancel]

/-- For a continuous map `g` from `X i` to a real topological vector space, the map
`z ↦ weight z i • g (coord z i)` is continuous on the iterated join. -/
theorem continuous_weight_smul {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [ContinuousSMul ℝ E] (i : Fin (m + 1)) {g : X i → E} (hg : Continuous g) :
    Continuous fun z : IteratedJoin X => weight z i • g (coord z i) := by
  induction m with
  | zero =>
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    have : (fun z : IteratedJoin X => weight z 0 • g (coord z 0)) = g :=
      funext fun z => one_smul ℝ _
    rw [this]
    exact hg
  | succ m ih =>
    refine isQuotientMap_cons.continuous_iff.2 ?_
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · have : (fun z : IteratedJoin X => weight z 0 • g (coord z 0)) ∘ cons =
          fun p => (p.2.2 : ℝ) • g p.1 := by
        funext p
        rw [Function.comp_apply, weight_cons_zero]
        by_cases h : p.2.2 = 0
        · simp [h]
        · rw [coord_cons_zero p h]
      rw [this]
      fun_prop
    · have : (fun z : IteratedJoin X => weight z i.succ • g (coord z i.succ)) ∘ cons =
          fun p => (1 - (p.2.2 : ℝ)) • weight p.2.1 i • g (coord p.2.1 i) := by
        funext p
        rw [Function.comp_apply, weight_cons_succ, mul_smul]
        by_cases h : p.2.2 = 1
        · simp [h]
        · rw [coord_cons_succ p h]
      rw [this]
      have h := (ih i hg).comp
        (continuous_fst.comp (continuous_snd (X := X 0)
          (Y := IteratedJoin (fun i : Fin (m + 1) => X i.succ) × I)))
      exact Continuous.smul (by fun_prop) h

/-- The weights are continuous. -/
theorem continuous_weight (i : Fin (m + 1)) :
    Continuous fun z : IteratedJoin X => weight z i := by
  simpa using continuous_weight_smul (X := X) i (continuous_const (y := (1 : ℝ)))

/-! ### The action -/

section Action

variable {G : Type*} [Monoid G] [∀ i, MulAction G (X i)]

/-- The weights are invariant. -/
theorem weight_smul (g : G) (z : IteratedJoin X) (i : Fin (m + 1)) :
    weight (g • z) i = weight z i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨p, rfl⟩ := exists_cons z
    rw [smul_cons]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [weight_cons_zero]
    · simp only [weight_cons_succ, ih]

/-- The coordinates with nonzero weight are equivariant. -/
theorem coord_smul (g : G) (z : IteratedJoin X) (i : Fin (m + 1)) (h : weight z i ≠ 0) :
    coord (g • z) i = g • coord z i := by
  induction m with
  | zero =>
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rfl
  | succ m ih =>
    obtain ⟨p, rfl⟩ := exists_cons z
    rw [smul_cons]
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · rw [weight_cons_zero] at h
      have h0 : p.2.2 ≠ 0 := fun h0 => h (by rw [h0]; rfl)
      rw [coord_cons_zero (g • p.1, g • p.2.1, p.2.2) h0, coord_cons_zero p h0]
    · rw [weight_cons_succ] at h
      have h1 : p.2.2 ≠ 1 := fun h1 => h (by rw [h1]; simp)
      rw [coord_cons_succ (g • p.1, g • p.2.1, p.2.2) h1, coord_cons_succ p h1]
      exact ih _ i (right_ne_zero_of_mul h)

/-- For an arbitrary function `f` on `X i` with values in a module, the function
`z ↦ weight z i • f (coord z i)` at `g • z`. -/
theorem weight_smul_coord_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (g : G)
    (z : IteratedJoin X) (i : Fin (m + 1)) (f : X i → E) :
    weight (g • z) i • f (coord (g • z) i) = weight z i • f (g • coord z i) := by
  rw [weight_smul]
  by_cases h : weight z i = 0
  · rw [h, zero_smul, zero_smul]
  · rw [coord_smul g z i h]

instance [∀ i, ContinuousConstSMul G (X i)] : ContinuousConstSMul G (IteratedJoin X) := by
  induction m with
  | zero => exact inferInstanceAs (ContinuousConstSMul G (X 0))
  | succ m ih =>
    have := ih (X := fun i => X i.succ)
    exact inferInstanceAs
      (ContinuousConstSMul G (QuotientJoin (X 0) (IteratedJoin fun i => X i.succ)))

end Action

end IteratedJoin

/-! ### Connectivity -/

/-- **Connectivity of an iterated join**: if `X i` is `(a i - 1)`-connected for `i = 0, …, m`,
then `X 0 ∗ ⋯ ∗ X m` is `(∑ i, a i + m - 1)`-connected. The case of two spaces is
Proposition 4.4.3 of J. Matoušek, *Using the Borsuk–Ulam Theorem*. -/
theorem isConnBelow_iteratedJoin {m : ℕ} {X : Fin (m + 1) → Type} [∀ i, TopologicalSpace (X i)]
    {a : Fin (m + 1) → ℕ} (h : ∀ i, IsConnBelow (a i) (X i)) :
    IsConnBelow (∑ i, a i + m) (IteratedJoin X) := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_one]
    exact h 0
  | succ m ih =>
    rw [Fin.sum_univ_succ, show a 0 + ∑ i : Fin (m + 1), a i.succ + (m + 1) =
      a 0 + (∑ i : Fin (m + 1), a i.succ + m) + 1 by ring]
    exact isConnBelow_quotientJoin (h 0) (ih fun i => h i.succ)

/-- **Connectivity of an iterated join**, with integers:
`conn (X 0 ∗ ⋯ ∗ X m) + 2 ≥ ∑ i, (conn (X i) + 2)` for nonempty spaces `X i`. -/
theorem connGE_iteratedJoin {m : ℕ} {X : Fin (m + 1) → Type} [∀ i, TopologicalSpace (X i)]
    {k : Fin (m + 1) → ℤ} (hk : ∀ i, -1 ≤ k i) (h : ∀ i, ConnGE (X i) (k i)) :
    ConnGE (IteratedJoin X) (∑ i, (k i + 2) - 2) := by
  have hc (i) : (((k i + 1).toNat : ℕ) : ℤ) = k i + 1 := Int.toNat_of_nonneg (by linarith [hk i])
  have key := connGE_sub_one_iff.2 (isConnBelow_iteratedJoin (X := X)
    (a := fun i => (k i + 1).toNat) fun i => h i _ (hc i).le)
  refine key.mono (le_of_eq ?_)
  push_cast
  simp only [hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

end TopComb
