module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The join of spaces and its geometric model

Definition 4.2.3 and Proposition 4.2.4 of J. Matoušek, *Using the Borsuk–Ulam Theorem*
(Universitext, 2003). The join `X ∗ Y` (`QuotientJoin X Y`) is the quotient of `X × Y × [0, 1]`
identifying `(x, y, 0) ≈ (x', y, 0)` and `(x, y, 1) ≈ (x, y', 1)`. If `X` and `Y` are compact
subsets of skew affine subspaces `U`, `V` of a finite-dimensional real space (`U ∩ V = ∅` and
`dim aff(U ∪ V) = dim U + dim V + 1`), the union `Z` of the segments `t x + (1 - t) y` is
homeomorphic to `X ∗ Y` through `[(x, y, t)] ↦ t x + (1 - t) y` (`exists_homeomorph_segmentJoin`).

Skewness makes the parameters unique (`eq_of_combination_eq`): the directions of `U` and `V`
meet only in `0`, and the vector between a point of `U` and a point of `V` is not in their sum.
The map from the join is then a continuous bijection from a compact space onto a Hausdorff space.
-/

@[expose] public section

noncomputable section

open Set Module unitInterval

namespace TopComb

/-- The relation of Definition 4.2.3 of J. Matoušek, *Using the Borsuk–Ulam Theorem*: at
`t = 0` the first point does not matter, at `t = 1` the second. -/
def joinSetoid (X Y : Type*) : Setoid (X × Y × I) where
  r a b := a = b ∨ (a.2.2 = 0 ∧ b.2.2 = 0 ∧ a.2.1 = b.2.1) ∨
    (a.2.2 = 1 ∧ b.2.2 = 1 ∧ a.1 = b.1)
  iseqv := by
    refine ⟨fun a => Or.inl rfl, fun {a b} h => ?_, fun {a b c} hab hbc => ?_⟩
    · rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
      · exact Or.inr (Or.inr ⟨h2, h1, h3.symm⟩)
    · rcases hab with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact hbc
      · rcases hbc with rfl | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
        · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
        · exact Or.inr (Or.inl ⟨h1, h5, h3.trans h6⟩)
        · exact absurd (h2.symm.trans h4) zero_ne_one
      · rcases hbc with rfl | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
        · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
        · exact absurd (h4.symm.trans h2) zero_ne_one
        · exact Or.inr (Or.inr ⟨h1, h5, h3.trans h6⟩)

/-- The join `X ∗ Y` of topological spaces (Definition 4.2.3 of J. Matoušek, *Using the
Borsuk–Ulam Theorem*): the quotient of `X × Y × [0, 1]` by `joinSetoid`. -/
def QuotientJoin (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Type _ :=
  Quotient (joinSetoid X Y)

instance (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    TopologicalSpace (QuotientJoin X Y) :=
  inferInstanceAs (TopologicalSpace (Quotient (joinSetoid X Y)))

instance (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] : CompactSpace (QuotientJoin X Y) :=
  inferInstanceAs (CompactSpace (Quotient (joinSetoid X Y)))

/-- The class of `(x, y, t)` in the join. -/
def QuotientJoin.mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p : X × Y × I) :
    QuotientJoin X Y :=
  Quotient.mk _ p

/-- Every point of the join is the class of a triple. -/
theorem QuotientJoin.exists_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (z : QuotientJoin X Y) : ∃ p, QuotientJoin.mk p = z :=
  Quotient.exists_rep z

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two affine subspaces are skew: they are disjoint and the affine hull of their union has
dimension `dim U + dim V + 1`. -/
def IsSkewPair (U V : AffineSubspace ℝ E) : Prop :=
  (U : Set E) ∩ V = ∅ ∧
    finrank ℝ (U ⊔ V).direction = finrank ℝ U.direction + finrank ℝ V.direction + 1

variable {U V : AffineSubspace ℝ E}

omit [FiniteDimensional ℝ E] in
theorem IsSkewPair.ne_bot (h : IsSkewPair U V) : U ≠ ⊥ ∧ V ≠ ⊥ := by
  constructor <;> intro hbot <;> have h2 := h.2 <;> rw [hbot] at h2
  · rw [bot_sup_eq, AffineSubspace.direction_bot, finrank_bot] at h2
    omega
  · rw [sup_bot_eq, AffineSubspace.direction_bot, finrank_bot] at h2
    omega

/-- For skew affine subspaces, the directions meet only in `0`, and the vector between a point of
`U` and a point of `V` is not in the sum of the directions. -/
theorem IsSkewPair.direction (h : IsSkewPair U V) {u₀ v₀ : E} (hu₀ : u₀ ∈ U) (hv₀ : v₀ ∈ V) :
    U.direction ⊓ V.direction = ⊥ ∧ v₀ - u₀ ∉ U.direction ⊔ V.direction := by
  have hdir := h.2
  rw [AffineSubspace.direction_sup hu₀ hv₀, vsub_eq_sub] at hdir
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U.direction V.direction
  have hL : finrank ℝ (ℝ ∙ (v₀ - u₀)) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({v₀ - u₀} : Set E)
  have hle := Submodule.finrank_add_le_finrank_add_finrank (U.direction ⊔ V.direction)
    (ℝ ∙ (v₀ - u₀))
  constructor
  · rw [← Submodule.finrank_eq_zero]
    omega
  · intro hmem
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)] at hdir
    omega

/-- **Uniqueness of the join parameters**: on skew affine subspaces, `t x + (1 - t) y`
determines `t`, `x` when `t ≠ 0`, and `y` when `t ≠ 1`. -/
theorem IsSkewPair.eq_of_combination_eq (h : IsSkewPair U V) {x x' y y' : E} (hx : x ∈ U)
    (hx' : x' ∈ U) (hy : y ∈ V) (hy' : y' ∈ V) {t s : ℝ}
    (heq : t • x + (1 - t) • y = s • x' + (1 - s) • y') :
    t = s ∧ (t ≠ 0 → x = x') ∧ (t ≠ 1 → y = y') := by
  obtain ⟨hinf, hnot⟩ := h.direction hx' hy'
  have ha : x - x' ∈ U.direction := by
    rw [← vsub_eq_sub]
    exact AffineSubspace.vsub_mem_direction hx hx'
  have hb : y - y' ∈ V.direction := by
    rw [← vsub_eq_sub]
    exact AffineSubspace.vsub_mem_direction hy hy'
  have key : t • (x - x') + (1 - t) • (y - y') = (t - s) • (y' - x') := by
    linear_combination (norm := module) heq
  have hts : t = s := by
    by_contra hne
    apply hnot
    have hmem : t • (x - x') + (1 - t) • (y - y') ∈ U.direction ⊔ V.direction :=
      Submodule.add_mem_sup (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb)
    rw [key] at hmem
    have := Submodule.smul_mem _ (t - s)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
  subst hts
  rw [sub_self, zero_smul] at key
  have hzero : t • (x - x') ∈ U.direction ⊓ V.direction := by
    refine ⟨Submodule.smul_mem _ _ ha, ?_⟩
    rw [eq_neg_of_add_eq_zero_left key]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hb)
  rw [hinf, Submodule.mem_bot] at hzero
  refine ⟨rfl, fun ht => ?_, fun ht => ?_⟩
  · rcases smul_eq_zero.mp hzero with h0 | h0
    · exact absurd h0 ht
    · exact sub_eq_zero.mp h0
  · rw [hzero, zero_add] at key
    rcases smul_eq_zero.mp key with h0 | h0
    · exact absurd (by linarith : t = 1) ht
    · exact sub_eq_zero.mp h0

/-- The union of the segments from points of `X` to points of `Y`. -/
def segmentJoin (X Y : Set E) : Set E :=
  {z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ X, ∃ y ∈ Y, z = t • x + (1 - t) • y}

/-- **Geometric join** (Proposition 4.2.4 of J. Matoušek, *Using the Borsuk–Ulam Theorem*, for
compact `X`, `Y`): if `X ⊆ U` and `Y ⊆ V` are compact and `U`, `V` are skew affine subspaces,
then `[(x, y, t)] ↦ t x + (1 - t) y` is a homeomorphism of the join `X ∗ Y` onto the union of the
segments. -/
theorem exists_homeomorph_segmentJoin {X Y : Set E} (hX : IsCompact X) (hY : IsCompact Y)
    (hXU : X ⊆ U) (hYV : Y ⊆ V) (hUV : IsSkewPair U V) :
    ∃ e : QuotientJoin X Y ≃ₜ segmentJoin X Y, ∀ (x : X) (y : Y) (t : I),
      (e (QuotientJoin.mk (x, y, t)) : E) = (t : ℝ) • (x : E) + (1 - (t : ℝ)) • (y : E) := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  let φ : X × Y × I → segmentJoin X Y := fun p =>
    ⟨(p.2.2 : ℝ) • (p.1 : E) + (1 - (p.2.2 : ℝ)) • (p.2.1 : E),
      ⟨p.2.2, p.2.2.2, p.1, p.1.2, p.2.1, p.2.1.2, rfl⟩⟩
  have hφ : Continuous φ := by fun_prop
  have hresp : ∀ a b, (joinSetoid X Y).r a b → φ a = φ b := by
    rintro a b (rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · rfl
    · apply Subtype.ext
      simp [φ, h1, h2, h3]
    · apply Subtype.ext
      simp [φ, h1, h2, h3]
  let Φ : QuotientJoin X Y → segmentJoin X Y := Quotient.lift (s := joinSetoid X Y) φ hresp
  have hΦ : Continuous Φ := hφ.quotient_lift (s := joinSetoid X Y) hresp
  have hinj : Function.Injective Φ := by
    intro a b hab
    induction a using Quotient.inductionOn with | h a => ?_
    induction b using Quotient.inductionOn with | h b => ?_
    have heq := congrArg Subtype.val hab
    obtain ⟨hts, hx, hy⟩ := hUV.eq_of_combination_eq (hXU a.1.2) (hXU b.1.2) (hYV a.2.1.2)
      (hYV b.2.1.2) heq
    have ht : a.2.2 = b.2.2 := Subtype.ext hts
    apply Quotient.sound (s := joinSetoid X Y)
    show (joinSetoid X Y).r a b
    by_cases h0 : (a.2.2 : ℝ) = 0
    · exact Or.inr (Or.inl ⟨Subtype.ext h0, ht ▸ Subtype.ext h0,
        Subtype.ext (hy (by rw [h0]; norm_num))⟩)
    · by_cases h1 : (a.2.2 : ℝ) = 1
      · exact Or.inr (Or.inr ⟨Subtype.ext h1, ht ▸ Subtype.ext h1, Subtype.ext (hx h0)⟩)
      · exact Or.inl (Prod.ext (Subtype.ext (hx h0)) (Prod.ext (Subtype.ext (hy h1)) ht))
  have hsurj : Function.Surjective Φ := by
    rintro ⟨z, t, ht, x, hx, y, hy, rfl⟩
    exact ⟨QuotientJoin.mk (⟨x, hx⟩, ⟨y, hy⟩, ⟨t, ht⟩), rfl⟩
  exact ⟨hΦ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hinj, hsurj⟩),
    fun _ _ _ => rfl⟩

end TopComb
