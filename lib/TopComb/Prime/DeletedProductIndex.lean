module

public import TopComb.Index.GIndexBounds
public import TopComb.Prime.TargetComplex
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# The `ℤ/p`-index of the deleted product of `ℝ^d`

For a prime `p`, the `p`-fold deleted product `(ℝ^d)^p_Δ` (`CyclicIndex.DeletedProduct p d`) is
the space of `p`-tuples `x : ℤ/p → ℝ^d` whose entries are not all equal, with the cyclic shift
`(k • x)_i = x_{i - k}` of `ℤ/p` (as `Multiplicative (ZMod p)`); the shift `ν` of J. Matoušek,
*Using the Borsuk–Ulam Theorem*, `(νx)_i = x_{i+1}`, is the element `-1`.

* `gIndex_deletedProduct_le`: `ind_{ℤ/p} (ℝ^d)^p_Δ ≤ d(p - 1) - 1` (the first inequality of
  Proposition 6.3.2 of the book). Instead of the radial projection to a sphere of the book, the
  map `radialMap` sends `x` to the point with barycentric coordinates
  `(max_i x_{i,j} - x_{i,j}) / A(x)` at the vertex `⟨j, i⟩` of the join of `d` copies of the
  boundary of the simplex on `ℤ/p` (`joinBoundaryCx`; `A(x)` normalizes). This complex is free and
  of dimension `d(p - 1) - 1`, so Proposition 6.2.4(v) applies
  (`GIndex.gIndex_le_of_dimension_le`).
* `exists_forall_smul_eq` (Theorem 6.3.3 of the book): if `ind_{ℤ/p} X ≥ d(p - 1)`, every map
  `f : X → ℝ^d` identifies a whole orbit: `f (k • x) = f x` for all `k`.

## References

* J. Matoušek, *Using the Borsuk–Ulam Theorem*, Proposition 6.3.2 and Theorem 6.3.3.
-/

noncomputable section

open Finset AbstractSimplicialComplex

namespace TopComb.CyclicIndex

variable (p d : ℕ)

/-- The `p`-fold deleted product `(ℝ^d)^p_Δ`: the tuples `x : ℤ/p → ℝ^d` whose entries are not all
equal. -/
abbrev DeletedProduct : Type :=
  {x : ZMod p → EuclideanSpace ℝ (Fin d) // ∃ i j, x i ≠ x j}

variable {p d}

/-- The cyclic shift `(k • x)_i = x_{i - k}` on `(ℝ^d)^p_Δ`. -/
instance : MulAction (Multiplicative (ZMod p)) (DeletedProduct p d) where
  smul k x := ⟨fun i => x.1 (i - Multiplicative.toAdd k), by
    obtain ⟨i, j, hij⟩ := x.2
    exact ⟨i + Multiplicative.toAdd k, j + Multiplicative.toAdd k, by simpa using hij⟩⟩
  one_smul x := Subtype.ext (funext fun i => by simp [HSMul.hSMul])
  mul_smul k l x := Subtype.ext (funext fun i => by
    change x.1 (i - Multiplicative.toAdd (k * l)) = x.1 (i - Multiplicative.toAdd k -
      Multiplicative.toAdd l)
    rw [toAdd_mul, sub_add_eq_sub_sub])

theorem smul_val (k : Multiplicative (ZMod p)) (x : DeletedProduct p d) (i : ZMod p) :
    (k • x).1 i = x.1 (i - Multiplicative.toAdd k) := rfl

instance : ContinuousConstSMul (Multiplicative (ZMod p)) (DeletedProduct p d) :=
  ⟨fun k => continuous_induced_rng.2 (continuous_pi fun i =>
    (continuous_apply (i - Multiplicative.toAdd k)).comp continuous_subtype_val)⟩

/-! ### The target complex -/

section Target

variable [Fact p.Prime]

/-- The join of `d` copies of the boundary of the simplex on `ℤ/p`. -/
abbrev targetComplex (p d : ℕ) [Fact p.Prime] : AbstractSimplicialComplex (Σ _ : Fin d, ZMod p) :=
  joinBoundaryCx (ZMod p) d

instance : MulAction (Multiplicative (ZMod p)) (targetComplex p d).Realization :=
  (targetComplex p d).realizationMulAction _

instance : ContinuousConstSMul (Multiplicative (ZMod p)) (targetComplex p d).Realization :=
  (targetComplex p d).continuousConstSMul_realization _

omit [Fact p.Prime] in
/-- A face of the join of `d` simplex boundaries on a finite label set `α` has at most
`d (|α| - 1)` vertices. -/
theorem card_le_of_mem_joinBoundaryCx {α : Type*} [Fintype α] [Nontrivial α]
    {σ : Finset (Σ _ : Fin d, α)} (hσ : σ ∈ joinBoundaryCx α d) :
    σ.card ≤ d * (Fintype.card α - 1) := by
  classical
  have hσeq : σ = univ.sigma fun j => univ.filter fun i => (⟨j, i⟩ : Σ _ : Fin d, α) ∈ σ := by
    ext ⟨j, i⟩
    simp
  rw [hσeq, card_sigma]
  calc ∑ j, (univ.filter fun i => (⟨j, i⟩ : Σ _ : Fin d, α) ∈ σ).card
      ≤ ∑ _j : Fin d, (Fintype.card α - 1) := by
        refine sum_le_sum fun j _ => ?_
        obtain ⟨i, hi⟩ := hσ.2 j
        have hlt : (univ.filter fun i => (⟨j, i⟩ : Σ _ : Fin d, α) ∈ σ).card <
            (univ : Finset α).card :=
          card_lt_card (filter_ssubset.mpr ⟨i, mem_univ _, hi⟩)
        rw [card_univ] at hlt
        omega
    _ = d * (Fintype.card α - 1) := by simp

theorem dimension_targetComplex_le :
    (targetComplex p d).dimension ≤ ((d * (p - 1) - 1 : ℕ) : WithBot ℕ∞) := by
  rw [dimension_le_iff]
  intro σ hσ
  have h := Nat.sub_le_sub_right (card_le_of_mem_joinBoundaryCx hσ) 1
  rw [ZMod.card] at h
  exact_mod_cast h

/-- `ℤ/p` acts freely on the realization of the target complex. -/
theorem isFreeAction_targetComplex :
    IsFreeAction (Multiplicative (ZMod p)) (targetComplex p d).Realization := by
  refine IsSimplicialAction.isFreeAction_realization_of_trivial_stabilizer _ _
    fun g σ hσ hmap => joinBoundaryCx_trivial_stabilizer (fun g hg a b => ?_) g hσ hmap
  have hc : Multiplicative.toAdd g ≠ 0 := fun h => hg (by rw [← ofAdd_toAdd g, h, ofAdd_zero])
  refine ⟨((b - a) * (Multiplicative.toAdd g)⁻¹).val, ?_⟩
  change Multiplicative.toAdd (g ^ _) + a = b
  rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hc, mul_one,
    sub_add_cancel]

theorem gIndex_targetComplex_le :
    GIndex.gIndex (Multiplicative (ZMod p)) (targetComplex p d).Realization ≤
      ((d * (p - 1) - 1 : ℕ) : WithBot ℕ∞) :=
  GIndex.gIndex_le_of_dimension_le _ isFreeAction_targetComplex dimension_targetComplex_le

end Target

/-! ### The radial map -/

section Radial

variable [NeZero p]

/-- `M_j(x) = max_i x_{i,j}`. -/
def colMax (x : ZMod p → EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℝ :=
  univ.sup' univ_nonempty fun i => x i j

/-- `a_{j,i}(x) = M_j(x) - x_{i,j}`, at the vertex `⟨j, i⟩`. -/
def gap (x : ZMod p → EuclideanSpace ℝ (Fin d)) (w : Σ _ : Fin d, ZMod p) : ℝ :=
  colMax x w.1 - x w.2 w.1

/-- `A(x) = ∑_{j,i} a_{j,i}(x)`. -/
def gapSum (x : ZMod p → EuclideanSpace ℝ (Fin d)) : ℝ := ∑ w, gap x w

/-- The barycentric coordinates `a_{j,i}(x) / A(x)`. -/
def radial (x : ZMod p → EuclideanSpace ℝ (Fin d)) (w : Σ _ : Fin d, ZMod p) : ℝ :=
  gap x w / gapSum x

theorem gap_nonneg (x : ZMod p → EuclideanSpace ℝ (Fin d)) (w : Σ _ : Fin d, ZMod p) :
    0 ≤ gap x w :=
  sub_nonneg.mpr (le_sup' (fun i => x i w.1) (mem_univ w.2))

theorem exists_gap_eq_zero (x : ZMod p → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ∃ i, gap x ⟨j, i⟩ = 0 := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := ZMod p)) fun i => x i j
  exact ⟨i, by simp [gap, colMax, hi]⟩

theorem gapSum_pos (x : DeletedProduct p d) : 0 < gapSum x.1 := by
  refine lt_of_le_of_ne (sum_nonneg fun w _ => gap_nonneg _ w) fun h => ?_
  have h0 := (sum_eq_zero_iff_of_nonneg fun w _ => gap_nonneg x.1 w).mp h.symm
  obtain ⟨i, i', hii'⟩ := x.2
  apply hii'
  ext j
  have h1 := h0 ⟨j, i⟩ (mem_univ _)
  have h2 := h0 ⟨j, i'⟩ (mem_univ _)
  simp only [gap, sub_eq_zero] at h1 h2
  exact h1.symm.trans h2

theorem continuous_colMax (j : Fin d) :
    Continuous fun x : ZMod p → EuclideanSpace ℝ (Fin d) => colMax x j :=
  Continuous.finset_sup'_apply univ_nonempty fun i _ =>
    (PiLp.continuous_apply 2 _ j).comp (continuous_apply i)

theorem continuous_gap (w : Σ _ : Fin d, ZMod p) :
    Continuous fun x : ZMod p → EuclideanSpace ℝ (Fin d) => gap x w :=
  (continuous_colMax w.1).sub ((PiLp.continuous_apply 2 _ w.1).comp (continuous_apply w.2))

theorem colMax_smul (k : Multiplicative (ZMod p)) (x : DeletedProduct p d) (j : Fin d) :
    colMax (k • x).1 j = colMax x.1 j := by
  refine le_antisymm (sup'_le _ _ fun i _ => ?_) (sup'_le _ _ fun i _ => ?_)
  · exact le_sup' (fun i => x.1 i j) (mem_univ _)
  · have e : (k • x).1 (i + Multiplicative.toAdd k) = x.1 i := by
      rw [smul_val, add_sub_cancel_right]
    calc x.1 i j = (k • x).1 (i + Multiplicative.toAdd k) j := by rw [e]
      _ ≤ colMax (k • x).1 j := le_sup' (fun i => (k • x).1 i j) (mem_univ _)

theorem gap_smul (k : Multiplicative (ZMod p)) (x : DeletedProduct p d) (w : Σ _ : Fin d, ZMod p) :
    gap (k • x).1 w = gap x.1 ⟨w.1, w.2 - Multiplicative.toAdd k⟩ := by
  simp only [gap, colMax_smul, smul_val]

theorem gapSum_smul (k : Multiplicative (ZMod p)) (x : DeletedProduct p d) :
    gapSum (k • x).1 = gapSum x.1 := by
  simp only [gapSum, gap_smul, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  exact Fintype.sum_equiv (Equiv.subRight (Multiplicative.toAdd k)) _ _ fun i => rfl

variable [Fact p.Prime]

/-- The point of the target complex with barycentric coordinates `radial x`. -/
def radialFun (x : DeletedProduct p d) : (targetComplex p d).Realization :=
  ⟨Finsupp.equivFunOnFinite.symm (radial x.1), by
    rw [TauCeti.mem_standardGeometricComplex_space_iff]
    refine ⟨fun w => div_nonneg (gap_nonneg _ w) (gapSum_pos x).le, ?_, ?_⟩
    · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp only [Finsupp.coe_equivFunOnFinite_symm, radial, ← sum_div]
      exact div_self (gapSum_pos x).ne'
    · refine ⟨Finsupp.support_nonempty_iff.mpr fun h0 => ?_, fun j => ?_⟩
      · obtain ⟨w, hw⟩ : ∃ w, gap x.1 w ≠ 0 := by
          by_contra! h
          exact (gapSum_pos x).ne' (sum_eq_zero fun w _ => h w)
        have h' := DFunLike.congr_fun h0 w
        simp only [Finsupp.coe_equivFunOnFinite_symm, radial, Finsupp.coe_zero, Pi.zero_apply,
          div_eq_zero_iff] at h'
        exact h'.elim hw (gapSum_pos x).ne'
      · obtain ⟨i, hi⟩ := exists_gap_eq_zero x.1 j
        refine ⟨i, ?_⟩
        rw [Finsupp.mem_support_iff, Finsupp.coe_equivFunOnFinite_symm, not_not, radial, hi,
          zero_div]⟩

theorem continuous_radialFun : Continuous (radialFun (p := p) (d := d)) := by
  let K := targetComplex p d
  let C : Set K.Realization := {x | (x.1.support : Set (Σ _ : Fin d, ZMod p)) ⊆ Set.univ}
  have hC : IsCompact C := K.isCompact_setOf_support_subset Set.univ Set.finite_univ
  let F' : DeletedProduct p d → C := fun x ↦ ⟨radialFun x, by simp [C]⟩
  have hF' : Continuous F' := by
    refine (K.isClosedEmbedding_realization_coe_restrict hC).continuous_iff.2 (continuous_pi ?_)
    intro w
    exact ((continuous_gap w).comp continuous_subtype_val).div
      ((continuous_finsetSum _ fun w _ => continuous_gap w).comp continuous_subtype_val)
      fun x => (gapSum_pos x).ne'
  exact continuous_subtype_val.comp hF'

theorem radialFun_smul (k : Multiplicative (ZMod p)) (x : DeletedProduct p d) :
    radialFun (k • x) = k • radialFun x := by
  apply Subtype.ext
  rw [realizationMulAction_smul_val]
  ext w
  have hw : w = k • (k⁻¹ • w) := (smul_inv_smul k w).symm
  conv_rhs => rw [hw, Finsupp.mapDomain_apply_of_injective (MulAction.injective k)]
  obtain ⟨j, i⟩ := w
  change gap (k • x).1 ⟨j, i⟩ / gapSum (k • x).1 = gap x.1 _ / gapSum x.1
  rw [gap_smul, gapSum_smul]
  congr 2
  rw [Sigma.smul_mk]
  refine Sigma.ext rfl (heq_of_eq ?_)
  change i - Multiplicative.toAdd k = Multiplicative.toAdd k⁻¹ + i
  rw [toAdd_inv]
  abel

/-- The `ℤ/p`-map `(ℝ^d)^p_Δ → |targetComplex p d|`. -/
def radialMap :
    EquivariantMap (Multiplicative (ZMod p)) (DeletedProduct p d) (targetComplex p d).Realization
    where
  toFun := radialFun
  continuous_toFun := continuous_radialFun
  map_smul' := radialFun_smul

/-- **The `ℤ/p`-index of the deleted product of `ℝ^d`.** The first inequality of Proposition
6.3.2 of J. Matoušek, *Using the Borsuk–Ulam Theorem*: for a prime `p`,
`ind_{ℤ/p} (ℝ^d)^p_Δ ≤ d(p - 1) - 1`. -/
theorem gIndex_deletedProduct_le :
    GIndex.gIndex (Multiplicative (ZMod p)) (DeletedProduct p d) ≤
      ((d * (p - 1) - 1 : ℕ) : WithBot ℕ∞) :=
  (GIndex.gIndex_mono radialMap).trans gIndex_targetComplex_le

/-- `ind_{ℤ/p} (ℝ^d)^p_Δ < d(p - 1)`, also for `d = 0`, where the deleted product is empty. -/
theorem gIndex_deletedProduct_lt :
    GIndex.gIndex (Multiplicative (ZMod p)) (DeletedProduct p d) <
      ((d * (p - 1) : ℕ) : WithBot ℕ∞) := by
  rcases Nat.eq_zero_or_pos (d * (p - 1)) with h | h
  · have hd : d = 0 := by
      rcases Nat.mul_eq_zero.mp h with hd | hp
      · exact hd
      · exact absurd hp (by have := (Fact.out : p.Prime).two_le; omega)
    subst hd
    have : IsEmpty (DeletedProduct p 0) := ⟨fun x => by
      obtain ⟨i, j, hij⟩ := x.2
      exact hij (Subsingleton.elim _ _)⟩
    rw [GIndex.gIndex_eq_bot_iff.mpr this, h]
    exact WithBot.bot_lt_coe _
  · refine gIndex_deletedProduct_le.trans_lt ?_
    exact_mod_cast (by omega : d * (p - 1) - 1 < d * (p - 1))

end Radial

/-- **`p`-fold coincidence points.** Theorem 6.3.3 of J. Matoušek, *Using the Borsuk–Ulam
Theorem*: let `p` be a prime and `X` a `ℤ/p`-space with `ind_{ℤ/p} X ≥ d(p - 1)`. Then every map
`f : X → ℝ^d` is constant on some orbit: there is `x` with `f (k • x) = f x` for all `k ∈ ℤ/p`. -/
theorem exists_forall_smul_eq [Fact p.Prime] {X : Type*} [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod p)) X] [ContinuousConstSMul (Multiplicative (ZMod p)) X]
    (h : ((d * (p - 1) : ℕ) : WithBot ℕ∞) ≤ GIndex.gIndex (Multiplicative (ZMod p)) X)
    (f : C(X, EuclideanSpace ℝ (Fin d))) :
    ∃ x, ∀ k : Multiplicative (ZMod p), f (k • x) = f x := by
  by_contra! hf
  let F : X → DeletedProduct p d := fun x =>
    ⟨fun i => f (Multiplicative.ofAdd (-i) • x), by
      obtain ⟨k, hk⟩ := hf x
      exact ⟨-Multiplicative.toAdd k, 0, by simpa using hk⟩⟩
  have hF : Continuous F := Continuous.subtype_mk (continuous_pi fun i =>
    f.continuous.comp (continuous_const_smul _)) _
  let Φ : EquivariantMap (Multiplicative (ZMod p)) X (DeletedProduct p d) :=
    ⟨⟨F, hF⟩, fun k x => Subtype.ext (funext fun i => by
      change f (Multiplicative.ofAdd (-i) • k • x) = f (Multiplicative.ofAdd (-(i -
        Multiplicative.toAdd k)) • x)
      rw [smul_smul]
      congr 2
      simp only [neg_sub]
      rw [← ofAdd_toAdd k, ← ofAdd_add, toAdd_ofAdd]
      congr 1
      abel)⟩
  exact (lt_irrefl _) ((h.trans (GIndex.gIndex_mono Φ)).trans_lt gIndex_deletedProduct_lt)

end TopComb.CyclicIndex
