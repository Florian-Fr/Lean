module

public import TopComb.PolytopeSections.SlicingChambers
import TopComb.Arrangement.FaceCounts.Perturbation
import TopComb.Cuttings.CuttingLowerBounds

/-!
# The number of slicing chambers

Let `P` be a polytope with `n` vertices in a real inner product space of dimension `d`.

* The cocircuit arrangement has at most `C(n, d)` hyperplanes and the sweep arrangement at most
  `C(n, 2)`: `TopComb.PolytopeSections.ncard_cocircuit_hyperplanes_le`,
  `TopComb.PolytopeSections.ncard_sweep_hyperplanes_le`.
* The numbers of open regions are at most `∑_{i ≤ d} C(C(n, d), i)` and `∑_{i ≤ d} C(C(n, 2), i)`,
  where the sums start at `i = 0`:
  `TopComb.PolytopeSections.card_regions_cocircuitArrangement_le`,
  `TopComb.PolytopeSections.card_regions_sweepArrangement_le`. With cells of all dimensions the
  bounds are `∑_{i ≤ d} 2 ^ i C(C(n, d), i)` and `∑_{i ≤ d} 2 ^ i C(C(n, 2), i)`.
* **The number of rotational slicing chambers** of all dimensions is at most
  `(∑_{i ≤ d} 2 ^ i C(C(n, d), i)) (∑_{i ≤ d} 2 ^ i C(n, i)) ≤ 4 n ^ (d² + d) 2 ^ (2 d)`:
  `TopComb.PolytopeSections.ncard_rotationalChambers_le`,
  `TopComb.PolytopeSections.ncard_rotationalChambers_le_pow`.
* **The number of translational slicing chambers** of all dimensions is at most
  `(∑_{i ≤ d} 2 ^ i C(C(n, 2), i)) (2 n + 1) ≤ 6 n ^ (2 d + 1) 2 ^ d`:
  `TopComb.PolytopeSections.ncard_translationalChambers_le`,
  `TopComb.PolytopeSections.ncard_translationalChambers_le_pow`.

The bounds with powers of `n` are for `n ≥ 1`; the constants `4` and `6` do not depend on `d`. The
pairs `(t, 0)` and `(0, β)`, which do not describe hyperplanes, are included in the count.

The number of chambers over one cell of the cocircuit arrangement is bounded by the number of cells
of one central arrangement. If the affine hull of `P` is the whole space, this holds since the
oriented matroid of the vectors `v + t` is constant on the cell. Otherwise there is one vector `t₀`
such that all sign vectors of the vertices with respect to hyperplanes occur in the central
arrangement of `P + t₀`.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Theorem 1.1 (ii), Propositions 3.3 and 3.9.
-/

@[expose] public section

open Module Set TopComb.AffineArrangement
open scoped RealInnerProductSpace

namespace TopComb.PolytopeSections

/-! ### Numerical bounds -/

/-- `∑_{i ≤ d} C(m, i) ≤ 2 m ^ d` for `m ≥ 1`. -/
theorem sum_choose_le_two_mul_pow {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), m.choose i ≤ 2 * m ^ d := by
  rcases hm.eq_or_lt with rfl | hm
  · rcases d with _ | d
    · simp
    · induction d with
      | zero => simp [Finset.sum_range_succ]
      | succ d ih =>
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega)]
        simpa using ih
  · induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ]
      calc _ ≤ 2 * m ^ d + m ^ (d + 1) := add_le_add ih (Nat.choose_le_pow m (d + 1))
        _ ≤ m * m ^ d + m ^ (d + 1) := by gcongr; exact hm
        _ = 2 * m ^ (d + 1) := by ring

theorem sum_choose_le_of_le {k m : ℕ} (h : k ≤ m) (hm : 1 ≤ m) (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), k.choose i ≤ 2 * m ^ d :=
  (Finset.sum_le_sum fun i _ => Nat.choose_le_choose i h).trans (sum_choose_le_two_mul_pow hm d)

theorem sum_two_pow_mul_choose_le_of_le {k m : ℕ} (h : k ≤ m) (hm : 1 ≤ m) (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), 2 ^ i * k.choose i ≤ 2 * (m ^ d * 2 ^ d) := by
  calc _ ≤ ∑ i ∈ Finset.range (d + 1), 2 ^ d * k.choose i := by
        refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ ?_
        exact Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    _ = 2 ^ d * ∑ i ∈ Finset.range (d + 1), k.choose i := by rw [Finset.mul_sum]
    _ ≤ 2 ^ d * (2 * m ^ d) := Nat.mul_le_mul_left _ (sum_choose_le_of_le h hm d)
    _ = _ := by ring

/-! ### Cells and regions of an arrangement with a bounded number of forms -/

section General

variable {ι V : Type*} [Finite ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ}

theorem ncard_faces_le_of_card_le (f : ι → V →ᵃ[ℝ] ℝ) (h : Nat.card ι ≤ m) :
    (faces f).ncard ≤ ∑ i ∈ Finset.range (finrank ℝ V + 1), 2 ^ i * m.choose i := by
  have := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card] at h
  exact (ncard_faces_le f).trans
    (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.choose_le_choose i h))

theorem ncard_regions_le_of_card_le (f : ι → V →ᵃ[ℝ] ℝ) (h : Nat.card ι ≤ m) :
    (regions f).ncard ≤ ∑ i ∈ Finset.range (finrank ℝ V + 1), m.choose i := by
  have := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card] at h
  exact (Cuttings.ncard_regions_le_sum f).trans
    (Finset.sum_le_sum fun i _ => Nat.choose_le_choose i h)

/-- The number of sets `{q | g q = g p}` is the number of values of `g`. -/
theorem ncard_range_fibers {α β : Type*} (g : α → β) :
    (range fun p => {q | g q = g p}).ncard = (range g).ncard := by
  have h : range (fun p => {q | g q = g p}) = (fun b => g ⁻¹' {b}) '' range g := by
    rw [← range_comp]
    rfl
  rw [h]
  refine InjOn.ncard_image ?_
  rintro _ ⟨p, rfl⟩ b _ hb
  have h1 : p ∈ g ⁻¹' {g p} := rfl
  rwa [show g ⁻¹' {g p} = g ⁻¹' {b} from hb] at h1

private theorem ncard_Iio_nat (k : ℕ) : (Iio k).ncard = k := by
  rw [← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio]

/-- A set of pairs has at most `k m` elements if the first entries lie in a set with at most `k`
elements and there are at most `m` pairs with a given first entry. -/
theorem ncard_le_mul_of_fibers {α β : Type*} [Finite α] [Finite β] {S : Set (α × β)} {A : Set α}
    {k m : ℕ} (hA : ∀ p ∈ S, p.1 ∈ A) (hk : A.ncard ≤ k)
    (hm : ∀ a ∈ A, {b | (a, b) ∈ S}.ncard ≤ m) : S.ncard ≤ k * m := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [ncard_eq_toFinset_card' S]
  have h1 := Finset.card_eq_sum_card_fiberwise (s := S.toFinset) (t := A.toFinset) (f := Prod.fst)
    fun p hp => by simpa using hA p (by simpa using hp)
  rw [h1]
  refine (Finset.sum_le_card_nsmul _ _ m fun a ha => ?_).trans ?_
  · refine le_trans (le_of_eq ?_) (hm a (by simpa using ha))
    rw [← ncard_coe_finset, ← ncard_image_of_injective {b | (a, b) ∈ S} (Prod.mk_right_injective a)]
    congr 1
    ext ⟨a', b⟩
    simp only [Finset.coe_filter, mem_toFinset, mem_ofPred_eq, mem_image, Prod.mk_inj]
    constructor
    · rintro ⟨h2, rfl⟩
      exact ⟨b, h2, rfl, rfl⟩
    · rintro ⟨b', h2, rfl, rfl⟩
      exact ⟨h2, rfl⟩
  · rw [smul_eq_mul, ← ncard_eq_toFinset_card']
    exact Nat.mul_le_mul_right _ hk

end General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Set E}

/-! ### The numbers of hyperplanes -/

theorem card_sweepIndex (hP : (P.extremePoints ℝ).Finite) :
    Nat.card {s : Finset (P.extremePoints ℝ) // s.card = 2} =
      (P.extremePoints ℝ).ncard.choose 2 := by
  have := hP.fintype
  rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

/-- **The number of hyperplanes of the sweep arrangement** (Proposition 3.9 of arXiv:2304.14239):
for a set with `n` extreme points there are at most `C(n, 2)` hyperplanes orthogonal to the
difference of two of them. -/
theorem ncard_sweep_hyperplanes_le (hP : (P.extremePoints ℝ).Finite) :
    {A : Set E | ∃ v ∈ P.extremePoints ℝ, ∃ w ∈ P.extremePoints ℝ, v ≠ w ∧
      A = {u | ⟪v - w, u⟫ = 0}}.ncard ≤ (P.extremePoints ℝ).ncard.choose 2 := by
  have hfin : Finite (P.extremePoints ℝ) := hP
  rw [← range_hyperplane_sweepArrangement, ← card_sweepIndex hP, ← image_univ, ← ncard_univ]
  exact ncard_image_le (toFinite _)

theorem card_cocircuitIndex_le (hP : (P.extremePoints ℝ).Finite) :
    Nat.card (CocircuitIndex P) ≤ (P.extremePoints ℝ).ncard.choose (finrank ℝ E) := by
  have := hP.fintype
  refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

variable [FiniteDimensional ℝ E]

/-- **The number of hyperplanes of the cocircuit arrangement** (Proposition 3.3 of
arXiv:2304.14239): for a set with `n` extreme points in dimension `d` there are at most `C(n, d)`
hyperplanes `aff(-v₁, …, -v_d)` for affinely independent extreme points `v₁, …, v_d`. -/
theorem ncard_cocircuit_hyperplanes_le (hP : (P.extremePoints ℝ).Finite) :
    {A : AffineSubspace ℝ E | ∃ v : Fin (finrank ℝ E) → E, (∀ i, v i ∈ P.extremePoints ℝ) ∧
      AffineIndependent ℝ v ∧ A = affineSpan ℝ (range fun i => -v i)}.ncard ≤
        (P.extremePoints ℝ).ncard.choose (finrank ℝ E) := by
  have hfin : Finite (P.extremePoints ℝ) := hP
  rw [← range_hyperplane_cocircuitArrangement, ← image_univ]
  refine (ncard_image_le (toFinite _)).trans ?_
  rw [ncard_univ]
  exact card_cocircuitIndex_le hP

/-! ### The numbers of regions and cells -/

/-- **The number of regions of the cocircuit arrangement** (Proposition 3.3 of arXiv:2304.14239):
for `n` vertices in dimension `d` the complement of the hyperplanes has at most
`∑_{i ≤ d} C(C(n, d), i)` connected components. The sum starts at `i = 0`. -/
theorem card_regions_cocircuitArrangement_le (hP : (P.extremePoints ℝ).Finite) :
    Nat.card (ConnectedComponents (complement (cocircuitArrangement P))) ≤
      ∑ i ∈ Finset.range (finrank ℝ E + 1),
        ((P.extremePoints ℝ).ncard.choose (finrank ℝ E)).choose i := by
  have hfin : Finite (P.extremePoints ℝ) := hP
  rw [natCard_connectedComponents_eq_ncard_regions]
  exact ncard_regions_le_of_card_le _ (card_cocircuitIndex_le hP)

/-- **The number of regions of the sweep arrangement** (Proposition 3.9 of arXiv:2304.14239): for
`n` vertices in dimension `d` the complement of the hyperplanes has at most
`∑_{i ≤ d} C(C(n, 2), i)` connected components. The sum starts at `i = 0`. -/
theorem card_regions_sweepArrangement_le (hP : (P.extremePoints ℝ).Finite) :
    Nat.card (ConnectedComponents (complement (sweepArrangement P))) ≤
      ∑ i ∈ Finset.range (finrank ℝ E + 1), ((P.extremePoints ℝ).ncard.choose 2).choose i := by
  have hfin : Finite (P.extremePoints ℝ) := hP
  rw [natCard_connectedComponents_eq_ncard_regions]
  exact ncard_regions_le_of_card_le _ (card_sweepIndex hP).le

private theorem choose_le_pow_of_pos {n : ℕ} (hn : 1 ≤ n) (k d : ℕ) :
    n.choose k ≤ n ^ k ∧ 1 ≤ n ^ k ∧ (n ^ k) ^ d = n ^ (k * d) :=
  ⟨Nat.choose_le_pow n k, Nat.one_le_pow _ _ hn, (pow_mul n k d).symm⟩

/-- The cocircuit arrangement of `n ≥ 1` points in dimension `d` has at most `2 n ^ (d ^ 2)`
regions. -/
theorem card_regions_cocircuitArrangement_le_pow (hP : (P.extremePoints ℝ).Finite)
    (h0 : (P.extremePoints ℝ).Nonempty) :
    Nat.card (ConnectedComponents (complement (cocircuitArrangement P))) ≤
      2 * (P.extremePoints ℝ).ncard ^ finrank ℝ E ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := choose_le_pow_of_pos ((ncard_pos hP).2 h0) (finrank ℝ E) (finrank ℝ E)
  refine (card_regions_cocircuitArrangement_le hP).trans ((sum_choose_le_of_le h1 h2 _).trans ?_)
  rw [h3, sq]

/-- The sweep arrangement of `n ≥ 1` points in dimension `d` has at most `2 n ^ (2 d)` regions. -/
theorem card_regions_sweepArrangement_le_pow (hP : (P.extremePoints ℝ).Finite)
    (h0 : (P.extremePoints ℝ).Nonempty) :
    Nat.card (ConnectedComponents (complement (sweepArrangement P))) ≤
      2 * (P.extremePoints ℝ).ncard ^ (2 * finrank ℝ E) := by
  obtain ⟨h1, h2, h3⟩ := choose_le_pow_of_pos ((ncard_pos hP).2 h0) 2 (finrank ℝ E)
  refine (card_regions_sweepArrangement_le hP).trans ((sum_choose_le_of_le h1 h2 _).trans ?_)
  rw [h3]

/-- **The number of cells of all dimensions of the cocircuit arrangement** (compare Proposition 3.3
of arXiv:2304.14239). -/
theorem ncard_faces_cocircuitArrangement_le (hP : (P.extremePoints ℝ).Finite) :
    (faces (cocircuitArrangement P)).ncard ≤ ∑ i ∈ Finset.range (finrank ℝ E + 1),
      2 ^ i * ((P.extremePoints ℝ).ncard.choose (finrank ℝ E)).choose i := by
  have hfin : Finite (P.extremePoints ℝ) := hP
  exact ncard_faces_le_of_card_le _ (card_cocircuitIndex_le hP)

/-- **The number of cells of all dimensions of the sweep arrangement** (compare Proposition 3.9 of
arXiv:2304.14239). -/
theorem ncard_faces_sweepArrangement_le (hP : (P.extremePoints ℝ).Finite) :
    (faces (sweepArrangement P)).ncard ≤ ∑ i ∈ Finset.range (finrank ℝ E + 1),
      2 ^ i * ((P.extremePoints ℝ).ncard.choose 2).choose i := by
  have hfin : Finite (P.extremePoints ℝ) := hP
  exact ncard_faces_le_of_card_le _ (card_sweepIndex hP).le

/-- The cocircuit arrangement of `n ≥ 1` points in dimension `d` has at most `2 n ^ (d ^ 2) 2 ^ d`
cells. -/
theorem ncard_faces_cocircuitArrangement_le_pow (hP : (P.extremePoints ℝ).Finite)
    (h0 : (P.extremePoints ℝ).Nonempty) : (faces (cocircuitArrangement P)).ncard ≤
      2 * ((P.extremePoints ℝ).ncard ^ finrank ℝ E ^ 2 * 2 ^ finrank ℝ E) := by
  obtain ⟨h1, h2, h3⟩ := choose_le_pow_of_pos ((ncard_pos hP).2 h0) (finrank ℝ E) (finrank ℝ E)
  refine (ncard_faces_cocircuitArrangement_le hP).trans
    ((sum_two_pow_mul_choose_le_of_le h1 h2 _).trans ?_)
  rw [h3, sq]

/-- The sweep arrangement of `n ≥ 1` points in dimension `d` has at most `2 n ^ (2 d) 2 ^ d`
cells. -/
theorem ncard_faces_sweepArrangement_le_pow (hP : (P.extremePoints ℝ).Finite)
    (h0 : (P.extremePoints ℝ).Nonempty) : (faces (sweepArrangement P)).ncard ≤
      2 * ((P.extremePoints ℝ).ncard ^ (2 * finrank ℝ E) * 2 ^ finrank ℝ E) := by
  obtain ⟨h1, h2, h3⟩ := choose_le_pow_of_pos ((ncard_pos hP).2 h0) 2 (finrank ℝ E)
  refine (ncard_faces_sweepArrangement_le hP).trans
    ((sum_two_pow_mul_choose_le_of_le h1 h2 _).trans ?_)
  rw [h3]

/-! ### Rotational slicing chambers -/

/-- The forms `u ↦ ⟪v + t, u⟫` for all vertices `v` of `P`. -/
private noncomputable def allForms (P : Set E) (t : E) : P.extremePoints ℝ → E →ᵃ[ℝ] ℝ :=
  fun v => (innerₗ E ((v : E) + t)).toAffineMap

omit [FiniteDimensional ℝ E] in
private theorem signVector_allForms (t u : E) :
    signVector (allForms P t) u = fun v : P.extremePoints ℝ => SignType.sign ⟪(v : E) + t, u⟫ :=
  rfl

/-- If the affine hull of `P` is not the whole space, then there is a vector `t₀` such that all sign
vectors of the vertices of `P` with respect to hyperplanes are given by hyperplanes through
`-t₀`. -/
private theorem exists_forall_exists_of_affineSpan_ne_top (hd : affineSpan ℝ P ≠ ⊤) :
    ∃ t₀ : E, ∀ (u : E) (β : ℝ), ∃ u', ∀ v ∈ P, ⟪v + t₀, u'⟫ = ⟪u, v⟫ - β := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨0, fun _ _ => ⟨0, fun _ h => absurd h (notMem_empty _)⟩⟩
  have h1 : (affineSpan ℝ P).direction ≠ ⊤ := fun h => hd
    ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p, subset_affineSpan ℝ _ hp⟩).1 h)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.1 h1)
  have hww : ⟪w, w⟫ ≠ 0 := inner_self_ne_zero.2 hw0
  have h2 : ∀ v ∈ P, ⟪v, w⟫ = ⟪p, w⟫ := fun v hv => by
    have h3 := (Submodule.mem_orthogonal _ _).1 hw (v - p) (AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ _ hv) (subset_affineSpan ℝ _ hp))
    rwa [inner_sub_left, sub_eq_zero] at h3
  let t₀ := ((1 - ⟪p, w⟫) / ⟪w, w⟫) • w
  have h3 : ⟪t₀, w⟫ = 1 - ⟪p, w⟫ := by
    rw [inner_smul_left, conj_trivial, div_mul_cancel₀ _ hww]
  refine ⟨t₀, fun u β => ⟨u - (β + ⟪t₀, u⟫) • w, fun v hv => ?_⟩⟩
  rw [inner_sub_right, inner_smul_right, inner_add_left, inner_add_left, h2 v hv, h3,
    real_inner_comm u v]
  ring

/-- Over each cell of the cocircuit arrangement all sign vectors occur in one central
arrangement. -/
private theorem exists_forall_mem_faces (hP : Convex.IsPolytope P)
    (σ : CocircuitIndex P → SignType) : ∃ t₀ : E, ∀ t u : E,
      signVector (cocircuitArrangement P) t = σ →
        (fun v : P.extremePoints ℝ => SignType.sign ⟪(v : E) + t, u⟫) ∈ faces (allForms P t₀) := by
  by_cases hd : affineSpan ℝ P = ⊤
  · by_cases h0 : ∃ t₀, signVector (cocircuitArrangement P) t₀ = σ
    · obtain ⟨t₀, rfl⟩ := h0
      refine ⟨t₀, fun t u h => ?_⟩
      have h1 : vertexSigns P (innerₗ E u) (-⟪u, t⟫) ∈
          range fun u => vertexSigns P (innerₗ E u) (-⟪u, t⟫) := ⟨u, rfl⟩
      rw [range_vertexSigns_eq hP hd h] at h1
      obtain ⟨u', hu'⟩ := h1
      refine ⟨u', funext fun v => ?_⟩
      have h2 := congrFun hu' v
      simp only [vertexSigns_inner_neg] at h2
      exact h2
    · exact ⟨0, fun t u h => absurd ⟨t, h⟩ h0⟩
  · obtain ⟨t₀, h⟩ := exists_forall_exists_of_affineSpan_ne_top hd
    refine ⟨t₀, fun t u _ => ?_⟩
    obtain ⟨u', hu'⟩ := h u (-⟪u, t⟫)
    refine ⟨u', funext fun v => ?_⟩
    change SignType.sign ⟪(v : E) + t₀, u'⟫ = _
    rw [hu' v v.2.1, ← vertexSigns_inner_neg]
    rfl

/-- **The set of the rotational slicing chambers** of `P`, with cells of all dimensions in both
arrangements. -/
def rotationalChambers (P : Set E) : Set (Set (E × E)) := range (rotationalChamber P)

theorem finite_rotationalChambers (hP : (P.extremePoints ℝ).Finite) :
    (rotationalChambers P).Finite := by
  have hfin : Finite (P.extremePoints ℝ) := hP
  have h : rotationalChambers P ⊆
      range fun b => {q | rotationalSigns P q = b} := by
    rintro _ ⟨p, rfl⟩
    exact ⟨_, rfl⟩
  exact (finite_range _).subset h

/-- **The number of rotational slicing chambers** (compare Proposition 3.3 and Theorem 1.1 (ii) of
arXiv:2304.14239): for a polytope with `n` vertices in dimension `d` there are at most
`(∑_{i ≤ d} 2 ^ i C(C(n, d), i)) (∑_{i ≤ d} 2 ^ i C(n, i))` rotational slicing chambers, with cells
of all dimensions in both arrangements. -/
theorem ncard_rotationalChambers_le (hP : Convex.IsPolytope P) :
    (rotationalChambers P).ncard ≤
      (∑ i ∈ Finset.range (finrank ℝ E + 1),
        2 ^ i * ((P.extremePoints ℝ).ncard.choose (finrank ℝ E)).choose i) *
      ∑ i ∈ Finset.range (finrank ℝ E + 1), 2 ^ i * (P.extremePoints ℝ).ncard.choose i := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  refine (ncard_range_fibers (rotationalSigns P)).le.trans (ncard_le_mul_of_fibers
    (A := faces (cocircuitArrangement P)) ?_
    (ncard_faces_cocircuitArrangement_le hP.extremePoints_finite) fun σ _ => ?_)
  · rintro _ ⟨p, rfl⟩
    exact ⟨p.1, rfl⟩
  · obtain ⟨t₀, h⟩ := exists_forall_mem_faces hP σ
    refine (ncard_le_ncard (t := faces (allForms P t₀)) ?_ (toFinite _)).trans
      (ncard_faces_le_of_card_le _ (Nat.card_coe_set_eq _).le)
    rintro τ ⟨p, hp⟩
    obtain ⟨h1, rfl⟩ := Prod.mk_inj.1 hp
    exact h _ _ h1

/-- **The number of rotational slicing chambers over open regions**: for a polytope with `n`
vertices in dimension `d` the pairs `(t, u)` such that `t` lies in an open region of the cocircuit
arrangement and the hyperplane `{x | ⟪u, x⟫ = -⟪u, t⟫}` contains no vertex of `P` form at most
`(∑_{i ≤ d} C(C(n, d), i)) (∑_{i ≤ d} C(n, i))` rotational slicing chambers. -/
theorem ncard_open_rotationalChambers_le (hP : Convex.IsPolytope P) :
    (rotationalChamber P '' {p | p.1 ∈ complement (cocircuitArrangement P) ∧
      ∀ v ∈ P.extremePoints ℝ, ⟪v + p.1, p.2⟫ ≠ 0}).ncard ≤
      (∑ i ∈ Finset.range (finrank ℝ E + 1),
        ((P.extremePoints ℝ).ncard.choose (finrank ℝ E)).choose i) *
      ∑ i ∈ Finset.range (finrank ℝ E + 1), (P.extremePoints ℝ).ncard.choose i := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  set S := {p : E × E | p.1 ∈ complement (cocircuitArrangement P) ∧
    ∀ v ∈ P.extremePoints ℝ, ⟪v + p.1, p.2⟫ ≠ 0}
  have h0 : rotationalChamber P '' S =
      (fun b => {q | rotationalSigns P q = b}) '' (rotationalSigns P '' S) := by
    rw [image_image]
    rfl
  rw [h0]
  refine (ncard_image_le (toFinite _)).trans (ncard_le_mul_of_fibers
    (A := regions (cocircuitArrangement P)) ?_
    (ncard_regions_le_of_card_le _ (card_cocircuitIndex_le hP.extremePoints_finite)) fun σ _ => ?_)
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p.1, hp.1, rfl⟩
  · obtain ⟨t₀, h⟩ := exists_forall_mem_faces hP σ
    refine (ncard_le_ncard (t := regions (allForms P t₀)) ?_ (toFinite _)).trans
      (ncard_regions_le_of_card_le _ (Nat.card_coe_set_eq _).le)
    rintro τ ⟨p, hpS, hp⟩
    obtain ⟨h1, rfl⟩ := Prod.mk_inj.1 hp
    exact mem_regions_iff.2 ⟨h _ _ h1, fun v hv => hpS.2 v v.2 (sign_eq_zero_iff.1 hv)⟩

/-- **The number of rotational slicing chambers is polynomial in the number of vertices** (Theorem
1.1 (ii) and Proposition 3.3 of arXiv:2304.14239, with an explicit constant): a polytope with
`n ≥ 1` vertices in dimension `d` has at most `4 n ^ (d ^ 2 + d) 2 ^ (2 d)` rotational slicing
chambers, with cells of all dimensions in both arrangements. -/
theorem ncard_rotationalChambers_le_pow (hP : Convex.IsPolytope P) (h0 : P.Nonempty) :
    (rotationalChambers P).ncard ≤
      4 * ((P.extremePoints ℝ).ncard ^ (finrank ℝ E ^ 2 + finrank ℝ E) *
        2 ^ (2 * finrank ℝ E)) := by
  have h1 : 1 ≤ (P.extremePoints ℝ).ncard :=
    (ncard_pos hP.extremePoints_finite).2 (hP.isCompact.extremePoints_nonempty h0)
  obtain ⟨h2, h3, h4⟩ := choose_le_pow_of_pos h1 (finrank ℝ E) (finrank ℝ E)
  refine (ncard_rotationalChambers_le hP).trans ((Nat.mul_le_mul
    (sum_two_pow_mul_choose_le_of_le h2 h3 _)
    (sum_two_pow_mul_choose_le_of_le le_rfl h1 _)).trans (le_of_eq ?_))
  rw [h4]
  ring

/-! ### Translational slicing chambers -/

/-- **The set of the translational slicing chambers** of `P`, with cells of all dimensions in both
arrangements. -/
def translationalChambers (P : Set E) : Set (Set (E × ℝ)) := range (translationalChamber P)

omit [FiniteDimensional ℝ E] in
/-- The cell of the sweep arrangement and the sum of the two numbers that describe the position
determine a translational slicing chamber. -/
private theorem injOn_translationalSigns (hP : (P.extremePoints ℝ).Finite) :
    InjOn (fun b : ({s : Finset (P.extremePoints ℝ) // s.card = 2} → SignType) × ℕ × ℕ =>
      (b.1, b.2.1 + b.2.2)) (range (translationalSigns P)) := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk_inj.1 h
  exact Eq.symm ((mem_translationalChamber_iff hP).2 ⟨Eq.symm h1,
    (vertexSigns_eq_of_numBelow_add_numAtMost_eq hP h1 h2).symm⟩)

omit [FiniteDimensional ℝ E] in
private theorem numBelow_le (hP : (P.extremePoints ℝ).Finite) (u : E) (β : ℝ) :
    numBelow P u β ≤ (P.extremePoints ℝ).ncard := by
  have hfin : Finite (P.extremePoints ℝ) := hP
  rw [← Nat.card_coe_set_eq (P.extremePoints ℝ)]
  exact ncard_le_card _

omit [FiniteDimensional ℝ E] in
private theorem numAtMost_le (hP : (P.extremePoints ℝ).Finite) (u : E) (β : ℝ) :
    numAtMost P u β ≤ (P.extremePoints ℝ).ncard := by
  have hfin : Finite (P.extremePoints ℝ) := hP
  rw [← Nat.card_coe_set_eq (P.extremePoints ℝ)]
  exact ncard_le_card _

omit [FiniteDimensional ℝ E] in
private theorem finite_and_ncard_translationalChambers_le (hP : (P.extremePoints ℝ).Finite) :
    (translationalChambers P).Finite ∧ (translationalChambers P).ncard ≤
      (faces (sweepArrangement P)).ncard * (2 * (P.extremePoints ℝ).ncard + 1) := by
  have hfin : Finite (P.extremePoints ℝ) := hP
  have hsub : (fun b : ({s : Finset (P.extremePoints ℝ) // s.card = 2} → SignType) × ℕ × ℕ =>
      (b.1, b.2.1 + b.2.2)) '' range (translationalSigns P) ⊆
        faces (sweepArrangement P) ×ˢ Iio (2 * (P.extremePoints ℝ).ncard + 1) := by
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    refine ⟨⟨p.1, rfl⟩, ?_⟩
    have h1 := numBelow_le hP p.1 p.2
    have h2 := numAtMost_le hP p.1 p.2
    change numBelow P p.1 p.2 + numAtMost P p.1 p.2 < _
    omega
  have hfin' : (faces (sweepArrangement P) ×ˢ
      Iio (2 * (P.extremePoints ℝ).ncard + 1)).Finite := (toFinite _).prod (finite_Iio _)
  have h1 : (range (translationalSigns P)).Finite :=
    (hfin'.subset hsub).of_finite_image (injOn_translationalSigns hP)
  constructor
  · refine (h1.image fun b => {q | translationalSigns P q = b}).subset ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨_, ⟨p, rfl⟩, rfl⟩
  · refine (ncard_range_fibers (translationalSigns P)).le.trans ?_
    rw [← (injOn_translationalSigns hP).ncard_image]
    refine (ncard_le_ncard hsub hfin').trans ?_
    rw [ncard_prod, ncard_Iio_nat]

omit [FiniteDimensional ℝ E] in
theorem finite_translationalChambers (hP : (P.extremePoints ℝ).Finite) :
    (translationalChambers P).Finite := (finite_and_ncard_translationalChambers_le hP).1

/-- **The number of translational slicing chambers** (compare Proposition 3.9 and Theorem 1.1 (ii)
of arXiv:2304.14239): for `n` vertices in dimension `d` there are at most
`(∑_{i ≤ d} 2 ^ i C(C(n, 2), i)) (2 n + 1)` translational slicing chambers, with cells of all
dimensions in both arrangements. -/
theorem ncard_translationalChambers_le (hP : (P.extremePoints ℝ).Finite) :
    (translationalChambers P).ncard ≤ (∑ i ∈ Finset.range (finrank ℝ E + 1),
      2 ^ i * ((P.extremePoints ℝ).ncard.choose 2).choose i) *
        (2 * (P.extremePoints ℝ).ncard + 1) :=
  (finite_and_ncard_translationalChambers_le hP).2.trans
    (Nat.mul_le_mul_right _ (ncard_faces_sweepArrangement_le hP))

/-- **The number of translational slicing chambers over open regions**: for `n` vertices in
dimension `d` the pairs `(u, β)` such that `u` lies in an open region of the sweep arrangement and
the hyperplane `{x | ⟪u, x⟫ = β}` contains no vertex of `P` form at most
`(∑_{i ≤ d} C(C(n, 2), i)) (n + 1)` translational slicing chambers. -/
theorem ncard_open_translationalChambers_le (hP : (P.extremePoints ℝ).Finite) :
    (translationalChamber P '' {p | p.1 ∈ complement (sweepArrangement P) ∧
      ∀ v ∈ P.extremePoints ℝ, ⟪p.1, v⟫ ≠ p.2}).ncard ≤
      (∑ i ∈ Finset.range (finrank ℝ E + 1), ((P.extremePoints ℝ).ncard.choose 2).choose i) *
        ((P.extremePoints ℝ).ncard + 1) := by
  have hfin : Finite (P.extremePoints ℝ) := hP
  set S := {p : E × ℝ | p.1 ∈ complement (sweepArrangement P) ∧
    ∀ v ∈ P.extremePoints ℝ, ⟪p.1, v⟫ ≠ p.2} with hS
  let g : E × ℝ → ({s : Finset (P.extremePoints ℝ) // s.card = 2} → SignType) × ℕ := fun p =>
    (signVector (sweepArrangement P) p.1, numBelow P p.1 p.2)
  have hg : ∀ p ∈ S, ∀ q ∈ S, g p = g q → translationalChamber P p = translationalChamber P q := by
    intro p hp q hq h
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 h
    have key : ∀ p ∈ S, numAtMost P p.1 p.2 = numBelow P p.1 p.2 := fun p hp => by
      rw [numAtMost, numBelow]
      congr 1
      ext v
      rw [mem_ofPred_eq, mem_ofPred_eq]
      exact ⟨fun h3 => lt_of_le_of_ne h3 (hp.2 v v.2), le_of_lt⟩
    have h3 : translationalSigns P p = translationalSigns P q := by
      rw [translationalSigns, translationalSigns, key p hp, key q hq, h1, h2]
    rw [translationalChamber, translationalChamber, h3]
  have hsub : g '' S ⊆ regions (sweepArrangement P) ×ˢ Iio ((P.extremePoints ℝ).ncard + 1) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p.1, hp.1, rfl⟩, Nat.lt_succ_of_le (numBelow_le hP p.1 p.2)⟩
  have hfin' : (regions (sweepArrangement P) ×ˢ Iio ((P.extremePoints ℝ).ncard + 1)).Finite :=
    (toFinite _).prod (finite_Iio _)
  obtain ⟨T, hTS, hT⟩ := exists_subset_bijOn S (translationalChamber P)
  have hinj : InjOn g T := fun p hp q hq h =>
    hT.injOn hp hq (hg p (hTS hp) q (hTS hq) h)
  rw [← hT.image_eq, hT.injOn.ncard_image, ← hinj.ncard_image]
  refine (ncard_le_ncard ((image_mono hTS).trans hsub) hfin').trans ?_
  rw [ncard_prod, ncard_Iio_nat]
  exact Nat.mul_le_mul_right _ (ncard_regions_le_of_card_le _ (card_sweepIndex hP).le)

/-- **The number of translational slicing chambers is polynomial in the number of vertices**
(Theorem 1.1 (ii) and Proposition 3.9 of arXiv:2304.14239, with an explicit constant): for `n ≥ 1`
vertices in dimension `d` there are at most `6 n ^ (2 d + 1) 2 ^ d` translational slicing chambers,
with cells of all dimensions in both arrangements. -/
theorem ncard_translationalChambers_le_pow (hP : (P.extremePoints ℝ).Finite)
    (h0 : (P.extremePoints ℝ).Nonempty) : (translationalChambers P).ncard ≤
      6 * ((P.extremePoints ℝ).ncard ^ (2 * finrank ℝ E + 1) * 2 ^ finrank ℝ E) := by
  have h1 : 1 ≤ (P.extremePoints ℝ).ncard := (ncard_pos hP).2 h0
  refine (finite_and_ncard_translationalChambers_le hP).2.trans ((Nat.mul_le_mul
    (ncard_faces_sweepArrangement_le_pow hP h0)
    (show 2 * (P.extremePoints ℝ).ncard + 1 ≤ 3 * (P.extremePoints ℝ).ncard by omega)).trans
      (le_of_eq ?_))
  ring

end TopComb.PolytopeSections
