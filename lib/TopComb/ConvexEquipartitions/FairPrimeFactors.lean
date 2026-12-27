module

public import TopComb.ConvexEquipartitions.FairSeparation
public import TopComb.ConvexEquipartitions.PrimePowerZeros
public import TopComb.PowerDiagrams.ConvexBodyParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat

@[expose] public section

/-!
# Convex fair partitions: induction over the prime factors

Let `K` be a set in the support of a measure with a density on a Euclidean space of dimension
`d ≥ 2`. The convex bodies in `K` with interior points form the space `BodiesIn K`, with the
Hausdorff distance. For every number `m ≥ 1` of parts there is a separating set of pairs `(C, y)`
such that `C` has a partition into `m` convex bodies with equal values of `d - 1` measures, on which
a given continuous function has the value `y` (`exists_isSeparating_isEqualPartition`). The proof is
by induction over the prime factors of `m`: it starts with the graph of the function, and the step
for a prime is `IsSeparating.equalPartsSet` for the power diagrams with parts of equal measure, with
the zero property `zeroProperty_of_isPrimePow` as the topological input.

* `IsEqualPartition μ C D`: the convex bodies `D i` have interior points, their union is `C`, their
  interiors are pairwise disjoint, and `μ j (D i) = μ j C / m` for the measures `μ j`;
* `exists_isEqualPartition_of_subset_support`: the partition for a convex body `K` in the support of
  the first measure.

## References

* A. Akopyan, S. Avvakumov, R. Karasev, *Convex fair partitions into an arbitrary number of pieces*,
  Adv. Math. (2026) (arXiv:1804.03057), Sections 4 and 5 and Appendix 7.
-/

open Set MeasureTheory Module
open scoped Topology ENNReal

namespace TopComb.ConvexEquipartitions

variable {ι κ J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-! ### Partitions into convex bodies with equal measures -/

/-- **Convex partitions with parts of equal measure**: the convex bodies `D i` have interior points,
their union is `C`, their interiors are pairwise disjoint, and each of the measures `μ j` gives the
same value `μ j C / m` to all parts, where `m` is the number of parts. -/
structure IsEqualPartition [Fintype ι] (μ : J → Measure E) (C : Set E) (D : ι → ConvexBody E) :
    Prop where
  interior_nonempty : ∀ i, (interior (D i : Set E)).Nonempty
  iUnion_eq : ⋃ i, (D i : Set E) = C
  disjoint_interior : Pairwise fun i j => Disjoint (interior (D i : Set E)) (interior (D j : Set E))
  measure_eq : ∀ j i, μ j (D i : Set E) = μ j C / Fintype.card ι

namespace IsEqualPartition

variable [Fintype ι] [Fintype κ] {μ : J → Measure E} {C : Set E}

/-- The partition with one part. -/
theorem of_unique [Unique ι] (C : ConvexBody E) (hC : (interior (C : Set E)).Nonempty) :
    IsEqualPartition μ C fun _ : ι => C where
  interior_nonempty _ := hC
  iUnion_eq := iUnion_const _
  disjoint_interior i j hij := (hij (Subsingleton.elim i j)).elim
  measure_eq j i := by simp

/-- The index set can be replaced by an equivalent one. -/
theorem comp_equiv {D : ι → ConvexBody E} (h : IsEqualPartition μ C D) (e : κ ≃ ι) :
    IsEqualPartition μ C (D ∘ e) where
  interior_nonempty i := h.interior_nonempty (e i)
  iUnion_eq := (e.surjective.iUnion_comp fun i => (D i : Set E)).trans h.iUnion_eq
  disjoint_interior i j hij := h.disjoint_interior (e.injective.ne hij)
  measure_eq j i := by rw [Fintype.card_congr e]; exact h.measure_eq j (e i)

/-- **Partitions of the parts** give a partition of the whole. -/
theorem prod {D : ι → ConvexBody E} (h : IsEqualPartition μ C D) {D' : ι → κ → ConvexBody E}
    (h' : ∀ i, IsEqualPartition μ (D i) (D' i)) :
    IsEqualPartition μ C fun p : ι × κ => D' p.1 p.2 where
  interior_nonempty p := (h' p.1).interior_nonempty p.2
  iUnion_eq := by
    rw [iUnion_prod', ← h.iUnion_eq]
    exact iUnion_congr fun i => (h' i).iUnion_eq
  disjoint_interior := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ hne
    by_cases hi : i = i'
    · subst hi
      exact (h' i).disjoint_interior fun hk => hne (Prod.ext rfl hk)
    · have hsub (i : ι) (k : κ) : (D' i k : Set E) ⊆ D i :=
        (subset_iUnion (fun k => (D' i k : Set E)) k).trans (h' i).iUnion_eq.subset
      exact (h.disjoint_interior hi).mono (interior_mono (hsub i k)) (interior_mono (hsub i' k'))
  measure_eq j p := by
    rw [(h' p.1).measure_eq, h.measure_eq, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv,
      div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _))
        (.inl (ENNReal.natCast_ne_top _)), mul_assoc]

end IsEqualPartition

section Sum

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}

/-- Convex sets with disjoint interiors overlap in a null set, for a measure with a density. -/
theorem measure_inter_eq_zero_of_disjoint_interior (hμ : μ ≪ volume) {A B : Set E}
    (hA : Convex ℝ A) (hB : Convex ℝ B) (h : Disjoint (interior A) (interior B)) :
    μ (A ∩ B) = 0 := by
  refine hμ (measure_mono_null (fun x hx => ?_)
    (measure_union_null (hA.addHaar_frontier volume) (hB.addHaar_frontier volume)))
  by_cases hxA : x ∈ interior A
  · exact .inr ⟨subset_closure hx.2, fun hxB => disjoint_left.1 h hxA hxB⟩
  · exact .inl ⟨subset_closure hx.1, hxA⟩

/-- The measure of a union of convex bodies with pairwise disjoint interiors, for a measure with a
density. -/
theorem measure_iUnion_convexBody [Fintype ι] (hμ : μ ≪ volume) {D : ι → ConvexBody E}
    (h : Pairwise fun i j => Disjoint (interior (D i : Set E)) (interior (D j : Set E))) :
    μ (⋃ i, (D i : Set E)) = ∑ i, μ (D i) := by
  rw [measure_iUnion₀ (fun i j hij => measure_inter_eq_zero_of_disjoint_interior hμ (D i).convex
    (D j).convex (h hij)) fun i => (D i).isClosed.nullMeasurableSet, tsum_fintype]

/-- If a measure with a density has the same value on all parts, then this value is determined. -/
theorem measure_eq_div_card [Fintype ι] (hμ : μ ≪ volume) {D : ι → ConvexBody E}
    (h : Pairwise fun i j => Disjoint (interior (D i : Set E)) (interior (D j : Set E)))
    (he : ∀ i j, μ (D i : Set E) = μ (D j)) (i : ι) :
    μ (D i : Set E) = μ (⋃ i, (D i : Set E)) / Fintype.card ι := by
  have : Nonempty ι := ⟨i⟩
  rw [measure_iUnion_convexBody hμ h, Finset.sum_congr rfl fun j _ => he j i, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_comm, ENNReal.mul_div_cancel_right
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

end Sum

/-! ### The convex bodies in a set and their parts -/

omit [MeasurableSpace E] in
/-- **The convex bodies with interior points in the set `K`**, with the Hausdorff distance. -/
abbrev BodiesIn (K : Set E) : Type _ :=
  {C : ConvexBody E // (C : Set E) ⊆ K ∧ (interior (C : Set E)).Nonempty}

variable [FiniteDimensional ℝ E] [BorelSpace E]

section Parts

variable {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {K : Set E} {d n : ℕ}

/-- The body `C` in the support of `μ` as an element of `FullBody μ`. -/
def BodiesIn.toFullBody (hK : K ⊆ μ.support) (C : BodiesIn K) : FullBody μ :=
  ⟨C.1, C.2.2, C.2.1.trans hK⟩

/-- **The `i`-th part of `C` for the configuration `x`**: the part of the power diagram with the
sites `e (x i)` that divides `C` into parts of equal measure. Here `e` is an isomorphism of `ℝ^d`
with the space. -/
noncomputable def BodiesIn.part (hμ : μ ≪ volume) (hK : K ⊆ μ.support)
    (e : (Fin d → ℝ) ≃L[ℝ] E) (C : BodiesIn K) (x : Sites d n) (i : Fin n) : BodiesIn K :=
  let P := (C.toFullBody hK).equalPart hμ ⟨e ∘ x.1, e.injective.comp x.2⟩ i
  ⟨P.1, ((C.toFullBody hK).equalPart_subset hμ _ i).trans C.2.1, P.2.1⟩

variable (hμ : μ ≪ volume) (hK : K ⊆ μ.support) (e : (Fin d → ℝ) ≃L[ℝ] E)

theorem BodiesIn.continuous_part (i : Fin n) :
    Continuous fun p : BodiesIn K × Sites d n => p.1.part hμ hK e p.2 i := by
  have h1 : Continuous fun p : BodiesIn K × Sites d n =>
      ((p.1.toFullBody hK, ⟨e ∘ p.2.1, e.injective.comp p.2.2⟩) :
        FullBody μ × {x : Fin n → E // Function.Injective x}) := by
    refine ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      (Continuous.subtype_mk (continuous_pi fun j => ?_) _)
    exact e.continuous.comp ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
  exact (continuous_subtype_val.comp ((FullBody.continuous_equalPart hμ i).comp h1)).subtype_mk _

theorem BodiesIn.part_permuteSites (C : BodiesIn K) (σ : Equiv.Perm (Fin n)) (x : Sites d n)
    (i : Fin n) : C.part hμ hK e (permuteSites σ x) i = C.part hμ hK e x (σ⁻¹ i) :=
  Subtype.ext (congrArg (fun B : FullBody μ => B.1) ((C.toFullBody hK).equalPart_permuteSites hμ σ
    ⟨e ∘ x.1, e.injective.comp x.2⟩ i))

/-- If finitely many further measures with densities have equal values on the parts, then the parts
form an equal partition. -/
theorem BodiesIn.isEqualPartition_part [NeZero n] {J : Type*} {ν : J → Measure E}
    (hν : ∀ j, ν j ≪ volume) (C : BodiesIn K) (x : Sites d n)
    (h : ∀ j, ν j = μ ∨ ∀ i i', ν j (C.part hμ hK e x i).1 = ν j (C.part hμ hK e x i').1) :
    IsEqualPartition ν C.1 fun i => (C.part hμ hK e x i).1 := by
  have h1 : ⋃ i, ((C.part hμ hK e x i).1 : Set E) = C.1 :=
    (C.toFullBody hK).iUnion_equalPart hμ ⟨e ∘ x.1, e.injective.comp x.2⟩
  have h2 : Pairwise fun i j => Disjoint (interior ((C.part hμ hK e x i).1 : Set E))
      (interior ((C.part hμ hK e x j).1 : Set E)) := fun i j hij =>
    (C.toFullBody hK).disjoint_interior_equalPart hμ ⟨e ∘ x.1, e.injective.comp x.2⟩ hij
  refine ⟨fun i => (C.part hμ hK e x i).2.2, h1, h2, fun j i => ?_⟩
  rcases h j with h | h
  · rw [h]
    exact (C.toFullBody hK).measure_equalPart hμ ⟨e ∘ x.1, e.injective.comp x.2⟩ i
  · rw [← h1]
    exact measure_eq_div_card (hν j) h2 h i

end Parts

/-- The measure of a body with a density depends continuously on the body. -/
theorem BodiesIn.continuous_toReal_measure {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (hμ : μ ≪ volume) {K : Set E} : Continuous fun C : BodiesIn K => (μ (C.1 : Set E)).toReal := by
  have h : Continuous fun C : ConvexBody E => (μ (C : Set E)).toReal :=
    continuous_iff_continuousAt.2 fun C =>
      (ENNReal.tendsto_toReal C.isCompact.measure_lt_top.ne).comp
        (ConvexConvergence.tendsto_measure_convexBody hμ C)
  exact h.comp continuous_subtype_val

/-! ### The induction -/

/-- **Induction over the prime factors.** Let `μ 0, …, μ k` be measures with densities on a
Euclidean space of dimension `k + 2`, let `K` be a subset of the support of `μ 0`, and let `h` be a
continuous function on the convex bodies in `K` with values in `(-1, 1)`. For every `m ≥ 1` there is
a separating set of pairs `(C, y)` such that `C` has a partition into `m` convex bodies with equal
values of all measures and with the value `y` of `h`. -/
theorem exists_isSeparating_isEqualPartition {k : ℕ} (hE : finrank ℝ E = k + 2)
    {μ : Fin (k + 1) → Measure E} [∀ j, IsFiniteMeasureOnCompacts (μ j)] (hμ : ∀ j, μ j ≪ volume)
    {K : Set E} (hK : K ⊆ (μ 0).support) {h : BodiesIn K → ℝ} (hc : Continuous h)
    (hh : ∀ C, -1 < h C ∧ h C < 1) {m : ℕ} (hm : m ≠ 0) :
    ∃ Y : Set (BodiesIn K × ℝ), IsSeparating Y ∧ ∀ z ∈ Y, ∃ D : Fin m → BodiesIn K,
      IsEqualPartition μ (z.1.1 : Set E) (fun i => (D i).1) ∧ ∀ i, h (D i) = z.2 := by
  induction m using induction_on_primes with
  | zero => exact (hm rfl).elim
  | one =>
    exact ⟨_, isSeparating_graph hc hh, fun z hz =>
      ⟨fun _ => z.1, .of_unique z.1.1 z.1.2.2, fun _ => hz⟩⟩
  | prime_mul p a hp ih =>
    obtain ⟨Y, hY, hYD⟩ := ih (right_ne_zero_of_mul hm)
    have : NeZero p := ⟨hp.ne_zero⟩
    let e : (Fin (k + 2) → ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
    let g : BodiesIn K → Fin (k + 2 - 2) → ℝ := fun C j => (μ (Fin.succ j) (C.1 : Set E)).toReal
    refine ⟨_, hY.equalPartsSet (g := g) hp.pos
      (zeroProperty_of_isPrimePow (by omega) hp.isPrimePow)
      (BodiesIn.continuous_part (hμ 0) hK e) (fun C σ x i => C.part_permuteSites (hμ 0) hK e σ x i)
      (continuous_pi fun j => BodiesIn.continuous_toReal_measure (hμ _)), ?_⟩
    rintro ⟨C, y⟩ ⟨x, -, h1, h2⟩
    choose D hD hDh using fun i => hYD _ (h1 i)
    have h3 := C.isEqualPartition_part (hμ 0) hK e hμ x fun j => by
      refine j.cases (.inl rfl) fun j => .inr fun i i' => ?_
      exact (ENNReal.toReal_eq_toReal_iff' (ConvexBody.isCompact _).measure_lt_top.ne
        (ConvexBody.isCompact _).measure_lt_top.ne).1 (congrFun (h2 i i') j)
    exact ⟨fun i => D (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2,
      (h3.prod hD).comp_equiv finProdFinEquiv.symm, fun i => hDh _ _⟩

/-- **Fair partitions of a body in the support of the first measure.** Let `μ 0, …, μ k` be measures
with densities on a Euclidean space of dimension `k + 2`, let `K` be a convex body with interior
points in the support of `μ 0`, and let `f` be a real function that is continuous on the convex
bodies with interior points in `K`. For every `m ≥ 1` the body `K` has a partition into `m` convex
bodies with equal values of all measures and of `f`. -/
theorem exists_isEqualPartition_of_subset_support {k : ℕ} (hE : finrank ℝ E = k + 2)
    {μ : Fin (k + 1) → Measure E} [∀ j, IsFiniteMeasureOnCompacts (μ j)] (hμ : ∀ j, μ j ≪ volume)
    (K : ConvexBody E) (hKi : (interior (K : Set E)).Nonempty) (hK : (K : Set E) ⊆ (μ 0).support)
    {f : ConvexBody E → ℝ}
    (hf : ContinuousOn f {C | (C : Set E) ⊆ K ∧ (interior (C : Set E)).Nonempty})
    {m : ℕ} (hm : m ≠ 0) :
    ∃ D : Fin m → ConvexBody E, IsEqualPartition μ (K : Set E) D ∧ ∀ i j, f (D i) = f (D j) := by
  let h : BodiesIn (K : Set E) → ℝ := fun C => 2 / Real.pi * Real.arctan (f C.1)
  have hc : Continuous h := continuous_const.mul
    (Real.continuous_arctan.comp (continuousOn_iff_continuous_domRestrict.1 hf))
  have hpi := Real.pi_pos
  have hh : ∀ C, -1 < h C ∧ h C < 1 := fun C => by
    have h1 := Real.neg_pi_div_two_lt_arctan (f C.1)
    have h2 := Real.arctan_lt_pi_div_two (f C.1)
    have h3 : h C * (Real.pi / 2) = Real.arctan (f C.1) := by
      simp only [h]
      field_simp
    constructor <;> nlinarith
  obtain ⟨Y, hY, hYD⟩ := exists_isSeparating_isEqualPartition hE hμ hK hc hh hm
  obtain ⟨y, hy⟩ := hY.exists_mem_fiber ⟨K, Subset.rfl, hKi⟩
  obtain ⟨D, hD, hDy⟩ := hYD _ hy
  refine ⟨fun i => (D i).1, hD, fun i j => Real.arctan_injective ?_⟩
  exact mul_left_cancel₀ (by positivity : 2 / Real.pi ≠ 0) ((hDy i).trans (hDy j).symm)

end TopComb.ConvexEquipartitions
