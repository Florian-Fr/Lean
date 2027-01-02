module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Shaking a compact convex set along a coordinate

For a set `K` in `ℝ^ι` and a coordinate `i`, the set `shake i K` has over each point of the
coordinate hyperplane `x i = 0` the segment `[0, ℓ]`, where `ℓ` is the length of the intersection
of `K` with the line in the direction `i` through this point (the shaking of W. Blaschke). For a
convex set the segment consists of all differences `s ≥ 0` of points of the intersection, and this
is the definition used here.

* `shake_mono`, `convex_shake`, `isCompact_shake`: shaking preserves inclusions, convexity and
  compactness;
* `volume_shake`: shaking preserves the volume of a compact convex set;
* `IsDownClosed`, `isDownClosed_shake`, `IsDownClosed.shake`: the shaken set contains with a point
  all points with a smaller nonnegative `i`-th coordinate, and shaking in another direction
  preserves this property;
* `lintegral_le_of_fibers`: integrals are compared along the lines in one direction.

## References

* S. Campi, A. Colesanti, P. Gronchi, *Shaking compact sets*, Beiträge Algebra Geom. 42 (2001),
  123–136.
* A. Freyer, E. Lucas, *Interpolating between volume and lattice point enumerator with successive
  minima*, Monatsh. Math. 198 (2022), 717–740, Lemma 3.2.
-/

@[expose] public section

open Set Function MeasureTheory
open scoped ENNReal

namespace TopComb.GeometryOfNumbers

variable {ι : Type*} [DecidableEq ι] {i j : ι} {K L : Set (ι → ℝ)} {x : ι → ℝ}

/-- The intersection of `K` with the line in the direction `i` through `x`, as a set of numbers. -/
def coordFiber (i : ι) (K : Set (ι → ℝ)) (x : ι → ℝ) : Set ℝ := {t | update x i t ∈ K}

/-- **Shaking in the direction `i`.** The points `x` such that `x i ≥ 0` is the difference of two
points of the intersection of `K` with the line in the direction `i` through `x`. -/
def shake (i : ι) (K : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {x | 0 ≤ x i ∧ ∃ t, update x i t ∈ K ∧ update x i (t + x i) ∈ K}

theorem mem_coordFiber {t : ℝ} : t ∈ coordFiber i K x ↔ update x i t ∈ K := Iff.rfl

@[simp]
theorem coordFiber_update (s : ℝ) : coordFiber i K (update x i s) = coordFiber i K x := by
  ext t; simp [coordFiber]

theorem coordFiber_shake : coordFiber i (shake i K) x =
    {s | 0 ≤ s ∧ ∃ t ∈ coordFiber i K x, t + s ∈ coordFiber i K x} := by
  ext s; simp [coordFiber, shake]

theorem shake_mono (h : K ⊆ L) : shake i K ⊆ shake i L :=
  fun _ hx => ⟨hx.1, hx.2.imp fun _ ht => ⟨h ht.1, h ht.2⟩⟩

theorem nonneg_of_mem_shake (hx : x ∈ shake i K) : 0 ≤ x i := hx.1

/-- The projection of `K` to the hyperplane `x i = 0` lies in `shake i K`. -/
theorem update_zero_mem_shake (hx : x ∈ K) : update x i 0 ∈ shake i K :=
  ⟨by simp, x i, by simpa using hx⟩

theorem convex_shake (hK : Convex ℝ K) : Convex ℝ (shake i K) := by
  rintro x ⟨hx, s, hs, hs'⟩ y ⟨hy, t, ht, ht'⟩ a b ha hb hab
  refine ⟨by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity, a * s + b * t,
    ?_, ?_⟩
  · convert hK hs ht ha hb hab using 1
    ext k; by_cases hk : k = i <;> simp [hk]
  · convert hK hs' ht' ha hb hab using 1
    ext k
    by_cases hk : k = i
    · subst hk; simp; ring
    · simp [hk]

theorem convex_coordFiber (hK : Convex ℝ K) : Convex ℝ (coordFiber i K x) := by
  intro s hs t ht a b ha hb hab
  have h := hK hs ht ha hb hab
  rw [mem_coordFiber]
  convert h using 1
  ext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk, ← add_mul, hab]

theorem isCompact_coordFiber (hK : IsCompact K) : IsCompact (coordFiber i K x) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (hK.isClosed.preimage (continuous_const.update i continuous_id)) ?_
  refine ((hK.image (continuous_apply i)).isBounded).subset fun t ht => ⟨_, ht, by simp⟩

theorem isCompact_shake (hK : IsCompact K) : IsCompact (shake i K) := by
  let C : Set ((ι → ℝ) × (ι → ℝ)) :=
    (K ×ˢ K) ∩ ({p | p.1 i ≤ p.2 i} ∩ {p | ∀ k, k ≠ i → p.1 k = p.2 k})
  have hC : IsCompact C := by
    have h1 (k : ι) : Continuous fun p : (ι → ℝ) × (ι → ℝ) => p.1 k := by fun_prop
    have h2 (k : ι) : Continuous fun p : (ι → ℝ) × (ι → ℝ) => p.2 k := by fun_prop
    refine (hK.prod hK).inter_right ((isClosed_le (h1 i) (h2 i)).inter ?_)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_eq (h1 k) (h2 k)
  have hc : Continuous fun p : (ι → ℝ) × (ι → ℝ) => update p.1 i (p.2 i - p.1 i) :=
    continuous_fst.update i (by fun_prop)
  convert hC.image hc using 1
  ext x
  constructor
  · rintro ⟨hx, t, ht, ht'⟩
    refine ⟨(update x i t, update x i (t + x i)), ⟨⟨ht, ht'⟩, by simpa using hx, fun k hk => ?_⟩,
        ?_⟩
    · simp [hk]
    · simp
  · rintro ⟨⟨p, q⟩, ⟨⟨hp, hq⟩, h, h'⟩, rfl⟩
    refine ⟨by simpa using h, p i, by simpa using hp, ?_⟩
    convert hq using 1
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simpa [hk] using h' k hk

/-! ### Differences of points of an interval -/

/-- A nonempty compact convex set of real numbers is a closed interval. -/
theorem exists_eq_Icc {I : Set ℝ} (hc : IsCompact I) (hI : Convex ℝ I) (hne : I.Nonempty) :
    ∃ a b, a ≤ b ∧ I = Icc a b :=
  ⟨sInf I, sSup I, csInf_le_csSup hne hc.bddBelow hc.bddAbove,
    eq_Icc_of_connected_compact ⟨hne, hI.isPreconnected⟩ hc⟩

/-- The differences `s ≥ 0` of points of `[a, b]` form the interval `[0, b - a]`. -/
theorem setOf_sub_Icc {a b : ℝ} (h : a ≤ b) :
    {s | 0 ≤ s ∧ ∃ t ∈ Icc a b, t + s ∈ Icc a b} = Icc 0 (b - a) := by
  ext s
  constructor
  · rintro ⟨hs, t, ht, ht'⟩
    exact ⟨hs, by linarith [ht.1, ht'.2]⟩
  · rintro ⟨hs, hs'⟩
    exact ⟨hs, a, ⟨le_rfl, h⟩, by constructor <;> linarith⟩

/-- The fibres of a compact convex set and of the shaken set: both are empty, or they are `[a, b]`
and `[0, b - a]`. -/
theorem coordFiber_cases (hc : IsCompact K) (hK : Convex ℝ K) (i : ι) (x : ι → ℝ) :
    (coordFiber i K x = ∅ ∧ coordFiber i (shake i K) x = ∅) ∨
      ∃ a b, a ≤ b ∧ coordFiber i K x = Icc a b ∧ coordFiber i (shake i K) x = Icc 0 (b - a) := by
  rcases (coordFiber i K x).eq_empty_or_nonempty with h | h
  · left; rw [coordFiber_shake, h]; simp
  · right
    obtain ⟨a, b, hab, h'⟩ := exists_eq_Icc (isCompact_coordFiber hc) (convex_coordFiber hK) h
    exact ⟨a, b, hab, h', by rw [coordFiber_shake, h', setOf_sub_Icc hab]⟩

/-! ### Volume -/

section Volume

variable [Fintype ι]

/-- Integrals of nonnegative functions are compared along the lines in the direction `i`. -/
theorem lintegral_le_of_fibers {f g : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (i : ι) (h : ∀ x, ∫⁻ t, f (update x i t) ≤ ∫⁻ t, g (update x i t)) :
    ∫⁻ x, f x ≤ ∫⁻ x, g x := by
  rw [volume_pi, lintegral_eq_lmarginal_univ 0, lintegral_eq_lmarginal_univ 0,
    lmarginal_erase' f hf (Finset.mem_univ i), lmarginal_erase' g hg (Finset.mem_univ i)]
  exact lmarginal_mono (fun x => h x) 0

/-- Volumes are compared along the lines in the direction `i`. -/
theorem volume_le_of_fibers (hK : MeasurableSet K) (hL : MeasurableSet L) (i : ι)
    (h : ∀ x, volume (coordFiber i K x) ≤ volume (coordFiber i L x)) : volume K ≤ volume L := by
  have h1 {M : Set (ι → ℝ)} (hM : MeasurableSet M) (x : ι → ℝ) :
      ∫⁻ t, M.indicator 1 (update x i t) = volume (coordFiber i M x) := by
    have h2 : MeasurableSet (coordFiber i M x) := hM.preimage (measurable_update x)
    rw [← lintegral_indicator_one h2]; rfl
  rw [← lintegral_indicator_one hK, ← lintegral_indicator_one hL]
  exact lintegral_le_of_fibers (measurable_one.indicator hK) (measurable_one.indicator hL) i
    fun x => by rw [h1 hK, h1 hL]; exact h x

/-- **Shaking preserves the volume** of a compact convex set. -/
theorem volume_shake (hc : IsCompact K) (hK : Convex ℝ K) : volume (shake i K) = volume K := by
  have h (x : ι → ℝ) : volume (coordFiber i (shake i K) x) = volume (coordFiber i K x) := by
    rcases coordFiber_cases hc hK i x with ⟨h1, h2⟩ | ⟨a, b, -, h1, h2⟩ <;> rw [h1, h2]
    simp
  have h1 := (isCompact_shake (i := i) hc).measurableSet
  exact (volume_le_of_fibers h1 hc.measurableSet i fun x => (h x).le).antisymm
    (volume_le_of_fibers hc.measurableSet h1 i fun x => (h x).ge)

end Volume

/-! ### Sets that are closed under decreasing a coordinate -/

/-- The `i`-th coordinate of the points of `K` is nonnegative, and `K` contains with a point all
points with a smaller nonnegative `i`-th coordinate. -/
def IsDownClosed (i : ι) (K : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ K, 0 ≤ x i ∧ ∀ t, 0 ≤ t → t ≤ x i → update x i t ∈ K

theorem isDownClosed_shake (hK : Convex ℝ K) : IsDownClosed i (shake i K) := by
  rintro x ⟨hx, t, ht, ht'⟩
  refine ⟨hx, fun s hs hsx => ⟨by simpa using hs, t, by simpa using ht, ?_⟩⟩
  have h : t + s ∈ coordFiber i K x := (convex_coordFiber hK).ordConnected.out ht ht'
    ⟨by linarith, by linarith⟩
  simpa [mem_coordFiber] using h

theorem IsDownClosed.shake (h : IsDownClosed j K) (hij : j ≠ i) :
    IsDownClosed j (shake i K) := by
  rintro x ⟨hx, t, ht, ht'⟩
  have h1 := h _ ht
  have h2 := h _ ht'
  simp only [update_of_ne hij] at h1 h2
  refine ⟨h1.1, fun s hs hsx => ⟨by simpa [hij.symm] using hx, t, ?_, ?_⟩⟩
  · rw [update_comm hij]; exact h1.2 s hs hsx
  · rw [update_comm hij, update_of_ne hij.symm]; exact h2.2 s hs hsx

end TopComb.GeometryOfNumbers
