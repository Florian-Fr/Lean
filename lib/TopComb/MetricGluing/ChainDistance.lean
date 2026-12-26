module

public import TopComb.LengthStructures.FiniteDistance
public import TauCeti.Topology.MetricSpace.Intrinsic.Basic

/-!
# The largest semi-metric below a function

Let `b : X → X → [0, ∞]` be any function on a set `X`. The *chain distance* `chainEDist b x y` is
the infimum of the sums `∑ b (p i) (p (i + 1))` over the finite sequences from `x` to `y`, where
each step can be taken in either direction. It is the largest semi-metric, with values in `[0, ∞]`,
that is at most `b` (`chainEDist_le`, `edist_le_chainEDist`, `chainEDist_eq_iSup`).

The set `X` with this distance is the type synonym `ChainSpace b`, a pseudo extended metric space,
with the identity map `toChainSpace b : X ≃ ChainSpace b`. It is a length space if and only if
`b x y` is at least the infimum of the lengths of the curves from `x` to `y`
(`isLengthSpace_chainSpace_iff`). So a semi-metric is intrinsic if it is the largest one below a
function that comes from intrinsic metrics.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.1.3.
-/

@[expose] public section

open Set TauCeti Finset
open scoped ENNReal

namespace TopComb.MetricGluing

/-! ### The chain distance -/

section Chain

variable {X : Type*} {b b' : X → X → ℝ≥0∞} {x y z : X}

/-- The **chain distance** of a function `b : X → X → [0, ∞]`: the infimum of the sums of `b` along
the finite sequences of points from `x` to `y`, where each step can be taken in either direction. It
is the largest semi-metric that is at most `b`. -/
noncomputable def chainEDist (b : X → X → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (p : ℕ → X) (_ : p 0 = x) (_ : p n = y),
    ∑ i ∈ range n, min (b (p i) (p (i + 1))) (b (p (i + 1)) (p i))

theorem chainEDist_le_sum_min (b : X → X → ℝ≥0∞) (p : ℕ → X) (n : ℕ) :
    chainEDist b (p 0) (p n) ≤ ∑ i ∈ range n, min (b (p i) (p (i + 1))) (b (p (i + 1)) (p i)) :=
  iInf₂_le_of_le n p <| iInf₂_le_of_le rfl rfl le_rfl

/-- The chain distance of the ends of a sequence is at most the sum along the sequence. -/
theorem chainEDist_le_sum (b : X → X → ℝ≥0∞) (p : ℕ → X) (n : ℕ) :
    chainEDist b (p 0) (p n) ≤ ∑ i ∈ range n, b (p i) (p (i + 1)) :=
  (chainEDist_le_sum_min b p n).trans (sum_le_sum fun _ _ => min_le_left _ _)

theorem chainEDist_lt_iff_min {r : ℝ≥0∞} : chainEDist b x y < r ↔ ∃ (n : ℕ) (p : ℕ → X),
    p 0 = x ∧ p n = y ∧ ∑ i ∈ range n, min (b (p i) (p (i + 1))) (b (p (i + 1)) (p i)) < r := by
  simp only [chainEDist, iInf_lt_iff, exists_prop]

/-- For a symmetric function `b`, the chain distance is less than `r` if and only if there is a
sequence with sum less than `r`. -/
theorem chainEDist_lt_iff (hb : ∀ x y, b x y = b y x) {r : ℝ≥0∞} :
    chainEDist b x y < r ↔
      ∃ (n : ℕ) (p : ℕ → X), p 0 = x ∧ p n = y ∧ ∑ i ∈ range n, b (p i) (p (i + 1)) < r := by
  have h (x y : X) : min (b x y) (b y x) = b x y := by rw [hb y x, min_self]
  simp only [chainEDist_lt_iff_min, h]

theorem chainEDist_self (b : X → X → ℝ≥0∞) (x : X) : chainEDist b x x = 0 :=
  nonpos_iff_eq_zero.1 <| (chainEDist_le_sum b (fun _ => x) 0).trans_eq (by simp)

private theorem chainEDist_le_step_add (b : X → X → ℝ≥0∞) (x y z : X) :
    chainEDist b x z ≤ min (b x y) (b y x) + chainEDist b y z := by
  rw [chainEDist.eq_1 b y z]
  simp only [ENNReal.add_iInf]
  refine le_iInf₂ fun n p => le_iInf₂ fun h0 hn => ?_
  have h := chainEDist_le_sum_min b (fun i => Nat.casesOn i x p) (n + 1)
  rw [sum_range_succ'] at h
  simp only [hn, h0] at h
  rwa [add_comm]

theorem chainEDist_triangle (b : X → X → ℝ≥0∞) (x y z : X) :
    chainEDist b x z ≤ chainEDist b x y + chainEDist b y z := by
  rw [chainEDist.eq_1 b x y]
  simp only [ENNReal.iInf_add]
  refine le_iInf₂ fun n p => le_iInf₂ fun h0 hn => ?_
  subst h0 hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_assoc]
    exact ih.trans (by gcongr; exact chainEDist_le_step_add b _ _ _)

/-- The chain distance is at most `b`. -/
theorem chainEDist_le (b : X → X → ℝ≥0∞) (x y : X) : chainEDist b x y ≤ b x y := by
  have h := chainEDist_le_step_add b x y y
  rw [chainEDist_self, add_zero] at h
  exact h.trans (min_le_left _ _)

theorem chainEDist_comm (b : X → X → ℝ≥0∞) (x y : X) : chainEDist b x y = chainEDist b y x := by
  have hle (x y : X) : chainEDist b x y ≤ chainEDist b y x := by
    rw [chainEDist.eq_1 b y x]
    refine le_iInf₂ fun n p => le_iInf₂ fun h0 hn => ?_
    subst h0 hn
    induction n with
    | zero => simp [chainEDist_self]
    | succ n ih =>
      rw [sum_range_succ]
      refine ((chainEDist_triangle b _ (p n) _).trans (add_le_add (le_min ?_ ?_) ih)).trans_eq
        (add_comm _ _)
      · have h := chainEDist_le_step_add b (p (n + 1)) (p n) (p n)
        rw [chainEDist_self, add_zero] at h
        exact h.trans (min_le_right _ _)
      · exact chainEDist_le b _ _
  exact le_antisymm (hle x y) (hle y x)

/-- **The largest semi-metric below a function**, first half (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Lemma 3.1.23): a function `d` that vanishes on the diagonal, is
symmetric and satisfies the triangle inequality is at most `chainEDist b` if it is at most `b`. -/
theorem le_chainEDist {d : X → X → ℝ≥0∞} (h0 : ∀ x, d x x = 0) (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) (h : ∀ x y, d x y ≤ b x y) (x y : X) :
    d x y ≤ chainEDist b x y := by
  refine le_iInf₂ fun n p => le_iInf₂ fun hx hy => ?_
  subst hx hy
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [sum_range_succ]
    exact (ht _ (p n) _).trans (add_le_add ih (le_min (h _ _) ((hs _ _).trans_le (h _ _))))

theorem chainEDist_mono (h : ∀ x y, b x y ≤ b' x y) (x y : X) :
    chainEDist b x y ≤ chainEDist b' x y :=
  le_chainEDist (chainEDist_self b) (chainEDist_comm b) (chainEDist_triangle b)
    (fun x y => (chainEDist_le b x y).trans (h x y)) x y

/-- A semi-metric is its own chain distance. -/
theorem chainEDist_eq_self (h0 : ∀ x, b x x = 0) (hs : ∀ x y, b x y = b y x)
    (ht : ∀ x y z, b x z ≤ b x y + b y z) : chainEDist b = b :=
  funext₂ fun x y => le_antisymm (chainEDist_le b x y) (le_chainEDist h0 hs ht (fun _ _ => le_rfl)
    x y)

/-- Two functions have the same chain distance if each chain distance is at most the other
function. -/
theorem chainEDist_eq_of_le (h : ∀ x y, chainEDist b x y ≤ b' x y)
    (h' : ∀ x y, chainEDist b' x y ≤ b x y) : chainEDist b = chainEDist b' :=
  funext₂ fun x y => le_antisymm
    (le_chainEDist (chainEDist_self b) (chainEDist_comm b) (chainEDist_triangle b) h x y)
    (le_chainEDist (chainEDist_self b') (chainEDist_comm b') (chainEDist_triangle b') h' x y)

end Chain

/-! ### The space with the chain distance -/

section Space

variable {X : Type*} {b : X → X → ℝ≥0∞} {x y : X}

/-- The set `X` with the chain distance of `b`. -/
def ChainSpace (_b : X → X → ℝ≥0∞) : Type _ := X

/-- The identity from `X` to `X` with the chain distance of `b`. -/
def toChainSpace (b : X → X → ℝ≥0∞) : X ≃ ChainSpace b := Equiv.refl X

noncomputable instance instPseudoEMetricSpaceChainSpace : PseudoEMetricSpace (ChainSpace b) where
  edist x y := chainEDist b ((toChainSpace b).symm x) ((toChainSpace b).symm y)
  edist_self _ := chainEDist_self b _
  edist_comm _ _ := chainEDist_comm b _ _
  edist_triangle _ _ _ := chainEDist_triangle b _ _ _

instance [Nonempty X] : Nonempty (ChainSpace b) := ‹Nonempty X›

@[simp]
theorem edist_toChainSpace (x y : X) :
    edist (toChainSpace b x) (toChainSpace b y) = chainEDist b x y := rfl

/-- **The largest semi-metric below a function** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Lemma 3.1.23): a pseudo extended metric that is at most `b` is at most the
chain distance of `b`. -/
theorem edist_le_chainEDist [PseudoEMetricSpace X] (h : ∀ x y : X, edist x y ≤ b x y) (x y : X) :
    edist x y ≤ chainEDist b x y :=
  le_chainEDist edist_self edist_comm edist_triangle h x y

/-- **Universal property**: a map `f` from the space with the chain distance of `b` to a pseudo
extended metric space is `1`-Lipschitz if and only if `edist (f x) (f y) ≤ b x y` for all `x`, `y`.
-/
theorem lipschitzWith_one_iff_edist_le {Y : Type*} [PseudoEMetricSpace Y] {f : X → Y} :
    LipschitzWith 1 (f ∘ (toChainSpace b).symm) ↔ ∀ x y, edist (f x) (f y) ≤ b x y := by
  constructor
  · intro h x y
    have h1 := h (toChainSpace b x) (toChainSpace b y)
    rw [ENNReal.coe_one, one_mul] at h1
    exact h1.trans (chainEDist_le b x y)
  · intro h x y
    rw [ENNReal.coe_one, one_mul]
    exact le_chainEDist (d := fun x y => edist (f x) (f y)) (fun _ => edist_self _)
      (fun _ _ => edist_comm _ _) (fun _ _ _ => edist_triangle _ _ _) h _ _

/-- The chain distance is the supremum of all semi-metrics that are at most `b`. -/
theorem chainEDist_eq_iSup (b : X → X → ℝ≥0∞) (x y : X) :
    chainEDist b x y = ⨆ (d : PseudoEMetricSpace X) (_ : ∀ x y, d.edist x y ≤ b x y),
      d.edist x y := by
  refine le_antisymm ?_ (iSup₂_le fun d hd => ?_)
  · exact le_iSup₂_of_le (f := fun (d : PseudoEMetricSpace X) (_ : ∀ x y, d.edist x y ≤ b x y) =>
      d.edist x y) instPseudoEMetricSpaceChainSpace (chainEDist_le b) le_rfl
  · let := d
    exact edist_le_chainEDist hd x y

end Space

/-! ### Lengths -/

section Length

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {x y : X}

/-- A map that does not increase distances does not increase the lengths of curves. -/
theorem eVariationOn_comp_le_of_lipschitzWith_one {f : X → Y} (hf : LipschitzWith 1 f) (γ : ℝ → X)
    (s : Set ℝ) : eVariationOn (f ∘ γ) s ≤ eVariationOn γ s := by
  refine iSup_le fun p => ?_
  refine le_trans (sum_le_sum fun i _ => ?_) (le_iSup (fun p : ℕ × { u : ℕ → ℝ //
    Monotone u ∧ ∀ i, u i ∈ s } => ∑ i ∈ range p.1, edist (γ (p.2.1 (i + 1))) (γ (p.2.1 i))) p)
  simpa using hf (γ (p.2.1 (i + 1))) (γ (p.2.1 i))

/-- A map that does not increase distances does not increase intrinsic distances. -/
theorem intrinsicEDist_le_of_lipschitzWith_one {f : X → Y} (hf : LipschitzWith 1 f) (x y : X) :
    intrinsicEDist (f x) (f y) ≤ intrinsicEDist x y := by
  rw [intrinsicEDist_eq_iInf_isCurveJoining x y]
  refine le_iInf₂ fun γ hγ => ?_
  have h := LengthStructures.isCurveJoining_comp hf.continuous hγ
  have h1 := intrinsicEDist_le_eVariationOn_Icc zero_le_one h.continuousOn
  rw [h.source, h.target] at h1
  exact h1.trans (eVariationOn_comp_le_of_lipschitzWith_one hf γ _)

/-- Points at distance `0` have intrinsic distance `0`. -/
theorem intrinsicEDist_eq_zero_of_edist_eq_zero (h : edist x y = 0) : intrinsicEDist x y = 0 := by
  let γ : ℝ → X := fun t => if t ≤ 0 then x else y
  have hγ (s t : ℝ) : edist (γ s) (γ t) = 0 := by
    simp only [γ]
    split_ifs <;> simp [h, edist_comm y x]
  have hc : Continuous γ :=
    LipschitzWith.continuous (K := 0) fun s t => by rw [hγ s t]; exact bot_le
  have h1 := intrinsicEDist_le_eVariationOn_Icc zero_le_one (hc.continuousOn (s := Icc (0 : ℝ) 1))
  have h2 : eVariationOn γ (Icc 0 1) = 0 := by
    refine nonpos_iff_eq_zero.1 (iSup_le fun p => ?_)
    simp [hγ]
  rw [h2] at h1
  simpa [γ, not_le.2 (zero_lt_one' ℝ)] using h1

/-- **When the chain distance is intrinsic.** The space with the chain distance of `b` is a length
space if and only if the intrinsic distance of this space is at most `b` (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, proof of Corollary 3.1.24). -/
theorem isLengthSpace_chainSpace_iff {X : Type*} {b : X → X → ℝ≥0∞} :
    IsLengthSpace (ChainSpace b) ↔
      ∀ x y : X, intrinsicEDist (toChainSpace b x) (toChainSpace b y) ≤ b x y := by
  rw [isLengthSpace_iff_edist_eq_intrinsicEDist]
  constructor
  · intro h x y
    rw [← h, edist_toChainSpace]
    exact chainEDist_le b x y
  · intro h x y
    refine le_antisymm (edist_le_intrinsicEDist x y) ?_
    exact le_chainEDist (d := fun x y => intrinsicEDist (toChainSpace b x) (toChainSpace b y))
      (fun _ => intrinsicEDist_self _) (fun _ _ => intrinsicEDist_comm _ _)
      (fun _ _ _ => intrinsicEDist_triangle _ _ _) h x y

/-- The identification of the points at distance `0` preserves distances. -/
theorem isometry_separationQuotientMk : Isometry (SeparationQuotient.mk (X := X)) :=
  fun x y => SeparationQuotient.edist_mk x y

/-- **Length spaces and points at distance `0`.** A pseudo extended metric space is a length space
if and only if the space that is obtained by the identification of the points at distance `0` is a
length space. -/
theorem isLengthSpace_separationQuotient_iff :
    IsLengthSpace (SeparationQuotient X) ↔ IsLengthSpace X := by
  constructor
  · intro _
    refine IsLengthSpace.of_exists_eVariationOn_lt fun x y c hc => ?_
    obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt
      ((SeparationQuotient.edist_mk x y).trans_lt hc)
    -- Every lift of the curve is a curve.
    have hx := hγ.source
    have hy := hγ.target
    let δ : ℝ → X := fun t => if t = 0 then x else if t = 1 then y else (γ t).out
    have hδ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : SeparationQuotient.mk (δ t) = γ t := by
      simp only [δ]
      split_ifs with h0 h1
      · rw [h0, hx]
      · rw [h1, hy]
      · exact Quotient.out_eq (γ t)
    have hiso : Isometry (SeparationQuotient.mk (X := X)) := isometry_separationQuotientMk
    refine ⟨δ, ⟨?_, by simp [δ], by simp [δ]⟩, ?_⟩
    · exact hiso.isUniformInducing.isInducing.continuousOn_iff.2 (hγ.continuousOn.congr hδ)
    · rw [← LengthStructures.eVariationOn_comp_isometry hiso]
      exact (eVariationOn.eq_of_eqOn hδ).trans_lt hlen
  · intro _
    rw [isLengthSpace_iff_edist_eq_intrinsicEDist]
    intro x y
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
    refine le_antisymm (edist_le_intrinsicEDist _ _) ?_
    refine (intrinsicEDist_le_of_lipschitzWith_one isometry_separationQuotientMk.lipschitzWith
      x y).trans_eq ?_
    rw [SeparationQuotient.edist_mk, isLengthSpace_iff_edist_eq_intrinsicEDist.1 ‹_›]

instance instIsLengthSpaceSeparationQuotient [IsLengthSpace X] :
    IsLengthSpace (SeparationQuotient X) :=
  isLengthSpace_separationQuotient_iff.2 ‹_›

end Length

end TopComb.MetricGluing
