module

public import TopComb.BorsukUlam
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!
# Consensus halving with nonadditive valuations

Simmons and Su, Theorem 1 (2003), for a measurable height with null level sets.
Each player evaluates whole portions. The continuity assumption below holds
both for valuations continuous in the measure of the symmetric difference and
for finite measures absolutely continuous with respect to the reference measure.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped symmDiff
open TopComb.Examples

namespace TopComb.FairDivision

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- Continuity for almost everywhere convergence of indicators. Values on
nonmeasurable sets are immaterial. -/
def ContinuousValuation (μ : Measure X) (V : Set X → ℝ) : Prop :=
  ∀ (A : Set X) (B : ℕ → Set X), MeasurableSet A → (∀ i, MeasurableSet (B i)) →
    (∀ᵐ x ∂μ, ∀ᶠ i in atTop, x ∈ B i ↔ x ∈ A) → Tendsto (fun i => V (B i)) atTop (𝓝 (V A))

theorem ContinuousValuation.congr {V : Set X → ℝ} (hV : ContinuousValuation μ V)
    {A B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B) (h : A =ᵐ[μ] B) :
    V A = V B := by
  refine tendsto_nhds_unique (f := fun _ : ℕ => V A) tendsto_const_nhds
    (hV B (fun _ => A) hb (fun _ => ha) ?_)
  filter_upwards [h] with x hx
  exact Eventually.of_forall fun _ => hx

/-- For a finite reference measure, continuity in the symmetric-difference
pseudometric suffices. -/
theorem continuousValuation_of_symmDiff [IsFiniteMeasure μ] {V : Set X → ℝ}
    (hV : ∀ (A : Set X) (B : ℕ → Set X), MeasurableSet A → (∀ i, MeasurableSet (B i)) →
      Tendsto (fun i => μ (B i ∆ A)) atTop (𝓝 0) →
      Tendsto (fun i => V (B i)) atTop (𝓝 (V A))) :
    ContinuousValuation μ V := by
  intro A B ha hb h
  apply hV A B ha hb
  rw [← measure_empty (μ := μ)]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    MeasurableSet.empty (fun i => (hb i).symmDiff ha)
  filter_upwards [h] with x hx
  filter_upwards [hx] with i hi
  simp [Set.mem_symmDiff, hi]

theorem continuousValuation_measure {ν : Measure X} [IsFiniteMeasure ν] (hν : ν ≪ μ) :
    ContinuousValuation μ ν.real := by
  intro A B ha hb h
  exact (ENNReal.tendsto_toReal (measure_ne_top ν A)).comp
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop ha hb
      (h.filter_mono hν.ae_le))

theorem ContinuousValuation.comp {V : Set X → ℝ} (hV : ContinuousValuation μ V)
    {f : ℝ → ℝ} (hf : Continuous f) : ContinuousValuation μ (fun A => f (V A)) :=
  fun A B ha hb h => (hf.tendsto _).comp (hV A B ha hb h)

namespace Halving

open Polynomial

/-- Unit vector of coefficients of a nonzero polynomial of degree at most n. -/
def poly (x : Sphere n) : ℝ[X] := Polynomial.ofFn (n + 1) x.val.ofLp

theorem poly_ne_zero (x : Sphere n) : poly x ≠ 0 := by
  intro hx
  have hv : x.val.ofLp = 0 := Polynomial.injective_ofFn (n + 1) (hx.trans (Polynomial.ofFn_zero _).symm)
  exact Metric.ne_of_mem_sphere x.property one_ne_zero
    (PiLp.ext fun i => congrFun hv i)

theorem poly_natDegree_le (x : Sphere n) : (poly x).natDegree ≤ n :=
  Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (Nat.succ_pos n) x.val.ofLp)

theorem poly_neg (x : Sphere n) : poly (-x) = -poly x :=
  map_neg (Polynomial.ofFn (n + 1)) x.val.ofLp

private theorem continuous_eval (t : ℝ) : Continuous fun x : Sphere n => (poly x).eval t := by
  simp only [poly, ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial]
  fun_prop

variable {h : X → ℝ}

def portion (h : X → ℝ) (x : Sphere n) := {z | 0 < (poly x).eval (h z)}

private theorem measurable_portion (hh : Measurable h) (x : Sphere n) :
    MeasurableSet (portion h x) :=
  measurableSet_lt measurable_const ((poly x).continuous.measurable.comp hh)

private theorem ae_eval_ne_zero (hn : ∀ t : ℝ, μ {z | h z = t} = 0) (x : Sphere n) :
    ∀ᵐ z ∂μ, (poly x).eval (h z) ≠ 0 := by
  have H : ∀ᵐ z ∂μ, ∀ t ∈ ((poly x).roots.toFinset : Set ℝ), h z ≠ t := by
    apply (ae_ball_iff (Finset.countable_toSet _)).mpr
    intro t _
    simpa [ae_iff] using hn t
  filter_upwards [H] with z hz
  exact fun he => hz (h z) (Multiset.mem_toFinset.mpr ((mem_roots (poly_ne_zero x)).mpr he)) rfl

private theorem continuous_value (hh : Measurable h) (hn : ∀ t : ℝ, μ {z | h z = t} = 0)
    {V : Set X → ℝ} (hV : ContinuousValuation μ V) :
    Continuous (fun x : Sphere n => V (portion h x)) := by
  apply continuous_iff_seqContinuous.mpr
  intro u x hux
  refine hV (portion h x) (fun i => portion h (u i)) (measurable_portion hh x)
    (fun i => measurable_portion hh _) ?_
  filter_upwards [ae_eval_ne_zero hn x] with z hz
  have ht := (continuous_eval (h z)).seqContinuous hux
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · filter_upwards [ht.eventually_lt_const hneg] with i hi
    exact iff_of_false (not_lt.mpr hi.le) (not_lt.mpr hneg.le)
  · filter_upwards [ht.eventually_const_lt hpos] with i hi
    exact iff_of_true hi hpos

private theorem balanced (hh : Measurable h) (hn : ∀ t : ℝ, μ {z | h z = t} = 0)
    (V : Fin n → Set X → ℝ) (hV : ∀ i, ContinuousValuation μ (V i)) :
    ∃ x : Sphere n, ∀ i, V i (portion h x) = V i (portion h x)ᶜ := by
  let F (x : Sphere n) (i : Fin n) := V i (portion h x) - V i (portion h (-x))
  have hcont : Continuous F := by
    apply continuous_pi
    intro i
    have hc := continuous_value (n := n) hh hn (hV i)
    exact hc.sub (hc.comp continuous_neg)
  have hodd : ∀ x, F (-x) = -F x := by
    intro x
    funext i
    simp [F]
  obtain ⟨x, hx⟩ := BorsukUlam.exists_zero_of_odd le_rfl hcont hodd
  refine ⟨x, fun i => (sub_eq_zero.mp (congrFun hx i)).trans
    ((hV i).congr (measurable_portion hh (-x)) (measurable_portion hh x).compl ?_)⟩
  filter_upwards [ae_eval_ne_zero hn x] with z hz
  change (0 < (poly (-x)).eval (h z)) ↔ ¬ 0 < (poly x).eval (h z)
  rw [poly_neg, eval_neg]
  grind

/-- The index of the piece containing t for a cut set c, numbered from
zero. Each cut belongs to the piece on its right. -/
def piece (c : Finset ℝ) (t : ℝ) := (c.filter fun r => r ≤ t).card

private theorem piece_lt {a b t : ℝ} {c : Finset ℝ} (ht : t ∈ c)
    (ha : a < t) (hb : t ≤ b) : piece c a < piece c b := by
  have hsub : (c.filter fun r => r ≤ a) ⊆ c.filter fun r => r ≤ b :=
    fun r hr => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.trans (ha.le.trans hb)⟩
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
    ⟨t, Finset.mem_filter.mpr ⟨ht, hb⟩, fun h => ha.not_ge (Finset.mem_filter.mp h).2⟩)

private theorem positive_same_piece {p : ℝ[X]} (hp : p ≠ 0) {a b : ℝ} (ha : 0 < p.eval a)
    (hb : p.eval b ≠ 0) (he : piece p.roots.toFinset a = piece p.roots.toFinset b) :
    0 < p.eval b := by
  by_contra! h
  obtain ⟨t, ht, hz⟩ := intermediate_value_uIcc (a := a) (b := b) p.continuous.continuousOn
    (mem_uIcc.mpr (Or.inr ⟨h, ha.le⟩))
  have hr : t ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hz)
  rcases mem_uIcc.mp ht with ⟨hat, htb⟩ | ⟨hbt, hta⟩
  · have hne : a ≠ t := fun h' => ha.ne' (h' ▸ hz)
    exact he.not_lt (piece_lt hr (lt_of_le_of_ne hat hne) htb)
  · have hne : b ≠ t := fun h' => hb (h' ▸ hz)
    exact he.not_gt (piece_lt hr (lt_of_le_of_ne hbt hne) hta)

/-- The portion formed by giving all pieces with indices in S to one side. -/
def cutPortion (h : X → ℝ) (c : Finset ℝ) (S : Set ℕ) := {z | piece c (h z) ∈ S}

theorem measurableSet_cutPortion (hh : Measurable h) (c : Finset ℝ) (S : Set ℕ) :
    MeasurableSet (cutPortion h c S) := by
  apply (Set.to_countable S).measurableSet.preimage (f := fun z => piece c (h z))
  simp only [piece, Finset.card_filter]
  exact c.measurable_fun_sum (f := fun t z => if t ≤ h z then (1 : ℕ) else 0)
    fun _ _ => Measurable.ite (measurableSet_le measurable_const hh)
      measurable_const measurable_const

end Halving

open Halving

/-- Consensus halving by at most n level cuts for n continuous valuations.
A measurable real height with null level sets suffices. -/
theorem consensus_halving {h : X → ℝ} (hh : Measurable h) (hn : ∀ t : ℝ, μ {z | h z = t} = 0)
    (V : Fin n → Set X → ℝ) (hV : ∀ i, ContinuousValuation μ (V i)) :
    ∃ (c : Finset ℝ) (S : Set ℕ), c.card ≤ n ∧
      ∀ i, V i (cutPortion h c S) = V i (cutPortion h c S)ᶜ := by
  obtain ⟨x, hx⟩ := Halving.balanced hh hn V hV
  let c := (poly x).roots.toFinset
  let S : Set ℕ := piece c '' {t | 0 < (poly x).eval t}
  have he : cutPortion h c S =ᵐ[μ] portion h x := by
    filter_upwards [Halving.ae_eval_ne_zero hn x] with z hz
    constructor
    · rintro ⟨t, ht, he⟩
      exact Halving.positive_same_piece (poly_ne_zero x) ht hz he
    · exact fun h => ⟨_, h, rfl⟩
  have hc := measurableSet_cutPortion hh c S
  have hp := Halving.measurable_portion hh x
  refine ⟨c, S, (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (poly_natDegree_le x)), fun i => ?_⟩
  rw [(hV i).congr hc hp he, hx i]
  apply (hV i).congr hp.compl hc.compl
  filter_upwards [he] with z hz
  exact not_congr hz.symm

/-- The measure form of Simmons–Su, Theorem 1. A linear height gives
parallel hyperplane cuts. -/
theorem consensus_halving_measures {h : X → ℝ} (hh : Measurable h)
    (hn : ∀ t : ℝ, μ {z | h z = t} = 0)
    (ν : Fin n → Measure X) [∀ i, IsFiniteMeasure (ν i)] (hν : ∀ i, ν i ≪ μ) :
    ∃ (c : Finset ℝ) (S : Set ℕ), c.card ≤ n ∧
      ∀ i, ν i (cutPortion h c S) = ν i (cutPortion h c S)ᶜ := by
  obtain ⟨c, S, hc, he⟩ := consensus_halving hh hn (fun i => (ν i).real)
    fun i => continuousValuation_measure (hν i)
  exact ⟨c, S, hc, fun i =>
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (he i)⟩

end TopComb.FairDivision
