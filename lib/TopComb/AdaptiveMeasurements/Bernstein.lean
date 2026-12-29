module

public import TopComb.AdaptiveMeasurements.Error
public import TopComb.AdaptiveMeasurements.OperatorSphere

@[expose] public section

/-!
# Bernstein-number lower bounds for adaptive continuous measurements

Bernstein radii are measured by a continuous linear operator. An affine subspace is encoded by
its linear direction `V` and its center `g`; the exterior points are `g + h` for `h : V`.
The number of order `k` uses directions of dimension `k + 1`. Supremal and infimal errors are
extended nonnegative reals, which permits arbitrary reconstruction maps.

The main inequality is Theorem 7 of M. Ullrich, *A Borsuk-Ulam theorem for adaptive continuous
measurements*, arXiv:2610.33781. Completeness is not needed for this lower bound.
-/

noncomputable section
open Set Metric
open scoped ENNReal NNReal

namespace TopComb.AdaptiveMeasurements

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Distance, measured through `S`, from `g` to the exterior of `F` in the affine subspace `g+V`.
The infimum of the empty exterior is infinity. -/
def bernsteinRadius (S : X →L[ℝ] Y) (F : Set X) (V : Submodule ℝ X) (g : X) : ℝ≥0∞ :=
  ⨅ (h : V) (_ : g + (h : X) ∉ F), ENNReal.ofReal ‖S (h : X)‖

/-- Bernstein number of order `k`, with affine subspaces of dimension `k+1`. -/
def bernsteinNumber (S : X →L[ℝ] Y) (F : Set X) (k : ℕ) : ℝ≥0∞ :=
  ⨆ (V : Submodule ℝ X) (_ : Module.finrank ℝ V = k + 1) (g : X) (_ : g ∈ F),
    bernsteinRadius S F V g

/-- Minimal worst-case error from `n` adaptive continuous measurements on the ambient space. -/
def minimalError (S : X →L[ℝ] Y) (F : Set X) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (N : AdaptiveMeasurements X n) (Φ : (Fin n → ℝ) → Y),
    worstError S F (fun x => Φ (N.eval x))

/-- A positive operator-distance to the exterior of a bounded set forces injectivity on the
affine direction: an operator-kernel line would be unbounded while contained in the set. -/
theorem injective_restrict_of_positive_gap (S : X →L[ℝ] Y) {F : Set X}
    (hF : Bornology.IsBounded F) (V : Submodule ℝ X) (g : X) {r : ℝ} (hr : 0 < r)
    (hgap : ∀ h : V, g + (h : X) ∉ F → r < ‖S (h : X)‖) :
    Function.Injective (S.comp V.subtypeL) := by
  have hker (h : V) (hh : S (h : X) = 0) : h = 0 := by
    by_contra hn
    have hne : (h : X) ≠ 0 := fun hz => hn (Subtype.ext hz)
    have hnorm : 0 < ‖(h : X)‖ := norm_pos_iff.mpr hne
    obtain ⟨C, hC, hbd⟩ := hF.exists_pos_norm_le
    let t : ℝ := (C + ‖g‖ + 1) / ‖(h : X)‖
    have ht : 0 < t := div_pos (by positivity) hnorm
    have hmem : g + ((t • h : V) : X) ∈ F := by
      by_contra hnot
      have hbad := hgap (t • h) hnot
      change r < ‖S (t • (h : X))‖ at hbad
      simp only [map_smul, hh, smul_zero, norm_zero] at hbad
      exact (hr.trans hbad).false
    have hb := hbd _ hmem
    have htri := norm_sub_le (g + t • (h : X)) g
    have he : (g + t • (h : X)) - g = t • (h : X) := by abel
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at htri
    have htn : t * ‖(h : X)‖ = C + ‖g‖ + 1 := div_mul_cancel₀ _ hnorm.ne'
    change ‖g + t • (h : X)‖ ≤ C at hb
    linarith
  intro a b hab
  apply sub_eq_zero.mp
  apply hker
  change S ((a : X) - (b : X)) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr hab

/-- Every affine Bernstein radius of dimension at least `2^n` bounds the error of each
algorithm using `n` adaptive continuous measurements. -/
theorem bernsteinRadius_le_worstError (S : X →L[ℝ] Y) {F : Set X}
    (hF : Bornology.IsBounded F) (V : Submodule ℝ X) [FiniteDimensional ℝ V]
    (g : X) {n : ℕ} (N : AdaptiveMeasurements X n) (Φ : (Fin n → ℝ) → Y)
    (hd : 2 ^ n ≤ Module.finrank ℝ V) :
    bernsteinRadius S F V g ≤ worstError S F (fun x => Φ (N.eval x)) := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  by_cases hr0 : r = 0
  · simp [hr0]
  have hpos : 0 < (r : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hr0)
  have hgap (h : V) (hh : g + (h : X) ∉ F) : (r : ℝ) < ‖S (h : X)‖ := by
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg).mp
    rw [ENNReal.ofReal_coe_nnreal]
    exact hr.trans_le (iInf_le_of_le h (iInf_le_of_le hh le_rfl))
  have hinj := injective_restrict_of_positive_gap S hF V g hpos hgap
  let j : C(V, X) := ⟨fun h => g + (h : X), by fun_prop⟩
  obtain ⟨h, hnorm, heq⟩ := ((N.comap j).exists_antipodal_eq_operator_sphere
    (S.comp V.subtypeL) hinj hpos hd)
  have hp : g + (h : X) ∈ F := by
    by_contra hout
    have := hgap h hout
    change ‖S (h : X)‖ = (r : ℝ) at hnorm
    linarith
  have hm : g + (-h : V) ∈ F := by
    by_contra hout
    have hh := hgap (-h) hout
    change (r : ℝ) < ‖S (-(h : X))‖ at hh
    rw [map_neg, norm_neg] at hh
    change ‖S (h : X)‖ = (r : ℝ) at hnorm
    linarith
  have heq' : N.eval (g + (h : X)) = N.eval (g + ((-h : V) : X)) := by
    simpa only [eval_comap, j, ContinuousMap.coe_mk] using heq
  have herr := ofReal_half_dist_le_worstError S F (fun x => Φ (N.eval x)) hp hm (congrArg Φ heq')
  have hsub : S (g + (h : X)) - S (g + ((-h : V) : X)) = (2 : ℝ) • S (h : X) := by
    change S (g + (h : X)) - S (g + -(h : X)) = (2 : ℝ) • S (h : X)
    rw [map_add, map_add, map_neg, two_smul]
    abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at herr
  change ‖S (h : X)‖ = (r : ℝ) at hnorm
  rw [hnorm] at herr
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.ofReal_coe_nnreal] using herr

/-- **Theorem 7, individual algorithms.** The Bernstein number of order `2^n-1` is a lower
bound for the error of every algorithm using `n` adaptive continuous measurements. -/
theorem bernsteinNumber_le_worstError (S : X →L[ℝ] Y) {F : Set X}
    (hF : Bornology.IsBounded F) {n : ℕ} (N : AdaptiveMeasurements X n)
    (Φ : (Fin n → ℝ) → Y) :
    bernsteinNumber S F (2 ^ n - 1) ≤ worstError S F (fun x => Φ (N.eval x)) := by
  refine iSup_le fun V => iSup_le fun hV => iSup_le fun g => iSup_le fun _ => ?_
  have hpow : 0 < 2 ^ n := pow_pos (by omega) n
  have hd : 2 ^ n ≤ Module.finrank ℝ V := by omega
  let : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (hpow.trans_le hd)
  exact bernsteinRadius_le_worstError S hF V g N Φ hd

/-- **Theorem 7.** Minimal adaptive continuous-measurement error is at least the Bernstein
number with the exponentially shifted index. -/
theorem bernsteinNumber_le_minimalError (S : X →L[ℝ] Y) {F : Set X}
    (hF : Bornology.IsBounded F) (n : ℕ) :
    bernsteinNumber S F (2 ^ n - 1) ≤ minimalError S F n := by
  exact le_iInf fun N => le_iInf fun Φ => bernsteinNumber_le_worstError S hF N Φ

end TopComb.AdaptiveMeasurements
