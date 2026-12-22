module

public import TopComb.TransformationGroups.StructureBundle
public import TopComb.TransformationGroups.RankCovers
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Gluing deformations over a numerable principal bundle

The deformation of a fibre need not commute with the structure group. Conjugating it by
a local coordinate on the principal bundle gives equivariance over that chart. Scale its
time by a cutoff supported inside the chart, then compose these deformations in order.
At each point some cutoff reaches one. The corresponding step collapses an entire
fibre to one point, and the remaining steps preserve that agreement.
-/

@[expose] public section

noncomputable section

open Set Function Filter Topology unitInterval

namespace TopComb.Dold

variable {E : Type*} [TopologicalSpace E]

private def threshold (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n / 4

private theorem threshold_pos (n : ℕ) : 0 < threshold n := by
  unfold threshold
  positivity

private theorem exists_threshold (π : PartitionOfUnity ℕ E) (e : E) :
    ∃ n, threshold n ≤ π n e := by
  by_contra! h
  have hsum := sum_le_hasSum (π.finsupport e) (fun n _ => by positivity) hasSum_geometric_two
  have hle := Finset.sum_le_sum (s := π.finsupport e) fun n _ => (h n).le
  rw [π.sum_finsupport (mem_univ e)] at hle
  unfold threshold at hle
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at hle
  linarith

private def cutoff (n : ℕ) (r : ℝ) : I :=
  projIcc 0 1 zero_le_one ((2 * r - threshold n) / threshold n)

private theorem continuous_cutoff (n : ℕ) : Continuous (cutoff n) :=
  continuous_projIcc.comp (by fun_prop : Continuous fun r : ℝ =>
    (2 * r - threshold n) / threshold n)

private theorem cutoff_eq_zero (n : ℕ) {r : ℝ} (h : 2 * r < threshold n) : cutoff n r = 0 :=
  projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (threshold_pos n).le)

private theorem cutoff_eq_one (n : ℕ) {r : ℝ} (h : threshold n ≤ r) : cutoff n r = 1 :=
  projIcc_of_right_le _ ((le_div_iff₀ (threshold_pos n)).mpr (by linarith))

variable {G Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G E] [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]

variable {W : Type*} [MulAction G W]

private theorem localStep (q : Z → W) (hq : ∀ (g : G) z, q (g • z) = g • q z)
    (H : C(I × Z, Z)) (h0 : ∀ z, H (0, z) = z)
    (h1 : ∀ z w, q z = q w → H (1, z) = H (1, w))
    (hfix : ∀ t z, q (H (t, z)) = q z)
    (n : ℕ) (φ : C(E, ℝ)) (hi : ∀ (g : G) e, φ (g • e) = φ e)
    (s : C({e : E // 0 < φ e}, G))
    (hs : ∀ (g : G) e (h : 0 < φ (g • e.val)), s ⟨g • e.val, h⟩ = g * s e) :
    ∃ D : C(I × E × Z, Z),
      (∀ (g : G) t e z, D (t, g • e, g • z) = g • D (t, e, z)) ∧
      (∀ e z, D (0, e, z) = z) ∧
      (∀ e z w, threshold n ≤ φ e → q z = q w → D (1, e, z) = D (1, e, w)) ∧
      (∀ t e z, q (D (t, e, z)) = q z) ∧
      (∀ t e z, φ e = 0 → D (t, e, z) = z) := by
  let D : I × E × Z → Z := fun p =>
    if h : 0 < φ p.2.1 then
      s ⟨p.2.1, h⟩ • H (p.1 * cutoff n (φ p.2.1), (s ⟨p.2.1, h⟩)⁻¹ • p.2.2)
    else p.2.2
  have pos (t : I) (e : E) (z : Z) (h : 0 < φ e) :
      D (t, e, z) = s ⟨e, h⟩ • H (t * cutoff n (φ e), (s ⟨e, h⟩)⁻¹ • z) :=
    dite_eq_left h
  have small (t : I) (e : E) (z : Z) (h : 2 * φ e < threshold n) : D (t, e, z) = z := by
    by_cases he : 0 < φ e
    · rw [pos _ _ _ he, cutoff_eq_zero n h, mul_zero, h0, smul_inv_smul]
    · exact dite_eq_right he
  have hc : Continuous D := by
    refine continuous_of_forall_isOpen fun p => ?_
    by_cases hp : 0 < φ p.2.1
    · let U := {q : I × E × Z | 0 < φ q.2.1}
      refine ⟨U, isOpen_lt continuous_const (φ.continuous.comp continuous_snd.fst), hp, ?_⟩
      let a : U → G := fun q => s ⟨q.val.2.1, q.property⟩
      have hca : Continuous a :=
        s.continuous.comp (continuous_subtype_val.snd.fst.subtype_mk _)
      have hcu := continuous_cutoff n
      have hc' : Continuous fun q : U =>
          a q • H (q.val.1 * cutoff n (φ q.val.2.1), (a q)⁻¹ • q.val.2.2) := by fun_prop
      exact hc'.congr fun q => (pos _ _ _ q.property).symm
    · let U := {q : I × E × Z | 2 * φ q.2.1 < threshold n}
      refine ⟨U, isOpen_lt (continuous_const.mul (φ.continuous.comp continuous_snd.fst))
        continuous_const, show 2 * φ p.2.1 < threshold n by linarith [threshold_pos n], ?_⟩
      exact continuous_subtype_val.snd.snd.congr fun q => (small _ _ _ q.property).symm
  refine ⟨⟨D, hc⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro g t e z
    change D _ = g • D _
    by_cases he : 0 < φ e
    · have hg : 0 < φ (g • e) := (hi g e).symm ▸ he
      rw [pos _ _ _ hg, pos _ _ _ he, hs g ⟨e, he⟩ hg, hi, mul_inv_rev, mul_smul,
        mul_smul, inv_smul_smul]
    · rw [small _ _ _ (by rw [hi]; linarith [threshold_pos n]),
        small _ _ _ (by linarith [threshold_pos n])]
  · intro e z
    change D _ = z
    by_cases he : 0 < φ e
    · rw [pos _ _ _ he, zero_mul, h0, smul_inv_smul]
    · exact dite_eq_right he
  · intro e z w he hw
    change D _ = D _
    have he' := (threshold_pos n).trans_le he
    rw [pos _ _ _ he', pos _ _ _ he', cutoff_eq_one n he, one_mul]
    exact congrArg (_ • ·) (h1 _ _ (by rw [hq, hq, hw]))
  · intro t e z
    change q (D _) = q z
    by_cases he : 0 < φ e
    · rw [pos _ _ _ he, hq, hfix, hq, smul_inv_smul]
    · exact congrArg q (dite_eq_right he)
  · intro t e z he
    exact small t e z (by rw [he, mul_zero]; exact threshold_pos n)

/-- An ordinary fibrewise contraction gives a family of fibrewise contractions
parametrized by a numerable principal space. This family is equivariant for the
diagonal action even if the original contraction is not. -/
theorem contract (π : PartitionOfUnity ℕ E) (hi : ∀ n (g : G) e, π n (g • e) = π n e)
    (hsec : ∀ n, ∃ s : C({e : E // 0 < π n e}, G),
      ∀ (g : G) e (h : 0 < π n (g • e.val)), s ⟨g • e.val, h⟩ = g * s e)
    (q : Z → W) (hq : ∀ (g : G) z, q (g • z) = g • q z)
    (H : C(I × Z, Z)) (h0 : ∀ z, H (0, z) = z)
    (h1 : ∀ z w, q z = q w → H (1, z) = H (1, w))
    (hfix : ∀ t z, q (H (t, z)) = q z) :
    ∃ T : C(I × E × Z, Z),
      (∀ (g : G) t e z, T (t, g • e, g • z) = g • T (t, e, z)) ∧
      (∀ e z, T (0, e, z) = z) ∧
      (∀ e z w, q z = q w → T (1, e, z) = T (1, e, w)) ∧
      (∀ t e z, q (T (t, e, z)) = q z) := by
  choose s hs using hsec
  choose D heq hstart hend hrel hzero using
    fun n => localStep q hq H h0 h1 hfix n (π n) (hi n) (s n) (hs n)
  let F : ℕ → I × E × Z → Z := Nat.rec (fun p => p.2.2)
    (fun n u p => D n (p.1, p.2.1, u p))
  have step (n : ℕ) (t : I) (e : E) (z : Z) :
      F (n+1) (t, e, z) = D n (t, e, F n (t, e, z)) := rfl
  have hc (n : ℕ) : Continuous (F n) := by
    induction n with
    | zero => exact continuous_snd.snd
    | succ n ih =>
      exact (D n).continuous.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk ih))
  have hequiv (n : ℕ) (g : G) (t : I) (e : E) (z : Z) :
      F n (t, g • e, g • z) = g • F n (t, e, z) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [step, step, ih, heq]
  have hover (n : ℕ) (t : I) (e : E) (z : Z) : q (F n (t, e, z)) = q z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [step, hrel, ih]
  have stable (t : I) (e : E) (z : Z) (N : ℕ) (he : ∀ n ≥ N, π n e = 0)
      (n : ℕ) (hn : N ≤ n) : F n (t, e, z) = F N (t, e, z) := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [step, hzero _ _ _ _ (he n hn), ih]
  have tail (e : E) : ∃ N : ℕ, ∀ᶠ x in 𝓝 e, ∀ n ≥ N, π n x = 0 := by
    obtain ⟨S, hS⟩ := π.locallyFinite.exists_finset_support e
    refine ⟨S.sup id + 1, ?_⟩
    filter_upwards [hS] with x hx n hn
    by_contra h
    exact (Nat.not_succ_le_self _)
      (hn.trans (show n ≤ S.sup id from Finset.le_sup (f := id) (hx h)))
  choose N hN using tail
  let T : I × E × Z → Z := fun p => F (N p.2.1) p
  have eq (t : I) (e : E) (z : Z) (n : ℕ) (hn : N e ≤ n) : F n (t, e, z) = T (t, e, z) :=
    stable t e z _ (hN e).self_of_nhds n hn
  have cont : Continuous T := by
    refine continuous_iff_continuousAt.mpr fun p =>
      (hc (N p.2.1)).continuousAt.congr_of_eventuallyEq ?_
    have hu : ContinuousAt (fun q : I × E × Z => q.2.1) p := continuous_snd.fst.continuousAt
    filter_upwards [hu.eventually (hN p.2.1)] with q hq
    exact (eq _ q.2.1 _ (max (N q.2.1) (N p.2.1)) (le_max_left ..)).symm.trans
      (stable _ _ _ (N p.2.1) hq _ (le_max_right ..))
  refine ⟨⟨T, cont⟩, ?_, ?_, ?_, ?_⟩
  · intro g t e z
    let n := max (N (g • e)) (N e)
    exact (eq t _ _ n (le_max_left ..)).symm.trans
      ((hequiv n g t e z).trans (congrArg (g • ·) (eq _ _ _ n (le_max_right ..))))
  · intro e z
    change F (N e) (0, e, z) = z
    induction N e with
    | zero => rfl
    | succ n ih => rw [step, hstart, ih]
  · intro e z w hw
    obtain ⟨i, hi⟩ := exists_threshold π e
    change T (1, e, z) = T (1, e, w)
    let m := max (i+1) (N e)
    rw [← eq 1 e z m (le_max_right ..), ← eq 1 e w m (le_max_right ..)]
    have h (n : ℕ) (hn : i + 1 ≤ n) : F n (1, e, z) = F n (1, e, w) := by
      induction n, hn using Nat.le_induction with
      | base =>
        rw [step, step]
        exact hend i _ _ _ hi (by rw [hover, hover, hw])
      | succ n _ ih => rw [step, step, ih]
    exact h _ (le_max_left ..)
  · exact fun t e z => hover (N e) t e z

end TopComb.Dold
