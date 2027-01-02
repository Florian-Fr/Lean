import SphericalRips.RipsJoinDecCone
import TopComb.MetricThickening.Wasserstein
import Mathlib.Topology.PartitionOfUnity

/-!
# Lemma `lem:approx`: transfer of compact families of laws to the zero slice

Manuscript, Lemma `lem:approx`: *Let `K` be a compact metric space, `s < r`, and `f : K → Z^m_s`
continuous. For every sufficiently small `ε > 0` there is a continuous map `g : K → Z_r` with
image in a finite subcomplex such that every support point of `g(y)` lies within `2ε` of
`supp f(y)`.* The lemma has two further clauses (the straight interpolation between `f` and `g` on
a compact `K' ⊂ K` mapped into `Z_s` is a homotopy in `Z_r`; if `f(y)` has at most `k` atoms, the
support of `g(y)` is covered by `k` balls of radius `2ε`); these two clauses are not formalized.

Here `Z^m_s` is the space of balanced finitely supported probability measures on `S^n` with
support of diameter less than `s`, with the `1`-Wasserstein metric (`TopComb.FiniteProbability`
with its library metric), and `Z_r` the zero slice of `|VR(D; r)|` in the weak topology.

* `exists_balanced_approx`: a balanced law is approximated, within `ε`, by a balanced
  probability vector on `D` (each atom `x` is replaced by a positive combination of points of
  `D` near `x` with mean `x`, `exists_cone`).
* `eventually_atoms_near`: atoms persist under Wasserstein perturbation (an atom of mass `a` with
  no point of the perturbed support within `ε` would cost `aε`).
* `lem_approx`: the lemma, by a partition of unity on `K` subordinate to a finite cover on which
  the atoms of the centre laws stay within `ε` of the atoms of `f(y)`.
-/

noncomputable section

open Set Topology Filter Real AbstractSimplicialComplex TopComb TopComb.Nerve TopComb.Rips
open TopComb.FiniteProbability
open scoped RealInnerProductSpace

namespace SphericalRips.JoinDec

open Law

variable {n : ℕ} {D : Set (GeoSphere n)}

/-- The Euclidean mean of a finite law on `S^n`. -/
def lawMean (q : FiniteProbability (GeoSphere n)) : Eu (n + 1) := q.weights.sum fun y t => t • Eg y

/-! ## Balanced approximation of one law -/

/-- **Balanced approximation on `D`** of a balanced law. -/
theorem exists_balanced_approx (hD : Dense D) (q : FiniteProbability (GeoSphere n))
    (hq : lawMean q = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : D →₀ ℝ, (∀ d, 0 ≤ ν d) ∧ ν.sum (fun _ t => t) = 1 ∧
      ν.sum (fun d t => t • ED D d) = 0 ∧
      ∀ d ∈ ν.support, ∃ x ∈ q.weights.support, dist (d : GeoSphere n) x < ε := by
  classical
  choose S c hSd hc hsum using fun x : GeoSphere n => exists_cone hD x hε
  set ν₀ : D →₀ ℝ := ∑ x ∈ q.weights.support, ∑ d ∈ S x, (q.weights x * c x d) • Finsupp.single d 1
  let L₁ : (D →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun _ => (1 : ℝ)
  let L₂ : (D →₀ ℝ) →ₗ[ℝ] Eu (n + 1) := Finsupp.linearCombination ℝ (ED D)
  have hL₁ : ∀ ν : D →₀ ℝ, L₁ ν = ν.sum (fun _ t => t) := fun ν => by
    simp [L₁, Finsupp.linearCombination_apply]
  have hL₂ : ∀ ν : D →₀ ℝ, L₂ ν = ν.sum (fun d t => t • ED D d) := fun ν =>
    Finsupp.linearCombination_apply ℝ ν
  have hSne : ∀ x, (S x).Nonempty := fun x => by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hsum x
    rw [h, Finset.sum_empty] at this
    have h1 := norm_Eg x
    rw [← this, norm_zero] at h1
    exact zero_ne_one h1
  set T := ∑ x ∈ q.weights.support, ∑ d ∈ S x, q.weights x * c x d
  have hT : L₁ ν₀ = T := by
    simp only [ν₀, map_sum, map_smul, L₁, Finsupp.linearCombination_single, smul_eq_mul,
      mul_one]
    rfl
  have hTpos : 0 < T := by
    obtain ⟨x, hx⟩ := q.support_nonempty
    refine Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun d hd =>
      mul_nonneg (q.nonneg x) (hc x d hd).le) ⟨x, hx, Finset.sum_pos (fun d hd =>
        mul_pos ((q.nonneg x).lt_of_ne' (Finsupp.mem_support_iff.1 hx)) (hc x d hd)) (hSne x)⟩
  have hM : L₂ ν₀ = 0 := by
    have : L₂ ν₀ = ∑ x ∈ q.weights.support, q.weights x • Eg x := by
      simp only [ν₀, map_sum, map_smul, L₂, Finsupp.linearCombination_single, one_smul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hsum x, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [smul_smul]
    rw [this]
    exact hq
  have happ : ∀ d, ν₀ d = ∑ x ∈ q.weights.support, ∑ d' ∈ S x,
      (q.weights x * c x d') * (Finsupp.single d' (1 : ℝ) d) := fun d => by
    simp only [ν₀, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine ⟨T⁻¹ • ν₀, fun d => ?_, ?_, ?_, fun d hd => ?_⟩
  · rw [Finsupp.smul_apply, smul_eq_mul, happ]
    refine mul_nonneg (inv_nonneg.2 hTpos.le) (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun d' hd' => mul_nonneg (mul_nonneg (q.nonneg x) (hc x d' hd').le) ?_)
    rw [Finsupp.single_apply]; split_ifs <;> norm_num
  · rw [← hL₁, map_smul, hT, smul_eq_mul, inv_mul_cancel₀ hTpos.ne']
  · rw [← hL₂, map_smul, hM, smul_zero]
  · have hd' : ν₀ d ≠ 0 := by
      rw [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul] at hd
      exact right_ne_zero_of_mul hd
    rw [happ] at hd'
    obtain ⟨x, hx, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd'
    obtain ⟨d', hd'S, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx'
    have : d' = d := by
      by_contra h
      simp [h] at hne
    subst this
    exact ⟨x, hx, hSd x d' hd'S⟩

/-! ## Atoms persist -/

/-- **Atoms persist under Wasserstein perturbation.** -/
theorem eventually_atoms_near {Y : Type*} [TopologicalSpace Y]
    {f : Y → FiniteProbability (GeoSphere n)} (hf : Continuous f) (y₀ : Y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 y₀, ∀ x ∈ (f y₀).weights.support, ∃ x' ∈ (f y).weights.support, dist x x' < ε := by
  refine (Filter.eventually_all_finset _).2 fun x hx => ?_
  set h : GeoSphere n → ℝ := fun z => max 0 (ε - dist x z)
  have hL : LipschitzWith 1 h := lipschitzWith_bump x ε
  have hφ : LipschitzWith 1 (linearExt h : FiniteProbability (GeoSphere n) → ℝ) :=
    LipschitzWith.of_le_add fun μ ν => by
      have := linearExt_sub_le_dist hL μ ν
      linarith
  have hc : Continuous fun y => linearExt h (f y) := hφ.continuous.comp hf
  have hpos : 0 < linearExt h (f y₀) := by
    unfold linearExt
    rw [Finsupp.sum]
    refine Finset.sum_pos' (fun z _ => mul_nonneg ((f y₀).nonneg z) (le_max_left _ _))
      ⟨x, hx, mul_pos (((f y₀).nonneg x).lt_of_ne' (Finsupp.mem_support_iff.1 hx)) ?_⟩
    simp [h, hε]
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hpos)] with y hy
  unfold linearExt at hy
  rw [Finsupp.sum] at hy
  obtain ⟨x', hx', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy.ne'
  refine ⟨x', hx', ?_⟩
  have : h x' ≠ 0 := right_ne_zero_of_mul hne
  by_contra hle
  push Not at hle
  exact this (max_eq_left (by linarith))

/-! ## The lemma -/

variable {r : ℝ} (h0 : 0 < r)

/-- **Lemma `lem:approx`.** Let `K` be a compact metric space and `f : K → Z^m_s` continuous
(balanced finite laws with support of diameter less than `s`). For `ε > 0` with `s + 4ε ≤ r`
there is a continuous map `g : K → Z_r` with image in a finite subcomplex (all supports in one
finite set `W ⊆ D`), such that every support point of `g(y)` lies within `2ε` of `supp f(y)`.
Only this first clause of the manuscript's lemma is formalized; the straight-interpolation clause
and the `k`-atom clause are not. -/
theorem lem_approx (hD : Dense D) {s ε : ℝ} (hε : 0 < ε) (hsr : s + 4 * ε ≤ r)
    {Kc : Type*} [MetricSpace Kc] [CompactSpace Kc] (f : C(Kc, FiniteProbability (GeoSphere n)))
    (hbal : ∀ y, lawMean (f y) = 0)
    (hdiam : ∀ y, ∀ x ∈ (f y).weights.support, ∀ x' ∈ (f y).weights.support, dist x x' < s) :
    ∃ (g : C(Kc, ZSl (ED D) (vrD D r h0))) (W : Finset D), ∀ y,
      (g y).1.1.support ⊆ W ∧
        ∀ d ∈ (g y).1.1.support, ∃ x ∈ (f y).weights.support, dist (d : GeoSphere n) x < 2 * ε := by
  classical
  set P : Kc → Kc → Prop := fun y₀ y =>
    ∀ x ∈ (f y₀).weights.support, ∃ x' ∈ (f y).weights.support, dist x x' < ε
  have hO : ∀ y₀, interior {y | P y₀ y} ∈ 𝓝 y₀ := fun y₀ =>
    interior_mem_nhds.2 (eventually_atoms_near f.continuous y₀ hε)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun y₀ => interior {y | P y₀ y})
    (fun _ => isOpen_interior) fun y _ => mem_iUnion.2 ⟨y, mem_of_mem_nhds (hO y)⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : T => interior {y | P i y}) (fun _ => isOpen_interior) fun y _ => by
      obtain ⟨i, hi, hy⟩ := mem_iUnion₂.1 (hT (mem_univ y))
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hy⟩
  have hρ1 : ∀ y, ∑ i, ρ i y = 1 := fun y => by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ y)
  have hρP : ∀ i y, ρ i y ≠ 0 → P i y := fun i y h =>
    interior_subset (hρ i (subset_tsupport _ h))
  choose ν hν0 hν1 hνm hνd using fun i : T => exists_balanced_approx hD (f i) (hbal i) hε
  set W : Finset D := Finset.univ.biUnion fun i => (ν i).support
  set G : Kc → D →₀ ℝ := fun y => ∑ i, ρ i y • ν i
  have hGapp : ∀ y d, G y d = ∑ i, ρ i y * ν i d := fun y d => by
    simp only [G, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  have hGsupp : ∀ y d, d ∈ (G y).support → ∃ i, ρ i y ≠ 0 ∧ d ∈ (ν i).support := fun y d hd => by
    rw [Finsupp.mem_support_iff, hGapp] at hd
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    exact ⟨i, left_ne_zero_of_mul hi, Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hi)⟩
  have hnear : ∀ y, ∀ d ∈ (G y).support, ∃ x ∈ (f y).weights.support,
      dist (d : GeoSphere n) x < 2 * ε := fun y d hd => by
    obtain ⟨i, hi, hdi⟩ := hGsupp y d hd
    obtain ⟨x, hx, hdx⟩ := hνd i d hdi
    obtain ⟨x', hx', hxx'⟩ := hρP i y hi x hx
    exact ⟨x', hx', by linarith [dist_triangle (d : GeoSphere n) x x']⟩
  have hsum1 : ∀ y, (G y).sum (fun _ t => t) = 1 := fun y => by
    have : ∀ ν' : D →₀ ℝ, ν'.sum (fun _ t => t) = Finsupp.linearCombination ℝ
        (fun _ => (1 : ℝ)) ν' := fun ν' => by simp [Finsupp.linearCombination_apply]
    rw [this, map_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (hρ1 y)
    rw [map_smul, ← this, hν1, smul_eq_mul, mul_one]
  have hmean : ∀ y, (G y).sum (fun d t => t • ED D d) = 0 := fun y => by
    have : ∀ ν' : D →₀ ℝ, ν'.sum (fun d t => t • ED D d) = Finsupp.linearCombination ℝ
        (ED D) ν' := fun ν' => (Finsupp.linearCombination_apply ℝ ν').symm
    rw [this, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, ← this, hνm, smul_zero]
  have hface : ∀ y, (G y).support ∈ vrD D r h0 := fun y => by
    refine ⟨?_, fun a ha b hb => ?_⟩
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := hsum1 y
      rw [Finsupp.sum, h, Finset.sum_empty] at this
      exact zero_ne_one this
    · obtain ⟨x, hx, hax⟩ := hnear y a ha
      obtain ⟨x', hx', hbx'⟩ := hnear y b hb
      have := hdiam y x hx x' hx'
      change dist (a : GeoSphere n) b < r
      have := dist_triangle4 (a : GeoSphere n) x x' b
      rw [dist_comm x' (b : GeoSphere n)] at this
      linarith
  have hG0 : ∀ y d, 0 ≤ G y d := fun y d => by
    rw [hGapp]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ρ.nonneg i y) (hν0 i d)
  let pt : Kc → Realization (vrD D r h0) := fun y =>
    realizationMk (G y) (G y).support (hface y) (hG0 y) (hsum1 y) subset_rfl
  have hGW : ∀ y, (G y).support ⊆ W := fun y d hd => by
    obtain ⟨i, -, hdi⟩ := hGsupp y d hd
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hdi⟩
  have hcont : Continuous pt := by
    refine continuous_realization_of_support_subset W hGW fun d => ?_
    change Continuous fun y => G y d
    simp only [hGapp]
    exact continuous_finsetSum _ fun i _ => (ρ i).continuous.mul continuous_const
  refine ⟨⟨fun y => ⟨pt y, hmean y⟩, hcont.subtype_mk _⟩, W, fun y => ⟨hGW y, hnear y⟩⟩

end SphericalRips.JoinDec
