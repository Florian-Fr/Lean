module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Families of finite sets of points without a common point of their convex hulls

Let `y : P → ℝ^d` be a finite family of points. If `A i`, `i ∈ J`, are nonempty disjoint subsets of
`P` with at most `(d + 1) (|J| - 1)` elements in total, then for `y` in general position the convex
hulls of the sets `y '' A i` have no common point.

* `dimH_commonPointSet_lt`: the families `y` with a common point for given sets `A i` form a set of
  Hausdorff dimension less than the dimension of the space of all families;
* `exists_dist_lt_forall_not_common`: hence every family `y₀` has arbitrarily small perturbations
  `y` such that for all choices of the sets `A i` there is no common point.
-/

@[expose] public section

noncomputable section

namespace TopComb.TverbergNumbers

open Finset Module Classical

variable {P κ : Type*} [Fintype P] {d : ℕ}

omit [Fintype P] in
/-- The points of the convex hull of a finite family as convex combinations. -/
theorem exists_weights_of_mem_convexHull {A : Finset P} {y : P → Fin d → ℝ} {w : Fin d → ℝ}
    (hw : w ∈ convexHull ℝ (y '' (A : Set P))) :
    ∃ a : P → ℝ, (∀ u, 0 ≤ a u) ∧ ∑ u ∈ A, a u = 1 ∧ ∑ u ∈ A, a u • y u = w := by
  refine convexHull_min (t := {w | ∃ a : P → ℝ, (∀ u, 0 ≤ a u) ∧ ∑ u ∈ A, a u = 1 ∧
    ∑ u ∈ A, a u • y u = w}) ?_ ?_ hw
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨Pi.single u 1, fun v => ?_, ?_, ?_⟩
    · by_cases h : v = u
      · subst h; simp
      · simp [h]
    · rw [sum_pi_single', ite_eq_left (mem_coe.mp hu)]
    · rw [sum_eq_single u]
      · simp
      · intro v _ hv
        simp [hv]
      · exact fun h => (h (mem_coe.mp hu)).elim
  · rintro _ ⟨a, ha, ha1, rfl⟩ _ ⟨b, hb, hb1, rfl⟩ s t hs ht hst
    refine ⟨fun u => s * a u + t * b u, fun u => ?_, ?_, ?_⟩
    · exact add_nonneg (mul_nonneg hs (ha u)) (mul_nonneg ht (hb u))
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, ha1, hb1, mul_one, mul_one, hst]
    · simp only [add_smul, sum_add_distrib, mul_smul, smul_sum]

/-- The families `y` for which the convex hulls of `y '' A i`, `i ∈ J`, have a common point. -/
def commonPointSet (d : ℕ) (J : Finset κ) (A : κ → Finset P) : Set (P → Fin d → ℝ) :=
  {y | ∃ w, ∀ i ∈ J, w ∈ convexHull ℝ (y '' (A i : Set P))}

section Parameters

variable (d) (J : Finset κ) (A : κ → Finset P) (v : κ → P)

/-- The parameters of the families with a common point: the common point, the points outside the
chosen representatives `v i` and the ratios of the coefficients of the convex combinations. -/
abbrev CommonPointParameters : Type _ :=
  (Fin d → ℝ) × ({u // u ∉ J.image v} → Fin d → ℝ) × ({u // u ∈ J.biUnion A \ J.image v} → ℝ)

variable {d J A v}

/-- The point with the index `u`, and `0` for a chosen representative. -/
def freePoint (q : CommonPointParameters d J A v) (u : P) : Fin d → ℝ :=
  if h : u ∉ J.image v then q.2.1 ⟨u, h⟩ else 0

/-- The ratio of coefficients with the index `u`. -/
def freeRatio (q : CommonPointParameters d J A v) (u : P) : ℝ :=
  if h : u ∈ J.biUnion A \ J.image v then q.2.2 ⟨u, h⟩ else 0

/-- The family given by the parameters. -/
def familyOfParameters (q : CommonPointParameters d J A v) (u : P) : Fin d → ℝ :=
  if h : ∃ i ∈ J, v i = u then
    q.1 + ∑ x ∈ (A h.choose).erase (v h.choose), freeRatio q x • (q.1 - freePoint q x)
  else freePoint q u

theorem differentiable_familyOfParameters :
    Differentiable ℝ (familyOfParameters (d := d) (J := J) (A := A) (v := v)) := by
  have h1 (u : P) : Differentiable ℝ fun q : CommonPointParameters d J A v => freePoint q u := by
    unfold freePoint
    split_ifs with h
    · exact differentiable_const _
    · fun_prop
  have h2 (u : P) : Differentiable ℝ fun q : CommonPointParameters d J A v => freeRatio q u := by
    unfold freeRatio
    split_ifs with h
    · fun_prop
    · exact differentiable_const _
  refine differentiable_pi.mpr fun u => ?_
  unfold familyOfParameters
  split_ifs with h
  · exact differentiable_fst.add
      (Differentiable.fun_sum fun x _ => (h2 x).smul (differentiable_fst.sub (h1 x)))
  · exact h1 u

theorem finrank_parameters_lt (hv : Set.InjOn v J) (hvA : ∀ i ∈ J, v i ∈ A i)
    (hcard : ∑ i ∈ J, (A i).card + (d + 1) ≤ (d + 1) * J.card) :
    finrank ℝ (CommonPointParameters d J A v) < finrank ℝ (P → Fin d → ℝ) := by
  have hj : (J.image v).card = J.card := card_image_of_injOn hv
  have h1 : Fintype.card {u // u ∉ J.image v} = Fintype.card P - J.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hj]
  have hsub : J.image v ⊆ J.biUnion A := fun u hu => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    exact mem_biUnion.mpr ⟨i, hi, hvA i hi⟩
  have h2 : Fintype.card {u // u ∈ J.biUnion A \ J.image v} = (J.biUnion A).card - J.card := by
    rw [Fintype.card_coe, card_sdiff_of_subset hsub, hj]
  have h3 : (J.biUnion A).card ≤ ∑ i ∈ J, (A i).card := card_biUnion_le
  have h4 : J.card ≤ (J.biUnion A).card := hj ▸ card_le_card hsub
  have h5 : (J.biUnion A).card ≤ Fintype.card P := card_le_univ _
  rw [finrank_prod, finrank_prod, finrank_pi_fintype, finrank_pi_fintype]
  simp only [finrank_pi_fintype, finrank_self, Fintype.card_fin, sum_const, card_univ, h1, h2,
    smul_eq_mul, mul_one]
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (h4.trans h5)
  rw [ha, Nat.add_sub_cancel_left, add_mul]
  have h6 : (d + 1) * J.card = J.card * d + J.card := by ring
  omega

omit [Fintype P] in
/-- A family with a common point is given by parameters. -/
theorem commonPointSet_subset (hJ : J.Nonempty) (hdisj : (J : Set κ).PairwiseDisjoint A) :
    commonPointSet d J A ⊆ ⋃ v ∈ {v : κ → P | ∀ i ∈ J, v i ∈ A i},
      Set.range (familyOfParameters (d := d) (J := J) (A := A) (v := v)) := by
  rintro y ⟨w, hw⟩
  have huniq {i j : κ} (hi : i ∈ J) (hj : j ∈ J) {u : P} (h1 : u ∈ A i) (h2 : u ∈ A j) : i = j := by
    by_contra hne
    exact disjoint_left.mp (hdisj hi hj hne) h1 h2
  have hex : ∀ i ∈ J, ∃ a : P → ℝ, (∀ u, 0 ≤ a u) ∧ ∑ u ∈ A i, a u = 1 ∧
      ∑ u ∈ A i, a u • y u = w := fun i hi => exists_weights_of_mem_convexHull (hw i hi)
  choose! a ha0 ha1 haw using hex
  have hpos : ∀ i ∈ J, ∃ u ∈ A i, 0 < a i u := fun i hi =>
    by
      by_contra! h
      exact absurd (ha1 i hi ▸ sum_nonpos h) (by norm_num)
  obtain ⟨i₀, hi₀⟩ := hJ
  obtain ⟨u₀, -, -⟩ := hpos i₀ hi₀
  have : Nonempty P := ⟨u₀⟩
  choose! v hvA hv0 using hpos
  -- the ratio of coefficients
  let r : P → ℝ := fun u =>
    if h : ∃ i ∈ J, u ∈ A i then a h.choose u / a h.choose (v h.choose) else 0
  have hr {i : κ} (hi : i ∈ J) {u : P} (hu : u ∈ A i) : r u = a i u / a i (v i) := by
    have h : ∃ i ∈ J, u ∈ A i := ⟨i, hi, hu⟩
    have he : h.choose = i := huniq h.choose_spec.1 hi h.choose_spec.2 hu
    simp only [r, h, dite_true, he]
  refine Set.mem_iUnion₂.mpr ⟨v, hvA, (w, fun u => y u, fun u => r u), funext fun u => ?_⟩
  unfold familyOfParameters
  split_ifs with h
  · obtain ⟨hi, hu⟩ := h.choose_spec
    set i := h.choose
    have hne {x : P} (hx : x ∈ (A i).erase (v i)) : x ∉ J.image v := fun hx' => by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx'
      obtain ⟨h1, h2⟩ := mem_erase.mp hx
      exact h1 (by rw [huniq hj hi (hvA j hj) h2])
    have hterm : ∀ x ∈ (A i).erase (v i),
        freeRatio (d := d) (J := J) (A := A) (v := v) (w, fun u => y u, fun u => r u) x •
          (w - freePoint (d := d) (J := J) (A := A) (v := v) (w, fun u => y u, fun u => r u) x) =
        (a i (v i))⁻¹ • (a i x • w - a i x • y x) := by
      intro x hx
      have hxA := mem_of_mem_erase hx
      have h1 : x ∈ J.biUnion A \ J.image v :=
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i, hi, hxA⟩, hne hx⟩
      rw [freeRatio, dite_eq_left h1, freePoint, dite_eq_left (hne hx)]
      change r x • (w - y x) = _
      rw [hr hi hxA, ← smul_sub, smul_smul]
      congr 1
      ring
    have hsum1 : ∑ x ∈ (A i).erase (v i), a i x = 1 - a i (v i) := by
      rw [← ha1 i hi, ← add_sum_erase _ _ (hvA i hi), add_sub_cancel_left]
    have hsum2 : ∑ x ∈ (A i).erase (v i), a i x • y x = w - a i (v i) • y (v i) := by
      rw [← haw i hi, ← add_sum_erase _ _ (hvA i hi), add_sub_cancel_left]
    change w + _ = y u
    rw [sum_congr rfl hterm, ← smul_sum, sum_sub_distrib, ← sum_smul, hsum1, hsum2, ← hu]
    have hv' := (hv0 i hi).ne'
    rw [sub_smul, one_smul, sub_sub_sub_cancel_left, smul_sub, smul_smul, smul_smul,
      inv_mul_cancel₀ hv', one_smul, one_smul]
    abel
  · have : u ∉ J.image v := fun h' => by
      obtain ⟨j, hj, he⟩ := mem_image.mp h'
      exact h ⟨j, hj, he⟩
    rw [freePoint, dite_eq_left this]

end Parameters

/-- The families with a common point of the convex hulls form a set of small Hausdorff dimension. -/
theorem dimH_commonPointSet_lt [Finite κ] {J : Finset κ} {A : κ → Finset P} (hJ : J.Nonempty)
    (hA : ∀ i ∈ J, (A i).Nonempty) (hdisj : (J : Set κ).PairwiseDisjoint A)
    (hcard : ∑ i ∈ J, (A i).card + (d + 1) ≤ (d + 1) * J.card) :
    dimH (commonPointSet d J A) < finrank ℝ (P → Fin d → ℝ) := by
  refine (dimH_mono (commonPointSet_subset hJ hdisj)).trans_lt ?_
  have hfin : ({v : κ → P | ∀ i ∈ J, v i ∈ A i}).Finite := Set.toFinite _
  rw [dimH_bUnion hfin.countable]
  have hne : ({v : κ → P | ∀ i ∈ J, v i ∈ A i}).Nonempty := by
    obtain ⟨i, hi⟩ := hJ
    obtain ⟨u, -⟩ := hA i hi
    have : Nonempty P := ⟨u⟩
    choose! v hv using hA
    exact ⟨v, hv⟩
  obtain ⟨v₀, hv₀, hmax⟩ := hfin.exists_maximalFor (fun v => dimH (Set.range
    (familyOfParameters (d := d) (J := J) (A := A) (v := v)))) _ hne
  refine lt_of_le_of_lt (iSup₂_le fun v hv => ?_)
    (differentiable_familyOfParameters.dimH_range_le.trans_lt
    (Nat.cast_lt.mpr (finrank_parameters_lt (v := v₀) (fun i hi j hj hij => ?_) hv₀ hcard)))
  · rcases le_total (dimH (Set.range (familyOfParameters (d := d) (J := J) (A := A) (v := v))))
      (dimH (Set.range (familyOfParameters (d := d) (J := J) (A := A) (v := v₀)))) with h | h
    · exact h
    · exact hmax hv h
  · by_contra h
    exact disjoint_left.mp (hdisj hi hj h) (hv₀ i hi) (hij ▸ hv₀ j hj)

/-- **General position.** Every family `y₀` of points of `ℝ^d` has an arbitrarily small perturbation
`y` such that the convex hulls of `y '' A i`, `i ∈ J`, have no common point whenever the sets `A i`
are nonempty and disjoint and have at most `(d + 1) (|J| - 1)` elements in total. -/
theorem exists_dist_lt_forall_not_common [Finite κ] (y₀ : P → Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : P → Fin d → ℝ, dist y y₀ < ε ∧ ∀ (J : Finset κ) (A : κ → Finset P), J.Nonempty →
      (∀ i ∈ J, (A i).Nonempty) → (J : Set κ).PairwiseDisjoint A →
      ∑ i ∈ J, (A i).card + (d + 1) ≤ (d + 1) * J.card →
      ¬ ∃ w, ∀ i ∈ J, w ∈ convexHull ℝ (y '' (A i : Set P)) := by
  let T : Set (Finset κ × (κ → Finset P)) := {q | q.1.Nonempty ∧ (∀ i ∈ q.1, (q.2 i).Nonempty) ∧
    (q.1 : Set κ).PairwiseDisjoint q.2 ∧
    ∑ i ∈ q.1, (q.2 i).card + (d + 1) ≤ (d + 1) * q.1.card}
  have hT : T.Finite := Set.toFinite _
  have hdense : Dense (⋃ q ∈ T, commonPointSet d q.1 q.2)ᶜ := by
    by_cases hne : T.Nonempty
    · refine dense_compl_of_dimH_lt_finrank ?_
      rw [dimH_bUnion hT.countable]
      obtain ⟨q₀, hq₀, hmax⟩ := hT.exists_maximalFor
        (fun q => dimH (commonPointSet d q.1 q.2)) _ hne
      refine lt_of_le_of_lt (iSup₂_le fun q hq => ?_)
        (dimH_commonPointSet_lt hq₀.1 hq₀.2.1 hq₀.2.2.1 hq₀.2.2.2)
      rcases le_total (dimH (commonPointSet d q.1 q.2)) (dimH (commonPointSet d q₀.1 q₀.2))
        with h | h
      · exact h
      · exact hmax hq h
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
  obtain ⟨y, hy, hyε⟩ := hdense.exists_dist_lt y₀ hε
  refine ⟨y, by rwa [dist_comm], fun J A hJ hA hdisj hcard hcommon => hy ?_⟩
  exact Set.mem_iUnion₂.mpr ⟨(J, A), ⟨hJ, hA, hdisj, hcard⟩, hcommon⟩

end TopComb.TverbergNumbers
