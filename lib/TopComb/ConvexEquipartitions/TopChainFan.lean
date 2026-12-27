module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.WellFounded
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Conical stratifications and the subdivision by chains

A real vector space `V` is divided into convex cones, the fibres of a map `cell : V → P` to a finite
poset `P`, such that the smaller elements belong to the smaller strata: the closure of the stratum
of `u` consists of strata `≤ u`. With a point `y u` in every stratum, the cones over the chains of
`P` above the stratum `τ` of `0` form a simplicial fan:

* `IsConeFan τ cell y`: the axioms, all of them elementary for strata given by linear inequalities;
* `IsConeFan.exists_combination`, `IsConeFan.combination_unique`: **every vector is a combination
  with positive coefficients of the points of exactly one chain above `τ`**;
* `IsConeFan.linearIndependent`: the points of a chain above `τ` are linearly independent;
* `IsConeFan.exists_extension`: a chain can be enlarged by elements whose points have positive
  coefficients in a given vector;
* `IsConeFan.exists_fullChain`: there is a chain whose points form a basis.

The points `y u` can be chosen freely in the strata. This is the combinatorial content of the
statement that the closed dual cell of `τ` is mapped onto a star-shaped neighbourhood of `0`.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
-/

open Finset

namespace TopComb.ConvexEquipartitions

/-- **A conical stratification with a point in every stratum.** The stratum of `u` is the set of the
`v` with `cell v = u`, `τ` is the stratum `{0}`, and `y u` is a point of the stratum of `u`. -/
structure IsConeFan {P V : Type*} [PartialOrder P] [AddCommGroup V] [Module ℝ V] (τ : P)
    (cell : V → P) (y : P → V) : Prop where
  base_le : ∀ v, τ ≤ cell v
  cell_zero : cell 0 = τ
  eq_zero : ∀ v, cell v = τ → v = 0
  value_base : y τ = 0
  cell_value : ∀ u, τ ≤ u → cell (y u) = u
  cell_add : ∀ p q, cell q ≤ cell p → cell (p + q) = cell p
  cell_smul : ∀ (t : ℝ) p, 0 < t → cell (t • p) = cell p
  exit : ∀ p q, cell p = cell q → cell p ≠ τ → ∃ t : ℝ, 0 < t ∧ cell (q - t • p) < cell p

/-- A nonnegative function whose support is a chain of elements above `τ`. -/
structure ChainCombination {P : Type*} [PartialOrder P] (τ : P) (a : P → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ a u
  above : ∀ u, a u ≠ 0 → τ < u
  chain : ∀ u v, a u ≠ 0 → a v ≠ 0 → u ≤ v ∨ v ≤ u

section Transport

variable {P V : Type*} [Fintype P] [DecidableEq P] [AddCommGroup V] [Module ℝ V]

/-- The function on `P` with the value `c i` at `f i`, for an injective family `f`. -/
def pushFun {ι : Type*} [Fintype ι] (f : ι → P) (c : ι → ℝ) (u : P) : ℝ :=
  ∑ i, if f i = u then c i else 0

theorem sum_pushFun_smul {ι : Type*} [Fintype ι] (f : ι → P) (c : ι → ℝ) (y : P → V) :
    ∑ u, pushFun f c u • y u = ∑ i, c i • y (f i) := by
  simp only [pushFun, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro u _ hu
    rw [ite_eq_right (Ne.symm hu), zero_smul]
  · simp

omit [Fintype P] in
theorem pushFun_apply {ι : Type*} [Fintype ι] {f : ι → P} (hf : Function.Injective f)
    (c : ι → ℝ) (i : ι) : pushFun f c (f i) = c i := by
  classical
  simp only [pushFun, hf.eq_iff]
  simp

omit [Fintype P] in
theorem pushFun_of_forall_ne {ι : Type*} [Fintype ι] {f : ι → P} (c : ι → ℝ) {u : P}
    (hu : ∀ i, f i ≠ u) : pushFun f c u = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right (hu i)

omit [Fintype P] in
theorem exists_of_pushFun_ne_zero {ι : Type*} [Fintype ι] {f : ι → P} {c : ι → ℝ} {u : P}
    (hu : pushFun f c u ≠ 0) : ∃ i, f i = u := by
  by_contra! h
  exact hu (pushFun_of_forall_ne c h)

omit [Fintype P] in
theorem chainCombination_pushFun [PartialOrder P] {τ : P} {ι : Type*} [Fintype ι] {f : ι → P}
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hτ : ∀ i, τ < f i) (hch : ∀ i j, f i ≤ f j ∨ f j ≤ f i) :
    ChainCombination τ (pushFun f c) where
  nonneg u := Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hc]
  above u hu := by
    obtain ⟨i, rfl⟩ := exists_of_pushFun_ne_zero hu
    exact hτ i
  chain u v hu hv := by
    obtain ⟨i, rfl⟩ := exists_of_pushFun_ne_zero hu
    obtain ⟨j, rfl⟩ := exists_of_pushFun_ne_zero hv
    exact hch i j

end Transport

namespace IsConeFan

variable {P V : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] [AddCommGroup V] [Module ℝ V]
  {τ : P} {cell : V → P} {y : P → V}

omit [Fintype P] in
/-- The stratum of a combination over a chain is its largest element. -/
theorem cell_sum (h : IsConeFan τ cell y) {a : P → ℝ} (s : Finset P) (hτ : ∀ u ∈ s, τ < u)
    (hs : ∀ u ∈ s, ∀ v ∈ s, u ≤ v ∨ v ≤ u) (ha : ∀ u ∈ s, 0 < a u) (hne : s.Nonempty) :
    ∃ u ∈ s, (∀ v ∈ s, v ≤ u) ∧ cell (∑ v ∈ s, a v • y v) = u := by
  induction s using Finset.strongInduction with
  | _ s ih =>
  obtain ⟨u, hu, hmax⟩ := s.exists_maximal hne
  have hle : ∀ v ∈ s, v ≤ u := fun v hv => (hs v hv u hu).elim id fun h' => hmax hv h'
  refine ⟨u, hu, hle, ?_⟩
  have hcu : cell (a u • y u) = u := by
    rw [h.cell_smul _ _ (ha u hu), h.cell_value u (hτ u hu).le]
  rw [← Finset.add_sum_erase s _ hu]
  refine (h.cell_add _ _ ?_).trans hcu
  rw [hcu]
  rcases (s.erase u).eq_empty_or_nonempty with h0 | h0
  · rw [h0, Finset.sum_empty, h.cell_zero]
    exact (hτ u hu).le
  · obtain ⟨v, hv, -, hv'⟩ := ih _ (Finset.erase_ssubset hu)
      (fun v hv => hτ v (mem_of_mem_erase hv))
      (fun v hv w hw => hs v (mem_of_mem_erase hv) w (mem_of_mem_erase hw))
      (fun v hv => ha v (mem_of_mem_erase hv)) h0
    rw [hv']
    exact hle v (mem_of_mem_erase hv)

/-- The stratum of a combination is the largest element of the support. -/
theorem cell_combination (h : IsConeFan τ cell y) {a : P → ℝ} (ha : ChainCombination τ a) :
    (∀ u, a u ≠ 0 → u ≤ cell (∑ u, a u • y u)) ∧
      ((∃ u, a u ≠ 0) → a (cell (∑ u, a u • y u)) ≠ 0) ∧
      ((∀ u, a u = 0) → cell (∑ u, a u • y u) = τ) := by
  have hsum : ∑ u, a u • y u = ∑ u ∈ univ.filter (fun u => a u ≠ 0), a u • y u := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => ?_).symm
    have : a u = 0 := by simpa using hu
    rw [this, zero_smul]
  by_cases hne : ∃ u, a u ≠ 0
  · obtain ⟨u, hu⟩ := hne
    obtain ⟨w, hw, hmax, hc⟩ := h.cell_sum (a := a) (univ.filter fun u => a u ≠ 0)
      (fun v hv => ha.above v (by simpa using hv))
      (fun v hv w hw => ha.chain v w (by simpa using hv) (by simpa using hw))
      (fun v hv => lt_of_le_of_ne (ha.nonneg v) (Ne.symm (by simpa using hv))) ⟨u, by simpa⟩
    rw [hsum, hc]
    exact ⟨fun v hv => hmax v (by simpa using hv), fun _ => by simpa using hw,
      fun h0 => absurd (h0 u) hu⟩
  · push Not at hne
    refine ⟨fun u hu => absurd (hne u) hu, fun ⟨u, hu⟩ => absurd (hne u) hu, fun _ => ?_⟩
    simp [hne, h.cell_zero]

/-- **The coefficients of a combination over a chain are determined by the vector.** -/
theorem combination_unique (h : IsConeFan τ cell y) {a a' : P → ℝ} (ha : ChainCombination τ a)
    (ha' : ChainCombination τ a') (heq : ∑ u, a u • y u = ∑ u, a' u • y u) : a = a' := by
  -- the common part is removed first
  let r : (P → ℝ) → P → ℝ := fun c u => if a u = a' u then 0 else c u
  have hr : ∀ {c : P → ℝ}, ChainCombination τ c → ChainCombination τ (r c) := by
    intro c hc
    have h1 : ∀ u, r c u ≠ 0 → c u ≠ 0 := by
      intro u hu
      by_cases h2 : a u = a' u
      · exact absurd (ite_eq_left h2) hu
      · rwa [show r c u = c u from ite_eq_right h2] at hu
    refine ⟨fun u => ?_, fun u hu => hc.above u (h1 u hu),
      fun u v hu hv => hc.chain u v (h1 u hu) (h1 v hv)⟩
    simp only [r]
    split_ifs
    exacts [le_rfl, hc.nonneg u]
  have heq' : ∑ u, r a u • y u = ∑ u, r a' u • y u := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at heq
    rw [← heq]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [r]
    split_ifs with h2
    · rw [h2, sub_self, sub_self]
    · rfl
  -- a combination whose largest coefficient is larger
  have key : ∀ {c c' : P → ℝ}, ChainCombination τ c → ChainCombination τ c' →
      ∑ u, c u • y u = ∑ u, c' u • y u → (∃ u, c u ≠ 0) →
      ¬ c (cell (∑ u, c u • y u)) < c' (cell (∑ u, c u • y u)) := by
    intro c c' hc hc' hcc hne hlt
    set u := cell (∑ u, c u • y u) with hu
    have hcu : c u ≠ 0 := (h.cell_combination hc).2.1 hne
    -- subtract `c u • y u` from both sides
    let d : P → ℝ := Function.update c u 0
    let d' : P → ℝ := Function.update c' u (c' u - c u)
    have hdu : ∀ v, d v ≠ 0 → c v ≠ 0 ∧ v ≠ u := by
      intro v hv
      by_cases h1 : v = u
      · exact absurd (by rw [h1]; exact Function.update_self ..) hv
      · exact ⟨by rwa [show d v = c v from Function.update_of_ne h1 ..] at hv, h1⟩
    have hd'u : ∀ v, d' v ≠ 0 → c' v ≠ 0 := by
      intro v hv
      by_cases h1 : v = u
      · rw [h1]
        exact (lt_of_le_of_lt (hc.nonneg u) hlt).ne'
      · rwa [show d' v = c' v from Function.update_of_ne h1 ..] at hv
    have hd : ChainCombination τ d := by
      refine ⟨fun v => ?_, fun v hv => hc.above v (hdu v hv).1,
        fun v w hv hw => hc.chain v w (hdu v hv).1 (hdu w hw).1⟩
      by_cases h1 : v = u
      · rw [h1, show d u = 0 from Function.update_self ..]
      · rw [show d v = c v from Function.update_of_ne h1 ..]; exact hc.nonneg v
    have hd' : ChainCombination τ d' := by
      refine ⟨fun v => ?_, fun v hv => hc'.above v (hd'u v hv),
        fun v w hv hw => hc'.chain v w (hd'u v hv) (hd'u w hw)⟩
      by_cases h1 : v = u
      · rw [h1, show d' u = c' u - c u from Function.update_self ..]; exact sub_nonneg.2 hlt.le
      · rw [show d' v = c' v from Function.update_of_ne h1 ..]; exact hc'.nonneg v
    have h1 : ∑ v, d v • y v = ∑ v, c v • y v - c u • y u := by
      rw [eq_sub_iff_add_eq, ← Finset.add_sum_erase _ _ (mem_univ u),
        ← Finset.add_sum_erase _ (fun v => c v • y v) (mem_univ u),
        show d u = 0 from Function.update_self .., zero_smul, zero_add, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [show d v = c v from Function.update_of_ne (ne_of_mem_erase hv) ..]
    have h2 : ∑ v, d' v • y v = ∑ v, c' v • y v - c u • y u := by
      rw [eq_sub_iff_add_eq, ← Finset.add_sum_erase _ _ (mem_univ u),
        ← Finset.add_sum_erase _ (fun v => c' v • y v) (mem_univ u),
        show d' u = c' u - c u from Function.update_self .., sub_smul, add_right_comm,
        sub_add_cancel]
      congr 1
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [show d' v = c' v from Function.update_of_ne (ne_of_mem_erase hv) ..]
    have h3 : ∑ v, d v • y v = ∑ v, d' v • y v := by rw [h1, h2, hcc]
    have h4 : u ≤ cell (∑ v, d' v • y v) := (h.cell_combination hd').1 u (by
      rw [show d' u = c' u - c u from Function.update_self ..]
      exact (sub_pos.2 hlt).ne')
    rw [← h3] at h4
    by_cases hne' : ∃ v, d v ≠ 0
    · have h5 := hdu _ ((h.cell_combination hd).2.1 hne')
      exact h5.2 (le_antisymm ((h.cell_combination hc).1 _ h5.1) h4)
    · push Not at hne'
      rw [(h.cell_combination hd).2.2 hne'] at h4
      exact absurd (hc.above u hcu) (not_lt_of_ge h4)
  by_contra hcon
  obtain ⟨u, hu⟩ := Function.ne_iff.1 hcon
  have hne : ∀ u, r a u ≠ r a' u ↔ a u ≠ a' u := by
    intro u
    simp only [r]
    split_ifs with h2 <;> simp [h2]
  -- both reduced combinations are different from zero
  have hx : ∃ u, r a u ≠ 0 := by
    by_contra! h0
    have h1 := (h.cell_combination (hr ha)).2.2 h0
    have h2 : ∃ u, r a' u ≠ 0 := ⟨u, fun h3 => (hne u).2 hu ((h0 u).trans h3.symm)⟩
    have h3 := (hr ha').above _ ((h.cell_combination (hr ha')).2.1 h2)
    rw [← heq', h1] at h3
    exact lt_irrefl _ h3
  have hx' : ∃ u, r a' u ≠ 0 := by
    by_contra! h0
    have h1 := (h.cell_combination (hr ha')).2.2 h0
    have h3 := (hr ha).above _ ((h.cell_combination (hr ha)).2.1 hx)
    rw [heq', h1] at h3
    exact lt_irrefl _ h3
  have h1 := key (hr ha) (hr ha') heq' hx
  have h2 := key (hr ha') (hr ha) heq'.symm hx'
  rw [← heq'] at h2
  have h3 := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
  have h4 := (h.cell_combination (hr ha)).2.1 hx
  have h5 : a (cell (∑ u, r a u • y u)) = a' (cell (∑ u, r a u • y u)) := by
    by_contra h6
    exact (hne _).2 h6 h3
  exact h4 (ite_eq_left h5)

/-- **Every vector is a combination over a chain above `τ`**, with elements in the closure of its
stratum. -/
theorem exists_combination (h : IsConeFan τ cell y) (v : V) :
    ∃ a : P → ℝ, ChainCombination τ a ∧ (∀ u, a u ≠ 0 → u ≤ cell v) ∧ ∑ u, a u • y u = v := by
  generalize hu : cell v = u
  induction u using WellFoundedLT.induction generalizing v with
  | _ u ih =>
  by_cases h0 : u = τ
  · refine ⟨0, ⟨fun _ => le_rfl, fun _ h => absurd rfl h, fun _ _ h => absurd rfl h⟩,
      fun _ h => absurd rfl h, ?_⟩
    rw [h.eq_zero v (hu.trans h0)]
    simp
  · have hτu : τ ≤ u := hu ▸ h.base_le v
    have hcu := h.cell_value u hτu
    obtain ⟨t, ht, hlt⟩ := h.exit (y u) v (hcu.trans hu.symm) (by rwa [hcu])
    rw [hcu] at hlt
    obtain ⟨a, ha, hau, hsum⟩ := ih _ hlt (v - t • y u) rfl
    have hau0 : a u = 0 := by
      by_contra h1
      exact (hau u h1).not_gt hlt
    have hs : ∀ w, Function.update a u t w ≠ 0 → w = u ∨ (a w ≠ 0 ∧ w ≤ u) := by
      intro w hw
      by_cases h1 : w = u
      · exact Or.inl h1
      · rw [Function.update_of_ne h1] at hw
        exact Or.inr ⟨hw, (hau w hw).trans hlt.le⟩
    refine ⟨Function.update a u t, ⟨fun w => ?_, fun w hw => ?_, fun w x hw hx => ?_⟩,
      fun w hw => ?_, ?_⟩
    · by_cases h1 : w = u
      · rw [h1, Function.update_self]; exact ht.le
      · rw [Function.update_of_ne h1]; exact ha.nonneg w
    · rcases hs w hw with rfl | h1
      exacts [lt_of_le_of_ne hτu (Ne.symm h0), ha.above w h1.1]
    · rcases hs w hw with rfl | h1 <;> rcases hs x hx with rfl | h2
      exacts [Or.inl le_rfl, Or.inr h2.2, Or.inl h1.2, ha.chain w x h1.1 h2.1]
    · rcases hs w hw with rfl | h1
      exacts [le_rfl, h1.2]
    · rw [← Finset.add_sum_erase _ _ (mem_univ u), Function.update_self]
      rw [← Finset.add_sum_erase _ _ (mem_univ u), hau0, zero_smul, zero_add] at hsum
      rw [Finset.sum_congr rfl fun w hw => by
        rw [Function.update_of_ne (ne_of_mem_erase hw)], hsum]
      abel

/-- A linear relation between the points of a chain above `τ` is trivial. -/
theorem eq_zero_of_sum_eq_zero (h : IsConeFan τ cell y) {d : P → ℝ} (hτ : ∀ u, d u ≠ 0 → τ < u)
    (hd : ∀ u v, d u ≠ 0 → d v ≠ 0 → u ≤ v ∨ v ≤ u) (h0 : ∑ u, d u • y u = 0) : d = 0 := by
  have hp : ∀ s : ℝ, ChainCombination τ fun u => max (s * d u) 0 := by
    intro s
    have h1 : ∀ u, max (s * d u) 0 ≠ 0 → d u ≠ 0 := by
      intro u hu h1
      rw [h1, mul_zero, max_self] at hu
      exact hu rfl
    exact ⟨fun u => le_max_right _ _, fun u hu => hτ u (h1 u hu),
      fun u v hu hv => hd u v (h1 u hu) (h1 v hv)⟩
  have hmm : ∀ x : ℝ, max (1 * x) 0 - max (-1 * x) 0 = x := by
    intro x
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have h1 := h.combination_unique (hp 1) (hp (-1)) (by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h0]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← sub_smul, hmm])
  funext u
  have h2 := congrFun h1 u
  rw [← hmm (d u), h2, sub_self, Pi.zero_apply]

/-- **The points of a chain above `τ` are linearly independent.** -/
theorem linearIndependent (h : IsConeFan τ cell y) {ι : Type*} [Fintype ι] {f : ι → P}
    (hf : Function.Injective f) (hτ : ∀ i, τ < f i) (hch : ∀ i j, f i ≤ f j ∨ f j ≤ f i) :
    LinearIndependent ℝ fun i => y (f i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 : pushFun f g = 0 := by
    refine h.eq_zero_of_sum_eq_zero (fun u hu => ?_) (fun u v hu hv => ?_)
      ((sum_pushFun_smul f g y).trans hg)
    · obtain ⟨i, rfl⟩ := exists_of_pushFun_ne_zero hu
      exact hτ i
    · obtain ⟨i, rfl⟩ := exists_of_pushFun_ne_zero hu
      obtain ⟨j, rfl⟩ := exists_of_pushFun_ne_zero hv
      exact hch i j
  rw [← pushFun_apply hf g i, h1]
  rfl

/-- **Enlarging a chain in the direction of a vector.** For a chain `f` above `τ` and a vector `v`
there is a combination `b` of a chain containing `f` that equals `v`, with positive coefficients at
the elements that do not belong to `f`. -/
theorem exists_extension (h : IsConeFan τ cell y) {ι : Type*} [Fintype ι] {f : ι → P}
    (hf : Function.Injective f) (hτ : ∀ i, τ < f i) (hch : ∀ i j, f i ≤ f j ∨ f j ≤ f i) (v : V) :
    ∃ b : P → ℝ, ∑ u, b u • y u = v ∧ (∀ u, (∀ i, f i ≠ u) → 0 ≤ b u) ∧
      (∀ u, (∀ i, f i ≠ u) → b u ≠ 0 → τ < u ∧ ∀ i, f i ≤ u ∨ u ≤ f i) := by
  classical
  let e : P → ℝ := pushFun f fun _ => 1
  have he : ChainCombination τ e := chainCombination_pushFun (fun _ => zero_le_one) hτ hch
  have hei : ∀ i, e (f i) = 1 := fun i => pushFun_apply hf _ i
  -- the vectors `N p + v` have combinations, and one support occurs infinitely often
  choose a ha _ hsum using fun N : ℕ => h.exists_combination ((N : ℝ) • ∑ u, e u • y u + v)
  obtain ⟨S, hS⟩ := Finite.exists_infinite_fiber fun N : ℕ => univ.filter fun u => a N u ≠ 0
  have hS' : Set.Infinite {N : ℕ | univ.filter (fun u => a N u ≠ 0) = S} :=
    Set.infinite_coe_iff.1 hS
  have hmem : ∀ {N : ℕ}, univ.filter (fun u => a N u ≠ 0) = S → ∀ u, a N u ≠ 0 ↔ u ∈ S := by
    intro N hN u
    rw [← hN]
    simp
  obtain ⟨N, hN⟩ := hS'.nonempty
  obtain ⟨N', hN', hNN⟩ := hS'.exists_gt N
  have hτS : ∀ u ∈ S, τ < u := fun u hu => (ha N).above u ((hmem hN u).2 hu)
  have hSS : ∀ u ∈ S, ∀ w ∈ S, u ≤ w ∨ w ≤ u := fun u hu w hw =>
    (ha N).chain u w ((hmem hN u).2 hu) ((hmem hN w).2 hw)
  have hpos : (0 : ℝ) < N' - N := sub_pos.2 (Nat.cast_lt.2 hNN)
  -- the coefficients are affine functions of `N`
  let α : P → ℝ := fun u => (a N' u - a N u) / (N' - N)
  let β : P → ℝ := fun u => a N u - N * α u
  have hα : ∑ u, α u • y u = ∑ u, e u • y u := by
    have h1 : ((N' : ℝ) - N) • ∑ u, α u • y u = ((N' : ℝ) - N) • ∑ u, e u • y u := by
      rw [Finset.smul_sum]
      calc ∑ u, ((N' : ℝ) - N) • α u • y u = ∑ u, a N' u • y u - ∑ u, a N u • y u := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [smul_smul, ← sub_smul, mul_div_cancel₀ _ hpos.ne']
        _ = _ := by rw [hsum, hsum, sub_smul]; abel
    exact smul_right_injective V hpos.ne' h1
  have hβ : ∑ u, β u • y u = v := by
    simp only [β, sub_smul, Finset.sum_sub_distrib, mul_smul]
    rw [← Finset.smul_sum, hα, hsum]
    abel
  have hαS : ∀ u, α u ≠ 0 → u ∈ S := by
    intro u hu
    by_contra h1
    have h2 : a N u = 0 := by
      by_contra h3
      exact h1 ((hmem hN u).1 h3)
    have h3 : a N' u = 0 := by
      by_contra h3
      exact h1 ((hmem hN' u).1 h3)
    exact hu (by simp [α, h2, h3])
  have hβS : ∀ u, β u ≠ 0 → u ∈ S := by
    intro u hu
    by_contra h1
    have h2 : a N u = 0 := by
      by_contra h3
      exact h1 ((hmem hN u).1 h3)
    have h3 : α u = 0 := by
      by_contra h3
      exact h1 (hαS u h3)
    exact hu (by simp [β, h2, h3])
  have haff : ∀ K : ℕ, univ.filter (fun u => a K u ≠ 0) = S → ∀ u, a K u = K * α u + β u := by
    intro K hK u
    have hd : ∀ u, a K u - (K * α u + β u) ≠ 0 → u ∈ S := by
      intro u hu
      by_contra h1
      have h2 : a K u = 0 := by
        by_contra h3
        exact h1 ((hmem hK u).1 h3)
      have h3 : α u = 0 := by
        by_contra h3
        exact h1 (hαS u h3)
      have h4 : β u = 0 := by
        by_contra h4
        exact h1 (hβS u h4)
      exact hu (by simp [h2, h3, h4])
    have h0 := h.eq_zero_of_sum_eq_zero (fun u hu => hτS u (hd u hu))
      (fun u w hu hw => hSS u (hd u hu) w (hd w hw)) (by
        simp only [sub_smul, add_smul, mul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [← Finset.smul_sum, hα, hβ, hsum, sub_self])
    exact sub_eq_zero.1 (congrFun h0 u)
  -- hence the slopes are nonnegative, and they are the coefficients of `p`
  have hα0 : ∀ u, 0 ≤ α u := by
    intro u
    by_contra! h1
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (β u / -α u)
    obtain ⟨K, hK, hKK⟩ := hS'.exists_gt K₀
    have h2 := (ha K).nonneg u
    rw [haff K hK u] at h2
    have h3 : β u / -α u < K := hK₀.trans (Nat.cast_lt.2 hKK)
    rw [div_lt_iff₀ (by linarith)] at h3
    linarith
  have hαe : α = e := h.combination_unique
    ⟨hα0, fun u hu => hτS u (hαS u hu), fun u w hu hw => hSS u (hαS u hu) w (hαS w hw)⟩ he hα
  have hfS : ∀ i, f i ∈ S := fun i => hαS _ (by rw [hαe, hei]; exact one_ne_zero)
  refine ⟨β, hβ, fun u hu => ?_, fun u _ hu' => ⟨hτS u (hβS u hu'), fun i => ?_⟩⟩
  · have h1 : α u = 0 := by rw [hαe]; exact pushFun_of_forall_ne _ hu
    have h2 := (ha N).nonneg u
    rwa [haff N hN u, h1, mul_zero, zero_add] at h2
  · exact hSS _ (hfS i) _ (hβS u hu')

end IsConeFan

/-- An element that is comparable with all elements of a strictly increasing family can be
inserted. -/
theorem exists_strictMono_insertNth {P : Type*} [PartialOrder P] {k : ℕ} {f : Fin k → P}
    (hf : StrictMono f) {u : P} (hu : ∀ i, f i ≠ u) (hc : ∀ i, f i ≤ u ∨ u ≤ f i) :
    ∃ j : Fin (k + 1), StrictMono (j.insertNth u f : Fin (k + 1) → P) := by
  classical
  induction k with
  | zero => exact ⟨0, Subsingleton.strictMono (α := Fin 1) _⟩
  | succ k ih =>
    rcases hc 0 with h0 | h0
    · obtain ⟨j, hj⟩ := ih (f := fun i => f i.succ) (fun i i' h => hf (Fin.succ_lt_succ_iff.2 h))
        (fun i => hu _) (fun i => hc _)
      obtain ⟨-, h1, h2⟩ := (Fin.strictMono_insertNth_iff _ _ _).1 hj
      refine ⟨j.succ, (Fin.strictMono_insertNth_iff _ _ _).2 ⟨hf, fun i hi => ?_, fun i hi => ?_⟩⟩
      · cases i using Fin.cases with
        | zero => exact lt_of_le_of_ne h0 (hu 0)
        | succ i => exact h1 i (by rwa [← Fin.succ_castSucc, Fin.succ_lt_succ_iff] at hi)
      · cases i using Fin.cases with
        | zero => exact absurd hi (by simp)
        | succ i => exact h2 i (by rwa [← Fin.succ_castSucc, Fin.succ_le_succ_iff] at hi)
    · have h1 := lt_of_le_of_ne h0 (Ne.symm (hu 0))
      exact ⟨0, (Fin.strictMono_insertNth_iff _ _ _).2 ⟨hf, fun i hi => absurd hi (by simp),
        fun i _ => h1.trans_le (hf.monotone (Fin.zero_le i))⟩⟩

/-- An element can be inserted at one position only. -/
theorem insertNth_position_unique {P : Type*} [PartialOrder P] {k : ℕ} {f : Fin k → P} {u : P}
    {j j' : Fin (k + 1)} (h : StrictMono (j.insertNth u f : Fin (k + 1) → P))
    (h' : StrictMono (j'.insertNth u f : Fin (k + 1) → P)) : j = j' := by
  have key : ∀ {j j' : Fin (k + 1)}, StrictMono (j.insertNth u f : Fin (k + 1) → P) →
      StrictMono (j'.insertNth u f : Fin (k + 1) → P) → ¬ j < j' := by
    intro j j' h h' hlt
    have hj : (j : ℕ) < k := by omega
    exact lt_asymm (((Fin.strictMono_insertNth_iff _ _ _).1 h).2.2 ⟨j, hj⟩ le_rfl)
      (((Fin.strictMono_insertNth_iff _ _ _).1 h').2.1 ⟨j, hj⟩ hlt)
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

namespace IsConeFan

variable {P V : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] [AddCommGroup V] [Module ℝ V]
  {τ : P} {cell : V → P} {y : P → V}

/-- A chain above `τ` has at most `dim V` elements. -/
theorem card_le_finrank (h : IsConeFan τ cell y) [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    {f : ι → P} (hf : Function.Injective f) (hτ : ∀ i, τ < f i)
    (hch : ∀ i j, f i ≤ f j ∨ f j ≤ f i) : Fintype.card ι ≤ Module.finrank ℝ V :=
  (h.linearIndependent hf hτ hch).fintype_card_le_finrank

/-- **There are chains above `τ` with `dim V` elements.** -/
theorem exists_fullChain (h : IsConeFan τ cell y) {k : ℕ}
    (hk : k ≤ Module.finrank ℝ V) : ∃ f : Fin k → P, StrictMono f ∧ ∀ i, τ < f i := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨f, hf, hτ⟩ := ih (by omega)
    have hch : ∀ i j, f i ≤ f j ∨ f j ≤ f i := fun i j =>
      (le_total i j).imp (fun h => hf.monotone h) (fun h => hf.monotone h)
    -- a vector outside of the span
    have hspan : Submodule.span ℝ (Set.range fun i => y (f i)) ≠ ⊤ := by
      intro htop
      have h1 := finrank_range_le_card (R := ℝ) fun i => y (f i)
      rw [Set.finrank, htop, finrank_top, Fintype.card_fin] at h1
      omega
    obtain ⟨v, -, hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.2 hspan)
    obtain ⟨b, hb, -, hbτ⟩ := h.exists_extension hf.injective hτ hch v
    obtain ⟨u, hu, hu0⟩ : ∃ u, (∀ i, f i ≠ u) ∧ b u ≠ 0 := by
      by_contra! h1
      refine hv ?_
      rw [← hb]
      refine Submodule.sum_mem _ fun u _ => ?_
      by_cases h2 : ∃ i, f i = u
      · obtain ⟨i, rfl⟩ := h2
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · push Not at h2
        rw [h1 u h2, zero_smul]
        exact Submodule.zero_mem _
    obtain ⟨j, hj⟩ := exists_strictMono_insertNth hf hu (hbτ u hu hu0).2
    refine ⟨_, hj, fun i => ?_⟩
    cases i using Fin.succAboveCases j with
    | x => rw [Fin.insertNth_apply_same]; exact (hbτ u hu hu0).1
    | p i => rw [Fin.insertNth_apply_succAbove]; exact hτ i

end IsConeFan

end TopComb.ConvexEquipartitions
