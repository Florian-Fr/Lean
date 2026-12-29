module

public import TopComb.Morse.Algebraic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Trajectories and critical chains of a matching

Let `M` be a matching on a poset `P` (`TopComb.PosetMatching`), written as a set of pairs `(a, b)`
where `b` covers `a`. A *trajectory* of `M` is a sequence `β₀, α₁, β₁, …, αᵣ, βᵣ` such that
`(αᵢ, βᵢ)` is a pair of `M`, the element `αᵢ` is covered by `βᵢ₋₁`, and `βᵢ₋₁ ≠ βᵢ`. The matching is
a *gradient* matching if it has no closed trajectory with `r > 0`.

Let `d` be a square-zero endomorphism of the free module `P →₀ R` such that the coefficient
`[x : y]` of `y` in `d x` has square one if `x` covers `y`, and is zero otherwise. The *critical
chain* of `x` is the sum of the end points of all trajectories from `x`, where a trajectory has the
weight `∏ (-[βᵢ₋₁ : αᵢ] [βᵢ : αᵢ])`.

## Main results

* `PosetMatching.IsGradient.map_criticalChain_apply`: the coefficient of the lower element `a` of a
  pair in the boundary of the critical chain of `x` is `[x : a]` if `x` is the partner of `a`, and
  zero otherwise.
* `PosetMatching.IsGradient.eq_zero_of_map_eq_zero`: a cycle that is supported on the upper elements
  of the pairs is zero.
* `PosetMatching.IsGradient.map_sum_criticalChain`: **the acyclicity lemma**. If there is no
  critical element of rank `q`, every cycle in this rank is a boundary, namely of an explicit linear
  combination of critical chains.

## References

* P. C. Pramanik, *A combinatorial Dold theorem with a combinatorial proof*, arXiv:2612.13068,
  Sections 2 and 3.
* R. Forman, *Morse theory for cell complexes*, Adv. Math. 134 (1998), 90–145.
-/

noncomputable section

open Finsupp Relation

namespace TopComb.PosetMatching

open AlgebraicMorse

variable {P : Type*} [PartialOrder P] (M : PosetMatching P)

/-! ### Trajectories -/

/-- One step `β, α, β'` of a trajectory: `(α, β')` is a pair of the matching, `α` is covered by `β`,
and `β ≠ β'`. -/
def TrajectoryStep (x y : P) : Prop := ∃ a, (a, y) ∈ M.pairs ∧ a ⋖ x ∧ x ≠ y

/-- The trajectories `β₀, α₁, β₁, …, αᵣ, βᵣ` with `β₀ = x`, given by the list `[β₁, …, βᵣ]`. The
elements `αᵢ` are the partners of the `βᵢ`. The trivial trajectory with `r = 0` is allowed. -/
def IsTrajectory (x : P) (l : List P) : Prop := (x :: l).IsChain M.TrajectoryStep

/-- A matching is a gradient matching if it has no nontrivial closed trajectory, that is, no
trajectory `β₀, α₁, β₁, …, αᵣ, βᵣ` with `r > 0` and `βᵣ = β₀`. -/
def IsGradient : Prop := ∀ x l, M.IsTrajectory x l → l ≠ [] → l.getLastD x ≠ x

variable {M}

@[simp] theorem isTrajectory_nil (x : P) : M.IsTrajectory x [] := List.isChain_singleton x

theorem isTrajectory_cons {x y : P} {l : List P} :
    M.IsTrajectory x (y :: l) ↔ M.TrajectoryStep x y ∧ M.IsTrajectory y l :=
  List.isChain_cons_cons

theorem trajectoryStep_up_iff {x a : P} (ha : a ∈ M.lower) :
    M.TrajectoryStep x (M.up a) ↔ a ⋖ x ∧ x ≠ M.up a := by
  constructor
  · rintro ⟨b, ⟨hb, h⟩, hbx, hx⟩
    exact ⟨M.up_injective hb ha h ▸ hbx, hx⟩
  · exact fun h => ⟨a, ⟨ha, rfl⟩, h⟩

theorem TrajectoryStep.mem_upper {x y : P} (h : M.TrajectoryStep x y) : y ∈ M.upper :=
  let ⟨a, ha, _⟩ := h
  ⟨a, ha⟩

theorem IsTrajectory.reflTransGen {x : P} {l : List P} (h : M.IsTrajectory x l) :
    ReflTransGen M.TrajectoryStep x (l.getLastD x) := by
  induction l generalizing x with
  | nil => exact .refl
  | cons y l ih =>
    rw [isTrajectory_cons] at h
    rw [List.getLastD_cons]
    exact .head h.1 (ih h.2)

/-- A gradient matching has no cycle of steps. -/
theorem isGradient_iff_not_transGen :
    M.IsGradient ↔ ∀ x, ¬ TransGen M.TrajectoryStep x x := by
  constructor
  · intro h x hx
    have key : ∀ z, TransGen M.TrajectoryStep z x →
        ∃ l, M.IsTrajectory z l ∧ l ≠ [] ∧ l.getLastD z = x := by
      intro z hz
      induction hz using TransGen.head_induction_on with
      | single h => exact ⟨[x], isTrajectory_cons.2 ⟨h, isTrajectory_nil _⟩, by simp, rfl⟩
      | head h _ ih =>
        obtain ⟨l, hl, -, hx⟩ := ih
        exact ⟨_ :: l, isTrajectory_cons.2 ⟨h, hl⟩, by simp, by rwa [List.getLastD_cons]⟩
    obtain ⟨l, hl, hne, hx⟩ := key x hx
    exact h x l hl hne hx
  · rintro h x (_ | ⟨y, l⟩) hl hne hx
    · exact hne rfl
    · rw [isTrajectory_cons] at hl
      rw [List.getLastD_cons] at hx
      have := hl.2.reflTransGen
      rw [hx] at this
      exact h x (.head' hl.1 this)

/-- A matching is a gradient matching if and only if it is acyclic with the covering relation in
place of the strict order. -/
theorem isGradient_iff_covBy :
    M.IsGradient ↔ ∀ a, ¬ TransGen (fun a' a => M.Step a' a ∧ a' ⋖ M.up a) a a := by
  have hstep : ∀ {a a'}, a ∈ M.lower → a' ∈ M.lower →
      (M.TrajectoryStep (M.up a) (M.up a') ↔ M.Step a' a ∧ a' ⋖ M.up a) := by
    intro a a' ha ha'
    rw [trajectoryStep_up_iff ha']
    constructor
    · rintro ⟨h, hne⟩
      exact ⟨⟨ha', ha, fun h => hne (h ▸ rfl), h.lt⟩, h⟩
    · rintro ⟨h, h'⟩
      exact ⟨h', fun h'' => h.2.2.1 (M.up_injective ha ha' h'').symm⟩
  rw [isGradient_iff_not_transGen]
  constructor
  · intro h a ha
    have hmem : ∀ {b c}, TransGen (fun a' a => M.Step a' a ∧ a' ⋖ M.up a) b c → b ∈ M.lower ∧
        c ∈ M.lower ∧ TransGen M.TrajectoryStep (M.up c) (M.up b) := by
      intro b c hbc
      induction hbc with
      | single h => exact ⟨h.1.1, h.1.2.1, .single ((hstep h.1.2.1 h.1.1).2 h)⟩
      | tail _ h ih => exact ⟨ih.1, h.1.2.1, .head ((hstep h.1.2.1 h.1.1).2 h) ih.2.2⟩
    exact h _ (hmem ha).2.2
  · intro h x hx
    obtain ⟨a, ha, rfl⟩ : x ∈ M.upper := by
      obtain ⟨z, -, hz⟩ := TransGen.tail'_iff.1 hx
      exact hz.mem_upper
    have key : ∀ y, TransGen M.TrajectoryStep (M.up a) y →
        ∃ b ∈ M.lower, M.up b = y ∧ TransGen (fun a' a => M.Step a' a ∧ a' ⋖ M.up a) b a := by
      intro y hy
      induction hy with
      | single h =>
        obtain ⟨b, hb, rfl⟩ := h.mem_upper
        exact ⟨b, hb, rfl, .single ((hstep ha hb).1 h)⟩
      | tail _ h ih =>
        obtain ⟨c, hc, rfl, hca⟩ := ih
        obtain ⟨b, hb, rfl⟩ := h.mem_upper
        exact ⟨b, hb, rfl, .head ((hstep hc hb).1 h) hca⟩
    obtain ⟨b, hb, hba, h'⟩ := key _ hx
    rw [M.up_injective hb ha hba] at h'
    exact h a h'

theorem IsAcyclic.isGradient (h : M.IsAcyclic) : M.IsGradient :=
  isGradient_iff_covBy.2 fun a ha => h a (TransGen.mono (fun _ _ h => h.1) _ _ ha)

theorem IsGradient.wellFounded [Finite P] (h : M.IsGradient) :
    WellFounded (Function.swap M.TrajectoryStep) := by
  rw [isGradient_iff_not_transGen] at h
  have : Std.Irrefl (TransGen (Function.swap M.TrajectoryStep)) :=
    ⟨fun x hx => h x (transGen_swap.1 hx)⟩
  exact Subrelation.wf (fun h => TransGen.single h)
    (Finite.wellFounded_of_trans_of_irrefl (TransGen (Function.swap M.TrajectoryStep)))

theorem IsGradient.wellFounded' [Finite P] (h : M.IsGradient) : WellFounded M.TrajectoryStep := by
  rw [isGradient_iff_not_transGen] at h
  have : Std.Irrefl (TransGen M.TrajectoryStep) := ⟨h⟩
  exact Subrelation.wf (fun h => TransGen.single h)
    (Finite.wellFounded_of_trans_of_irrefl (TransGen M.TrajectoryStep))

theorem finite_isTrajectory [Finite P] (h : M.IsGradient) (x : P) :
    {l | M.IsTrajectory x l}.Finite := by
  induction x using h.wellFounded.induction with
  | _ x ih =>
    refine ((Set.finite_singleton []).union (Set.Finite.biUnion
      (Set.toFinite {y | M.TrajectoryStep x y}) fun y hy =>
        (ih y hy).image (List.cons y))).subset ?_
    rintro (_ | ⟨y, l⟩) hl
    · exact .inl rfl
    · have hl := isTrajectory_cons.1 hl
      exact .inr (Set.mem_biUnion (x := y) hl.1 ⟨l, hl.2, rfl⟩)

/-! ### Critical chains -/

variable {R : Type*} [CommRing R] (d : Module.End R (P →₀ R))

variable (M) in
/-- The weight `∏ (-[βᵢ₋₁ : αᵢ] [βᵢ : αᵢ])` of the trajectory `β₀, α₁, β₁, …, αᵣ, βᵣ` that is given
by `x = β₀` and the list `[β₁, …, βᵣ]`. The incidence number `[x : y]` is the coefficient of `y` in
`d x`, and `αᵢ` is the partner `M.down βᵢ`. The trivial trajectory has the weight `1`. -/
def trajectoryWeight : P → List P → R
  | _, [] => 1
  | x, y :: l => -(weight d x (M.down y) * weight d y (M.down y)) * trajectoryWeight y l

variable (M) in
/-- **The critical chain** of `x`: the sum of the end points of all trajectories that begin at `x`,
with the weights of the trajectories as coefficients. -/
def criticalChain (x : P) : P →₀ R :=
  ∑ᶠ l ∈ {l | M.IsTrajectory x l}, M.trajectoryWeight d x l • single (l.getLastD x) 1

variable {d}

/-- The recursion for critical chains by the first step of the trajectories. -/
theorem IsGradient.criticalChain_eq [Finite P] (h : M.IsGradient) (x : P) :
    M.criticalChain d x = single x 1 + ∑ᶠ y ∈ {y | M.TrajectoryStep x y},
      -(weight d x (M.down y) * weight d y (M.down y)) • M.criticalChain d y := by
  have hset : {l | M.IsTrajectory x l} =
      insert [] (⋃ y ∈ {y | M.TrajectoryStep x y}, List.cons y '' {l | M.IsTrajectory y l}) := by
    ext l
    cases l with
    | nil => simp
    | cons y l => simp [isTrajectory_cons, and_comm]
  have hfin : ∀ y, (List.cons y '' {l | M.IsTrajectory y l}).Finite := fun y =>
    (finite_isTrajectory h y).image _
  rw [criticalChain, hset, finsum_mem_insert _ (by simp)
    ((Set.toFinite _).biUnion fun y _ => hfin y), finsum_mem_biUnion _ (Set.toFinite _)
    fun y _ => hfin y]
  · congr 1
    · simp [trajectoryWeight]
    · refine finsum_mem_congr rfl fun y _ => ?_
      rw [finsum_mem_image (List.cons_injective.injOn), criticalChain,
        smul_finsum_mem (finite_isTrajectory h y)]
      refine finsum_mem_congr rfl fun l _ => ?_
      rw [trajectoryWeight, List.getLastD_cons, mul_smul]
  · intro y _ z _ hyz
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨l, -, rfl⟩ ⟨l', -, h'⟩
    exact hyz (List.cons_eq_cons.1 h').1.symm

/-- The critical chain of `x` is supported on the elements that are reached from `x`. -/
theorem IsGradient.reflTransGen_of_criticalChain_ne_zero [Finite P] (h : M.IsGradient) {x z : P}
    (hz : M.criticalChain d x z ≠ 0) : ReflTransGen M.TrajectoryStep x z := by
  classical
  rw [criticalChain, finsum_mem_eq_finite_toFinset_sum _ (finite_isTrajectory h x),
    Finsupp.finsetSum_apply] at hz
  obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  rw [Set.Finite.mem_toFinset] at hl
  have : l.getLastD x = z := by
    by_contra h'
    rw [Finsupp.smul_apply, single_apply, ite_eq_right h', smul_zero] at hne
    exact hne rfl
  exact this ▸ hl.reflTransGen

open Classical in
/-- **The boundary of a critical chain.** Let `a` be the lower element of a pair. The coefficient of
`a` in the boundary of the critical chain of `x` is zero, unless `x` is the partner of `a`; in this
case it is the incidence number `[x : a]`. For a critical element `x` this is Lemma 3.4 of
arXiv:2612.13068. -/
theorem IsGradient.map_criticalChain_apply [Finite P] (h : M.IsGradient)
    (hsq : ∀ x y, y ⋖ x → weight d x y * weight d x y = 1)
    (hd : ∀ x y, weight d x y ≠ 0 → y ⋖ x) (x : P) {a : P} (ha : a ∈ M.lower) :
    d (M.criticalChain d x) a = if x = M.up a then weight d x a else 0 := by
  induction x using h.wellFounded.induction with
  | _ x ih =>
    have hfin : {y | M.TrajectoryStep x y}.Finite := Set.toFinite _
    rw [h.criticalChain_eq x, map_add, Finsupp.add_apply, ← weight_def,
      finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum, Finsupp.finsetSum_apply]
    have hsum : ∀ y ∈ hfin.toFinset, d (-(weight d x (M.down y) * weight d y (M.down y)) •
        M.criticalChain d y) a = if y = M.up a then -weight d x a else 0 := by
      intro y hy
      rw [map_smul, Finsupp.smul_apply, ih y (hfin.mem_toFinset.1 hy)]
      split_ifs with hya
      · subst hya
        rw [M.down_up ha, smul_eq_mul, neg_mul, mul_assoc, hsq _ _ (M.covBy_up ha), mul_one]
      · rw [smul_zero]
    have hmem : M.up a ∈ hfin.toFinset ↔ a ⋖ x ∧ x ≠ M.up a :=
      hfin.mem_toFinset.trans (trajectoryStep_up_iff ha)
    rw [Finset.sum_congr rfl hsum, Finset.sum_ite_eq']
    simp only [hmem]
    by_cases hx : x = M.up a
    · simp [hx]
    · by_cases hax : a ⋖ x
      · simp [hx, hax]
      · have : weight d x a = 0 := by_contra fun h' => hax (hd _ _ h')
        simp [hx, hax, this]

/-- **A cycle that is supported on the upper elements of the pairs is zero**: Lemma 3.3 of
arXiv:2612.13068. -/
theorem IsGradient.eq_zero_of_map_eq_zero [Finite P] (h : M.IsGradient)
    (hsq : ∀ x y, y ⋖ x → weight d x y * weight d x y = 1)
    (hd : ∀ x y, weight d x y ≠ 0 → y ⋖ x) {c : P →₀ R} (hc : ∀ x, c x ≠ 0 → x ∈ M.upper)
    (hdc : d c = 0) : c = 0 := by
  by_contra hne
  obtain ⟨x, hx, hmin⟩ := h.wellFounded'.has_min {x | c x ≠ 0} (by
    obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 hne
    exact ⟨x, hx⟩)
  obtain ⟨a, ha, rfl⟩ := hc x hx
  have h0 : d c a = c (M.up a) * weight d (M.up a) a := by
    rw [apply_eq_sum, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_eq_single (M.up a)]
    · rw [Finsupp.smul_apply, smul_eq_mul, weight_def]
    · intro z hz hza
      rw [Finsupp.smul_apply, smul_eq_mul, ← weight_def]
      by_contra hw
      exact hmin z (Finsupp.mem_support_iff.1 hz)
        ((trajectoryStep_up_iff ha).2 ⟨hd _ _ (right_ne_zero_of_mul hw), hza⟩)
    · intro hz
      rw [Finsupp.notMem_support_iff.1 hz, zero_smul, Finsupp.zero_apply]
  refine hx ?_
  rw [hdc, Finsupp.zero_apply] at h0
  calc c (M.up a) = c (M.up a) * weight d (M.up a) a * weight d (M.up a) a := by
        rw [mul_assoc, hsq _ _ (M.covBy_up ha), mul_one]
    _ = 0 := by rw [← h0, zero_mul]

/-! ### Deletion of a pair -/

variable (M) in
open Classical in
/-- The matching without the pair `(a, M.up a)`. -/
def erasePair (a : P) : PosetMatching P where
  lower := M.lower \ {a}
  up := Function.update M.up a a
  covBy_up b hb := by
    rw [Function.update_of_ne hb.2]
    exact M.covBy_up hb.1
  up_notMem b hb h := by
    rw [Function.update_of_ne hb.2] at h
    exact M.up_notMem hb.1 h.1
  injOn_up b hb c hc h := by
    rw [Function.update_of_ne hb.2, Function.update_of_ne hc.2] at h
    exact M.injOn_up hb.1 hc.1 h
  up_of_notMem b hb := by
    by_cases hba : b = a
    · rw [hba, Function.update_self]
    · rw [Function.update_of_ne hba]
      exact M.up_of_notMem fun h => hb ⟨h, hba⟩

/-- The pairs of the matching without `(a, M.up a)`. -/
theorem pairs_erasePair (a : P) : (M.erasePair a).pairs = M.pairs \ {(a, M.up a)} := by
  classical
  ext ⟨b, c⟩
  simp only [mk_mem_pairs, erasePair, Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hb, hba⟩, h⟩
    rw [Function.update_of_ne hba] at h
    exact ⟨⟨hb, h⟩, fun h' => hba h'.1⟩
  · rintro ⟨⟨hb, rfl⟩, h⟩
    have hba : b ≠ a := fun h' => h ⟨h', h' ▸ rfl⟩
    exact ⟨⟨hb, hba⟩, Function.update_of_ne hba _ _⟩

theorem trajectoryStep_erasePair_iff {a : P} (ha : a ∈ M.lower) {x y : P} :
    (M.erasePair a).TrajectoryStep x y ↔ M.TrajectoryStep x y ∧ y ≠ M.up a := by
  rw [TrajectoryStep, TrajectoryStep, pairs_erasePair]
  constructor
  · rintro ⟨b, ⟨hb, hne⟩, h⟩
    refine ⟨⟨b, hb, h⟩, fun hy => hne ?_⟩
    exact Prod.ext (M.up_injective hb.1 ha (hb.2.trans hy)) hy
  · rintro ⟨⟨b, hb, h⟩, hy⟩
    exact ⟨b, ⟨hb, fun h' => hy (congrArg Prod.snd h')⟩, h⟩

/-- The matching without one of the pairs is a gradient matching. -/
theorem IsGradient.erasePair (h : M.IsGradient) {a : P} (ha : a ∈ M.lower) :
    (M.erasePair a).IsGradient := by
  rw [isGradient_iff_not_transGen] at h ⊢
  exact fun x hx => h x
    (TransGen.mono (fun _ _ h => ((trajectoryStep_erasePair_iff ha).1 h).1) _ _ hx)

/-- No trajectory of a gradient matching returns to its first element. So the critical chain of the
upper element of a pair is the same for the matching without this pair. -/
theorem IsGradient.criticalChain_erasePair (h : M.IsGradient) {a : P} (ha : a ∈ M.lower) :
    (M.erasePair a).criticalChain d (M.up a) = M.criticalChain d (M.up a) := by
  have key : ∀ l x, ReflTransGen M.TrajectoryStep (M.up a) x →
      ((M.erasePair a).IsTrajectory x l ↔ M.IsTrajectory x l) ∧
        (M.IsTrajectory x l →
          (M.erasePair a).trajectoryWeight d x l = M.trajectoryWeight d x l) := by
    intro l
    induction l with
    | nil => exact fun x _ => ⟨by simp, fun _ => rfl⟩
    | cons y l ih =>
      intro x hx
      have hstep : (M.erasePair a).TrajectoryStep x y ↔ M.TrajectoryStep x y := by
        rw [trajectoryStep_erasePair_iff ha, and_iff_left_iff_imp]
        rintro hxy rfl
        exact isGradient_iff_not_transGen.1 h _ (TransGen.tail' hx hxy)
      rw [isTrajectory_cons, isTrajectory_cons, hstep]
      refine ⟨and_congr_right fun hxy => (ih y (hx.tail hxy)).1, fun hl => ?_⟩
      have hdown : (M.erasePair a).down y = M.down y := by
        obtain ⟨b, hb, -⟩ := hstep.2 hl.1
        have hb' : (b, y) ∈ M.pairs := (pairs_erasePair a ▸ hb).1
        have h₁ : (M.erasePair a).down y = b :=
          (congrArg _ hb.2.symm).trans ((M.erasePair a).down_up hb.1)
        have h₂ : M.down y = b := (congrArg _ hb'.2.symm).trans (M.down_up hb'.1)
        rw [h₁, h₂]
      rw [trajectoryWeight, trajectoryWeight, hdown, (ih y (hx.tail hl.1)).2 hl.2]
  rw [criticalChain, criticalChain]
  exact finsum_mem_congr (Set.ext fun l => (key l _ .refl).1)
    fun l hl => by rw [(key l _ .refl).2 hl]

/-! ### The acyclicity lemma -/

section Rank

variable {rk : P → ℕ} (hrk : ∀ ⦃x y⦄, y ⋖ x → rk x = rk y + 1)
include hrk

/-- All elements in the support of a critical chain have the same rank. -/
theorem IsGradient.rank_eq_of_criticalChain_ne_zero [Finite P] (h : M.IsGradient) {x z : P}
    (hz : M.criticalChain d x z ≠ 0) : rk z = rk x := by
  have hxz := h.reflTransGen_of_criticalChain_ne_zero hz
  clear hz
  induction hxz with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨a, ha, hax, -⟩ := hs
    have h' := hrk (M.covBy_up ha.1)
    rw [show M.up a = _ from ha.2] at h'
    rw [← ih, hrk hax, h']

/-- The sum of critical chains in `IsGradient.map_sum_criticalChain` has rank `q + 1`. -/
theorem IsGradient.rank_eq_of_sum_criticalChain_ne_zero [Finite P] (h : M.IsGradient) {q : ℕ}
    {η : P →₀ R} (hη : ∀ x, η x ≠ 0 → rk x = q) {x : P} (hx : (∑ᶠ a ∈ M.lower,
      (η a * weight d (M.up a) a) • (M.erasePair a).criticalChain d (M.up a)) x ≠ 0) :
    rk x = q + 1 := by
  have hfin : M.lower.Finite := Set.toFinite _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finsupp.finsetSum_apply] at hx
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have ha := hfin.mem_toFinset.1 ha
  rw [Finsupp.smul_apply, smul_eq_mul] at hne
  rw [(h.erasePair ha).rank_eq_of_criticalChain_ne_zero hrk (right_ne_zero_of_mul hne),
    hrk (M.covBy_up ha), hη a (left_ne_zero_of_mul (left_ne_zero_of_mul hne))]

/-- **The acyclicity lemma.** Let `M` be a gradient matching without critical elements of rank `q`,
and let `η` be a cycle of rank `q`. Then `η` is the boundary of the sum of the chains
`η(a) [M.up a : a] c(a)`, where `a` runs over the lower elements of the pairs and `c(a)` is the
critical chain of `M.up a` for the matching without the pair `(a, M.up a)`. Lemma 3.5 of
arXiv:2612.13068, for posets. -/
theorem IsGradient.map_sum_criticalChain [Finite P] (h : M.IsGradient)
    (hsq : ∀ x y, y ⋖ x → weight d x y * weight d x y = 1)
    (hd : ∀ x y, weight d x y ≠ 0 → y ⋖ x) (hdd : d ∘ₗ d = 0) {q : ℕ}
    (hq : ∀ x ∈ M.critical, rk x ≠ q) {η : P →₀ R} (hη : ∀ x, η x ≠ 0 → rk x = q)
    (hdη : d η = 0) :
    d (∑ᶠ a ∈ M.lower, (η a * weight d (M.up a) a) • (M.erasePair a).criticalChain d (M.up a)) =
      η := by
  have hfin : M.lower.Finite := Set.toFinite _
  -- the support of the chain has rank `q + 1`
  have hξrk := fun x hx => h.rank_eq_of_sum_criticalChain_ne_zero (d := d) hrk hη (x := x) hx
  rw [finsum_mem_congr rfl fun a ha => by rw [h.criticalChain_erasePair ha]] at hξrk
  rw [finsum_mem_congr rfl fun a ha => by rw [h.criticalChain_erasePair ha],
    finsum_mem_eq_finite_toFinset_sum _ hfin]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hξrk
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = ∑ a ∈ hfin.toFinset,
      (η a * weight d (M.up a) a) • M.criticalChain d (M.up a) := ⟨_, rfl⟩
  rw [← hξ] at hξrk ⊢
  rw [← sub_eq_zero]
  -- the coefficients of `d ξ` on the lower elements are those of `η`
  have hlow : ∀ a ∈ M.lower, d ξ a = η a := by
    intro a ha
    rw [hξ, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single a]
    · rw [map_smul, Finsupp.smul_apply, h.map_criticalChain_apply hsq hd _ ha, ite_eq_left rfl,
        smul_eq_mul, mul_assoc, hsq _ _ (M.covBy_up ha), mul_one]
    · intro b hb hba
      rw [map_smul, Finsupp.smul_apply, h.map_criticalChain_apply hsq hd _ ha,
        ite_eq_right fun h' => hba (M.up_injective (hfin.mem_toFinset.1 hb) ha h'), smul_zero]
    · exact fun h' => absurd (hfin.mem_toFinset.2 ha) h'
  refine h.eq_zero_of_map_eq_zero hsq hd (fun x hx => ?_) (by
    rw [map_sub, hdη, sub_zero]
    exact LinearMap.congr_fun hdd ξ)
  rw [Finsupp.sub_apply] at hx
  rcases M.mem_lower_or_upper_or_critical x with hx' | hx' | hx'
  · exact absurd (sub_eq_zero.2 (hlow x hx')) hx
  · exact hx'
  · refine absurd ?_ (hq x hx')
    by_cases hηx : η x = 0
    · rw [hηx, sub_zero] at hx
      obtain ⟨z, hz, hzx⟩ := exists_weight_ne_zero hx
      have := hrk (hd _ _ hzx)
      have := hξrk z hz
      omega
    · exact hη x hηx

end Rank

end TopComb.PosetMatching
