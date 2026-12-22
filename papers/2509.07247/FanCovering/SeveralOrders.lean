module

public import FanCovering.Defs
public import TopComb.BorsukUlam

/-!
# Alternating intersection patterns for several orders

Chornomaz, *A topological proof of Ky Fan's covering lemma*, Theorems 2 and 3
(arXiv:2507.22184). We count feasible vectors of lengths. A maximal vector
can be realized by indices of only one sign. Distance to the positive part
of each level of the count then gives a Borsuk–Ulam argument.

For signed coverage our bound is `m^(2^d) ≥ n + 1` with `d + 1` orders.
For a cover by the sets themselves it improves to `m^(2^d) ≥ n + 2`.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Examples Filter Topology Finset
open scoped Classical

namespace FanCovering.SeveralOrders

variable {n M d : ℕ}

/-- Give the rank of each index in each of the `d + 1` orders. -/
abbrev Orders (M d : ℕ) := Fin (d + 1) → Equiv.Perm (Fin (M + 1))

/-- The first order is increasing. For every other order `true` denotes increasing. -/
abbrev Direction (d : ℕ) := Fin d → Bool

/-- Comparison with the indicated directions in every order. -/
def Before (O : Orders M d) (r : Direction d) (i j : Fin (M + 1)) : Prop :=
  O 0 i < O 0 j ∧ ∀ a : Fin d, if r a then O a.succ i < O a.succ j
    else O a.succ j < O a.succ i

variable (C : AntipodalCover n M) (O : Orders M d)

/-- A monotone sequence in every order alternating between indices covering
`x` and indices covering `-x`. Either starting sign is allowed. -/
structure Pattern (x : Sphere n) (r : Direction d) {m : ℕ}
    (f : Fin (m + 1) → Fin (M + 1)) : Prop where
  hit : ∀ a, x ∈ C.A (f a) ∨ -x ∈ C.A (f a)
  alternate : ∀ a : Fin m, x ∈ C.A (f a.castSucc) ↔ x ∉ C.A (f a.succ)
  step : ∀ a : Fin m, Before O r (f a.castSucc) (f a.succ)

variable {C O} {x y : Sphere n} {r : Direction d} {m : ℕ}
    {f : Fin (m + 1) → Fin (M + 1)}

theorem Pattern.first_strictMono (h : Pattern C O x r f) :
    StrictMono (O 0 ∘ f) :=
  Fin.strictMono_iff_lt_succ.mpr fun i => (h.step i).1

theorem Pattern.other_monotone (h : Pattern C O x r f) (a : Fin d) :
    StrictMono (O a.succ ∘ f) ∨ StrictAnti (O a.succ ∘ f) := by
  cases hr : r a with
  | true =>
    left
    exact Fin.strictMono_iff_lt_succ.mpr fun i => by simpa [hr] using (h.step i).2 a
  | false =>
    right
    exact Fin.strictAnti_iff_succ_lt.mpr fun i => by simpa [hr] using (h.step i).2 a

theorem Pattern.neg (h : Pattern C O x r f) : Pattern C O (-x) r f := by
  have hs (a) : -x ∈ C.A (f a) ↔ x ∉ C.A (f a) :=
    ⟨fun ha hx => C.disj _ _ hx ha, fun hx => (h.hit a).resolve_left hx⟩
  refine ⟨fun a => by simpa using (h.hit a).symm, fun a => ?_, h.step⟩
  rw [hs, hs, h.alternate]

private theorem before_of_lt (i j : Fin (M + 1)) (h : O 0 i < O 0 j) :
    ∃ r, Before O r i j := by
  refine ⟨fun a => decide (O a.succ i < O a.succ j), h, fun a => ?_⟩
  have hne : O a.succ i ≠ O a.succ j :=
    fun he => h.ne (congrArg (O 0) ((O a.succ).injective he))
  simp only [decide_eq_true_eq]
  split
  · assumption
  · exact lt_of_le_of_ne (le_of_not_gt ‹_›) hne.symm

private theorem prepend {i : Fin (M + 1)} (h : Pattern C O x r f)
    (hi : x ∈ C.A i ∨ -x ∈ C.A i) (ha : x ∈ C.A i ↔ x ∉ C.A (f 0))
    (hb : Before O r i (f 0)) :
    Pattern C O x r (m := m + 1) (Fin.cons i f) := by
  constructor
  · intro a
    cases a using Fin.cases with
    | zero => simpa using hi
    | succ a => simpa using h.hit a
  · intro a
    cases a using Fin.cases with
    | zero => simpa using ha
    | succ a => simpa using h.alternate a
  · intro a
    cases a using Fin.cases with
    | zero => simpa using hb
    | succ a => simpa using h.step a

/-! ## Feasible vectors -/

variable (C O)

private def reaches (x : Sphere n) (i : Fin (M + 1)) (r : Direction d) (l : ℕ) : Prop :=
  ∃ f : Fin (l + 1) → Fin (M + 1), f 0 = i ∧ Pattern C O x r f

/-- The coordinates count steps, so the vector of zeros asks for singleton patterns. -/
private def feasible {k : ℕ} (x : Sphere n) (i : Fin (M + 1))
    (v : Direction d → Fin (k + 1)) : Prop :=
  ∀ r, reaches C O x i r (v r).val

private def profile (k : ℕ) (x : Sphere n) : Finset (Direction d → Fin (k + 1)) :=
  univ.filter fun v => ∃ i, feasible C O x i v

variable {C O} {k : ℕ} {v : Direction d → Fin (k + 1)} {i j : Fin (M + 1)}

private theorem mem_profile :
    v ∈ profile C O k x ↔ ∃ i, feasible C O x i v := by
  simp [profile]

private theorem feasible_zero (O : Orders M d) (hi : x ∈ C.A i ∨ -x ∈ C.A i) :
    feasible C O x i (0 : Direction d → Fin (k + 1)) := by
  intro r
  exact ⟨fun _ => i, rfl, fun _ => hi, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩

private theorem zero_mem_profile (C : AntipodalCover n M) (O : Orders M d)
    (k : ℕ) (x : Sphere n) : 0 ∈ profile C O k x := by
  obtain ⟨i, hi⟩ := C.cover x
  exact mem_profile.mpr ⟨i, feasible_zero O hi⟩

private theorem feasible_neg (h : feasible C O x i v) : feasible C O (-x) i v := by
  intro r
  obtain ⟨f, hf, hp⟩ := h r
  exact ⟨f, hf, hp.neg⟩

private theorem profile_neg (C : AntipodalCover n M) (O : Orders M d)
    (k : ℕ) (x : Sphere n) : profile C O k (-x) = profile C O k x := by
  ext v
  rw [mem_profile, mem_profile]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, by simpa using feasible_neg hi⟩,
    fun ⟨i, hi⟩ => ⟨i, feasible_neg hi⟩⟩

private def weight (v : Direction d → Fin (k + 1)) := ∑ r, (v r).val

private def peak (s : Finset (Direction d → Fin (k + 1))) (hs : s.Nonempty) :=
  (s.exists_max_image weight hs).choose

private theorem peak_spec (s : Finset (Direction d → Fin (k + 1))) (hs : s.Nonempty) :
    peak s hs ∈ s ∧ ∀ w ∈ s, weight w ≤ weight (peak s hs) :=
  (s.exists_max_image weight hs).choose_spec

private def topVector (C : AntipodalCover n M) (O : Orders M d) (k : ℕ) (x : Sphere n) :=
  peak (profile C O k x) ⟨0, zero_mem_profile C O k x⟩

private theorem topVector_congr (h : profile C O k y = profile C O k x) :
    topVector C O k y = topVector C O k x := by
  unfold topVector
  congr 1

private theorem topVector_mem (C : AntipodalCover n M) (O : Orders M d)
    (k : ℕ) (x : Sphere n) : topVector C O k x ∈ profile C O k x :=
  (peak_spec _ ⟨0, zero_mem_profile C O k x⟩).1

private theorem weight_le_topVector (h : v ∈ profile C O k x) :
    weight v ≤ weight (topVector C O k x) :=
  (peak_spec _ ⟨0, zero_mem_profile C O k x⟩).2 v h

private def bounded (C : AntipodalCover n M) (O : Orders M d) (k : ℕ) : Prop :=
  ∀ x r (f : Fin (k + 2) → Fin (M + 1)), ¬ Pattern C O x r f

/-- Indices of opposite sign can be put in order in some direction. Prepending the first
to the sequence at the second increases that entry of the first index's vector. -/
private theorem larger_vector (h : bounded C O k) (hi : feasible C O x i v)
    (hj : feasible C O x j v) (hij : O 0 i < O 0 j)
    (ha : x ∈ C.A i ↔ x ∉ C.A j) :
    ∃ w ∈ profile C O k x, weight v < weight w := by
  obtain ⟨r, hr⟩ := before_of_lt i j hij
  obtain ⟨f, rfl, hp⟩ := hj r
  obtain ⟨g, hg, hq⟩ := hi r
  have hs := prepend hp (by rw [← hg]; exact hq.hit 0) ha hr
  have hv : (v r).val < k := by
    by_contra! hn
    have he : (v r).val = k := by omega
    have hno : ∀ p : Fin ((v r).val + 2) → Fin (M + 1), ¬ Pattern C O x r p := by
      rw [he]
      exact h x r
    exact hno _ hs
  let new : Fin (k + 1) := ⟨(v r).val + 1, by omega⟩
  let w := Function.update v r new
  refine ⟨w, mem_profile.mpr ⟨i, fun a => ?_⟩, ?_⟩
  · by_cases he : a = r
    · subst a
      rw [show w r = new from Function.update_self _ _ _]
      exact ⟨Fin.cons i f, by simp, hs⟩
    · rw [show w a = v a from Function.update_of_ne he _ _]
      exact hi a
  · apply Finset.sum_lt_sum
    · intro a _
      by_cases he : a = r
      · subst a
        simp [w, new]
      · simp [w, Function.update_of_ne he]
    · exact ⟨r, mem_univ r, by simp [w, new]⟩

private def positive (C : AntipodalCover n M) (O : Orders M d) (k : ℕ) (x : Sphere n) : Prop :=
  ∃ i, feasible C O x i (topVector C O k x) ∧ x ∈ C.A i

private theorem positive_or (C : AntipodalCover n M) (O : Orders M d) (k : ℕ) (x : Sphere n) :
    positive C O k x ∨ positive C O k (-x) := by
  obtain ⟨i, hi⟩ := mem_profile.mp (topVector_mem C O k x)
  obtain ⟨f, hf, hp⟩ := hi (fun _ => true)
  have ha := hp.hit 0
  rw [hf] at ha
  rcases ha with ha | ha
  · exact .inl ⟨i, hi, ha⟩
  · exact .inr ⟨i, by rw [topVector_congr (profile_neg C O k x)]; exact feasible_neg hi, ha⟩

private theorem positive_disjoint (h : bounded C O k)
    (hx : positive C O k x) (hy : positive C O k (-x)) : False := by
  obtain ⟨i, hi, ha⟩ := hx
  obtain ⟨j, hj, hb⟩ := hy
  rw [topVector_congr (profile_neg C O k x)] at hj
  have hj' := feasible_neg hj
  rw [neg_neg] at hj'
  have hn : x ∉ C.A j := fun hc => C.disj _ _ hc hb
  rcases lt_trichotomy (O 0 i) (O 0 j) with hl | he | hl
  · obtain ⟨w, hw, hw'⟩ := larger_vector h hi hj' hl (iff_of_true ha hn)
    exact hw'.not_ge (weight_le_topVector hw)
  · exact hn ((O 0).injective he ▸ ha)
  · obtain ⟨w, hw, hw'⟩ := larger_vector h hj' hi hl (iff_of_false hn (not_not.mpr ha))
    exact hw'.not_ge (weight_le_topVector hw)

/-! ## How profiles change under enlargement of a signed sample -/

private def subSample (C : AntipodalCover n M) (y x : Sphere n) : Prop :=
  ∀ i, (y ∈ C.A i → x ∈ C.A i) ∧ (-y ∈ C.A i → -x ∈ C.A i)

private theorem pattern_mono (h : subSample C y x) (p : Pattern C O y r f) :
    Pattern C O x r f := by
  have hiff (a) : x ∈ C.A (f a) ↔ y ∈ C.A (f a) :=
    ⟨fun hx => (p.hit a).resolve_right fun hn => C.disj _ _ hx ((h _).2 hn), (h _).1⟩
  refine ⟨fun a => (p.hit a).imp (h _).1 (h _).2, fun a => ?_, p.step⟩
  rw [hiff, hiff]
  exact p.alternate a

private theorem feasible_mono (h : subSample C y x) (hv : feasible C O y i v) :
    feasible C O x i v := by
  intro r
  obtain ⟨f, hf, hp⟩ := hv r
  exact ⟨f, hf, pattern_mono h hp⟩

private theorem positive_of_subSample (h : subSample C y x)
    (hc : (profile C O k y).card = (profile C O k x).card)
    (hp : positive C O k y) : positive C O k x := by
  have hsub : profile C O k y ⊆ profile C O k x := by
    intro v hv
    obtain ⟨i, hi⟩ := mem_profile.mp hv
    exact mem_profile.mpr ⟨i, feasible_mono h hi⟩
  have he := topVector_congr (eq_of_subset_of_card_le hsub hc.ge)
  obtain ⟨i, hi, ha⟩ := hp
  rw [he] at hi
  exact ⟨i, feasible_mono h hi, (h _).1 ha⟩

private theorem eventually_subSample (C : AntipodalCover n M) (x : Sphere n) :
    ∀ᶠ y in 𝓝 x, subSample C y x := by
  have help (A : Set (Sphere n)) (hA : IsClosed A) : ∀ᶠ y in 𝓝 x, y ∈ A → x ∈ A := by
    by_cases hx : x ∈ A
    · exact Eventually.of_forall fun _ _ => hx
    · filter_upwards [hA.isOpen_compl.eventually_mem hx] with y hy ha
      exact (hy ha).elim
  unfold subSample
  exact eventually_all.mpr fun i => (help _ (C.closed i)).and
    (help _ ((C.closed i).preimage (antipode n).continuous))

private theorem positive_of_closure
    (hx : x ∈ closure {y | (profile C O k y).card = (profile C O k x).card ∧ positive C O k y}) :
    positive C O k x := by
  obtain ⟨y, hy, he, hp⟩ := mem_closure_iff_nhds.mp hx _ (eventually_subSample C x)
  exact positive_of_subSample hy he hp

private theorem card_profile_le (C : AntipodalCover n M) (O : Orders M d) (k : ℕ)
    (x : Sphere n) : (profile C O k x).card ≤ (k + 1) ^ (2 ^ d) := by
  simpa [Direction, Fintype.card_fun] using card_le_univ (profile C O k x)

/-- A genuine cover has both signs in every sample. The zero vector alone
would be maximal and give both signs to the peak. -/
private theorem two_le_card_profile (h : bounded C O k) (hc : ∀ x, ∃ i, x ∈ C.A i)
    (x : Sphere n) : 2 ≤ (profile C O k x).card := by
  by_contra! hl
  have hz : topVector C O k x = 0 := by
    have hs : profile C O k x = {0} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (zero_mem_profile C O k x))
        (by rw [card_singleton]; omega)).symm
    exact mem_singleton.mp (hs ▸ topVector_mem C O k x :
      topVector C O k x ∈ ({0} : Finset (Direction d → Fin (k + 1))))
  obtain ⟨i, hi⟩ := hc x
  obtain ⟨j, hj⟩ := hc (-x)
  apply positive_disjoint h (x := x)
  · exact ⟨i, by rw [hz]; exact feasible_zero O (.inl hi), hi⟩
  · exact ⟨j, by rw [topVector_congr (profile_neg C O k x), hz]
                 exact feasible_zero O (.inl hj), hj⟩

/-- Distances to the positive sets in each rank. The sets need not be closed
in the sphere, but are relatively closed in their respective ranks. -/
private theorem rank_bound (h : bounded C O k) {b : ℕ}
    (hlow : ∀ x, b ≤ (profile C O k x).card) : n + b ≤ (k + 1) ^ (2 ^ d) := by
  by_contra! hlt
  let A : Fin n → Set (Sphere n) :=
    fun a => {x | (profile C O k x).card = a.val + b ∧ positive C O k x}
  let F : Sphere n → Fin n → ℝ := fun x i => Metric.infDist x (A i)
  have hF : Continuous F := continuous_pi fun i => Metric.continuous_infDist_pt (A i)
  have hne (x : Sphere n) (hp : positive C O k x) (he : F x = F (-x)) : False := by
    have hlow' := hlow x
    have hu := card_profile_le C O k x
    let a : Fin n := ⟨(profile C O k x).card - b, by omega⟩
    have hr : (profile C O k x).card = a.val + b := (Nat.sub_add_cancel hlow').symm
    have hxa : x ∈ A a := ⟨hr, hp⟩
    have hcl : -x ∈ closure (A a) := by
      rw [Metric.mem_closure_iff_infDist_zero ⟨x, hxa⟩]
      change F (-x) a = 0
      rw [← he]
      exact Metric.infDist_zero_of_mem hxa
    refine positive_disjoint h hp (positive_of_closure ?_)
    rw [profile_neg C O k x, hr]
    exact hcl
  obtain ⟨x, hx⟩ := BorsukUlam.exists_antipodal_eq le_rfl hF
  rcases positive_or C O k x with hp | hp
  · exact hne x hp hx
  · exact hne (-x) hp (by simpa using hx.symm)

private theorem choose_length (C : AntipodalCover n M) (O : Orders M d) (b : ℕ)
    (hlow : ∀ k, bounded C O k → ∀ x, b ≤ (profile C O k x).card) :
    ∃ (m : ℕ) (x : Sphere n) (r : Direction d) (f : Fin (m + 1) → Fin (M + 1)),
      Pattern C O x r f ∧ n + b ≤ (m + 1) ^ (2 ^ d) := by
  have hex : ∃ m : ℕ, n + b ≤ (m + 1) ^ (2 ^ d) :=
    ⟨n + b, (Nat.le_succ _).trans (Nat.le_self_pow (by positivity) _)⟩
  refine ⟨Nat.find hex, ?_⟩
  have hs := Nat.find_spec hex
  by_cases hz : Nat.find hex = 0
  · rw [hz] at hs ⊢
    obtain ⟨x⟩ := sphere_nonempty n
    obtain ⟨i, hi⟩ := C.cover x
    exact ⟨x, fun _ => true, fun _ => i,
      ⟨fun _ => hi, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩, hs⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
  rw [hk] at hs ⊢
  have hu : ¬ bounded C O k :=
    fun h => Nat.find_min hex (show k < Nat.find hex by omega) (rank_bound h (hlow k h))
  unfold bounded at hu
  push Not at hu
  obtain ⟨x, r, f, hp⟩ := hu
  exact ⟨x, r, f, hp, hs⟩

/-- For a signed cover of the sphere, there is an alternating sequence monotone in all
`d + 1` orders whose length raised to the power `2^d` is at least `n + 1`. -/
theorem signed_cover (C : AntipodalCover n M) (O : Orders M d) :
    ∃ (m : ℕ) (x : Sphere n) (r : Direction d) (f : Fin (m + 1) → Fin (M + 1)),
      Pattern C O x r f ∧ n + 1 ≤ (m + 1) ^ (2 ^ d) :=
  choose_length C O 1 fun k _ x => one_le_card.mpr ⟨0, zero_mem_profile C O k x⟩

/-- For a cover by the closed antipode-free sets themselves, the corresponding bound
is `n + 2`. In particular, this sharpens the lower bound in Chornomaz, Theorem 3. -/
theorem closed_cover (C : AntipodalCover n M) (hc : ∀ x, ∃ i, x ∈ C.A i) (O : Orders M d) :
    ∃ (m : ℕ) (x : Sphere n) (r : Direction d) (f : Fin (m + 1) → Fin (M + 1)),
      Pattern C O x r f ∧ n + 2 ≤ (m + 1) ^ (2 ^ d) :=
  choose_length C O 2 fun _ h => two_le_card_profile h hc

/-- Chornomaz's two-order setting, with the strengthened lower bound. -/
theorem two_orders (C : AntipodalCover n M) (hc : ∀ x, ∃ i, x ∈ C.A i) (O : Orders M 1) :
    ∃ (m : ℕ) (x : Sphere n) (r : Direction 1) (f : Fin (m + 1) → Fin (M + 1)),
      Pattern C O x r f ∧ n + 2 ≤ (m + 1) ^ 2 := by
  simpa using closed_cover C hc O

end FanCovering.SeveralOrders
