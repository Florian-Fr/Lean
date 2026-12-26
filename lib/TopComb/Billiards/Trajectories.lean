module

public import TopComb.Billiards.BrokenLines
public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Order.Interval.Set.Monotone

/-!
# Trajectories of a semi-dispersing billiard

Let `B i` be convex sets in a Euclidean space, the *walls*. The *table* `table B` is the closure of
the complement of their union. A *trajectory* is a curve `γ` in the table, defined on a set `I` of
times, that moves with unit speed along straight lines, except at the times when it is at a wall and
is reflected there according to the law of reflection (`IsTrajectoryOn B γ I`). The times when the
direction changes are the *collision times* (`collisionTimes γ I`). A tangential contact with a wall
is not a collision.

The definition is local: near every time `t` the curve is straight on both sides of `t`. It follows
that on a compact interval there are finitely many collisions
(`IsTrajectoryOn.finite_collisionTimes`) and that the trajectory is a broken line with vertices on
the walls, which is reflected in the sense of `TopComb.Billiards.BrokenLines`
(`IsTrajectoryOn.exists_isItinerary`).

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Definition
9.4.1, for complete Riemannian manifolds of nonpositive curvature.

## Main results

* `IsTrajectoryOn.exists_isItinerary`: trajectories on compact intervals are reflected broken lines.
* `IsTrajectoryOn.hasUnitSpeedOn`: the length of a trajectory is the time.
* `IsTrajectoryOn.sub_le_dist_add_dist`: a trajectory is not longer than the way over a common point
  of the walls.
* `isTrajectoryOn_iff_of_isSmoothAt`: for walls with a smooth boundary the law of reflection says
  that the velocities before and after a collision have the same projection onto the tangent plane.
* `IsTrajectoryOn.encard_collisionTimes_le_one`: with one wall there is at most one collision.
-/

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace TopComb.Billiards

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} {B : ι → Set E}
  {γ : ℝ → E} {I J : Set ℝ} {a b t : ℝ} {u v : E}

/-! ### Definitions -/

/-- The **billiard table** with the walls `B i` is the closure of the complement of their union. -/
def table (B : ι → Set E) : Set E := closure (⋃ i, B i)ᶜ

omit [InnerProductSpace ℝ E] in
theorem notMem_interior_of_mem_table {x : E} (hx : x ∈ table B) (i : ι) : x ∉ interior (B i) := by
  rw [table, closure_compl] at hx
  exact fun h ↦ hx (interior_mono (subset_iUnion B i) h)

/-- The curve `γ`, restricted to the times in `I`, moves along a straight line with velocity `u`
shortly before the time `t`, and with velocity `v` shortly after `t`. -/
def HasVelocitiesAt (γ : ℝ → E) (I : Set ℝ) (t : ℝ) (u v : E) : Prop :=
  (∀ᶠ s in 𝓝[I ∩ Iic t] t, γ s = γ t + (s - t) • u) ∧
    ∀ᶠ s in 𝓝[I ∩ Ici t] t, γ s = γ t + (s - t) • v

/-- A **billiard trajectory** at the times in `I`: a curve in the table that moves along straight
lines with unit speed, except at the times when it is reflected at one of the walls. -/
structure IsTrajectoryOn (B : ι → Set E) (γ : ℝ → E) (I : Set ℝ) : Prop where
  /-- The trajectory stays in the table. -/
  mem_table : ∀ t ∈ I, γ t ∈ table B
  /-- At every time the trajectory continues along a line or is reflected at a wall. -/
  exists_velocities : ∀ t ∈ I, ∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ HasVelocitiesAt γ I t u v ∧
    (u = v ∨ ∃ i, ReflectsAt (B i) (γ t) u v)

/-- The **collision times** of a trajectory are the inner times at which it changes its direction.
-/
def collisionTimes (γ : ℝ → E) (I : Set ℝ) : Set ℝ := {t ∈ interior I | ¬ DifferentiableAt ℝ γ t}

/-! ### Velocities -/

theorem HasVelocitiesAt.mono (h : HasVelocitiesAt γ I t u v) (hJ : J ⊆ I) :
    HasVelocitiesAt γ J t u v :=
  ⟨h.1.filter_mono (nhdsWithin_mono _ (inter_subset_inter_left _ hJ)),
    h.2.filter_mono (nhdsWithin_mono _ (inter_subset_inter_left _ hJ))⟩

theorem HasVelocitiesAt.eventually_lt (h : HasVelocitiesAt γ (Icc a b) t u v) (ht : t ∈ Ioc a b) :
    ∀ᶠ s in 𝓝[<] t, γ s = γ t + (s - t) • u := by
  have hsub : Ioo a t ⊆ Icc a b ∩ Iic t := fun s hs ↦ ⟨⟨hs.1.le, hs.2.le.trans ht.2⟩, hs.2.le⟩
  rw [← nhdsWithin_Ioo_eq_nhdsLT ht.1]
  exact h.1.filter_mono (nhdsWithin_mono _ hsub)

theorem HasVelocitiesAt.eventually_gt (h : HasVelocitiesAt γ (Icc a b) t u v) (ht : t ∈ Ico a b) :
    ∀ᶠ s in 𝓝[>] t, γ s = γ t + (s - t) • v := by
  have hsub : Ioo t b ⊆ Icc a b ∩ Ici t := fun s hs ↦ ⟨⟨ht.1.trans hs.1.le, hs.2.le⟩, hs.1.le⟩
  rw [← nhdsWithin_Ioo_eq_nhdsGT ht.2]
  exact h.2.filter_mono (nhdsWithin_mono _ hsub)

theorem hasDerivWithinAt_of_eventually {S : Set ℝ} (h : ∀ᶠ s in 𝓝[S] t, γ s = γ t + (s - t) • u) :
    HasDerivWithinAt γ u S t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ γ t + (s - t) • u) u t := by
    simpa using (((hasDerivAt_id t).sub_const t).smul_const u).const_add (γ t)
  exact h1.hasDerivWithinAt.congr_of_eventuallyEq h (by simp)

theorem eq_of_eventually_lt (h : ∀ᶠ s in 𝓝[<] t, γ s = γ t + (s - t) • u)
    (h' : ∀ᶠ s in 𝓝[<] t, γ s = γ t + (s - t) • v) : u = v :=
  (uniqueDiffWithinAt_Iio t).eq_deriv _ (hasDerivWithinAt_of_eventually h)
    (hasDerivWithinAt_of_eventually h')

theorem eq_of_eventually_gt (h : ∀ᶠ s in 𝓝[>] t, γ s = γ t + (s - t) • u)
    (h' : ∀ᶠ s in 𝓝[>] t, γ s = γ t + (s - t) • v) : u = v :=
  (uniqueDiffWithinAt_Ioi t).eq_deriv _ (hasDerivWithinAt_of_eventually h)
    (hasDerivWithinAt_of_eventually h')

/-- The velocities at an inner time are equal if and only if the curve is differentiable. -/
theorem differentiableAt_iff_of_eventually (h : ∀ᶠ s in 𝓝[<] t, γ s = γ t + (s - t) • u)
    (h' : ∀ᶠ s in 𝓝[>] t, γ s = γ t + (s - t) • v) : DifferentiableAt ℝ γ t ↔ u = v := by
  constructor
  · intro hd
    exact ((uniqueDiffWithinAt_Iio t).eq_deriv _ (hasDerivWithinAt_of_eventually h)
      hd.hasDerivAt.hasDerivWithinAt).trans ((uniqueDiffWithinAt_Ioi t).eq_deriv _
      (hasDerivWithinAt_of_eventually h') hd.hasDerivAt.hasDerivWithinAt).symm
  · rintro rfl
    have h1 : ∀ᶠ s in 𝓝[≠] t, γ s = γ t + (s - t) • u := by
      rw [← nhdsLT_sup_nhdsGT]
      exact eventually_sup.2 ⟨h, h'⟩
    have h2 : γ =ᶠ[𝓝 t] fun s : ℝ ↦ γ t + (s - t) • u := by
      filter_upwards [eventually_nhdsWithin_iff.1 h1] with s hs
      rcases eq_or_ne s t with rfl | hst
      · simp
      · exact hs hst
    have h3 : Differentiable ℝ fun s : ℝ ↦ γ t + (s - t) • u := by fun_prop
    exact (h3 t).congr_of_eventuallyEq h2

theorem collisionTimes_Icc (γ : ℝ → E) (a b : ℝ) :
    collisionTimes γ (Icc a b) = {t ∈ Ioo a b | ¬ DifferentiableAt ℝ γ t} := by
  rw [collisionTimes, interior_Icc]

theorem collisionTimes_mono (γ : ℝ → E) (h : J ⊆ I) : collisionTimes γ J ⊆ collisionTimes γ I :=
  fun _ ht ↦ ⟨interior_mono h ht.1, ht.2⟩

namespace IsTrajectoryOn

theorem mono (h : IsTrajectoryOn B γ I) (hJ : J ⊆ I) : IsTrajectoryOn B γ J where
  mem_table t ht := h.mem_table t (hJ ht)
  exists_velocities t ht := by
    obtain ⟨u, v, hu, hv, huv, h'⟩ := h.exists_velocities t (hJ ht)
    exact ⟨u, v, hu, hv, huv.mono hJ, h'⟩

theorem continuousOn (h : IsTrajectoryOn B γ I) : ContinuousOn γ I := by
  intro t ht
  obtain ⟨u, v, -, -, ⟨h1, h2⟩, -⟩ := h.exists_velocities t ht
  have hc (w : E) : Tendsto (fun s : ℝ ↦ γ t + (s - t) • w) (𝓝 t) (𝓝 (γ t)) := by
    have : Continuous fun s : ℝ ↦ γ t + (s - t) • w := by fun_prop
    simpa using this.tendsto t
  have e : 𝓝[I] t = 𝓝[I ∩ Iic t] t ⊔ 𝓝[I ∩ Ici t] t := by
    rw [← nhdsWithin_union, ← inter_union_distrib_left, Iic_union_Ici, inter_univ]
  rw [ContinuousWithinAt, e]
  exact (((hc u).mono_left nhdsWithin_le_nhds).congr' (h1.mono fun _ hs ↦ hs.symm)).sup
    (((hc v).mono_left nhdsWithin_le_nhds).congr' (h2.mono fun _ hs ↦ hs.symm))

/-- On a compact interval there are finitely many collisions. -/
theorem finite_collisionTimes (h : IsTrajectoryOn B γ (Icc a b)) :
    (collisionTimes γ (Icc a b)).Finite := by
  have key : (collisionTimes γ (Icc a b) ∩ Icc a b).Finite := by
    refine isCompact_Icc.induction_on (p := fun S ↦ (collisionTimes γ (Icc a b) ∩ S).Finite)
      (by simp) (fun S S' hS hS' ↦ hS'.subset (inter_subset_inter_right _ hS))
      (fun S S' hS hS' ↦ by rw [inter_union_distrib_left]; exact hS.union hS') fun t ht ↦ ?_
    obtain ⟨u, v, -, -, huv, -⟩ := h.exists_velocities t ht
    have aux {S : Set ℝ} (hS : IsOpen S) {w : E}
        (hw : ∀ᶠ s in 𝓝[S] t, γ s = γ t + (s - t) • w) :
        ∀ᶠ s in 𝓝[S] t, s ∉ collisionTimes γ (Icc a b) := by
      filter_upwards [eventually_eventually_nhdsWithin.2 hw, self_mem_nhdsWithin] with s hs hsS
      rw [hS.nhdsWithin_eq hsS] at hs
      refine fun hcol ↦ hcol.2 ?_
      have : Differentiable ℝ fun s : ℝ ↦ γ t + (s - t) • w := by fun_prop
      exact (this s).congr_of_eventuallyEq hs
    have h1 : ∀ᶠ s in 𝓝[<] t, s ∉ collisionTimes γ (Icc a b) := by
      rcases ht.1.eq_or_lt with rfl | hat
      · filter_upwards [self_mem_nhdsWithin] with s hs hcol
        rw [collisionTimes_Icc] at hcol
        exact lt_asymm hs hcol.1.1
      · exact aux isOpen_Iio (huv.eventually_lt ⟨hat, ht.2⟩)
    have h2 : ∀ᶠ s in 𝓝[>] t, s ∉ collisionTimes γ (Icc a b) := by
      rcases ht.2.eq_or_lt with rfl | htb
      · filter_upwards [self_mem_nhdsWithin] with s hs hcol
        rw [collisionTimes_Icc] at hcol
        exact lt_asymm hs hcol.1.2
      · exact aux isOpen_Ioi (huv.eventually_gt ⟨ht.1, htb⟩)
    have h3 : ∀ᶠ s in 𝓝[≠] t, s ∉ collisionTimes γ (Icc a b) := by
      rw [← nhdsLT_sup_nhdsGT]
      exact eventually_sup.2 ⟨h1, h2⟩
    rw [eventually_nhdsWithin_iff] at h3
    refine ⟨_, mem_nhdsWithin_of_mem_nhds h3, (finite_singleton t).subset fun s hs ↦ ?_⟩
    by_contra hst
    exact hs.2 hst hs.1
  refine key.subset fun t ht ↦ ⟨ht, ?_⟩
  exact interior_subset ht.1

/-- Without collisions a trajectory is a segment. -/
theorem exists_eq_add_smul (h : IsTrajectoryOn B γ (Icc a b)) (hab : a < b)
    (h0 : collisionTimes γ (Icc a b) = ∅) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ s ∈ Icc a b, γ s = γ a + (s - a) • u := by
  obtain ⟨_, v, -, hv, hvel, -⟩ := h.exists_velocities a (left_mem_Icc.2 hab.le)
  refine ⟨v, hv, ?_⟩
  set F : Set ℝ := {s ∈ Icc a b | γ s = γ a + (s - a) • v} with hF
  have hFc : IsClosed F := by
    have : ContinuousOn (fun s ↦ γ s - (γ a + (s - a) • v)) (Icc a b) :=
      h.continuousOn.sub (by fun_prop)
    have h2 := this.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : E)))
    convert h2 using 1
    ext s
    simp [hF, sub_eq_zero]
  set S : Set ℝ := {s | Icc a s ⊆ F} with hS
  have hSF : S ∩ Icc a b ⊆ F := fun s hs ↦ hs.1 ⟨hs.2.1, le_rfl⟩
  have hSc : IsClosed (S ∩ Icc a b) := by
    refine isClosed_of_closure_subset fun x hx ↦ ⟨fun r hr ↦ ?_, ?_⟩
    · rcases hr.2.eq_or_lt with rfl | hrx
      · exact hFc.closure_subset_iff.2 hSF hx
      · obtain ⟨s, hs, hs'⟩ := mem_closure_iff.1 hx (Ioi r) isOpen_Ioi hrx
        exact hs'.1 ⟨hr.1, le_of_lt hs⟩
    · exact isClosed_Icc.closure_subset_iff.2 inter_subset_right hx
  have haS : a ∈ S := by
    intro r hr
    rw [Icc_self, mem_singleton_iff] at hr
    subst hr
    exact ⟨left_mem_Icc.2 hab.le, by simp⟩
  suffices Icc a b ⊆ S from fun s hs ↦ (hSF ⟨this hs, hs⟩).2
  refine hSc.Icc_subset_of_forall_exists_gt haS fun x hx y hy ↦ ?_
  have hgt : ∀ᶠ s in 𝓝[>] x, γ s = γ x + (s - x) • v := by
    rcases hx.2.1.eq_or_lt with hax | hax
    · rw [← hax]
      exact hvel.eventually_gt ⟨le_rfl, hab⟩
    · obtain ⟨p, q, -, -, hpq, -⟩ := h.exists_velocities x ⟨hx.2.1, hx.2.2.le⟩
      have hl := hpq.eventually_lt ⟨hax, hx.2.2.le⟩
      have hr := hpq.eventually_gt hx.2
      have hd : DifferentiableAt ℝ γ x := by
        by_contra hd
        have : x ∈ collisionTimes γ (Icc a b) := by
          rw [collisionTimes_Icc]
          exact ⟨⟨hax, hx.2.2⟩, hd⟩
        rwa [h0] at this
      have hl' : ∀ᶠ s in 𝓝[<] x, γ s = γ x + (s - x) • v := by
        filter_upwards [Ioo_mem_nhdsLT hax] with s hs
        rw [(hx.1 ⟨hs.1.le, hs.2.le⟩).2, (hx.1 ⟨hax.le, le_rfl⟩).2]
        module
      rw [eq_of_eventually_lt hl' hl, (differentiableAt_iff_of_eventually hl hr).1 hd]
      exact hr
  obtain ⟨z, hz, hzs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hgt
  refine ⟨min z (min y b), fun r hr ↦ ?_, lt_min hz (lt_min hy hx.2.2),
    (min_le_right _ _).trans (min_le_left _ _)⟩
  rcases le_or_gt r x with hrx | hrx
  · exact hx.1 ⟨hr.1, hrx⟩
  · refine ⟨⟨hr.1, hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩, ?_⟩
    have h1 : γ r = γ x + (r - x) • v := hzs ⟨hrx, hr.2.trans (min_le_left _ _)⟩
    rw [h1, (hx.1 ⟨hx.2.1, le_rfl⟩).2]
    module

end IsTrajectoryOn

/-! ### The itinerary of a trajectory -/

/-- The **itinerary** of a trajectory `γ` on `[a, b]` with `N` collisions: the collisions are at the
times `T 1 < ⋯ < T N`, where `T 0 = a` and `T (N + 1) = b`. Between `T k` and `T (k + 1)` the
velocity is `u k`, and at the time `T (k + 1)` the trajectory is reflected at the wall `C k`. -/
structure IsItinerary (B : ι → Set E) (γ : ℝ → E) (a b : ℝ) (N : ℕ) (T : ℕ → ℝ) (C : ℕ → Set E)
    (u : ℕ → E) : Prop where
  zero_eq : T 0 = a
  last_eq : T (N + 1) = b
  lt_succ : ∀ k ≤ N, T k < T (k + 1)
  norm_eq : ∀ k ≤ N, ‖u k‖ = 1
  eq_add_smul : ∀ k ≤ N, ∀ s ∈ Icc (T k) (T (k + 1)), γ s = γ (T k) + (s - T k) • u k
  mem_range : ∀ k < N, C k ∈ range B
  reflectsAt : ∀ k < N, ReflectsAt (C k) (γ (T (k + 1))) (u k) (u (k + 1))
  collisionTimes_eq : collisionTimes γ (Icc a b) = T '' Icc 1 N

/-- **The structure of trajectories.** A trajectory on a compact interval has an itinerary: it is a
broken line that is reflected at finitely many walls. -/
theorem IsTrajectoryOn.exists_isItinerary (h : IsTrajectoryOn B γ (Icc a b)) (hab : a < b) :
    ∃ (N : ℕ) (T : ℕ → ℝ) (C : ℕ → Set E) (u : ℕ → E), IsItinerary B γ a b N T C u := by
  obtain ⟨n, hn⟩ : ∃ n, (collisionTimes γ (Icc a b)).ncard = n := ⟨_, rfl⟩
  induction n generalizing a with
  | zero =>
    have h0 := (ncard_eq_zero h.finite_collisionTimes).1 hn
    obtain ⟨u, hu, hγ⟩ := h.exists_eq_add_smul hab h0
    refine ⟨0, fun k ↦ if k = 0 then a else b, fun _ ↦ ∅, fun _ ↦ u, rfl, rfl, ?_, fun _ _ ↦ hu, ?_,
      by simp, by simp, by simpa using h0⟩
    · intro k hk
      obtain rfl := Nat.le_zero.1 hk
      simpa using hab
    · intro k hk s hs
      obtain rfl := Nat.le_zero.1 hk
      exact hγ s hs
  | succ n ih =>
    obtain ⟨c, hc, hcmin⟩ := h.finite_collisionTimes.exists_minimal
      (nonempty_of_ncard_ne_zero (by omega))
    have hcI : c ∈ Ioo a b := by
      rw [collisionTimes_Icc] at hc
      exact hc.1
    have hmin (s : ℝ) (hs : s ∈ collisionTimes γ (Icc a b)) : c ≤ s :=
      (le_total c s).elim id fun hle ↦ hcmin hs hle
    have h1 : IsTrajectoryOn B γ (Icc a c) := h.mono (Icc_subset_Icc_right hcI.2.le)
    have h2 : IsTrajectoryOn B γ (Icc c b) := h.mono (Icc_subset_Icc_left hcI.1.le)
    have e1 : collisionTimes γ (Icc a c) = ∅ := by
      refine eq_empty_of_forall_notMem fun s hs ↦ ?_
      have := hmin s (collisionTimes_mono γ (Icc_subset_Icc_right hcI.2.le) hs)
      rw [collisionTimes_Icc] at hs
      exact this.not_gt hs.1.2
    have e2 : collisionTimes γ (Icc a b) = insert c (collisionTimes γ (Icc c b)) := by
      ext s
      constructor
      · intro hs
        rcases (hmin s hs).eq_or_lt with rfl | hcs
        · exact mem_insert _ _
        · rw [collisionTimes_Icc] at hs ⊢
          exact mem_insert_of_mem _ ⟨⟨hcs, hs.1.2⟩, hs.2⟩
      · rintro (rfl | hs)
        · exact hc
        · exact collisionTimes_mono γ (Icc_subset_Icc_left hcI.1.le) hs
    have hc2 : c ∉ collisionTimes γ (Icc c b) := by
      rw [collisionTimes_Icc]
      exact fun h' ↦ lt_irrefl _ h'.1.1
    have hn' : (collisionTimes γ (Icc c b)).ncard = n := by
      rw [e2, ncard_insert_of_notMem hc2 h2.finite_collisionTimes] at hn
      omega
    obtain ⟨u₀, hu₀, hγ₀⟩ := h1.exists_eq_add_smul hcI.1 e1
    obtain ⟨N, T, C, u, hT⟩ := ih h2 hcI.2 hn'
    -- the law of reflection at the first collision
    obtain ⟨p, q, -, -, hpq, hrefl⟩ := h.exists_velocities c ⟨hcI.1.le, hcI.2.le⟩
    have hl := hpq.eventually_lt ⟨hcI.1, hcI.2.le⟩
    have hr := hpq.eventually_gt ⟨hcI.1.le, hcI.2⟩
    have hne : p ≠ q := fun e ↦ hc.2 ((differentiableAt_iff_of_eventually hl hr).2 e)
    obtain ⟨i, hi⟩ := hrefl.resolve_left hne
    have hp : u₀ = p := by
      refine eq_of_eventually_lt ?_ hl
      filter_upwards [Ioo_mem_nhdsLT hcI.1] with s hs
      rw [hγ₀ s ⟨hs.1.le, hs.2.le⟩, hγ₀ c ⟨hcI.1.le, le_rfl⟩]
      module
    have hq : u 0 = q := by
      refine eq_of_eventually_gt ?_ hr
      have h01 : c < T (0 + 1) := hT.zero_eq ▸ hT.lt_succ 0 N.zero_le
      filter_upwards [Ioo_mem_nhdsGT h01] with s hs
      have := hT.eq_add_smul 0 N.zero_le s
      rw [hT.zero_eq] at this
      exact this ⟨hs.1.le, hs.2.le⟩
    refine ⟨N + 1, fun k ↦ Nat.casesOn k a T, fun k ↦ Nat.casesOn k (B i) C,
      fun k ↦ Nat.casesOn k u₀ u, rfl, hT.last_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | k) hk
      · show a < T 0
        exact hT.zero_eq ▸ hcI.1
      · exact hT.lt_succ k (by omega)
    · rintro (_ | k) hk
      · exact hu₀
      · exact hT.norm_eq k (by omega)
    · rintro (_ | k) hk s hs
      · replace hs : s ∈ Icc a (T 0) := hs
        exact hγ₀ s (hT.zero_eq ▸ hs)
      · exact hT.eq_add_smul k (by omega) s hs
    · rintro (_ | k) hk
      · exact ⟨i, rfl⟩
      · exact hT.mem_range k (by omega)
    · rintro (_ | k) hk
      · show ReflectsAt (B i) (γ (T 0)) u₀ (u 0)
        rw [hT.zero_eq, hp, hq]
        exact hi
      · exact hT.reflectsAt k (by omega)
    · rw [e2, hT.collisionTimes_eq]
      ext s
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact ⟨1, ⟨le_rfl, by omega⟩, hT.zero_eq⟩
        · exact ⟨k + 1, ⟨by omega, Nat.succ_le_succ hk.2⟩, rfl⟩
      · rintro ⟨_ | _ | k, hk, rfl⟩
        · exact absurd hk.1 (by omega)
        · exact .inl hT.zero_eq
        · exact .inr ⟨k + 1, ⟨by omega, Nat.le_of_succ_le_succ hk.2⟩, rfl⟩

namespace IsItinerary

variable {N : ℕ} {T : ℕ → ℝ} {C : ℕ → Set E} {u : ℕ → E}

theorem strictMonoOn (h : IsItinerary B γ a b N T C u) : StrictMonoOn T (Iic (N + 1)) :=
  strictMonoOn_Iic_of_lt_succ fun k hk ↦ h.lt_succ k (Nat.lt_succ_iff.1 hk)

theorem mem_Icc (h : IsItinerary B γ a b N T C u) {k : ℕ} (hk : k ≤ N + 1) : T k ∈ Icc a b := by
  rw [← h.zero_eq, ← h.last_eq]
  exact ⟨h.strictMonoOn.monotoneOn (Nat.zero_le _) hk k.zero_le,
    h.strictMonoOn.monotoneOn hk (mem_Iic.2 le_rfl) hk⟩

theorem lt (h : IsItinerary B γ a b N T C u) : a < b := by
  rw [← h.zero_eq, ← h.last_eq]
  exact h.strictMonoOn (Nat.zero_le _) (mem_Iic.2 le_rfl) N.succ_pos

/-- The number of collisions. -/
theorem encard_collisionTimes (h : IsItinerary B γ a b N T C u) :
    (collisionTimes γ (Icc a b)).encard = N := by
  have hsub : Icc 1 N ⊆ Iic (N + 1) := fun k hk ↦ hk.2.trans N.le_succ
  rw [h.collisionTimes_eq, (h.strictMonoOn.injOn.mono hsub).encard_image,
    ← Finset.coe_Icc, encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel]

theorem dist_eq (h : IsItinerary B γ a b N T C u) {k : ℕ} (hk : k ≤ N) {s t : ℝ}
    (hs : s ∈ Icc (T k) (T (k + 1))) (ht : t ∈ Icc (T k) (T (k + 1))) :
    dist (γ s) (γ t) = |s - t| := by
  rw [h.eq_add_smul k hk s hs, h.eq_add_smul k hk t ht, dist_eq_norm, add_sub_add_left_eq_sub,
    ← sub_smul, norm_smul, h.norm_eq k hk, mul_one, Real.norm_eq_abs, sub_sub_sub_cancel_right]

theorem dist_succ (h : IsItinerary B γ a b N T C u) {k : ℕ} (hk : k ≤ N) :
    dist (γ (T k)) (γ (T (k + 1))) = T (k + 1) - T k := by
  have := (h.lt_succ k hk).le
  rw [h.dist_eq hk (left_mem_Icc.2 this) (right_mem_Icc.2 this), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 this)]

/-- The vertices of a trajectory are a reflected broken line. -/
theorem isReflectedLine (h : IsItinerary B γ a b N T C u) :
    IsReflectedLine C N (fun k ↦ γ (T k)) u where
  norm_eq := h.norm_eq
  ne k hk := by
    rw [← dist_pos, h.dist_succ hk]
    exact sub_pos.2 (h.lt_succ k hk)
  sub_eq k hk := by
    rw [h.dist_succ hk, h.eq_add_smul k hk _ (right_mem_Icc.2 (h.lt_succ k hk).le),
      add_sub_cancel_left]
  reflectsAt := h.reflectsAt

/-- The length of the broken line is the time. -/
theorem sum_dist (h : IsItinerary B γ a b N T C u) :
    ∑ k ∈ Finset.range (N + 1), dist (γ (T k)) (γ (T (k + 1))) = b - a := by
  rw [Finset.sum_congr rfl fun k hk ↦ h.dist_succ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)),
    Finset.sum_range_sub, h.zero_eq, h.last_eq]

/-- A trajectory has unit speed. -/
theorem hasUnitSpeedOn (h : IsItinerary B γ a b N T C u) : HasUnitSpeedOn γ (Icc a b) := by
  have piece (k : ℕ) (hk : k ≤ N) : HasUnitSpeedOn γ (Icc (T k) (T (k + 1))) := by
    rw [HasUnitSpeedOn, hasConstantSpeedOnWith_iff_ordered]
    intro s hs t ht hst
    have hsub : Icc s t ⊆ Icc (T k) (T (k + 1)) := Icc_subset_Icc hs.1 ht.2
    rw [inter_eq_right.2 hsub, NNReal.coe_one, one_mul]
    have hl : LipschitzOnWith 1 γ (Icc s t) := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [h.dist_eq hk (hsub hx) (hsub hy), Real.dist_eq, NNReal.coe_one, one_mul]
    refine le_antisymm ?_ ?_
    · have h1 := hl.comp_eVariationOn_le (g := id) (s := Icc s t) (mapsTo_id _)
      rw [ENNReal.coe_one, one_mul] at h1
      have h2 := (monotone_id.monotoneOn (Icc s t)).eVariationOn_eq (left_mem_Icc.2 hst)
        (right_mem_Icc.2 hst)
      rw [inter_self] at h2
      exact h1.trans h2.le
    · refine le_trans (le_of_eq ?_) (eVariationOn.edist_le γ (right_mem_Icc.2 hst)
        (left_mem_Icc.2 hst))
      rw [edist_dist, h.dist_eq hk ht hs, abs_of_nonneg (sub_nonneg.2 hst)]
  have key (n : ℕ) (hn : n ≤ N) : HasUnitSpeedOn γ (Icc (T 0) (T (n + 1))) := by
    induction n with
    | zero => exact piece 0 hn
    | succ n ih =>
      exact (ih (by omega)).Icc_Icc (piece (n + 1) hn)
  have := key N le_rfl
  rwa [h.zero_eq, h.last_eq] at this

/-- **Length comparison**, for the walls that are hit. -/
theorem sub_le_dist_add_dist (h : IsItinerary B γ a b N T C u) {z : E} (hz : ∀ k < N, z ∈ C k) :
    b - a ≤ dist (γ a) z + dist z (γ b) := by
  have := h.isReflectedLine.sum_dist_le_of_mem hz
  rwa [h.sum_dist, h.zero_eq, h.last_eq] at this

end IsItinerary

namespace IsTrajectoryOn

/-- A trajectory has unit speed. -/
theorem hasUnitSpeedOn (h : IsTrajectoryOn B γ (Icc a b)) (hab : a < b) :
    HasUnitSpeedOn γ (Icc a b) := by
  obtain ⟨N, T, C, u, hT⟩ := h.exists_isItinerary hab
  exact hT.hasUnitSpeedOn

/-- The length of a trajectory is the time. -/
theorem eVariationOn_eq (h : IsTrajectoryOn B γ (Icc a b)) (hab : a < b) :
    eVariationOn γ (Icc a b) = ENNReal.ofReal (b - a) := by
  have := h.hasUnitSpeedOn hab (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
  simpa using this

/-- **Length comparison.** A trajectory from `γ a` to `γ b` is not longer than the way from `γ a` to
`γ b` over a point `z` that belongs to all walls. The number of walls is arbitrary. -/
theorem sub_le_dist_add_dist (h : IsTrajectoryOn B γ (Icc a b)) (hab : a ≤ b) {z : E}
    (hz : ∀ i, z ∈ B i) : b - a ≤ dist (γ a) z + dist z (γ b) := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [sub_self]
    positivity
  · obtain ⟨N, T, C, u, hT⟩ := h.exists_isItinerary hab
    refine hT.sub_le_dist_add_dist fun k hk ↦ ?_
    obtain ⟨i, hi⟩ := hT.mem_range k hk
    exact hi ▸ hz i

end IsTrajectoryOn

/-! ### Bounds for the number of collisions on all intervals -/

/-- If there are at most `n` collisions on every compact interval in an interval `I`, then there are
at most `n` collisions on `I`. -/
theorem encard_collisionTimes_le_of_forall_Icc (hI : I.OrdConnected) {n : ℕ}
    (h : ∀ a b, a < b → Icc a b ⊆ I → (collisionTimes γ (Icc a b)).encard ≤ n) :
    (collisionTimes γ I).encard ≤ n := by
  by_contra! hcon
  obtain ⟨S, hS, hSn⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hcon)
  have hSfin : S.Finite := finite_of_encard_eq_coe (k := n + 1) (by exact_mod_cast hSn)
  have hSne : S.Nonempty := by
    rw [← encard_ne_zero, hSn]
    exact_mod_cast n.succ_ne_zero
  obtain ⟨p, hpS, hp⟩ := hSfin.exists_minimal hSne
  obtain ⟨q, hqS, hq⟩ := hSfin.exists_maximal hSne
  have hp' (s : ℝ) (hs : s ∈ S) : p ≤ s := (le_total p s).elim id fun hle ↦ hp hs hle
  have hq' (s : ℝ) (hs : s ∈ S) : s ≤ q := (le_total s q).elim id fun hle ↦ hq hs hle
  obtain ⟨a, ha, haI⟩ := mem_nhdsLE_iff_exists_Icc_subset.1
    (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hS hpS).1))
  obtain ⟨b, hb, hbI⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
    (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hS hqS).1))
  have ha : a < p := ha
  have hb : q < b := hb
  have hpq := hp' q hqS
  have h1 := h a b (by linarith) (hI.out (haI ⟨le_rfl, ha.le⟩) (hbI ⟨hb.le, le_rfl⟩))
  have h2 : S ⊆ collisionTimes γ (Icc a b) := fun s hs ↦ by
    rw [collisionTimes_Icc]
    exact ⟨⟨ha.trans_le (hp' s hs), (hq' s hs).trans_lt hb⟩, (hS hs).2⟩
  have h3 := (encard_le_encard h2).trans h1
  rw [hSn] at h3
  exact absurd h3 (by exact_mod_cast (Nat.lt_succ_self n).not_ge)

/-- **One wall**: a trajectory collides at most once. -/
theorem IsTrajectoryOn.encard_collisionTimes_le_one [Subsingleton ι] (hI : I.OrdConnected)
    (h : IsTrajectoryOn B γ I) : (collisionTimes γ I).encard ≤ 1 := by
  refine encard_collisionTimes_le_of_forall_Icc (n := 1) hI fun a b hab hsub ↦ ?_
  obtain ⟨N, T, C, u, hT⟩ := (h.mono hsub).exists_isItinerary hab
  rw [hT.encard_collisionTimes, Nat.cast_le]
  refine hT.isReflectedLine.le_one_of_forall_eq fun k hk ↦ ?_
  obtain ⟨i, hi⟩ := hT.mem_range k hk
  obtain ⟨j, hj⟩ := hT.mem_range 0 (by omega)
  rw [← hi, ← hj, Subsingleton.elim i j]

/-- **A trajectory with one collision.** Let `u` be a unit vector that is reflected at the wall
`B i` in the point `w` to `v`. The curve that arrives at `w` at the time `0` with velocity `u` and
leaves with velocity `v` is a trajectory if it is in the table, and `0` is its only collision time.
-/
theorem isTrajectoryOn_univ_of_reflectsAt {w : E} {i : ι} (hu : ‖u‖ = 1)
    (h : ReflectsAt (B i) w u v) (h0 : ∀ t ≤ 0, γ t = w + t • u) (h1 : ∀ t, 0 ≤ t → γ t = w + t • v)
    (ht : ∀ t, γ t ∈ table B) : IsTrajectoryOn B γ univ ∧ collisionTimes γ univ = {0} := by
  have hv : ‖v‖ = 1 := h.norm_eq.trans hu
  have hneg {t : ℝ} (ht : t < 0) : ∀ᶠ s in 𝓝 t, γ s = γ t + (s - t) • u := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    rw [h0 s (le_of_lt hs), h0 t ht.le]
    module
  have hpos {t : ℝ} (ht : 0 < t) : ∀ᶠ s in 𝓝 t, γ s = γ t + (s - t) • v := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [h1 s (le_of_lt hs), h1 t ht.le]
    module
  have hw : γ 0 = w := by simpa using h0 0 le_rfl
  have hl : ∀ s ≤ 0, γ s = γ 0 + (s - 0) • u := fun s hs ↦ by rw [h0 s hs, hw, sub_zero]
  have hr : ∀ s, 0 ≤ s → γ s = γ 0 + (s - 0) • v := fun s hs ↦ by rw [h1 s hs, hw, sub_zero]
  refine ⟨⟨fun t _ ↦ ht t, fun t _ ↦ ?_⟩, ?_⟩
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact ⟨u, u, hu, hu, ⟨(hneg ht).filter_mono nhdsWithin_le_nhds,
        (hneg ht).filter_mono nhdsWithin_le_nhds⟩, .inl rfl⟩
    · refine ⟨u, v, hu, hv, ⟨?_, ?_⟩, .inr ⟨i, hw.symm ▸ h⟩⟩
      · filter_upwards [self_mem_nhdsWithin] with s hs using hl s hs.2
      · filter_upwards [self_mem_nhdsWithin] with s hs using hr s hs.2
    · exact ⟨v, v, hv, hv, ⟨(hpos ht).filter_mono nhdsWithin_le_nhds,
        (hpos ht).filter_mono nhdsWithin_le_nhds⟩, .inl rfl⟩
  · ext t
    rw [collisionTimes, interior_univ, mem_singleton_iff]
    refine ⟨fun h' ↦ ?_, ?_⟩
    · by_contra ht0
      refine h'.2 ?_
      rcases lt_or_gt_of_ne ht0 with ht | ht
      · exact (differentiableAt_iff_of_eventually ((hneg ht).filter_mono nhdsWithin_le_nhds)
          ((hneg ht).filter_mono nhdsWithin_le_nhds)).2 rfl
      · exact (differentiableAt_iff_of_eventually ((hpos ht).filter_mono nhdsWithin_le_nhds)
          ((hpos ht).filter_mono nhdsWithin_le_nhds)).2 rfl
    · rintro rfl
      refine ⟨mem_univ _, fun hd ↦ h.ne ?_⟩
      refine (differentiableAt_iff_of_eventually ?_ ?_).1 hd
      · filter_upwards [self_mem_nhdsWithin] with s hs using hl s (le_of_lt hs)
      · filter_upwards [self_mem_nhdsWithin] with s hs using hr s (le_of_lt hs)

/-! ### Walls with a smooth boundary -/

/-- **Billiard trajectories for walls with a smooth boundary.** Let the walls be convex sets with
interior points and with a tangent plane at every point of the boundary. Then `γ` is a trajectory at
the times in the interval `I` if and only if `γ` is in the table and near every time `t` it is
straight on both sides of `t`, with unit velocities `u` and `v`, where `u = v` or `γ t` is in the
boundary of a wall `B i` and `u` and `v` have the same projection onto the tangent plane of `B i` at
`γ t`. -/
theorem isTrajectoryOn_iff_of_isSmoothAt [CompleteSpace E] (hI : I.OrdConnected)
    (hB : ∀ i, Convex ℝ (B i)) (hcl : ∀ i, IsClosed (B i)) (hne : ∀ i, (interior (B i)).Nonempty)
    (hsm : ∀ i, ∀ w ∈ frontier (B i), IsSmoothAt (B i) w) :
    IsTrajectoryOn B γ I ↔ (∀ t ∈ I, γ t ∈ table B) ∧ ∀ t ∈ I, ∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      HasVelocitiesAt γ I t u v ∧ (u = v ∨ ∃ i, γ t ∈ frontier (B i) ∧ ∀ ν,
        IsOuterNormal (B i) (γ t) ν → (ℝ ∙ ν)ᗮ.starProjection u = (ℝ ∙ ν)ᗮ.starProjection v) := by
  constructor
  · intro h
    refine ⟨h.mem_table, fun t ht ↦ ?_⟩
    obtain ⟨u, v, hu, hv, huv, h'⟩ := h.exists_velocities t ht
    refine ⟨u, v, hu, hv, huv, h'.imp_right ?_⟩
    rintro ⟨i, hi⟩
    have hfr : γ t ∈ frontier (B i) := ⟨subset_closure hi.mem, hi.notMem_interior⟩
    refine ⟨i, hfr, fun ν hν ↦ ?_⟩
    obtain ⟨-, ν', hν', -, rfl⟩ := hi
    have h0 : (ℝ ∙ ν')ᗮ.starProjection ν' = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact Submodule.mem_span_singleton_self ν'
    rw [(hsm i _ hfr).unique hν hν', reflection_eq_sub hν'.norm_eq, map_sub, map_smul, h0,
      smul_zero, sub_zero]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun t ht ↦ ?_⟩
    obtain ⟨u, v, hu, hv, huv, h'⟩ := h2 t ht
    by_cases hleft : ∃ a ∈ I, a < t
    · obtain ⟨a, haI, hat⟩ := hleft
      refine ⟨u, v, hu, hv, huv, or_iff_not_imp_left.2 fun hne' ↦ ?_⟩
      obtain ⟨i, hfr, hi⟩ := h'.resolve_left hne'
      have hmem : γ t ∈ B i := (hcl i).frontier_subset hfr
      obtain ⟨ν, hν, -⟩ := hsm i _ hfr
      refine ⟨i, ((hsm i _ hfr).reflectsAt_iff (hB i) (hne i) hmem hν hu hv hne' ?_).2 (hi ν hν)⟩
      have h3 : ∀ᶠ s in 𝓝[<] t, γ s = γ t + (s - t) • u ∧ γ s ∉ interior (B i) := by
        have hsub : Ioo a t ⊆ I ∩ Iic t := fun s hs ↦
          ⟨hI.out haI ht ⟨hs.1.le, hs.2.le⟩, hs.2.le⟩
        rw [← nhdsWithin_Ioo_eq_nhdsLT hat]
        filter_upwards [huv.1.filter_mono (nhdsWithin_mono _ hsub), self_mem_nhdsWithin] with
          s hs hs'
        exact ⟨hs, notMem_interior_of_mem_table (h1 s (hsub hs').1) i⟩
      have h4 : Tendsto (fun s : ℝ ↦ t - s) (𝓝[>] 0) (𝓝[<] t) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Continuous fun s : ℝ ↦ t - s := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs using sub_lt_self t hs
      refine (h4.eventually h3).frequently.mono fun s hs ↦ ?_
      have e : γ t - s • u = γ (t - s) := by
        rw [hs.1]
        module
      rw [e]
      exact hs.2
    · push Not at hleft
      refine ⟨v, v, hv, hv, ⟨?_, huv.2⟩, .inl rfl⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [le_antisymm hs.2 (hleft s hs.1)]
      simp

end TopComb.Billiards
