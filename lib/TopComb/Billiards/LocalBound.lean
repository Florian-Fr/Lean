module

public import TopComb.Billiards.Trajectories
public import TopComb.Billiards.TwoWalls

/-!
# The number of collisions in a billiard with two walls

A family of walls `B i` is *nondegenerate* with constants `c` and `ε₀` if every point that is
`ε`-close to some of the walls, `ε < ε₀`, is `c ε`-close to their intersection
(`IsNondegenerateWith B c ε₀`). This rules out walls that are tangent to each other.

For at most two convex walls a trajectory that stays in a set of diameter less than `ε₀` has at most
`2 * (c + 1) ^ 2 + 4` collisions (`IsTrajectoryOn.encard_collisionTimes_le`). So every point of the
table has a neighborhood in which the number of collisions is bounded by a constant that does not
depend on the point (`exists_nhds_encard_collisionTimes_le`). If the condition holds for all `ε`,
for instance for the walls of a system of balls, the bound holds for all trajectories, in infinite
time (`IsTrajectoryOn.encard_collisionTimes_le_of_forall`).

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Theorem 9.4.4,
where the proof is given for two walls.
-/

@[expose] public section

open Set Filter Topology

namespace TopComb.Billiards

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} {B : ι → Set E} {c ε₀ : ℝ}

/-! ### The nondegeneracy condition -/

/-- The walls `B i` are **nondegenerate** with constants `c` and `ε₀`: for every nonempty set `J` of
walls and all `ε < ε₀`, a point that is `ε`-close to the walls in `J` is `c ε`-close to a common
point of these walls. -/
def IsNondegenerateWith (B : ι → Set E) (c ε₀ : ℝ) : Prop :=
  ∀ J : Set ι, J.Nonempty → ∀ ε, 0 < ε → ε < ε₀ → ∀ p, (∀ i ∈ J, ∃ y ∈ B i, dist p y ≤ ε) →
    ∃ z ∈ ⋂ i ∈ J, B i, dist p z ≤ c * ε

/-- The **nondegeneracy condition**: there is a constant `c` such that, for all sufficiently small
`ε`, every point that is `ε`-close to some of the walls is `c ε`-close to their intersection. -/
def IsNondegenerate (B : ι → Set E) : Prop := ∃ c ε₀, 0 < ε₀ ∧ IsNondegenerateWith B c ε₀

theorem IsNondegenerateWith.isNondegenerate (h : IsNondegenerateWith B c ε₀) (hε : 0 < ε₀) :
    IsNondegenerate B := ⟨c, ε₀, hε, h⟩

theorem IsNondegenerateWith.pair (h : IsNondegenerateWith B c ε₀) (i j : ι) :
    IsNondegeneratePair (B i) (B j) c ε₀ := fun ε h0 h1 p hi hj ↦ by
  obtain ⟨z, hz, hpz⟩ := h {i, j} ⟨i, mem_insert _ _⟩ ε h0 h1 p (by
    rintro k (rfl | rfl)
    exacts [hi, hj])
  rw [mem_iInter₂] at hz
  exact ⟨z, ⟨hz i (mem_insert _ _), hz j (mem_insert_of_mem _ rfl)⟩, hpz⟩

/-- For two walls the condition is about points that are close to both walls. -/
theorem isNondegenerateWith_two {A B : Set E} (hc : 1 ≤ c) (h : IsNondegeneratePair A B c ε₀) :
    IsNondegenerateWith ![A, B] c ε₀ := by
  intro J hJ ε h0 h1 p hp
  have one (i : Fin 2) (hi : J = {i}) : ∃ z ∈ ⋂ i ∈ J, ![A, B] i, dist p z ≤ c * ε := by
    obtain ⟨y, hy, hpy⟩ := hp i (hi ▸ rfl)
    exact ⟨y, by simpa [hi] using hy, hpy.trans (le_mul_of_one_le_left h0.le hc)⟩
  by_cases h00 : (0 : Fin 2) ∈ J <;> by_cases h11 : (1 : Fin 2) ∈ J
  · obtain ⟨z, hz, hpz⟩ := h ε h0 h1 p (hp 0 h00) (hp 1 h11)
    refine ⟨z, mem_iInter₂.2 fun i _ ↦ ?_, hpz⟩
    fin_cases i
    exacts [hz.1, hz.2]
  · refine one 0 (eq_singleton_iff_unique_mem.2 ⟨h00, fun i hi ↦ ?_⟩)
    fin_cases i
    exacts [rfl, absurd hi h11]
  · refine one 1 (eq_singleton_iff_unique_mem.2 ⟨h11, fun i hi ↦ ?_⟩)
    fin_cases i
    exacts [absurd hi h00, rfl]
  · obtain ⟨i, hi⟩ := hJ
    fin_cases i
    exacts [absurd hi h00, absurd hi h11]

/-! ### The bound -/

variable [InnerProductSpace ℝ E] {γ : ℝ → E} {I : Set ℝ}

/-- **The number of collisions with two walls.** Let the walls `B i` be at most two convex sets that
are nondegenerate with constants `c` and `ε₀`. A trajectory at the times in an interval `I` that
stays in a set of diameter less than `ε₀` has at most `2 * (c + 1) ^ 2 + 4` collisions. -/
theorem IsTrajectoryOn.encard_collisionTimes_le [Finite ι] (hι : Nat.card ι ≤ 2)
    (hB : ∀ i, Convex ℝ (B i)) (hnd : IsNondegenerateWith B c ε₀) (hI : I.OrdConnected)
    (h : IsTrajectoryOn B γ I) (hdist : ∀ s ∈ I, ∀ t ∈ I, dist (γ s) (γ t) < ε₀) :
    (collisionTimes γ I).encard ≤ ⌊2 * (c + 1) ^ 2 + 4⌋₊ := by
  refine encard_collisionTimes_le_of_forall_Icc hI fun a b hab hsub ↦ ?_
  obtain ⟨N, T, C, u, hT⟩ := (h.mono hsub).exists_isItinerary hab
  rw [hT.encard_collisionTimes, Nat.cast_le]
  refine Nat.le_floor ?_
  rcases le_or_gt N 1 with hN | hN
  · have : (N : ℝ) ≤ 1 := by exact_mod_cast hN
    nlinarith [sq_nonneg (c + 1)]
  have hl := hT.isReflectedLine
  choose i hi using fun k (hk : k < N) ↦ hT.mem_range k hk
  refine hl.le_of_two_walls (fun k hk ↦ hi k hk ▸ hB _) (fun k hk ↦ ?_)
    (hi 0 (by omega) ▸ hi 1 hN ▸ hnd.pair _ _)
    fun k hk ↦ hdist _ (hsub (hT.mem_Icc (by omega))) _ (hsub (hT.mem_Icc (by omega)))
  -- the walls alternate
  have h1 := hl.ne_succ (k := k) (by omega)
  have h2 := hl.ne_succ (k := k + 1) hk
  rw [← hi k (by omega), ← hi (k + 1) (by omega)] at h1
  rw [← hi (k + 1) (by omega), ← hi (k + 1 + 1) hk] at h2
  rw [← hi (k + 2) hk, ← hi k (by omega)]
  by_contra h3
  have := Fintype.ofFinite ι
  classical
  have h4 : ({i k (by omega), i (k + 1) (by omega), i (k + 2) hk} : Finset ι).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, fun e ↦ h1 (congrArg B e), fun e ↦ h3 (congrArg B e.symm),
      fun e ↦ h2 (congrArg B e), rfl⟩
  have h5 := Finset.card_le_univ ({i k (by omega), i (k + 1) (by omega), i (k + 2) hk} : Finset ι)
  rw [h4, ← Nat.card_eq_fintype_card] at h5
  omega

/-- **The local bound** for at most two convex walls: every point `p` has a neighborhood `U`, and
in fact a ball with radius `ε₀ / 2`, such that every trajectory in `U` has at most
`2 * (c + 1) ^ 2 + 4` collisions. -/
theorem IsTrajectoryOn.encard_collisionTimes_le_of_mapsTo_ball [Finite ι] (hι : Nat.card ι ≤ 2)
    (hB : ∀ i, Convex ℝ (B i)) (hnd : IsNondegenerateWith B c ε₀) (hI : I.OrdConnected)
    (h : IsTrajectoryOn B γ I) {p : E} (hU : MapsTo γ I (Metric.ball p (ε₀ / 2))) :
    (collisionTimes γ I).encard ≤ ⌊2 * (c + 1) ^ 2 + 4⌋₊ :=
  h.encard_collisionTimes_le hι hB hnd hI fun s hs t ht ↦ by
    have h1 := Metric.mem_ball.1 (hU hs)
    have h2 := Metric.mem_ball'.1 (hU ht)
    linarith [dist_triangle (γ s) p (γ t)]

/-- **Theorem of D. Burago, Ferleger, Kononenko for two walls** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Theorem 9.4.4). If at most two convex walls satisfy the
nondegeneracy condition, then there is a number `P` such that every point has a neighborhood `U`
for which all trajectories in `U` have at most `P` collisions. -/
theorem exists_nhds_encard_collisionTimes_le [Finite ι] (hι : Nat.card ι ≤ 2)
    (hB : ∀ i, Convex ℝ (B i)) (hnd : IsNondegenerate B) :
    ∃ P : ℕ, ∀ p : E, ∃ U ∈ 𝓝 p, ∀ (γ : ℝ → E) (I : Set ℝ), I.OrdConnected →
      IsTrajectoryOn B γ I → MapsTo γ I U → (collisionTimes γ I).encard ≤ P := by
  obtain ⟨c, ε₀, hε, hnd⟩ := hnd
  exact ⟨_, fun p ↦ ⟨_, Metric.ball_mem_nhds p (half_pos hε), fun γ I hI h hU ↦
    h.encard_collisionTimes_le_of_mapsTo_ball hι hB hnd hI hU⟩⟩

/-- **The global bound** for at most two convex walls that satisfy the nondegeneracy condition with
the same constant `c` for all `ε`: every trajectory has at most `2 * (c + 1) ^ 2 + 4` collisions, in
infinite time. -/
theorem IsTrajectoryOn.encard_collisionTimes_le_of_forall [Finite ι] (hι : Nat.card ι ≤ 2)
    (hB : ∀ i, Convex ℝ (B i)) (hnd : ∀ ε₀, IsNondegenerateWith B c ε₀) (hI : I.OrdConnected)
    (h : IsTrajectoryOn B γ I) : (collisionTimes γ I).encard ≤ ⌊2 * (c + 1) ^ 2 + 4⌋₊ := by
  refine encard_collisionTimes_le_of_forall_Icc hI fun a b hab hsub ↦ ?_
  have h' := h.mono hsub
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 (isCompact_Icc.image_of_continuousOn
    h'.continuousOn).isBounded
  exact h'.encard_collisionTimes_le hι hB (hnd (R + 1)) ordConnected_Icc fun s hs t ht ↦
    (hR (mem_image_of_mem γ hs) (mem_image_of_mem γ ht)).trans_lt (lt_add_one R)

end TopComb.Billiards
