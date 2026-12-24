module

public import Mathlib.Topology.EMetricSpace.Paracompact
public import TopComb.ClassifyingSpaces.SimplicialRealization.GroupPowers
public import TopComb.CompactLie.LieBridge
public import TopComb.EquivariantHomotopy.FamilyHomology.ParacompactNumerable
public import TopComb.TransformationGroups.BundleExercises.PrincipalSubgroups

/-!
# The realization of `[n] ↦ Gⁿ⁺¹` is a model for `EG`

Let `G` be a compact Lie group. We show that the geometric realization `|G^{•+1}|` is a universal
principal `G`-space (`isUniversalPrincipal_groupPowers`). This is Exercise 15 of (8.22) of Chapter
I of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987).

The space is contractible, so it is enough to construct a `G`-map to a metrizable space on which
`G` acts freely. A point `[x, t]` of `|G^{•+1}|` is regarded as the step function on `[0, 1]` which
has the value `x_i` on the interval from `t_0 + … + t_{i-1}` to `t_0 + … + t_i`. For a faithful
orthogonal representation `ψ` of `G` the integrals of `ψ ∘ [x, t]` over the intervals `[a, b]` with
rational end points form a family of matrices, on which `G` acts by multiplication from the left.
The family determines the values of the step function, so it has a trivial isotropy group.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity MulAction Opposite Topology

universe u

namespace TopComb

/-! ### Partial sums and the length of an interval -/

/-- The point of `[a, b]` next to `u`. For `u ≤ v` the difference of the values at `v` and `u` is
the length of the intersection of `[a, b]` and `[u, v]`. -/
def clampTo (a b u : ℝ) : ℝ := max a (min b u)

theorem continuous_clampTo (a b : ℝ) : Continuous (clampTo a b) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clampTo_of_le {a b u : ℝ} (h : u ≤ a) : clampTo a b u = a :=
  max_eq_left ((min_le_right b u).trans h)

theorem clampTo_of_ge {a b u : ℝ} (hab : a ≤ b) (h : b ≤ u) : clampTo a b u = b := by
  rw [clampTo, min_eq_left h, max_eq_right hab]

section Sums

variable {n : ℕ}

/-- The contribution of the `i`-th interval: the difference of the values of `c` at its end points.
-/
def intervalGain (c : ℝ → ℝ) (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  c (∑ k with k ≤ i, t k) - c (∑ k with k < i, t k)

/-- The sum of the contributions over an initial segment. -/
theorem sum_intervalGain (c : ℝ → ℝ) (t : Fin n → ℝ) (T : Finset (Fin n))
    (hT : ∀ i ∈ T, ∀ k ≤ i, k ∈ T) : ∑ i ∈ T, intervalGain c t i = c (∑ i ∈ T, t i) - c 0 := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a T ha ih =>
    have haT : a ∉ T := fun h => (ha a h).false
    have h1 : (Finset.univ.filter fun k => k < a) = T := by
      ext k
      rw [Finset.mem_filter_univ]
      refine ⟨fun hk => ?_, ha k⟩
      exact (Finset.mem_insert.1 (hT a (Finset.mem_insert_self a T) k hk.le)).resolve_left hk.ne
    have h2 : (Finset.univ.filter fun k => k ≤ a) = insert a T := by
      ext k
      rw [Finset.mem_filter_univ, ← h1, Finset.mem_insert, Finset.mem_filter_univ, le_iff_eq_or_lt]
    rw [Finset.sum_insert haT, ih fun i hi k hk => ?_, intervalGain, h1, h2]
    · ring
    · refine (Finset.mem_insert.1 (hT i (Finset.mem_insert_of_mem hi) k hk)).resolve_left ?_
      exact (hk.trans_lt (ha i hi)).ne

/-- The contributions are compatible with monotone maps. -/
theorem sum_intervalGain_fiber {m : ℕ} (c : ℝ → ℝ) (f : Fin m →o Fin n)
    (t : StdSimplex ℝ (Fin m)) (j : Fin n) :
    ∑ i with f i = j, intervalGain c t.weights i = intervalGain c (t.map f).weights j := by
  classical
  have key (p : Fin n → Prop) [DecidablePred p] :
      ∑ k with p k, (t.map f).weights k = ∑ i with p (f i), t.weights i := by
    simp only [weights_map_apply]
    rw [Finset.sum_fiberwise_eq_sum_filter]
    refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
    simp
  rw [intervalGain, key, key]
  have h1 := sum_intervalGain c t.weights (Finset.univ.filter fun i => f i ≤ j) fun i hi k hk => by
    rw [Finset.mem_filter_univ] at hi ⊢
    exact (f.monotone hk).trans hi
  have h2 := sum_intervalGain c t.weights (Finset.univ.filter fun i => f i < j) fun i hi k hk => by
    rw [Finset.mem_filter_univ] at hi ⊢
    exact (f.monotone hk).trans_lt hi
  have h3 : (Finset.univ.filter fun i => f i ≤ j) =
      (Finset.univ.filter fun i => f i < j) ∪ Finset.univ.filter fun i => f i = j := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter_univ]
    exact le_iff_lt_or_eq
  have h4 : Disjoint (Finset.univ.filter fun i => f i < j)
      (Finset.univ.filter fun i => f i = j) :=
    Finset.disjoint_filter.2 fun i _ h h' => h.ne h'
  rw [h3, Finset.sum_union h4, h2] at h1
  rw [h3]
  linarith

end Sums

/-! ### The target space -/

section Matrices

variable {G : Type u} [Group G] {d : ℕ} (ψ : G →* Matrix.orthogonalGroup (Fin d) ℝ)

/-- Families of matrices on which only the unit element of `G` acts trivially. -/
def FreeMatrixFamily : Type :=
  {w : ℚ × ℚ → Matrix (Fin d) (Fin d) ℝ //
    ∀ g : G, (∀ k, (ψ g : Matrix (Fin d) (Fin d) ℝ) * w k = w k) → g = 1}

namespace FreeMatrixFamily

variable {ψ}

instance : TopologicalSpace (FreeMatrixFamily ψ) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

instance : TopologicalSpace.MetrizableSpace (FreeMatrixFamily ψ) :=
  have : TopologicalSpace.MetrizableSpace (ℚ × ℚ → Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace (ℚ × ℚ → Fin d → Fin d → ℝ))
  IsEmbedding.subtypeVal.metrizableSpace

instance : MulAction G (FreeMatrixFamily ψ) where
  smul g w := ⟨fun k => (ψ g : Matrix (Fin d) (Fin d) ℝ) * w.1 k, fun h hh => by
    have h1 : g⁻¹ * h * g = 1 := w.2 _ fun k => by
      have h2 := congrArg (fun A => (ψ g⁻¹ : Matrix (Fin d) (Fin d) ℝ) * A) (hh k)
      simp only [← mul_assoc, ← Submonoid.coe_mul, ← map_mul] at h2
      rw [inv_mul_cancel, map_one] at h2
      simpa using h2
    have h3 : h = g * (g⁻¹ * h * g) * g⁻¹ := by group
    rw [h3, h1]
    group⟩
  one_smul w := Subtype.ext (funext fun k => by
    change (ψ 1 : Matrix (Fin d) (Fin d) ℝ) * w.1 k = w.1 k
    rw [map_one]
    exact one_mul _)
  mul_smul g h w := Subtype.ext (funext fun k => by
    change (ψ (g * h) : Matrix (Fin d) (Fin d) ℝ) * w.1 k =
      (ψ g : Matrix (Fin d) (Fin d) ℝ) * ((ψ h : Matrix (Fin d) (Fin d) ℝ) * w.1 k)
    rw [map_mul, Submonoid.coe_mul, mul_assoc])

theorem smul_val (g : G) (w : FreeMatrixFamily ψ) (k : ℚ × ℚ) :
    (g • w).1 k = (ψ g : Matrix (Fin d) (Fin d) ℝ) * w.1 k := rfl

theorem stabilizer_eq_bot (w : FreeMatrixFamily ψ) : stabilizer G w = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => w.2 g fun k => ?_
  exact congrFun (congrArg (fun v : FreeMatrixFamily ψ => v.1) (mem_stabilizer_iff.1 hg)) k

theorem continuousSMul [TopologicalSpace G] (hψ : Continuous ψ) :
    ContinuousSMul G (FreeMatrixFamily ψ) := by
  refine ⟨Continuous.subtype_mk (continuous_pi fun k => ?_) _⟩
  exact ((continuous_subtype_val.comp hψ).comp continuous_fst).matrix_mul
    ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd))

end FreeMatrixFamily

end Matrices

/-! ### The map -/

namespace SimplicialRealization

variable {G : Type u} [Group G] {d : ℕ} (ψ : G →* Matrix.orthogonalGroup (Fin d) ℝ)

/-- The integral over `[a, b]` of the step function with values `ψ(x_i)` on intervals of the
lengths `t_i`. -/
def stepIntegral {n : ℕ} (x : Fin (n + 1) → G) (t : StdSimplex ℝ (Fin (n + 1))) (k : ℚ × ℚ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i, intervalGain (clampTo k.1 k.2) t.weights i • (ψ (x i) : Matrix (Fin d) (Fin d) ℝ)

theorem stepIntegral_smul {n : ℕ} (g : G) (x : Fin (n + 1) → G) (t : StdSimplex ℝ (Fin (n + 1)))
    (k : ℚ × ℚ) : stepIntegral ψ (fun i => g * x i) t k =
      (ψ g : Matrix (Fin d) (Fin d) ℝ) * stepIntegral ψ x t k := by
  rw [stepIntegral, stepIntegral, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Submonoid.coe_mul, mul_smul_comm]

theorem stepIntegral_comp {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (x : Fin (n + 1) → G)
    (t : StdSimplex ℝ (Fin (m + 1))) (k : ℚ × ℚ) :
    stepIntegral ψ (x ∘ f) t k = stepIntegral ψ x (t.map f) k := by
  classical
  rw [stepIntegral, stepIntegral, ← Finset.sum_fiberwise Finset.univ f]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_intervalGain_fiber, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.comp_apply, (Finset.mem_filter.1 hi).2]

theorem continuous_stepIntegral [TopologicalSpace G] (hψ : Continuous ψ) (n : ℕ) (k : ℚ × ℚ) :
    Continuous fun p : (Fin (n + 1) → G) × StdSimplex ℝ (Fin (n + 1)) =>
      stepIntegral ψ p.1 p.2 k := by
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 : Continuous fun p : (Fin (n + 1) → G) × StdSimplex ℝ (Fin (n + 1)) =>
      intervalGain (clampTo k.1 k.2) p.2.weights i := by
    have h (p : Fin (n + 1) → Prop) [DecidablePred p] :
        Continuous fun q : (Fin (n + 1) → G) × StdSimplex ℝ (Fin (n + 1)) =>
          ∑ k with p k, q.2.weights k :=
      continuous_finsetSum _ fun j _ =>
        (StdSimplex.continuous_weights_apply ℝ j).comp continuous_snd
    exact ((continuous_clampTo _ _).comp (h fun k => k ≤ i)).sub
      ((continuous_clampTo _ _).comp (h fun k => k < i))
  have h2 : Continuous fun p : (Fin (n + 1) → G) × StdSimplex ℝ (Fin (n + 1)) =>
      (ψ (p.1 i) : Matrix (Fin d) (Fin d) ℝ) :=
    continuous_subtype_val.comp (hψ.comp ((continuous_apply i).comp continuous_fst))
  exact h1.smul h2

/-- For each vertex with a positive weight, some integral is a positive multiple of its value. -/
theorem exists_stepIntegral_eq {n : ℕ} (x : Fin (n + 1) → G) (t : StdSimplex ℝ (Fin (n + 1))) :
    ∃ (k : ℚ × ℚ) (i : Fin (n + 1)) (r : ℝ), 0 < r ∧
      stepIntegral ψ x t k = r • (ψ (x i) : Matrix (Fin d) (Fin d) ℝ) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, 0 < t.weights i := by
    by_contra! h
    have h1 := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => h i
    rw [t.total_of_fintype] at h1
    linarith
  -- partial sums are monotone
  have mono {p q : Fin (n + 1) → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ k, p k → q k) :
      ∑ k with p k, t.weights k ≤ ∑ k with q k, t.weights k :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => (Finset.mem_filter_univ _).2 (h k ((Finset.mem_filter_univ _).1 hk)))
      fun k _ _ => t.weights_nonneg k
  have hlt : ∑ k with k < i, t.weights k < ∑ k with k ≤ i, t.weights k := by
    refine Finset.sum_lt_sum_of_subset (i := i) (fun k hk => ?_) (by simp) (by simp) hi
      fun k _ _ => t.weights_nonneg k
    exact (Finset.mem_filter_univ _).2 ((Finset.mem_filter_univ _).1 hk).le
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn hlt
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn ha'
  refine ⟨(a, b), i, b - a, sub_pos.2 hb, ?_⟩
  refine (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_
  · refine (congrArg (· • _) ?_).trans (zero_smul ℝ _)
    rcases hj.lt_or_gt with h | h
    · have h1 := (mono fun k (hk : k ≤ j) => hk.trans_lt h).trans ha.le
      rw [intervalGain, clampTo_of_le h1,
        clampTo_of_le ((mono fun k (hk : k < j) => hk.le).trans h1), sub_self]
    · have h1 := hb'.le.trans (mono fun k (hk : k ≤ i) => hk.trans_lt h)
      rw [intervalGain, clampTo_of_ge hb.le h1,
        clampTo_of_ge hb.le (h1.trans (mono fun k (hk : k < j) => hk.le)), sub_self]
  · rw [intervalGain, clampTo_of_ge hb.le hb'.le, clampTo_of_le ha.le]

variable [TopologicalSpace G]

/-- The `G`-map from `|G^{•+1}|` to the families of matrices. -/
def toMatrixFamily (hinj : Function.Injective ψ) :
    SimplicialRealization (groupPowers G) → FreeMatrixFamily ψ :=
  powerLift (fun n x t => ⟨stepIntegral ψ x t, fun g hg => by
    obtain ⟨k, i, r, hr, h⟩ := exists_stepIntegral_eq ψ x t
    have h1 := hg k
    rw [h, mul_smul_comm] at h1
    have h2 := smul_right_injective _ hr.ne' h1
    rw [← Submonoid.coe_mul] at h2
    exact hinj ((mul_eq_right.1 (Subtype.ext h2)).trans (map_one ψ).symm)⟩)
    fun f x t => Subtype.ext (funext fun k => stepIntegral_comp ψ f x t k)

theorem continuous_toMatrixFamily (hψ : Continuous ψ) (hinj : Function.Injective ψ) :
    Continuous (toMatrixFamily ψ hinj) :=
  continuous_iff.2 fun n => Continuous.subtype_mk
    (continuous_pi fun k => continuous_stepIntegral ψ hψ n.len k) _

theorem toMatrixFamily_smul (hinj : Function.Injective ψ) (g : G)
    (z : SimplicialRealization (groupPowers G)) :
    toMatrixFamily ψ hinj (g • z) = g • toMatrixFamily ψ hinj z := by
  induction z using power_ind with
  | h n x t => exact Subtype.ext (funext fun k => stepIntegral_smul ψ g x t k)

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **`|G^{•+1}|` is a numerable principal `G`-space**, for a compact Lie group `G`. -/
theorem isNumerablePrincipal_groupPowers (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    MilnorJoin.IsNumerablePrincipal G (SimplicialRealization (groupPowers G)) := by
  have : T2Space G := hG.1
  obtain ⟨d, ψ, hψ, hinj⟩ := exists_orthogonalHom_injective hG.hasNoSmallSubgroups
  have := FreeMatrixFamily.continuousSMul (ψ := ψ) hψ
  let := TopologicalSpace.metrizableSpaceMetric (FreeMatrixFamily ψ)
  obtain ⟨l, hl⟩ := isNumerablePrincipal_iff_isFamilyNumerable.2
    (isFamilyNumerable_of_paracompactSpace (X := FreeMatrixFamily ψ) hG
      fun w => FreeMatrixFamily.stabilizer_eq_bot w)
  exact ⟨l.comp ⟨toMatrixFamily ψ hinj, continuous_toMatrixFamily ψ hψ hinj⟩, fun g z =>
    (congrArg l (toMatrixFamily_smul ψ hinj g z)).trans (hl g _)⟩

/-- **The geometric realization of `[n] ↦ Gⁿ⁺¹` is a model for `EG`** (tom Dieck, *Transformation
Groups*, I (8.22), Exercise 15), for a compact Lie group `G`: it is a numerable principal
`G`-space, and each numerable principal `G`-space has a `G`-map into it, which is unique up to
`G`-homotopy. -/
theorem isUniversalPrincipal_groupPowers (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    IsUniversalPrincipal G (SimplicialRealization (groupPowers G)) := by
  have : T2Space G := hG.1
  exact isUniversalPrincipal_iff.2
    ⟨isNumerablePrincipal_groupPowers hG, contractibleSpace_groupPowers⟩

end SimplicialRealization

end TopComb
