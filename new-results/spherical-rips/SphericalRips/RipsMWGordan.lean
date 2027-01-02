import Mathlib.Analysis.LocallyConvex.Separation
import SphericalRips.RipsStationary

/-!
# Descent without flows, I: the Gordan alternative in stress form

First part of a proof of the Mémoli–Wang criterion (`MWCriterion`) by a fixed-label *discrete*
descent, with no Clarke calculus and no ODE flows. Here we prove:

* **Gordan's alternative** for finitely many linear functionals (`gordan_alternative`), from the
  Hahn–Banach separation theorem;
* its **stress form** (`exists_ascent_of_not_stressed`): a configuration `x` of unit vectors
  that carries no nonzero equilibrium stress (`IsStress`, the stress form `eq:stress` of the
  manuscript, (MW2)) on its pairs at inner product `c` admits a tangent direction `v` along which
  every pair at inner product `c` is pushed apart to first order. Together with
  `IsStress`/`StationaryDiam` this is the alternative "stationary, or a first-order descent
  direction for the diameter exists";
* the `N`-label stationary values (`StationaryN`, `StressedCos`) and their **closedness**
  (`isClosed_stressedCos`, `isClosed_stationaryN_Icc`), with the consequence that a non-stationary
  value has room below it (`exists_room_below`, `exists_room_below_Icc`);
* `stationaryDiam_iff_exists_stationaryN`: `StationaryDiam n D` holds iff some number `N` of
  labels realizes it.
-/

noncomputable section

open Real Finset
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## Elementary lemmas -/

/-- Finitely many positive reals have a common positive lower bound. -/
theorem exists_pos_le_of_finset {α : Type*} (t : Finset α) (g : α → ℝ)
    (hg : ∀ k ∈ t, 0 < g k) : ∃ ε > 0, ∀ k ∈ t, ε ≤ g k := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, hε, h⟩ := ih (fun k hk => hg k (mem_insert_of_mem hk))
    refine ⟨min ε (g a), lt_min hε (hg a (mem_insert_self a s)), ?_⟩
    intro k hk
    rcases mem_insert.1 hk with rfl | hk
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h k hk)

/-- Finitely many positive reals (indexed by a finite type) have a common positive lower
bound. -/
theorem exists_pos_le_of_fintype {α : Type*} [Fintype α] (g : α → ℝ) (hg : ∀ k, 0 < g k) :
    ∃ ε > 0, ∀ k, ε ≤ g k := by
  obtain ⟨ε, hε, h⟩ := exists_pos_le_of_finset univ g (fun k _ => hg k)
  exact ⟨ε, hε, fun k => h k (mem_univ k)⟩

/-! ## Gordan's alternative -/

/-- **Gordan's alternative.** For finitely many linear functionals `f k` on a real vector space,
either some vector is strictly positive on all of them, or a nonzero nonnegative combination
of them vanishes identically. -/
theorem gordan_alternative {E κ : Type*} [AddCommGroup E] [Module ℝ E] [Fintype κ]
    (f : κ → E →ₗ[ℝ] ℝ) :
    (∃ v, ∀ k, 0 < f k v) ∨
      ∃ l : κ → ℝ, (∀ k, 0 ≤ l k) ∧ l ≠ 0 ∧ ∀ v, ∑ k, l k * f k v = 0 := by
  classical
  by_cases h : ∃ v, ∀ k, 0 < f k v
  · exact Or.inl h
  right
  push Not at h
  set F : E →ₗ[ℝ] (κ → ℝ) := LinearMap.pi f with hF
  have hFv : ∀ v, F v = fun k => f k v := fun v => by ext k; simp [hF]
  set W : Set (κ → ℝ) := (LinearMap.range F : Set (κ → ℝ))
  set P : Set (κ → ℝ) := Set.univ.pi fun _ => Set.Ioi 0
  have hPo : IsOpen P := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi)
  have hPc : Convex ℝ P := convex_pi (fun _ _ => convex_Ioi 0)
  have hWc : Convex ℝ W := (LinearMap.range F).convex
  have hdis : Disjoint P W := by
    rw [Set.disjoint_left]
    rintro p hp ⟨v, rfl⟩
    obtain ⟨k, hk⟩ := h v
    have := hp k (Set.mem_univ _)
    rw [hFv] at this
    exact absurd this (not_lt.2 hk)
  obtain ⟨φ, u, hφP, hφW⟩ := geometric_hahn_banach_open hPc hPo hWc hdis
  have hzero : ∀ v, φ (F v) = 0 := by
    intro v
    by_contra hne
    have := hφW _ ⟨((u - 1) / φ (F v)) • v, rfl⟩
    rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  set e : κ → κ → ℝ := fun i j => if i = j then 1 else 0 with he
  have hrep : ∀ p, φ p = ∑ i, p i * φ (e i) := fun p => by
    have := LinearMap.pi_apply_eq_sum_univ (φ : (κ → ℝ) →ₗ[ℝ] ℝ) p
    simpa [smul_eq_mul, he] using this
  have hu : u ≤ 0 := by
    have := hφW _ ⟨0, rfl⟩
    rwa [map_zero, map_zero] at this
  refine ⟨fun k => -φ (e k), ?_, ?_, ?_⟩
  · intro k
    by_contra hk
    push Not at hk
    have hk' : 0 < φ (e k) := by linarith
    set S := ∑ i, φ (e i)
    set t := (|S| + 1) / φ (e k)
    have ht : 0 < t := div_pos (by positivity) hk'
    have hp : (fun i => 1 + t * e k i) ∈ P := by
      intro i _
      simp only [Set.mem_Ioi, he]
      split_ifs <;> nlinarith
    have h1 := hφP _ hp
    rw [hrep] at h1
    have h2 : ∑ i, (1 + t * e k i) * φ (e i) = S + t * φ (e k) := by
      simp only [add_mul, one_mul, sum_add_distrib, he, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, sum_ite_eq, mem_univ, ite_true, S]
    rw [h2, div_mul_cancel₀ _ hk'.ne'] at h1
    have := le_abs_self S
    linarith [neg_abs_le S]
  · intro hl
    have h0 : ∀ i, φ (e i) = 0 := fun i => by
      have := congrFun hl i
      simpa using this
    have h1 := hφP (fun _ => 1) (fun i _ => by simp)
    rw [hrep] at h1
    simp [h0] at h1
    linarith
  · intro v
    have := hzero v
    rw [hrep, hFv] at this
    have h3 : ∑ k, -φ (e k) * f k v = -∑ k, f k v * φ (e k) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl (fun k _ => by ring)
    rw [h3, this, neg_zero]

/-! ## The stress form -/

section StressForm

variable {ι : Type*} {m : ℕ}

/-- The tangential projection of a variation `v` at the configuration `x`
(`vᵢ ↦ vᵢ - ⟪vᵢ, xᵢ⟫ xᵢ`). -/
def tproj (x v : ι → Eu m) : ι → Eu m := fun i => v i - ⟪v i, x i⟫ • x i

/-- The first-order variation of the pair inner product `⟪xᵢ, xⱼ⟫` along `v`. -/
def pairVar (x v : ι → Eu m) (i j : ι) : ℝ := ⟪v i, x j⟫ + ⟪x i, v j⟫

theorem inner_tproj_self {x : ι → Eu m} (hx : IsUnit x) (v : ι → Eu m) (i : ι) :
    ⟪tproj x v i, x i⟫ = 0 := by
  simp only [tproj, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx i]
  ring

theorem tproj_eq_self {x v : ι → Eu m} (hv : ∀ i, ⟪v i, x i⟫ = 0) : tproj x v = v := by
  ext1 i; simp [tproj, hv i]

theorem tproj_add (x v w : ι → Eu m) : tproj x (v + w) = tproj x v + tproj x w := by
  ext1 i; simp only [tproj, Pi.add_apply, inner_add_left, add_smul]; abel

theorem tproj_smul (x v : ι → Eu m) (r : ℝ) : tproj x (r • v) = r • tproj x v := by
  ext1 i; simp only [tproj, Pi.smul_apply, real_inner_smul_left, smul_sub, mul_smul]

theorem pairVar_add (x v w : ι → Eu m) (i j : ι) :
    pairVar x (v + w) i j = pairVar x v i j + pairVar x w i j := by
  simp only [pairVar, Pi.add_apply, inner_add_left, inner_add_right]; ring

theorem pairVar_smul (x v : ι → Eu m) (r : ℝ) (i j : ι) :
    pairVar x (r • v) i j = r * pairVar x v i j := by
  simp only [pairVar, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]; ring

/-- `v ↦ pairVar x (tproj x v) i j` as a linear functional. -/
def pairVarL (x : ι → Eu m) (i j : ι) : (ι → Eu m) →ₗ[ℝ] ℝ where
  toFun v := pairVar x (tproj x v) i j
  map_add' v w := by rw [tproj_add, pairVar_add]
  map_smul' r v := by rw [tproj_smul, pairVar_smul]; rfl

/-- The identity behind the stress form: a nonnegative combination `L` of the pair variations
equals the pairing of `v` with the resultant forces of the symmetrized weights. -/
theorem sum_pairVar_eq [Fintype ι] (x u : ι → Eu m) (L : ι × ι → ℝ) :
    ∑ q, L q * pairVar x u q.1 q.2 = ∑ i, ⟪u i, ∑ j, (L (i, j) + L (j, i)) • x j⟫ := by
  simp only [pairVar, mul_add, sum_add_distrib, Fintype.sum_prod_type, inner_sum,
    real_inner_smul_right, add_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [real_inner_comm]

/-- **Gordan alternative, stress form.** If a configuration `x` of unit vectors carries no
nonzero equilibrium stress (`IsStress x (-c) w`, the stress form (MW2)/`eq:stress`) on its pairs
at inner product `c`, then some tangent variation `v` (`⟪vᵢ, xᵢ⟫ = 0`) strictly increases, to
first order, every pair inner product equal to `c`: it is a first-order descent direction for
the diameter `arccos c`. -/
theorem exists_ascent_of_not_stressed [Fintype ι] {x : ι → Eu m} (hx : IsUnit x) {c : ℝ}
    (hns : ∀ w, IsStress x (-c) w → w = 0) :
    ∃ v : ι → Eu m, (∀ i, ⟪v i, x i⟫ = 0) ∧
      ∀ i j, i ≠ j → ⟪x i, x j⟫ = c → 0 < pairVar x v i j := by
  classical
  set T : Finset (ι × ι) := univ.filter fun p => p.1 ≠ p.2 ∧ ⟪x p.1, x p.2⟫ = c with hT
  rcases gordan_alternative (fun p : T => pairVarL x p.1.1 p.1.2) with ⟨v, hv⟩ | ⟨l, hl0, hl, hsum⟩
  · refine ⟨tproj x v, inner_tproj_self hx v, fun i j hij hc => ?_⟩
    have hmem : (i, j) ∈ T := by simp [hT, hij, hc]
    exact hv ⟨(i, j), hmem⟩
  exfalso
  set L : ι × ι → ℝ := fun q => if h : q ∈ T then l ⟨q, h⟩ else 0 with hL
  have hL0 : ∀ q, 0 ≤ L q := fun q => by
    simp only [hL]; split_ifs with h
    · exact hl0 _
    · exact le_rfl
  have hLT : ∀ q, L q ≠ 0 → q ∈ T := fun q hq => by
    by_contra h; simp [hL, h] at hq
  set w : ι → ι → ℝ := fun i j => L (i, j) + L (j, i) with hw
  have hsumL : ∀ v, ∑ q, L q * pairVar x (tproj x v) q.1 q.2 = 0 := by
    intro v
    rw [← hsum v]
    rw [← sum_subset (subset_univ T) (fun q _ hq => by
      have : L q = 0 := by simp [hL, hq]
      rw [this, zero_mul])]
    rw [← sum_coe_sort T]
    refine sum_congr rfl (fun q _ => ?_)
    simp [hL, pairVarL]
  set S : ι → Eu m := fun i => ∑ j, w i j • x j with hS
  have hsupp : ∀ i j, w i j ≠ 0 → i ≠ j ∧ ⟪x i, x j⟫ = c := by
    intro i j hij
    by_cases h1 : L (i, j) = 0
    · have h2 : L (j, i) ≠ 0 := by
        intro h2; apply hij; simp [hw, h1, h2]
      have := hLT _ h2
      simp only [hT, mem_filter, mem_univ, true_and] at this
      exact ⟨fun h => this.1 h.symm, by rw [real_inner_comm]; exact this.2⟩
    · have := hLT _ h1
      simp only [hT, mem_filter, mem_univ, true_and] at this
      exact this
  -- the resultant forces are normal to the sphere
  have htan : ∀ i, tproj x S i = 0 := by
    have key := hsumL S
    rw [sum_pairVar_eq] at key
    have hterm : ∀ i, ⟪tproj x S i, ∑ j, (L (i, j) + L (j, i)) • x j⟫ = ‖tproj x S i‖ ^ 2 := by
      intro i
      have hSi : ∑ j, (L (i, j) + L (j, i)) • x j = tproj x S i + ⟪S i, x i⟫ • x i := by
        simp [tproj, hS, hw]
      rw [hSi, inner_add_right, real_inner_smul_right, inner_tproj_self hx, mul_zero, add_zero,
        real_inner_self_eq_norm_sq]
    simp only [hterm] at key
    intro i
    have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖tproj x S i‖)).1 key i (mem_univ i)
    exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
  have hstress : IsStress x (-c) w := by
    refine ⟨fun i j => by simp [hw, add_comm], fun i j => add_nonneg (hL0 _) (hL0 _),
      fun i j h => by rw [neg_neg]; exact hsupp i j h, fun i => ?_⟩
    have h1 : S i = ⟪S i, x i⟫ • x i := by
      have := htan i; simp only [tproj] at this; exact sub_eq_zero.1 this
    have h2 : ⟪S i, x i⟫ = c * ∑ j, w i j := by
      simp only [hS, sum_inner, real_inner_smul_left, mul_sum]
      refine sum_congr rfl (fun j _ => ?_)
      by_cases hj : w i j = 0
      · simp [hj]
      · rw [real_inner_comm, (hsupp i j hj).2]; ring
    rw [neg_neg]
    change S i = _
    rw [h1, h2]
  have hw0 := hns w hstress
  obtain ⟨p, hp⟩ : ∃ p, l p ≠ 0 := by
    by_contra h; push Not at h; exact hl (funext h)
  have hLp : L p.1 = l p := by simp [hL]
  have : 0 < w p.1.1 p.1.2 := by
    have h1 : 0 < l p := lt_of_le_of_ne (hl0 p) (Ne.symm hp)
    have : w p.1.1 p.1.2 = L p.1 + L (p.1.2, p.1.1) := rfl
    rw [this, hLp]; linarith [hL0 (p.1.2, p.1.1)]
  rw [hw0] at this
  simp at this

end StressForm

/-! ## `N`-label stationary values and their closedness -/

/-- Inner products `c` at which some `N`-label configuration of unit vectors in `ℝⁿ⁺¹` with all
pair inner products at least `c` carries a nonzero equilibrium stress (the stress form
`eq:stress`, (MW2)). -/
def StressedCos (n N : ℕ) : Set ℝ :=
  {c | ∃ x : Fin N → Eu (n + 1), IsUnit x ∧ PairBound x (-c) ∧ ∃ w, IsStress x (-c) w ∧ w ≠ 0}

/-- `D ∈ (0, π)` is an *`N`-label stationary diameter* of `S^n`: `StationaryDiam n D` realized by
a configuration with exactly `N` labels (repetitions allowed). -/
def StationaryN (n N : ℕ) (D : ℝ) : Prop :=
  0 < D ∧ D < π ∧
    ∃ x : Fin N → Eu (n + 1), IsUnit x ∧ PairBound x (-cos D) ∧
      ∃ w, IsStress x (-cos D) w ∧ w ≠ 0

theorem stationaryN_iff {n N : ℕ} {D : ℝ} :
    StationaryN n N D ↔ 0 < D ∧ D < π ∧ cos D ∈ StressedCos n N := Iff.rfl

/-- Equilibrium stresses transport along relabelings. -/
theorem IsStress.comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ} {x : ι → Eu m}
    {a : ℝ} {w : ι → ι → ℝ} (hw : IsStress x a w) (e : κ ≃ ι) :
    IsStress (fun k => x (e k)) a (fun k l => w (e k) (e l)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  refine ⟨fun k l => h1 _ _, fun k l => h2 _ _, fun k l h => ?_, fun k => ?_⟩
  · obtain ⟨hne, hin⟩ := h3 _ _ h
    exact ⟨fun hkl => hne (by rw [hkl]), hin⟩
  · have := h4 (e k)
    rw [← e.sum_comp (fun j => w (e k) j • x j), ← e.sum_comp (fun j => w (e k) j)] at this
    exact this

theorem StationaryN.stationaryDiam {n N : ℕ} {D : ℝ} (h : StationaryN n N D) :
    StationaryDiam n D := by
  obtain ⟨h0, hπ, x, hx, hb, w, hw, hw0⟩ := h
  exact ⟨h0, hπ, Fin N, inferInstance, x, hx, hb, w, hw, hw0⟩

/-- `StationaryDiam n D` holds exactly when some number of labels realizes it. -/
theorem stationaryDiam_iff_exists_stationaryN {n : ℕ} {D : ℝ} :
    StationaryDiam n D ↔ ∃ N, StationaryN n N D := by
  refine ⟨fun h => ?_, fun ⟨N, h⟩ => h.stationaryDiam⟩
  obtain ⟨h0, hπ, ι, _, x, hx, hb, w, hw, hw0⟩ := h
  classical
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, h0, hπ, fun k => x (e k), fun k => hx _,
    fun k l hkl => hb _ _ (fun h => hkl (e.injective h)), _, hw.comp_equiv e, ?_⟩
  intro h
  apply hw0
  ext i j
  have := congrFun (congrFun h (e.symm i)) (e.symm j)
  simpa using this

/-- The compact set of normalized stressed configurations. -/
private def stressedData (n N : ℕ) :
    Set (ℝ × (Fin N → Eu (n + 1)) × (Fin N → Fin N → ℝ)) :=
  {z | z.1 ∈ Set.Icc (-1) 1 ∧ (∀ i, ‖z.2.1 i‖ = 1) ∧
    (∀ i j, z.1 ≤ ⟪z.2.1 i, z.2.1 j⟫ ∨ i = j) ∧ (∀ i j, z.2.2 i j = z.2.2 j i) ∧
    (∀ i j, 0 ≤ z.2.2 i j) ∧ (∀ i, z.2.2 i i = 0) ∧
    (∀ i j, z.2.2 i j * (⟪z.2.1 i, z.2.1 j⟫ - z.1) = 0) ∧
    (∀ i, ∑ j, z.2.2 i j • z.2.1 j = (z.1 * ∑ j, z.2.2 i j) • z.2.1 i) ∧
    ∑ i, ∑ j, z.2.2 i j = 1}

private theorem isClosed_stressedData (n N : ℕ) : IsClosed (stressedData n N) := by
  have hc1 : Continuous fun z : ℝ × (Fin N → Eu (n + 1)) × (Fin N → Fin N → ℝ) => z.1 :=
    continuous_fst
  have hx : ∀ i, Continuous fun z : ℝ × (Fin N → Eu (n + 1)) × (Fin N → Fin N → ℝ) => z.2.1 i :=
    fun i => (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hw : ∀ i j,
      Continuous fun z : ℝ × (Fin N → Eu (n + 1)) × (Fin N → Fin N → ℝ) => z.2.2 i j :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_snd.comp continuous_snd))
  simp only [stressedData, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_or]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))))))
  · exact isClosed_Icc.preimage hc1
  · exact isClosed_iInter fun i => isClosed_eq (hx i).norm continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun j =>
      (isClosed_le hc1 ((hx i).inner (hx j))).union isClosed_const
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hw i j) (hw j i)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const (hw i j)
  · exact isClosed_iInter fun i => isClosed_eq (hw i i) continuous_const
  · refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ continuous_const
    exact (hw i j).mul (((hx i).inner (hx j)).sub hc1)
  · refine isClosed_iInter fun i => isClosed_eq ?_ ?_
    · exact continuous_finsetSum _ fun j _ => (hw i j).smul (hx j)
    · exact (hc1.mul (continuous_finsetSum _ fun j _ => hw i j)).smul (hx i)
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hw i j)
      continuous_const

private theorem isCompact_stressedData (n N : ℕ) : IsCompact (stressedData n N) := by
  refine IsCompact.of_isClosed_subset ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    ((isCompact_closedBall (0 : Fin N → Eu (n + 1)) 1).prod
      (isCompact_closedBall (0 : Fin N → Fin N → ℝ) 1))) (isClosed_stressedData n N) ?_
  rintro ⟨c, x, w⟩ ⟨hc, hx, -, -, hw0, -, -, -, hsum⟩
  refine ⟨hc, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (hx i).le
  · rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hw0 i j)]
    calc w i j ≤ ∑ j', w i j' := single_le_sum (fun j' _ => hw0 i j') (mem_univ j)
      _ ≤ ∑ i', ∑ j', w i' j' :=
          single_le_sum (f := fun i' => ∑ j', w i' j')
            (fun i' _ => sum_nonneg fun j' _ => hw0 i' j') (mem_univ i)
      _ = 1 := hsum

private theorem stressedCos_eq_image (n N : ℕ) :
    StressedCos n N = Prod.fst '' stressedData n N := by
  ext c
  constructor
  · rintro ⟨x, hx, hb, w, ⟨hs, hn, hsupp, heq⟩, hw0⟩
    obtain ⟨i₀, j₀, hij⟩ : ∃ i j, w i j ≠ 0 := by
      by_contra h; push Not at h; exact hw0 (funext fun i => funext fun j => h i j)
    obtain ⟨hne₀, hin₀⟩ := hsupp i₀ j₀ hij
    rw [neg_neg] at hin₀
    have hcle : c ∈ Set.Icc (-1) 1 := by
      have := abs_real_inner_le_norm (x i₀) (x j₀)
      rw [hx i₀, hx j₀, mul_one, hin₀] at this
      exact abs_le.1 this
    set s := ∑ i, ∑ j, w i j with hsdef
    have hspos : 0 < s := by
      have h1 : 0 < w i₀ j₀ := lt_of_le_of_ne (hn _ _) (Ne.symm hij)
      calc 0 < w i₀ j₀ := h1
        _ ≤ ∑ j, w i₀ j := single_le_sum (fun j _ => hn i₀ j) (mem_univ j₀)
        _ ≤ s := single_le_sum (f := fun i => ∑ j, w i j)
            (fun i _ => sum_nonneg fun j _ => hn i j) (mem_univ i₀)
    refine ⟨(c, x, fun i j => s⁻¹ * w i j), ⟨hcle, hx, fun i j => ?_,
      fun i j => by simp only [hs i j], fun i j => mul_nonneg (inv_nonneg.2 hspos.le) (hn i j), fun i => ?_, fun i j => ?_,
      fun i => ?_, ?_⟩, rfl⟩
    · by_cases h : i = j
      · exact Or.inr h
      · left; have := hb i j h; rwa [neg_neg] at this
    · by_contra h
      have h' : w i i ≠ 0 := fun h0 => h (by simp [h0])
      exact (hsupp i i h').1 rfl
    · by_cases h : w i j = 0
      · simp [h]
      · rw [(hsupp i j h).2, neg_neg, sub_self, mul_zero]
    · simp only [mul_smul, ← smul_sum, heq i, neg_neg, ← mul_sum]
      simp only [smul_smul]; congr 1; ring
    · simp only [← mul_sum]; exact inv_mul_cancel₀ hspos.ne'
  · rintro ⟨⟨c', x, w⟩, ⟨-, hx, hb, hs, hn, hdiag, hprod, heq, hsum⟩, rfl⟩
    refine ⟨x, hx, fun i j hij => ?_, w, ⟨hs, hn, fun i j h => ?_, fun i => ?_⟩, ?_⟩
    · rw [neg_neg]; exact (hb i j).resolve_right hij
    · refine ⟨fun hij => h (hij ▸ hdiag i), ?_⟩
      have := hprod i j
      rw [neg_neg]
      have := (mul_eq_zero.1 this).resolve_left h
      linarith
    · rw [neg_neg]; exact heq i
    · intro h; simp [h] at hsum

/-- **Closedness of the stressed values** for a fixed number `N` of labels. -/
theorem isClosed_stressedCos (n N : ℕ) : IsClosed (StressedCos n N) := by
  rw [stressedCos_eq_image]
  exact ((isCompact_stressedData n N).image continuous_fst).isClosed

/-- The diameters `D` with `cos D` a stressed value form a closed set. -/
theorem isClosed_cos_preimage_stressedCos (n N : ℕ) :
    IsClosed {D : ℝ | cos D ∈ StressedCos n N} :=
  (isClosed_stressedCos n N).preimage continuous_cos

/-- **Closedness of the `N`-label stationary diameters** on `[δ, π - δ]`. -/
theorem isClosed_stationaryN_Icc (n N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    IsClosed {D : ℝ | D ∈ Set.Icc δ (π - δ) ∧ StationaryN n N D} := by
  have : {D : ℝ | D ∈ Set.Icc δ (π - δ) ∧ StationaryN n N D} =
      Set.Icc δ (π - δ) ∩ {D : ℝ | cos D ∈ StressedCos n N} := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, stationaryN_iff, Set.mem_Icc]
    constructor
    · rintro ⟨h, -, -, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by linarith, by linarith, h'⟩
  rw [this]
  exact isClosed_Icc.inter (isClosed_cos_preimage_stressedCos n N)

/-- **Room below a non-stationary value.** If `a ∈ (0, π)` is not an `N`-label stationary
diameter, neither is any value in some interval `[a', a)` with `0 < a' < a`. -/
theorem exists_room_below {n N : ℕ} {a : ℝ} (h0 : 0 < a) (hπ : a < π)
    (ha : ¬ StationaryN n N a) :
    ∃ a', 0 < a' ∧ a' < a ∧ ∀ D, a' ≤ D → D < a → ¬ StationaryN n N D := by
  have hnot : a ∈ {D : ℝ | cos D ∈ StressedCos n N}ᶜ := fun h => ha ⟨h0, hπ, h⟩
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 (isClosed_cos_preimage_stressedCos n N).isOpen_compl a hnot
  refine ⟨max (a - ε / 2) (a / 2), lt_max_of_lt_right (by linarith),
    max_lt (by linarith) (by linarith), fun D hD1 hD2 hD => ?_⟩
  have hmem : D ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_left (a - ε / 2) (a / 2)]
  exact hball hmem hD.2.2

/-- Closed form of the room: no `N`-label stationary value in `[a, b]` (`0 < a`, `b < π`) gives
none in `[a', b]` for some `0 < a' < a`. -/
theorem exists_room_below_Icc {n N : ℕ} {a b : ℝ} (h0 : 0 < a) (hab : a ≤ b) (hb : b < π)
    (h : ∀ D, a ≤ D → D ≤ b → ¬ StationaryN n N D) :
    ∃ a', 0 < a' ∧ a' < a ∧ ∀ D, a' ≤ D → D ≤ b → ¬ StationaryN n N D := by
  obtain ⟨a', h0', ha', hroom⟩ := exists_room_below h0 (hab.trans_lt hb) (h a le_rfl hab)
  refine ⟨a', h0', ha', fun D hD1 hD2 => ?_⟩
  rcases lt_or_ge D a with hDa | hDa
  · exact hroom D hD1 hDa
  · exact h D hDa hD2

/-- The half-open hypothesis of `MWCriterion` leaves room below `r` for every fixed number of
labels: no `StationaryDiam n D` with `D ∈ [r, s)` (`0 < r < s ≤ π`) implies that for each `N`
there is `a ∈ (0, r)` with no `N`-label stationary value in `[a, s)`. -/
theorem exists_room_below_of_mw {n : ℕ} (N : ℕ) {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (hs : s ≤ π) (h : ∀ D, r ≤ D → D < s → ¬ StationaryDiam n D) :
    ∃ a, 0 < a ∧ a < r ∧ ∀ D, a ≤ D → D < s → ¬ StationaryN n N D := by
  obtain ⟨a, h0, har, hroom⟩ := exists_room_below (n := n) (N := N) hr (by linarith)
    (fun hst => h r le_rfl hrs hst.stationaryDiam)
  refine ⟨a, h0, har, fun D hD1 hD2 => ?_⟩
  rcases lt_or_ge D r with hDr | hDr
  · exact hroom D hD1 hDr
  · exact fun hst => h D hDr hD2 hst.stationaryDiam

end SphericalRips
