module

public import TopComb.ConfigurationRestriction.EpicycleMap

/-!
# Configurations with separated first coordinates

Let `d = k + 1` and `n = a + b`. The set `separatedSet a n` consists of the unordered configurations
of `n` points of `ℝ^d` for which the first coordinates of `a` of the points are less than the first
coordinates of the other points.

* `separatedSplit`: the decomposition of a configuration in `separatedSet a (a + b)` into two
  configurations of `a` and `b` points;
* `subtypeVal_homotopic`: the inclusion of `separatedSet a (a + b)` into `F(ℝ^d, a + b)/𝔖_{a+b}` is
  homotopic to the composition of this decomposition with the map `μ_s` that places two
  configurations in disjoint balls, where `s` is the negative of the first basis vector;
* `pull_separatedSet_eq_zero`: hence a class with `μ_s^* x = 0` restricts to zero on
  `separatedSet a (a + b)`.

This relates the restriction to pairs of configurations in Section 4 of P. V. M. Blagojević,
F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces
mod 2* (2021), arXiv:2004.12350, to the decomposition of the space of configurations into cells.
-/

@[expose] public section

noncomputable section

open Module Topology
open TopComb.Examples TopComb.Height TopComb.ProjectionBundle
open TopComb.Postnikov (pull pull_comp pull_id)
open TopComb.Geometry (Vec Conf UnorderedEuclidean)
open TopComb.Configuration

namespace TopComb.ConfigurationRestriction

variable {k a b n : ℕ}

/-! ### The separated configurations -/

/-- The ordered configurations with `pᵢ(0) < pⱼ(0)` for `i < a ≤ j`. -/
def orderedSeparatedSet (k a n : ℕ) : Set (Conf (k + 1) n) :=
  {p | ∀ i j : Fin n, i.1 < a → a ≤ j.1 → p.1 i 0 < p.1 j 0}

/-- **The configurations for which the first coordinates of `a` points are less than those of the
other points.** -/
def separatedSet (k a n : ℕ) : Set (UnorderedEuclidean (k + 1) n) :=
  proj (k + 1) n '' orderedSeparatedSet k a n

theorem isOpen_orderedSeparatedSet (k a n : ℕ) : IsOpen (orderedSeparatedSet k a n) := by
  simp only [orderedSeparatedSet, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦ isOpen_lt ?_ ?_ <;>
  exact (PiLp.continuous_apply 2 _ 0).comp ((continuous_apply _).comp continuous_subtype_val)

/-- The projection to the unordered configurations. -/
def separatedProj (k a n : ℕ) : C(orderedSeparatedSet k a n, separatedSet k a n) :=
  ⟨fun p ↦ ⟨proj (k + 1) n p.1, p.1, p.2, rfl⟩,
    ((proj (k + 1) n).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem isOpenQuotientMap_separatedProj (k a n : ℕ) :
    IsOpenQuotientMap (separatedProj k a n) where
  surjective := by
    rintro ⟨_, p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  continuous := (separatedProj k a n).continuous
  isOpenMap := ((isOpenQuotientMap_proj (k + 1) n).isOpenMap.comp
    (isOpen_orderedSeparatedSet k a n).isOpenMap_subtype_val).subtype_mk _

theorem isOpen_separatedSet (k a n : ℕ) : IsOpen (separatedSet k a n) :=
  (isOpenQuotientMap_proj (k + 1) n).isOpenMap _ (isOpen_orderedSeparatedSet k a n)

/-- A permutation between two numberings preserves the first `a` points. -/
theorem perm_lt_of_separated {p q : Conf (k + 1) n} (hp : p ∈ orderedSeparatedSet k a n)
    (hq : q ∈ orderedSeparatedSet k a n) {σ : Equiv.Perm (Fin n)} (h : ∀ i, p.1 i = q.1 (σ i))
    {i : Fin n} (hi : i.1 < a) : (σ i).1 < a := by
  by_contra hσ
  -- otherwise a later point is mapped to one of the first `a` points
  obtain ⟨j, hj, hj'⟩ : ∃ j : Fin n, a ≤ j.1 ∧ (σ j).1 < a := by
    by_contra! hc
    have h1 : σ '' {j | a ≤ j.1} = {j | a ≤ j.1} :=
      Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.2 fun j hj ↦ hc j hj)
        (Set.ncard_image_of_injective _ σ.injective).ge
    obtain ⟨j, hj, hji⟩ : σ i ∈ σ '' {j | a ≤ j.1} := h1.symm.subset (not_lt.1 hσ)
    exact absurd hi (not_lt.2 (σ.injective hji ▸ hj))
  have h1 := hp i j hi hj
  have h2 := hq (σ j) (σ i) hj' (not_lt.1 hσ)
  rw [h, h] at h1
  exact lt_asymm h1 h2

/-! ### The decomposition -/

/-- The first `a` points. -/
def firstConf (d a b : ℕ) : C(Conf d (a + b), Conf d a) :=
  ⟨fun p ↦ ⟨fun i ↦ p.1 (Fin.castAdd b i), p.2.comp (Fin.castAdd_injective a b)⟩,
    by
      refine (continuous_pi fun i ↦ ?_).subtype_mk _
      exact (continuous_apply (Fin.castAdd b i)).comp continuous_subtype_val⟩

/-- The last `b` points. -/
def lastConf (d a b : ℕ) : C(Conf d (a + b), Conf d b) :=
  ⟨fun p ↦ ⟨fun i ↦ p.1 (Fin.natAdd a i), p.2.comp (Fin.natAdd_injective b a)⟩,
    by
      refine (continuous_pi fun i ↦ ?_).subtype_mk _
      exact (continuous_apply (Fin.natAdd a i)).comp continuous_subtype_val⟩

/-- Two numberings of a separated configuration differ by permutations of the first `a` and of the
last `b` points. -/
theorem exists_perm_of_separatedProj_eq {p q : orderedSeparatedSet k a (a + b)}
    (h : separatedProj k a (a + b) p = separatedProj k a (a + b) q) :
    ∃ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)),
      (∀ i, p.1.1 (Fin.castAdd b i) = q.1.1 (Fin.castAdd b (σ i))) ∧
        ∀ j, p.1.1 (Fin.natAdd a j) = q.1.1 (Fin.natAdd a (τ j)) := by
  obtain ⟨σ, hσ⟩ := proj_eq_iff.1 (congrArg Subtype.val h)
  obtain ⟨⟨σ₁, σ₂⟩, h1⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
    (σ := finSumFinEquiv.symm.permCongr σ) (by
      rintro _ ⟨i, rfl⟩
      have h2 := perm_lt_of_separated p.2 q.2 hσ (i := Fin.castAdd b i) i.2
      refine ⟨⟨_, h2⟩, finSumFinEquiv.injective ?_⟩
      rw [Equiv.permCongr_apply, Equiv.apply_symm_apply]
      exact Fin.ext rfl)
  have h2 (x : Fin a ⊕ Fin b) : σ (finSumFinEquiv x) = finSumFinEquiv (Sum.map σ₁ σ₂ x) := by
    have := DFunLike.congr_fun h1 x
    rw [Equiv.permCongr_apply] at this
    exact ((Equiv.apply_symm_apply _ _).symm.trans (congrArg finSumFinEquiv this.symm))
  exact ⟨σ₁, σ₂, fun i ↦ (hσ _).trans (congrArg _ (h2 (.inl i))),
    fun j ↦ (hσ _).trans (congrArg _ (h2 (.inr j)))⟩

theorem factorsThrough_split : Function.FactorsThrough
    ((((proj (k + 1) a).comp (firstConf (k + 1) a b)).prodMk
      ((proj (k + 1) b).comp (lastConf (k + 1) a b))).comp (.subtypeVal _))
    (separatedProj k a (a + b)) := fun p q h ↦ by
  obtain ⟨σ, τ, hσ, hτ⟩ := exists_perm_of_separatedProj_eq h
  exact Prod.ext (proj_eq_iff.2 ⟨σ, fun i ↦ hσ i⟩) (proj_eq_iff.2 ⟨τ, fun j ↦ hτ j⟩)

/-- **The decomposition of a separated configuration** into the `a` points with small first
coordinates and the other `b` points. -/
def separatedSplit (k a b : ℕ) : C(separatedSet k a (a + b),
    UnorderedEuclidean (k + 1) a × UnorderedEuclidean (k + 1) b) :=
  (isOpenQuotientMap_separatedProj k a (a + b)).isQuotientMap.lift _ factorsThrough_split

theorem separatedSplit_proj (p : orderedSeparatedSet k a (a + b)) :
    separatedSplit k a b (separatedProj k a (a + b) p) =
      (proj _ a (firstConf _ a b p.1), proj _ b (lastConf _ a b p.1)) :=
  DFunLike.congr_fun ((isOpenQuotientMap_separatedProj k a (a + b)).isQuotientMap.lift_comp _
    factorsThrough_split) p

/-! ### The homotopy -/

/-- The negative of the first basis vector. -/
def leftPole (k : ℕ) : Sphere k := -⟨EuclideanSpace.single 0 1, by simp⟩

theorem sphereVec_leftPole (k : ℕ) : sphereVec k (leftPole k) 0 = -1 := by
  change -(EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) 0) = _
  simp

theorem abs_ballMap_lt {d : ℕ} (x : Vec d) (i : Fin d) : |Configuration.ballMap d x i| < 1 :=
  (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (Configuration.ballMap d x) i).trans_lt
    (norm_ballMap_lt x)

theorem plusMap_leftPole_neg (x : Vec (k + 1)) : plusMap k (leftPole k, x) 0 < 0 := by
  have h := abs_lt.1 (abs_ballMap_lt x 0)
  change sphereVec k (leftPole k) 0 + (2 : ℝ)⁻¹ * Configuration.ballMap (k + 1) x 0 < 0
  rw [sphereVec_leftPole]
  linarith [h.2]

theorem minusMap_leftPole_pos (x : Vec (k + 1)) : 0 < minusMap k (leftPole k, x) 0 := by
  have h := abs_lt.1 (abs_ballMap_lt x 0)
  change 0 < -sphereVec k (leftPole k) 0 + (2 : ℝ)⁻¹ * Configuration.ballMap (k + 1) x 0
  rw [sphereVec_leftPole]
  linarith [h.1]

/-- For `0 ≤ t ≤ 1` the maps `x ↦ (1 - t) x + t (s + σ(x)/2)` are injective. -/
theorem line_plusMap_injective (t : unitInterval) (s : Sphere k) :
    Function.Injective fun x : Vec (k + 1) ↦ (1 - (t : ℝ)) • x + (t : ℝ) • plusMap k (s, x) := by
  have h0 := t.2.1
  have h1 := t.2.2
  intro x y h
  refine add_smul_ballMap_injective (a := 1 - t) (b := t * 2⁻¹) (by linarith) (by positivity)
    (by linarith) (add_left_cancel (a := (t : ℝ) • sphereVec k s) ?_)
  have h2 (x : Vec (k + 1)) : (1 - (t : ℝ)) • x + (t : ℝ) • plusMap k (s, x) =
      (t : ℝ) • sphereVec k s +
        ((1 - (t : ℝ)) • x + ((t : ℝ) * 2⁻¹) • Configuration.ballMap (k + 1) x) := by
    change (1 - (t : ℝ)) • x +
      (t : ℝ) • (sphereVec k s + (2 : ℝ)⁻¹ • Configuration.ballMap (k + 1) x) = _
    module
  exact (h2 x).symm.trans (h.trans (h2 y))

/-- **The inclusion of the separated configurations** is homotopic to the composition of
`separatedSplit` and the map `μ_s` for `s = -e₀`. -/
theorem subtypeVal_homotopic (k a b : ℕ) :
    (ContinuousMap.subtypeVal (separatedSet k a (a + b))).Homotopic
      ((spherePairAt k a b (leftPole k)).comp (separatedSplit k a b)) := by
  let A := appendConf (d := k + 1) (n := a) (n' := b) (plusMap k) (minusMap k) plusMap_injective
    minusMap_injective plusMap_ne_minusMap
  let F₁ : C(orderedSeparatedSet k a (a + b), Conf (k + 1) (a + b)) := A.comp
    ((ContinuousMap.const _ (leftPole k)).prodMk
      (((firstConf (k + 1) a b).prodMk (lastConf (k + 1) a b)).comp (.subtypeVal _)))
  have hl (p i) : (F₁ p).1 (Fin.castAdd b i) = plusMap k (leftPole k, p.1.1 (Fin.castAdd b i)) :=
    appendConf_castAdd (plusMap k) (minusMap k) plusMap_injective minusMap_injective
      plusMap_ne_minusMap _ _ _ _
  have hr (p j) : (F₁ p).1 (Fin.natAdd a j) = minusMap k (leftPole k, p.1.1 (Fin.natAdd a j)) :=
    appendConf_natAdd (plusMap k) (minusMap k) plusMap_injective minusMap_injective
      plusMap_ne_minusMap _ _ _ _
  refine homotopic_of_line (isOpenQuotientMap_separatedProj k a (a + b)) (.subtypeVal _) F₁
    (fun _ ↦ rfl) (fun p ↦ ?_) (fun t p ↦ ?_) fun p q h ↦ ?_
  · rw [ContinuousMap.comp_apply, separatedSplit_proj, spherePairAt_proj]
    rfl
  · have h0 := t.2.1
    have h1 := t.2.2
    -- the first coordinates of the two blocks remain separated
    have hlt (i : Fin a) (j : Fin b) :
        ((1 - (t : ℝ)) • p.1.1 (Fin.castAdd b i) + (t : ℝ) • (F₁ p).1 (Fin.castAdd b i)) 0 <
          ((1 - (t : ℝ)) • p.1.1 (Fin.natAdd a j) + (t : ℝ) • (F₁ p).1 (Fin.natAdd a j)) 0 := by
      have h2 := p.2 (Fin.castAdd b i) (Fin.natAdd a j) i.2 (Nat.le_add_right a j)
      have h3 := plusMap_leftPole_neg (p.1.1 (Fin.castAdd b i))
      have h4 := minusMap_leftPole_pos (p.1.1 (Fin.natAdd a j))
      rw [← hl] at h3
      rw [← hr] at h4
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases h0.eq_or_lt with h5 | h5
      · rw [← h5]
        linarith
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h2.le (by linarith))
          (mul_lt_mul_of_pos_left (h3.trans h4) h5)
    intro i j h
    change (1 - (t : ℝ)) • p.1.1 i + (t : ℝ) • (F₁ p).1 i =
      (1 - (t : ℝ)) • p.1.1 j + (t : ℝ) • (F₁ p).1 j at h
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [hl, hl] at h
        exact p.1.2 (line_plusMap_injective t (leftPole k) h)
      | right j => exact absurd (congrArg (· 0) h) (hlt i j).ne
    | right i =>
      induction j using Fin.addCases with
      | left j => exact absurd (congrArg (· 0) h) (hlt j i).ne'
      | right j =>
        rw [hr, hr] at h
        exact p.1.2 (line_plusMap_injective t (-leftPole k) h)
  · obtain ⟨σ, τ, hσ, hτ⟩ := exists_perm_of_separatedProj_eq h
    refine ⟨finSumFinEquiv.permCongr (Equiv.sumCongr σ τ), fun i ↦ ?_⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
        Sum.map_inl, finSumFinEquiv_apply_left]
      exact ⟨hσ i, by rw [hl, hl, hσ]⟩
    | right j =>
      simp only [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
        Sum.map_inr, finSumFinEquiv_apply_right]
      exact ⟨hτ j, by rw [hr, hr, hτ]⟩

/-- **The restriction to the separated configurations.** A class on `F(ℝ^d, n)/𝔖_n`, `n = a + b`,
that restricts to zero along `μ_s` restricts to zero on `separatedSet k a n`. -/
theorem pull_separatedSet_eq_zero (h : a + b = n) {i : ℕ} {x : H (UnorderedEuclidean (k + 1) n) i}
    (hx : pull ((castMap (k + 1) h).comp (spherePairAt k a b (leftPole k))) R i x = 0) :
    pull (ContinuousMap.subtypeVal (separatedSet k a n)) R i x = 0 := by
  subst h
  rw [Postnikov.pull_homotopic (subtypeVal_homotopic k a b), pull_comp]
  exact .trans (congrArg _ hx) (map_zero _)

end TopComb.ConfigurationRestriction
