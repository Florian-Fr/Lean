module

public import TopComb.BrieskornFibres.SemifreeFamily
public import TopComb.SemifreeCorollaries.FiniteOrder

@[expose] public section

/-!
# Infinitely many semifree circle actions on a sphere

* `TopComb.SemifreeCorollaries.fillingIndex_eq_or_eq_neg_of_inv`: the index of parallelizable
  fillings up to sign for diffeomorphisms `φ` with `φ(g x) = g⁻¹ φ(x)`;
* `TopComb.SemifreeCorollaries.nonempty_diffeomorph_sphere_family`: the boundary of the fibre with
  the index `8j` is diffeomorphic to the sphere if `j` is a multiple of a certain number;
* `TopComb.SemifreeCorollaries.exists_semifree_actions_on_sphere`: the semifree circle actions on
  `S^{4n - 1}` with the fixed set `S^{4k - 1}`, `1 < k < n` (Bredon, *Introduction to Compact
  Transformation Groups*, Corollary VI.9.5 (p. 351)), for numbers `n` and `k` with
  `HasStandardIndexMultiple`.
-/

noncomputable section

open Metric Set Module TauCeti Manifold MulAction TopologicalSpace
open TopComb.FramedManifolds TopComb.BrieskornFibres

open scoped ContDiff Manifold

namespace TopComb.SemifreeCorollaries

/-! ### The inverse action -/

/-- **The index of a filling up to sign, for the inverse action.** Let `S` and `S'` be closed
oriented smooth manifolds of dimension `4n - 1` with smooth circle actions, let `S` be a homotopy
sphere with a non-trivial action, and let `φ : S → S'` be a diffeomorphism with
`φ(g x) = g⁻¹ φ(x)`. If `W` and `W'` are parallelizable fillings of `S` and `S'`, then
`τ(W) = ±τ(W')`. -/
theorem fillingIndex_eq_or_eq_neg_of_inv {m n : ℕ} (hm : m + 1 = 4 * n)
    {S S' : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [IsManifold (𝓡 m) ∞ S]
    [MulAction Circle S] [ContMDiffSMul (𝓡 1) (𝓡 m) ∞ Circle S]
    [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) S'] [A : MulAction Circle S']
    (hS : Nonempty (ContinuousMap.HomotopyEquiv S
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)))
    (o : HomologicalOrientation S (EuclideanSpace ℝ (Fin m)) m)
    (o' : HomologicalOrientation S' (EuclideanSpace ℝ (Fin m)) m)
    (hne : ∃ (g : Circle) (x : S), g • x ≠ x)
    (φ : S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ S') (hφ : ∀ (g : Circle) (x : S), φ (g • x) = g⁻¹ • φ x)
    {W W' : Type}
    [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
    [MulAction Circle W] [ContMDiffSMul (𝓡 1) (𝓡∂ (m + 1)) ∞ Circle W]
    [TopologicalSpace W'] [T2Space W'] [CompactSpace W']
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W'] [IsManifold (𝓡∂ (m + 1)) ∞ W']
    [B : MulAction Circle W'] [hB : ContMDiffSMul (𝓡 1) (𝓡∂ (m + 1)) ∞ Circle W']
    {i : S → W} {w} (hW : IsCircleFilling o i w)
    {i' : S' → W'} {w'} (hW' : IsCircleFilling o' i' w')
    (hT : haveI : IsManifold (𝓡∂ (m + 1)) 1 W := .of_le (n := ∞) (by simp)
      IsParallelizable (𝓡∂ (m + 1)) W)
    (hT' : haveI : IsManifold (𝓡∂ (m + 1)) 1 W' := .of_le (n := ∞) (by simp)
      IsParallelizable (𝓡∂ (m + 1)) W') :
    fillingIndex hm w = fillingIndex hm w' ∨ fillingIndex hm w = -fillingIndex hm w' := by
  have h : ContMDiff ((𝓡 1).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) ∞
      fun p : Circle × W' => p.1⁻¹ • p.2 :=
    hB.contMDiff_smul.comp ((contMDiff_inv (𝓡 1) ∞).prodMap contMDiff_id)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hW'
  let A' : MulAction Circle S' := .compHom S' (invMonoidHom : Circle →* Circle)
  let B' : MulAction Circle W' := .compHom W' (invMonoidHom : Circle →* Circle)
  have hB' : ContMDiffSMul (𝓡 1) (𝓡∂ (m + 1)) ∞ Circle W' := ⟨h⟩
  exact fillingIndex_eq_or_eq_neg hm hS o o' hne φ hφ hW
    (IsCircleFilling.mk h₁ h₂ (fun g x => h₃ g⁻¹ x) h₄ h₅) hT hT'

/-! ### The family -/

section Family

variable {k r d : ℕ} [hd : Fact (2 * Fintype.card (Fin (2 * k + 1) ⊕ Fin r × Fin 2) = d + 3)]

/-- **The standard sphere in the family.** Let `n = k + r ≥ 2` be a number with
`HasStandardIndexMultiple n`. There is `s ≥ 1` such that the boundary of the fibre with the index
`8j` is diffeomorphic to `S^{4n - 1}` for all `j ≥ 1` that are divisible by `s`. -/
theorem nonempty_diffeomorph_sphere_family {n : ℕ} (hF : HasStandardIndexMultiple n)
    (hk : 1 ≤ k) (hn : d + 1 = 4 * n) (h2 : 2 ≤ n) :
    ∃ s : ℕ, 0 < s ∧ ∀ (j : ℕ) [NeZero j], s ∣ j →
      Nonempty (CircleBoundary (familyExp k j) r ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  obtain ⟨s, hs, H⟩ := hF
  refine ⟨s, hs, fun j _ hj => ?_⟩
  have h := hd.out
  rw [card_coord, Fintype.card_fin] at h
  obtain ⟨o, w, hw, hi⟩ := exists_isCircleFilling_family (k := k) (j := j) (r := r) hk hn
  obtain ⟨e⟩ := nonempty_homeomorph_sphere_family (k := k) (j := j) (r := r) (d := d) hk (by omega)
  have hc : IsNConnected (2 * (k + r) - 1) (CircleFibre (familyExp k j) r) := isNConnected_family hk
  have := hc.pathConnectedSpace
  refine H hn _ _ o _ w ⟨e.toHomotopyEquiv⟩ hw.isOrientedFilling (isParallelizable_family hk) ?_
  rw [hi]
  exact (Int.natCast_dvd_natCast.2 hj).mul_left 8

/-- **The family up to the automorphisms of the circle**: if there is a diffeomorphism
`φ : ∂V_{k,j}^r ≅ ∂V_{k,j'}^r` with `φ(c x) = c φ(x)` or with `φ(c x) = c⁻¹ φ(x)`, then `j = j'`. -/
theorem eq_of_diffeomorph_of_inv {j j' : ℕ} [hj : NeZero j] [NeZero j'] (hk : 1 ≤ k) (hr : 1 ≤ r)
    (φ : CircleBoundary (familyExp k j) r ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ CircleBoundary (familyExp k j') r)
    (hφ : (∀ (c : Circle) (x : CircleBoundary (familyExp k j) r), φ (c • x) = c • φ x) ∨
      ∀ (c : Circle) (x : CircleBoundary (familyExp k j) r), φ (c • x) = c⁻¹ • φ x) :
    j = j' := by
  obtain hφ | hφ := hφ
  · exact eq_of_equivariant_diffeomorph hk hr φ hφ
  have h := hd.out
  rw [card_coord, Fintype.card_fin] at h
  have hn : d + 1 = 4 * (k + r) := by omega
  obtain ⟨o, w, hw, hi⟩ := exists_isCircleFilling_family (k := k) (j := j) (r := r) hk hn
  obtain ⟨o', w', hw', hi'⟩ := exists_isCircleFilling_family (k := k) (j := j') (r := r) hk hn
  obtain ⟨e⟩ := nonempty_homeomorph_sphere_family (k := k) (j := j) (r := r) (d := d) hk (by omega)
  have := fillingIndex_eq_or_eq_neg_of_inv hn ⟨e.toHomotopyEquiv⟩ o o'
    (CircleBoundary.exists_smul_ne (fun i => NeZero.ne _) hr) φ hφ hw hw'
    (isParallelizable_family hk) (isParallelizable_family hk)
  have h₁ := Nat.pos_of_ne_zero hj.ne
  rw [hi, hi'] at this
  omega

end Family

/-! ### Actions on the sphere -/

/-- **Infinitely many semifree circle actions on a sphere** (Bredon, *Introduction to Compact
Transformation Groups*, Corollary VI.9.5 (p. 351)). Let `1 < k < n` be such that
`HasStandardIndexMultiple` holds for `n` and `k`. There is a sequence `A₀, A₁, …` of smooth,
semifree, non-trivial circle actions on `S^{4n - 1}` such that the fixed set of each `Aⱼ` is the
image of a smooth embedding of `S^{4k - 1}`. If there is a diffeomorphism `φ` of `S^{4n - 1}` with
`φ(c x) = c φ(x)` or with `φ(c x) = c⁻¹ φ(x)`, with respect to `Aⱼ` and `Aₗ`, then `j = l`. -/
theorem exists_semifree_actions_on_sphere {n k d d' : ℕ} (hFn : HasStandardIndexMultiple n)
    (hFk : HasStandardIndexMultiple k) (hk : 1 < k) (hkn : k < n) (hd : d + 1 = 4 * n)
    (hd' : d' + 1 = 4 * k) :
    ∃ A : ℕ → MulAction Circle (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
      (∀ j, letI := A j
        ContMDiffSMul (𝓡 1) (𝓡 d) ∞ Circle (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
        (∀ (c : Circle) (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1), c • x = x →
          c = 1 ∨ x ∈ fixedPoints Circle (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) ∧
        (∃ (c : Circle) (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1), c • x ≠ x) ∧
        ∃ i : sphere (0 : EuclideanSpace ℝ (Fin (d' + 1))) 1 →
            sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          IsSmoothEmbedding (𝓡 d') (𝓡 d) ∞ i ∧
          range i = fixedPoints Circle (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) ∧
      ∀ (j l : ℕ) (φ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯
          sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
        ((∀ c x, φ ((A j).smul c x) = (A l).smul c (φ x)) ∨
          ∀ c x, φ ((A j).smul c x) = (A l).smul c⁻¹ (φ x)) → j = l := by
  obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, by omega⟩
  have hk1 : 1 ≤ k := hk.le
  have := fact_family (k := k) (r := r) hd
  have := fact_family (k := k) (r := 0) hd'
  obtain ⟨s, hs, H⟩ := nonempty_diffeomorph_sphere_family (r := r) hFn hk1 hd (by omega)
  obtain ⟨s', hs', H'⟩ := nonempty_diffeomorph_sphere_family (r := 0) hFk hk1 hd' hk
  let J (j : ℕ) : ℕ := s * s' * (j + 1)
  have hJ (j : ℕ) : NeZero (J j) := ⟨by positivity⟩
  let F (j : ℕ) := (H (J j) ((dvd_mul_right s s').mul_right _)).some
  let F' (j : ℕ) := (H' (J j) ((dvd_mul_left s' s).mul_right _)).some
  let A (j : ℕ) : MulAction Circle (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    (F j).symm.toEquiv.mulAction Circle
  have hA (j : ℕ) (c : Circle) (x) : (A j).smul c x = F j (c • (F j).symm x) := rfl
  refine ⟨A, fun j => ⟨?_, ?_, ?_, ?_⟩, fun j l φ hφ => ?_⟩
  · refine @ContMDiffSMul.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (A j).toSMul ?_
    have h : ContMDiff ((𝓡 1).prod (𝓡 d)) (𝓡 d) ∞
        fun p : Circle × CircleBoundary (familyExp k (J j)) r => p.1 • p.2 :=
      ContMDiffSMul.contMDiff_smul
    exact (F j).contMDiff.comp (h.comp (contMDiff_fst.prodMk
      ((F j).symm.contMDiff.comp contMDiff_snd)))
  · intro c x hx
    have h := (F j).injective (hx.trans ((F j).apply_symm_apply x).symm)
    refine (CircleBoundary.eq_one_or_mem_fixedPoints h).imp_right fun h' c' => ?_
    exact (congrArg (F j) (h' c')).trans ((F j).apply_symm_apply x)
  · obtain ⟨c, x, hx⟩ := CircleBoundary.exists_smul_ne (a := familyExp k (J j)) (r := r)
      (fun i => NeZero.ne _) (by omega)
    refine ⟨c, F j x, fun h => hx ?_⟩
    exact (congrArg (c • ·) ((F j).symm_apply_apply x)).symm.trans ((F j).injective h)
  · refine ⟨F j ∘ CircleBoundary.fixedIncl r ∘ (F' j).symm,
      isSmoothEmbedding_diffeomorph_comp
      (isSmoothEmbedding_comp_diffeomorph _ CircleBoundary.isSmoothEmbedding_fixedIncl) _, ?_⟩
    have h1 : range (CircleBoundary.fixedIncl (a := familyExp k (J j)) r ∘ (F' j).symm) = _ :=
      (F' j).symm.surjective.range_comp _
    rw [range_comp, h1, CircleBoundary.range_fixedIncl]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ c
      exact congrArg (F j) ((congrArg (c • ·) ((F j).symm_apply_apply y)).trans (hy c))
    · intro hx
      exact ⟨(F j).symm x, fun c => (F j).injective ((hx c).trans
        ((F j).apply_symm_apply x).symm), (F j).apply_symm_apply x⟩
  · have h : J j = J l := by
      refine eq_of_diffeomorph_of_inv hk1 (r := r) (by omega)
        (((F j).trans φ).trans (F l).symm) (hφ.imp (fun h c x => ?_) fun h c x => ?_)
      all_goals
        have h1 := h c (F j x)
        rw [hA, hA, (F j).symm_apply_apply] at h1
        exact (congrArg (F l).symm h1).trans ((F l).symm_apply_apply _)
    have h1 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hs hs') h
    omega

end TopComb.SemifreeCorollaries
