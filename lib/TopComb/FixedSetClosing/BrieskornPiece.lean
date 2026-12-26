module

public import TopComb.FixedSetClosing.InteriorEnds
public import TopComb.BrieskornFibres.FibreFilling
public import TopComb.BrieskornFibres.Parallelizable

@[expose] public section

/-!
# The fibre of `u³ + z₁² + ⋯ + z_l²`

The interior `X` of the compact fibre of `u³ + z₁² + ⋯ + z_l²`, `l` even, is a framed manifold with
a cylindrical end over the Brieskorn manifold, and the form of `X` on the cohomology of the middle
dimension with support in a compact set is definite of rank `2`
(`TopComb.FixedSetClosing.exists_brieskornPiece`).

The form is definite because of the automorphism `s` given by a third root of unity: it preserves
the form and satisfies `1 + s + s² = 0`
(`TopComb.FixedSetClosing.quadIndex_eq_two_of_cubic`).
-/

noncomputable section

open Set Function Topology Manifold TauCeti Module

open TopComb.FramedManifolds TopComb.InvolutionSignature TopComb.BrieskornFibres TopComb.Brieskorn

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

/-- **Forms with an automorphism of order three.** Let `b` be a bilinear form on a real vector space
of dimension `2` and `s` an endomorphism which preserves `b` and satisfies `1 + s + s² = 0`. If
`b(x, x) ≠ 0` for some `x`, then the quadratic form of `b` is definite. -/
theorem quadIndex_eq_two_of_cubic {M : Type*} [AddCommGroup M] [Module ℝ M]
    (hM : finrank ℝ M = 2) (b : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (s : M →ₗ[ℝ] M)
    (hs : ∀ x, x + s x + s (s x) = 0) (hb : ∀ x y, b (s x) (s y) = b x y) {x : M}
    (hx : b x x ≠ 0) : quadIndex (LinearMap.BilinMap.toQuadraticMap b) = 2 ∨
      quadIndex (LinearMap.BilinMap.toQuadraticMap b) = -2 := by
  have : FiniteDimensional ℝ M := Module.finite_of_finrank_pos (by omega)
  have h1 : b x (s x) + b (s x) x = -b x x := by
    have h2 : s (s x) = -(x + s x) := eq_neg_of_add_eq_zero_right (hs x)
    have h3 : b (s (s x)) (s (s x)) = b x x := by rw [hb, hb]
    rw [h2] at h3
    simp only [map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply, hb] at h3
    linarith
  let T : (Fin 2 → ℝ) →ₗ[ℝ] M :=
    { toFun := fun v ↦ (v 0 + v 1 / 2) • x + v 1 • s x
      map_add' := fun v w ↦ by simp only [Pi.add_apply]; module
      map_smul' := fun c v ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  have hT : ∀ v, b (T v) (T v) = (v 0 ^ 2 + 3 / 4 * v 1 ^ 2) * b x x := fun v ↦ by
    change b ((v 0 + v 1 / 2) • x + v 1 • s x) ((v 0 + v 1 / 2) • x + v 1 • s x) = _
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hb]
    linear_combination (v 0 + v 1 / 2) * v 1 * h1
  have hTi : Injective T := (injective_iff_map_eq_zero T).2 fun v hv ↦ by
    have h2 := hT v
    rw [hv, LinearMap.map_zero₂] at h2
    have h3 : v 0 ^ 2 + 3 / 4 * v 1 ^ 2 = 0 := (mul_eq_zero.1 h2.symm).resolve_right hx
    have h4 : v 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    have h5 : v 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    ext i
    fin_cases i
    exacts [h4, h5]
  let e := LinearEquiv.ofInjectiveOfFinrankEq T hTi (by simp [hM])
  have h2 : quadIndex (QuadraticMap.weightedSumSquares ℝ ![b x x, 3 / 4 * b x x]) =
      quadIndex (LinearMap.BilinMap.toQuadraticMap b) :=
    quadIndex_eq_of_linearEquiv e fun v ↦ by
      refine (hT v).trans ?_
      simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]
      ring
  rw [← h2, quadIndex_weightedSumSquares, Fin.sum_univ_two]
  rcases hx.lt_or_gt with h | h
  · right
    have h3 : 3 / 4 * b x x < 0 := by linarith
    simp [h, sign_neg h3]
  · left
    simp [h]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} [ha : ∀ i, NeZero (a i)] {n m : ℕ}
  [hn : Fact (2 * Fintype.card ι = n + 3)] {u : ι}

/-- **The fibre of `u³ + ∑ zⱼ²`** in `m + 2` variables, `m` odd: there is a connected framed
oriented manifold `X` of dimension `2m + 2` with a cylindrical end over the Brieskorn manifold
and with `H¹(X; ℤ/2) = 0`, and an open set `A ⊆ X` with compact complement such that
`H^{m+1}(X, A; ℝ) → H^{m+1}(X; ℝ)` is bijective and the form of `(X, A)` has the index `2` or
`-2`. -/
theorem exists_brieskornPiece (hm : Fintype.card ι = m + 2) (hmo : Odd m) (hu : a u = 3)
    (h₂ : ∀ j, j ≠ u → a j = 2) (h : (m + 1) + (m + 1) = n + 1) (K : Type)
    [NormedAddCommGroup K] [NormedSpace ℝ K] :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (Euc (n + 1)) X) (_ : T2Space X)
      (_ : IsManifold (𝓡 (n + 1)) ∞ X) (_ : ConnectedSpace X) (c : ℝ × Brieskorn a → X) (H : X → ℝ)
      (o : HomologicalOrientation X (Euc (n + 1)) (n + 1)) (A : Set X) (hA : IsCompact Aᶜ),
      IsCylinderEnd n (Euc (n + 1)) c H ∧
      (haveI : IsManifold (𝓡 (n + 1)) 1 X := .of_le (n := ∞) (by simp)
       HasFraming (𝓡 (n + 1)) X K (Euc (n + 1) × K)) ∧ Subsingleton (AbsH (ZMod 2) X 1) ∧
      Bijective (toAbs (k := ℝ) A (m + 1)) ∧ FiniteDimensional ℝ (PairH ℝ X A (m + 1)) ∧
      (pairIndex A h (endFunctional o (by simp) hA) = 2 ∨
        pairIndex A h (endFunctional o (by simp) hA) = -2) := by
  have hm₀ := hmo.pos
  obtain ⟨v, hv⟩ : ∃ v, v ≠ u := Fintype.exists_ne_of_one_lt_card (by omega) u
  have h₂' : ∀ j, j ≠ u → j ≠ v → a j = 2 := fun j hj _ ↦ h₂ j hj
  have hk : ∀ j, j ≠ u → Nat.Coprime (a u) (a j) := fun j hj ↦ by
    rw [hu, h₂ j hj]
    norm_num
  have ha₂ : ∀ i, 2 ≤ a i := fun i ↦ by
    by_cases hi : i = u
    · rw [hi, hu]
      norm_num
    · exact (h₂ i hi).ge
  have : Nonempty (Brieskorn a) := nonempty_brieskorn (by omega)
  have hconn := isConnBelow_fibre (n := n) hm hv.symm h₂'
  have : SimplyConnectedSpace (Fibre a) :=
    isConnBelow_two_iff_simplyConnectedSpace.1 (hconn.mono (by omega))
  obtain ⟨w, -, hw, -⟩ := exists_relFundamentalClass (j := (boundaryIncl : Brieskorn a → Fibre a))
    (isSmoothlyEmbedded_boundaryIncl (n := n)) range_boundaryIncl
    (isSmoothEmbedding_boundaryIncl (n := n)).isEmbedding
  obtain ⟨X, i₁, i₂, i₃, i₄, i₅, c, H, o, A, hA, g, hg, hc, hf, hAo, hAs, hgb, hev⟩ :=
    exists_interiorEnd (isSmoothEmbedding_boundaryIncl (n := n) (a := a)) range_boundaryIncl hw
      (isParallelizable_fibre ha₂ (h₂ v hv)) K
  -- the relative classes of the fibre
  let B : Set (Fibre a) := (𝓡∂ (n + 1)).boundary (Fibre a)
  have hB : Bijective (toAbs (k := ℝ) B (m + 1)) :=
    bijective_toAbs_boundary (n := n) hk hm₀ (by omega)
  have hAb : Bijective (toAbs (k := ℝ) A (m + 1)) :=
    FiniteOrder.bijective_toAbs rfl
      (hAs ℝ m (subsingleton_absH_brieskorn (n := n) hk hm₀ (by omega)))
      (hAs ℝ (m + 1) (subsingleton_absH_brieskorn (n := n) hk (by omega) (by omega)))
  have hΦ : Bijective (pairPull (k := ℝ) g hg (m + 1)) := by
    have h1 : toAbs (k := ℝ) B (m + 1) ∘ pairPull g hg (m + 1) =
        absPull g (m + 1) ∘ toAbs A (m + 1) := funext fun x ↦ toAbs_pairPull g hg (m + 1) x
    refine (Bijective.of_comp_iff' hB _).1 ?_
    rw [h1]
    exact (hgb ℝ (m + 1)).comp hAb
  obtain ⟨hfin, hdim⟩ := finrank_absH_fibre (n := n) hm hv.symm hu h₂' m
  rw [ite_eq_left rfl, h₂ v hv] at hdim
  let eB := LinearEquiv.ofBijective _ hB
  have hdimB : finrank ℝ (PairH ℝ (Fibre a) B (m + 1)) = 2 := eB.finrank_eq.trans hdim
  let Φ := LinearEquiv.ofBijective _ hΦ
  have hfd : FiniteDimensional ℝ (PairH ℝ X A (m + 1)) :=
    Module.finite_of_finrank_pos (by rw [Φ.finrank_eq, hdimB]; norm_num)
  let b : PairH ℝ (Fibre a) B (m + 1) →ₗ[ℝ] PairH ℝ (Fibre a) B (m + 1) →ₗ[ℝ] ℝ :=
    (pairCup B h).compr₂ (pairEval w)
  have hbΦ : ∀ x y, b (Φ x) (Φ y) = endFunctional o (by simp) hA (pairCup A h x y) := fun x y ↦ by
    rw [hev, pairPull_pairCup g hg]
    rfl
  -- the form is not zero
  obtain ⟨x, hx⟩ : ∃ x, b x x ≠ 0 := by
    by_contra! h0
    have h1 : ∀ x y, b (Φ x) (Φ y) = b (Φ y) (Φ x) := fun x y ↦ by
      rw [hbΦ, hbΦ]
      have h2 := pairCup_comm_of_res hAo subset_rfl hmo.add_one h x y
      rw [res_self, res_self] at h2
      rw [h2]
    have h2 : ∀ x y, b x y = 0 := fun x y ↦ by
      obtain ⟨x, rfl⟩ := Φ.surjective x
      obtain ⟨y, rfl⟩ := Φ.surjective y
      have h3 := h0 (Φ x + Φ y)
      simp only [map_add, LinearMap.add_apply, h0, h1 y x] at h3
      linarith
    have : Nontrivial (PairH ℝ (Fibre a) B (m + 1)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdimB]; norm_num)
    obtain ⟨x, hx⟩ := exists_ne (0 : PairH ℝ (Fibre a) B (m + 1))
    exact hx (hB.1 ((eq_zero_of_forall_pairEval (isSmoothlyEmbedded_boundaryIncl (n := n))
      range_boundaryIncl hw h (toAbs _ (m + 1) x) (h2 x)).trans (map_zero _).symm))
  -- the automorphism of order three
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) (a u) := by
    rw [hu]
    exact_mod_cast Complex.isPrimitiveRoot_exp 3 (by norm_num)
  let r : C(Fibre a, Fibre a) := rootMap (coordRoot a u hζ.pow_eq_one)
  let s : PairH ℝ (Fibre a) B (m + 1) →ₗ[ℝ] PairH ℝ (Fibre a) B (m + 1) :=
    pairPull r (mapsTo_rootMap _) (m + 1)
  have hs : ∀ x, x + s x + s (s x) = 0 := fun x ↦ hB.1 (by
    have h1 := LinearMap.congr_fun ((Finset.sum_congr (congrArg Finset.range hu) fun _ _ ↦
      rfl).symm.trans (sum_rootRep_pow_eq_zero (n := n) u hζ m)) (toAbs B (m + 1) x)
    have h2 : ∀ y, toAbs B (m + 1) (s y) =
        rootRep a (m + 1) (coordRoot a u hζ.pow_eq_one) (toAbs B (m + 1) y) := fun y ↦
      toAbs_pairPull r (mapsTo_rootMap _) (m + 1) y
    rw [map_add, map_add, h2, h2, h2, map_zero]
    simpa [Finset.sum_range_succ, pow_two] using h1)
  have := subsingleton_absH_top (n := n) hm hv.symm hu h₂'
  have hsb : ∀ x y, b (s x) (s y) = b x y := fun x y ↦ by
    change pairEval w (pairCup B h (s x) (s y)) = pairEval w (pairCup B h x y)
    rw [← pairPull_pairCup r (mapsTo_rootMap _), pairPull_coordRoot_eq hk hζ.pow_eq_one]
  have hindex := quadIndex_eq_two_of_cubic hdimB b s hs hsb hx
  have hform : pairIndex A h (endFunctional o (by simp) hA) =
      quadIndex (LinearMap.BilinMap.toQuadraticMap b) :=
    quadIndex_eq_of_linearEquiv Φ fun x ↦ hbΦ x x
  refine ⟨X, i₁, i₂, i₃, i₄, i₅, c, H, o, A, hA, hc, hf, ?_, hAb, hfd, hform ▸ hindex⟩
  have h1 : Subsingleton (AbsH (ZMod 2) (Fibre a) 1) :=
    (Volovikov.isZero_singularHomology_iff_subsingleton_singularCohomology (ZMod 2)
      (TopCat.of (Fibre a)) 1).1 ((isConnBelow_succ_iff_isNConnected'.1
        (hconn.mono (show 1 + 1 ≤ m + 1 by omega))).isZero_singularHomology (ZMod 2) le_rfl le_rfl)
  exact (hgb (ZMod 2) 1).1.subsingleton

end TopComb.FixedSetClosing
