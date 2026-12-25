module

public import TopComb.RegularMaps.Basic
public import TopComb.RegularMaps.PointMaps
public import TopComb.StiefelWhitney.DualProducts

/-!
# Dual Stiefel–Whitney classes and the dimension of the target of regular and skew maps

Let `F` be a bundle of rank `k` with the property `ProjectionBundle.HasPointMaps F ℝ^d k`: maps from
`ℝ^d` to `W` give linear maps from the fibres of `F` to `W` of the form `v ↦ ∑ vᵢ f(pᵢ)` for `k`
distinct points. If `f` is `k`-regular, then these maps are injective, so the dual classes of `F`
vanish in degrees greater than `dim W - k`. In the same way a `k`-regular-`ℓ`-skew map gives an
injective map from `F ⊞ (d + 1) F'` to `ℝ ⊕ W`, where `F'` has rank `ℓ`.

* `RegularMaps.HasDualBundle M c n b`: there is a bundle `F` of rank `n` with this property such
  that `c F` has a nonzero dual class in a degree `≥ b`;
* `RegularMaps.HasDualBundle.le_finrank_of_isRegular`: then `b + k ≤ dim W` for a `k`-regular map
  (for `n = k`, `c = 1`);
* `RegularMaps.HasDualBundle.le_finrank_of_isRegularSkew`: the bound
  `b + b' + k + (d + 1) ℓ ≤ dim W + 1` for a `k`-regular-`ℓ`-skew map;
* `RegularMaps.HasDualBundle.list_sum`: external sums of these bundles.

These are the criteria of Lemmas 5.4, 5.16 and 5.20 of P. V. M. Blagojević, F. R. Cohen, M. C.
Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021),
arXiv:2004.12350, in a form without configuration spaces.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.ProjectionBundle

namespace TopComb.RegularMaps

variable {M : Type} [NormedAddCommGroup M]

/-- There is a bundle `F` of rank `n` over a nonempty space whose fibres have linear maps given by
`n` distinct points of `M`, such that `c F` has a nonzero dual Stiefel–Whitney class in a degree
`≥ b`. -/
def HasDualBundle (M : Type) [NormedAddCommGroup M] (c n b : ℕ) : Prop :=
  ∃ (X V : Type) (_ : TopologicalSpace X) (_ : Nonempty X) (_ : NormedAddCommGroup V)
    (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V) (F : ProjectionBundle X V)
    (hr : F.HasRank n), F.HasPointMaps M n ∧ (hr.copies c).HasDualClassFrom b

theorem HasDualBundle.mono {c n b b' : ℕ} (h : HasDualBundle M c n b) (hb : b' ≤ b) :
    HasDualBundle M c n b' := by
  obtain ⟨X, V, _, _, _, _, _, F, hr, hF, hw⟩ := h
  exact ⟨X, V, _, ‹_›, _, _, ‹_›, F, hr, hF, hw.mono hb⟩

/-- The bundle with zero fibres over a point. -/
theorem hasDualBundle_zero (M : Type) [NormedAddCommGroup M] (c : ℕ) :
    HasDualBundle M c 0 0 :=
  ⟨Unit, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, zero Unit ℝ,
    hasRank_zero, hasPointMaps_zero _ _ _, HasRank.hasDualClassFrom_zero _⟩

/-- External sums of bundles. -/
theorem HasDualBundle.add [InnerProductSpace ℝ M] [Nontrivial M] {c n n' b b' : ℕ}
    (h : HasDualBundle M c n b) (h' : HasDualBundle M c n' b') :
    HasDualBundle M c (n + n') (b + b') := by
  obtain ⟨X, V, _, _, _, _, _, F, hr, hF, hw⟩ := h
  obtain ⟨X', V', _, _, _, _, _, F', hr', hF', hw'⟩ := h'
  exact ⟨X × X', WithLp 2 (V × V'), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, F.prodSum F', hr.prodSum hr', hF.prodSum hF',
    HasRank.HasDualClassFrom.copies_prodSum (hr := hr) (hs := hr') hw hw'⟩

/-- **Sums of powers of two.** Bundles of rank `2^m` for the elements `m` of a list give a bundle of
rank `∑ 2^m`. -/
theorem HasDualBundle.list_sum [InnerProductSpace ℝ M] [Nontrivial M] {c : ℕ} {b : ℕ → ℕ}
    (h : ∀ m, HasDualBundle M c (2 ^ m) (b m)) (L : List ℕ) :
    HasDualBundle M c (L.map fun m => 2 ^ m).sum (L.map b).sum := by
  induction L with
  | nil => exact hasDualBundle_zero M c
  | cons m L ih => exact (h m).add ih

/-! ### Regular maps -/

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **The criterion for regular maps.** If there is a bundle of rank `k` with maps given by `k`
points and a nonzero dual class in a degree `≥ b`, then a `k`-regular map `M → W` needs
`dim W ≥ b + k`. -/
theorem HasDualBundle.le_finrank_of_isRegular [FiniteDimensional ℝ W] {k b : ℕ}
    (h : HasDualBundle M 1 k b) {f : M → W} (hf : IsRegular k f) : b + k ≤ finrank ℝ W := by
  obtain ⟨X, V, _, _, _, _, _, F, hr, hF, hw⟩ := h
  obtain ⟨i, hi, h0⟩ := (HasRank.hasDualClassFrom_copies_one (hr := hr)).1 hw
  obtain ⟨op, hop⟩ := hF W ⟨f, hf.1⟩
  by_contra! hlt
  refine h0 (hr.dualSW_eq_zero_of_injective (op.comp ⟨fun x => ((0, 1), x), by fun_prop⟩)
    (fun x v hv hv0 => ?_) (by omega))
  obtain ⟨p, coord, hp, -, hc, hs⟩ := hop 0 1 x one_pos
  refine hc v hv (funext fun i => ?_)
  exact Fintype.linearIndependent_iff.1 (hf.2 p hp) (coord v) ((hs v hv).symm.trans hv0) i

/-! ### Regular-skew maps -/

section Skew

variable {d : ℕ}

/-- The functions `p ↦ (1, f(p))` and `p ↦ (0, df_p(e_t))` with values in `ℝ ⊕ W`. -/
def jet (f : EuclideanSpace ℝ (Fin d) → W) (hf : ContDiff ℝ 1 f) :
    C(EuclideanSpace ℝ (Fin d), PiLp 2 (fun _ : Fin (d + 1) => WithLp 2 (ℝ × W))) where
  toFun p := WithLp.toLp 2 (Fin.cons (WithLp.toLp 2 (1, f p)) fun t =>
    WithLp.toLp 2 (0, fderiv ℝ f p (EuclideanSpace.single t 1)))
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    induction i using Fin.cases with
    | zero => exact (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk hf.continuous)
    | succ t => exact (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk
        ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const))

/-- The function `p ↦ (1, f(p))` with values in `ℝ ⊕ W`. -/
def jetPoint (f : M → W) (hf : Continuous f) : C(M, WithLp 2 (ℝ × W)) :=
  ⟨fun p => WithLp.toLp 2 (1, f p),
    (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk hf)⟩

theorem jet_zero (f : EuclideanSpace ℝ (Fin d) → W) (hf : ContDiff ℝ 1 f)
    (p : EuclideanSpace ℝ (Fin d)) : jet f hf p 0 = WithLp.toLp 2 (1, f p) := rfl

theorem jet_succ (f : EuclideanSpace ℝ (Fin d) → W) (hf : ContDiff ℝ 1 f)
    (p : EuclideanSpace ℝ (Fin d)) (t : Fin d) : jet f hf p t.succ =
      WithLp.toLp 2 (0, fderiv ℝ f p (EuclideanSpace.single t 1)) := rfl

/-- The sum `w ↦ ∑ᵢ wᵢᵢ` of the diagonal entries. -/
def diagonalSum (n : ℕ) (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] :
    PiLp 2 (fun _ : Fin n => PiLp 2 (fun _ : Fin n => U)) →L[ℝ] U :=
  LinearMap.toContinuousLinearMap
    { toFun w := ∑ i, w i i
      map_add' v w := Finset.sum_add_distrib
      map_smul' c v := by simp [Finset.smul_sum] }

theorem diagonalSum_apply {n : ℕ} {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] (w : PiLp 2 (fun _ : Fin n => PiLp 2 (fun _ : Fin n => U))) :
    diagonalSum n U w = ∑ i, w i i := rfl

/-- **The criterion for regular-skew maps.** Let `F` be a bundle of rank `k` with maps given by `k`
points and a nonzero dual class in a degree `≥ b`, and `F'` a bundle of rank `ℓ` with maps given by
`ℓ` points such that `(d + 1) F'` has a nonzero dual class in a degree `≥ b'`. Then a
`k`-regular-`ℓ`-skew map `ℝ^d → W` needs `dim W + 1 ≥ b + b' + k + (d + 1) ℓ`. -/
theorem HasDualBundle.le_finrank_of_isRegularSkew [FiniteDimensional ℝ W] (hd : 0 < d)
    {k l b b' : ℕ}
    (h : HasDualBundle (EuclideanSpace ℝ (Fin d)) 1 k b)
    (h' : HasDualBundle (EuclideanSpace ℝ (Fin d)) (d + 1) l b')
    {f : EuclideanSpace ℝ (Fin d) → W} (hf : IsRegularSkew k l f) :
    b + b' + (k + (d + 1) * l) ≤ finrank ℝ W + 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨X, V, _, _, _, _, _, F, hr, hF, hw⟩ := h
  obtain ⟨X', V', _, _, _, _, _, F', hr', hF', hw'⟩ := h'
  obtain ⟨i, hi, h0⟩ := ((HasRank.hasDualClassFrom_copies_one (hr := hr)).1 hw).prodSum hw'
  obtain ⟨Φ, hΦ⟩ := hF _ (jetPoint f hf.1.continuous)
  obtain ⟨Ψ, hΨ⟩ := hF' _ (jet f hf.1)
  obtain ⟨u, hu⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin d)) zero_le_one
  have hdim : finrank ℝ (WithLp 2 (ℝ × W)) = finrank ℝ W + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × W)).finrank_eq, finrank_prod, finrank_self, add_comm]
  by_contra! hlt
  let op : C(X × X', WithLp 2 (V × PiLp 2 (fun _ : Fin (d + 1) => V')) →L[ℝ] WithLp 2 (ℝ × W)) :=
    ⟨fun z => (Φ ((0 + (1 : ℝ) • u, 1 / 4), z.1)).comp (WithLp.fstL 2 ℝ _ _) +
        ((diagonalSum (d + 1) _).comp (copiesOp (d + 1) (Ψ ((0 - (1 : ℝ) • u, 1 / 4), z.2)))).comp
          (WithLp.sndL 2 ℝ _ _), by
      refine .add (.clm_comp (Φ.continuous.comp (by fun_prop)) continuous_const)
        (.clm_comp (.clm_comp continuous_const ?_) continuous_const)
      exact continuous_copiesOp (d + 1) (Ψ.comp ⟨fun z : X × X' => ((_, 1 / 4), z.2), by fun_prop⟩)⟩
  refine h0 ((hr.prodSum (hr'.copies (d + 1))).dualSW_eq_zero_of_injective op
    (fun z v hv hv0 => ?_) (by omega))
  obtain ⟨hv1, hv2⟩ := mem_fiber_prodSum.1 hv
  obtain ⟨p, a, hp, hb, ha, hs⟩ := hΦ (0 + (1 : ℝ) • u) (1 / 4) z.1 (by norm_num)
  obtain ⟨q, a', hq, hb', ha', hs'⟩ := hΨ (0 - (1 : ℝ) • u) (1 / 4) z.2 (by norm_num)
  have hpq := (Fin.append_injective_iff.1 (injective_append one_pos hu hp hq hb hb').1).2.2
  have h1 : ∑ j, a v.fst j • jetPoint f hf.1.continuous (p j) +
      ∑ t, ∑ i, a' (v.snd t) i • jet f hf.1 (q i) t = 0 := by
    have h2 : ∀ t, Ψ ((0 - (1 : ℝ) • u, 1 / 4), z.2) (v.snd t) t =
        ∑ i, a' (v.snd t) i • jet f hf.1 (q i) t := fun t => by
      rw [hs' _ (mem_fiber_copies.1 hv2 t)]
      simp
    have h3 : op z v = Φ ((0 + (1 : ℝ) • u, 1 / 4), z.1) v.fst +
        ∑ t, Ψ ((0 - (1 : ℝ) • u, 1 / 4), z.2) (v.snd t) t := rfl
    rw [hv0, hs _ hv1, Finset.sum_congr rfl fun t _ => h2 t] at h3
    exact h3.symm
  obtain ⟨h4, h5, h6⟩ := hf.2 p q (Function.Injective.sumElim hp hq hpq) (a v.fst) (a' (v.snd 0))
    (fun i => ∑ t : Fin d, a' (v.snd t.succ) i • EuclideanSpace.single t 1)
    (by
      have h2 := congrArg (WithLp.fstL 2 ℝ ℝ W) h1
      simp only [map_add, map_sum, map_smul, map_zero] at h2
      simpa [Fin.sum_univ_succ, jet_zero, jet_succ, jetPoint] using h2)
    (by
      have h2 := congrArg (WithLp.sndL 2 ℝ ℝ W) h1
      rw [Fin.sum_univ_succ, Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))] at h2
      simp only [map_add, map_sum, map_smul, map_zero] at h2
      simpa [jet_zero, jet_succ, jetPoint, Finset.sum_add_distrib] using h2)
  have h7 : ∀ t, v.snd t = 0 := fun t => ha' _ (mem_fiber_copies.1 hv2 t) (by
    induction t using Fin.cases with
    | zero => exact h5
    | succ t =>
      funext i
      have h8 := congrArg (fun w : EuclideanSpace ℝ (Fin d) => w t) (congrFun h6 i)
      simpa [Finset.sum_apply, Pi.single_apply] using h8)
  exact WithLp.ofLp_injective 2 (Prod.ext (ha _ hv1 h4) (PiLp.ext h7))

end Skew

end TopComb.RegularMaps
