module

public import TopComb.MassAssignments.TautologicalNonvanishing

/-!
# Splitting a bundle into orthogonal lines

Let `Q` be a vector bundle of rank `m` over `X`, given as a family of projections of `V`.

* `ProjectionBundle.HasRank.exists_section`: a line bundle has a section of its projective bundle;
* `ProjectionBundle.orthSum`: the sum of the members of a finite family of mutually orthogonal
  subbundles, with the polynomial `∏ (T + y_i)` of Stiefel–Whitney classes for line bundles with the
  classes `y_i` (`ProjectionBundle.swPoly_orthSum`);
* `ProjectionBundle.HasRank.exists_lines`: there are a space `T` over `X` and mutually orthogonal
  line bundles `L₀, …, L_{m-1}` over `T` with sum `Q` such that `a ∏ y_i^i ≠ 0` in the cohomology
  of `T` for the classes `y_i = w₁(L_i)` and a given class `a ≠ 0` of `X`. For the trivial bundle
  over a point, `T` is the space of the complete flags of `V`, and `∏ y_i^i` is a class of the top
  degree.

The proof is by induction on `m`: over the projective bundle of `Q` the class `a x^{m-1}` is not
zero by the Leray–Hirsch theorem.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104.
-/

@[expose] public section

noncomputable section

open Module Topology
open scoped RealInnerProductSpace
open TopComb.Height TopComb.Height.DoubleCover
open TopComb.Postnikov (pull)

namespace TopComb.ProjectionBundle

/-! ### Line bundles -/

section Line

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E : ProjectionBundle X V}

omit [FiniteDimensional ℝ V] in
/-- Two unit vectors in a fibre of a line bundle are equal or opposite. -/
theorem HasRank.line_eq (h : E.HasRank 1) {z z' : E.Sph} (hz : z.pt = z'.pt) :
    E.line z = E.line z' := by
  refine E.line_eq_line_iff.2 ⟨hz, ?_⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨z'.vec, z'.vec_mem⟩ : E.fiber z'.pt)
    fun h0 => z'.vec_ne_zero (congrArg Subtype.val h0)).1 (h z'.pt) ⟨z.vec, hz ▸ z.vec_mem⟩
  have h1 : c • z'.vec = z.vec := congrArg Subtype.val hc
  have h2 := congrArg norm h1
  rw [norm_smul, z.norm_vec, z'.norm_vec, mul_one, Real.norm_eq_abs] at h2
  rcases eq_or_eq_neg_of_abs_eq h2 with rfl | rfl
  · exact Or.inl (by rw [← h1, one_smul])
  · exact Or.inr (by rw [← h1, neg_smul, one_smul])

omit [FiniteDimensional ℝ V] in
/-- **The section of a line bundle**: the projection of the projective bundle of a line bundle has
an inverse. -/
theorem HasRank.exists_section (h : E.HasRank 1) :
    ∃ s : C(X, E.Projective), ∀ x, E.toBase (s x) = x := by
  choose l hl using HasRank.toBase_surjective (r := 0) h
  refine ⟨⟨l, continuous_iff_continuousAt.2 fun x₀ => ?_⟩, hl⟩
  obtain ⟨z₀, hz₀⟩ := E.line_surjective (l x₀)
  have h0 : z₀.pt = x₀ := by rw [← E.toBase_line, hz₀, hl]
  let O : Set X := {x | E.pr x z₀.vec ≠ 0}
  have hc : Continuous fun x => E.pr x z₀.vec := E.pr.continuous.clm_apply continuous_const
  have hO : O ∈ 𝓝 x₀ := (isOpen_ne_fun hc continuous_const).mem_nhds (by
    change E.pr x₀ z₀.vec ≠ 0
    rw [← h0, E.mem_fiber.1 z₀.vec_mem]
    exact z₀.vec_ne_zero)
  let w : O → E.Sph := fun x => .of x.1 (‖E.pr x.1 z₀.vec‖⁻¹ • E.pr x.1 z₀.vec)
    ((E.fiber x.1).smul_mem _ (E.pr_mem _ _))
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 x.2)])
  have hw : Continuous w := Sph.continuous_iff.2 ⟨continuous_subtype_val,
    ((hc.comp continuous_subtype_val).norm.inv₀ fun x => norm_ne_zero_iff.2 x.2).smul
      (hc.comp continuous_subtype_val)⟩
  refine ContinuousOn.continuousAt (s := O) ?_ hO
  rw [continuousOn_iff_continuous_domRestrict]
  refine (E.line.continuous.comp hw).congr fun x => ?_
  obtain ⟨z, hz⟩ := E.line_surjective (l x.1)
  refine Eq.trans (h.line_eq ?_) hz
  rw [← E.toBase_line z, hz, hl]
  rfl

/-- A section pulls the class of the projective bundle back to the Stiefel–Whitney class. -/
theorem HasRank.pullRing_section (h : E.HasRank 1) (s : C(X, E.Projective))
    (hs : ∀ x, E.toBase (s x) = x) : pullRing s E.tautRing = cls 1 (h.sw 1) := by
  rw [tautRing, h.taut_eq_pull_sw_one, ← pullRing_cls, ← pullRing_comp,
    show E.toBase.comp s = .id X from ContinuousMap.ext hs, pullRing_id]

theorem HasRank.swPoly_line (h : E.HasRank 1) :
    h.swPoly = Polynomial.X + Polynomial.C (cls 1 (h.sw 1)) := by
  rw [HasRank.swPoly, Finset.sum_range_succ, Finset.sum_range_one, HasRank.sw_zero, cls_one,
    map_one, one_mul, Nat.sub_zero, pow_one, Nat.sub_self, pow_zero, mul_one]

theorem HasRank.swPoly_congr {E' : ProjectionBundle X V} {r r' : ℕ} (h : E.HasRank r)
    (h' : E'.HasRank r') (hE : E = E') (hr : r = r') : h.swPoly = h'.swPoly := by
  subst hE hr
  rfl

end Line

/-! ### Sums of orthogonal subbundles -/

section OrthSum

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type*}

/-- The members of a family of subbundles of the trivial bundle are mutually orthogonal. -/
def Orthogonal (L : ι → ProjectionBundle X V) : Prop :=
  ∀ i j, i ≠ j → ∀ x v, (L i).pr x ((L j).pr x v) = 0

theorem Orthogonal.comp {κ : Type*} {L : ι → ProjectionBundle X V} (h : Orthogonal L)
    (e : κ → ι) (he : Function.Injective e) : Orthogonal (L ∘ e) :=
  fun i j hij => h (e i) (e j) (he.ne hij)

/-- The sum of the members `L i`, `i ∈ S`, of a family of mutually orthogonal subbundles. -/
def orthSum (L : ι → ProjectionBundle X V) (h : Orthogonal L) (S : Finset ι) :
    ProjectionBundle X V where
  pr := ∑ i ∈ S, (L i).pr
  idem x v := by
    have h1 : ∀ w, (∑ i ∈ S, (L i).pr) x w = ∑ i ∈ S, (L i).pr x w := fun w => by
      rw [ContinuousMap.coe_sum, Finset.sum_apply, _root_.sum_apply]
    rw [h1, h1]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_sum, Finset.sum_eq_single i (fun j _ hj => h i j hj.symm x v) fun h0 => (h0 hi).elim,
      (L i).idem]
  symm x v w := by
    have h1 : ∀ w, (∑ i ∈ S, (L i).pr) x w = ∑ i ∈ S, (L i).pr x w := fun w => by
      rw [ContinuousMap.coe_sum, Finset.sum_apply, _root_.sum_apply]
    rw [h1, h1, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i _ => (L i).symm x v w

variable {L : ι → ProjectionBundle X V} (h : Orthogonal L)

theorem orthSum_pr (S : Finset ι) (x : X) (v : V) :
    (orthSum L h S).pr x v = ∑ i ∈ S, (L i).pr x v := by
  change (∑ i ∈ S, (L i).pr) x v = _
  rw [ContinuousMap.coe_sum, Finset.sum_apply, _root_.sum_apply]

theorem pr_orthSum (S : Finset ι) {i : ι} (hi : i ∈ S) (x : X) (v : V) :
    (L i).pr x ((orthSum L h S).pr x v) = (L i).pr x v := by
  rw [orthSum_pr, map_sum, Finset.sum_eq_single i (fun j _ hj => h i j hj.symm x v)
    fun h0 => (h0 hi).elim, (L i).idem]

theorem pr_orthSum_of_notMem (S : Finset ι) {i : ι} (hi : i ∉ S) (x : X) (v : V) :
    (L i).pr x ((orthSum L h S).pr x v) = 0 := by
  rw [orthSum_pr, map_sum]
  exact Finset.sum_eq_zero fun j hj => h i j (fun h0 => hi (h0 ▸ hj)) x v

theorem mem_fiber_orthSum {S : Finset ι} {x : X} {v : V} :
    v ∈ (orthSum L h S).fiber x ↔ ∑ i ∈ S, (L i).pr x v = v := by
  rw [mem_fiber, orthSum_pr]

theorem fiber_le_orthSum {S : Finset ι} {i : ι} (hi : i ∈ S) (x : X) :
    (L i).fiber x ≤ (orthSum L h S).fiber x := fun v hv => by
  have h1 := (L i).mem_fiber.1 hv
  rw [mem_fiber_orthSum, Finset.sum_eq_single i (fun j _ hj => ?_) fun h0 => (h0 hi).elim, h1]
  rw [← h1]
  exact h j i hj x v

theorem orthSum_mono {S S' : Finset ι} (hS : S ⊆ S') (x : X) :
    (orthSum L h S).fiber x ≤ (orthSum L h S').fiber x := fun v hv => by
  rw [← (mem_fiber_orthSum h).1 hv]
  exact Submodule.sum_mem _ fun i hi => fiber_le_orthSum h (hS hi) x ((L i).pr_mem x v)

variable [FiniteDimensional ℝ V] {y : ι → H X 1}
  (hL : ∀ i, ∃ hr : (L i).HasRank 1, hr.sw 1 = y i)

include hL in
/-- **The sum of orthogonal line bundles** `L i`, `i ∈ S`, with the classes `y i` has the rank `|S|`
and the polynomial `∏ (T + y i)` of Stiefel–Whitney classes. -/
theorem exists_swPoly_orthSum (S : Finset ι) : ∃ hr : (orthSum L h S).HasRank S.card,
    hr.swPoly = ∏ i ∈ S, (Polynomial.X + Polynomial.C (cls 1 (y i))) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (orthSum L h ∅).HasRank 0 := fun x => Submodule.finrank_eq_zero.2 (by
      refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
      rw [← (mem_fiber_orthSum h).1 hv, Finset.sum_empty])
    have h1 : h0.swPoly = 1 := by
      rw [HasRank.swPoly, Finset.sum_range_one, HasRank.sw_zero, cls_one, map_one, one_mul,
        Nat.sub_zero, pow_zero]
    refine ⟨h0, ?_⟩
    rw [Finset.prod_empty]
    exact h1
  | insert a S ha ih =>
    obtain ⟨hr, hp⟩ := ih
    obtain ⟨h1, hy⟩ := hL a
    have ho : ∀ x v, (L a).pr x ((orthSum L h S).pr x v) = 0 := pr_orthSum_of_notMem h S ha
    have hj : (orthSum L h S).join (L a) ho = orthSum L h (insert a S) := by
      refine ext_fiber fun x => Submodule.ext fun v => ?_
      rw [mem_fiber, mem_fiber, join_pr, orthSum_pr, orthSum_pr, Finset.sum_insert ha, add_comm]
    have hr' : (orthSum L h (insert a S)).HasRank (insert a S).card := by
      rw [← hj, Finset.card_insert_of_notMem ha]
      exact hr.join ho h1
    refine ⟨hr', ?_⟩
    have φ : FiberMap (.id X) ((orthSum L h S).sum (L a)) ((orthSum L h S).join (L a) ho) := by
      have h2 := diffSumMap (fiber_le_join ho)
      rwa [diff_join] at h2
    have h3 := (hr.sum h1).map_swPoly (hr.join ho h1) φ
    rw [show pullRing (ContinuousMap.id X) = RingHom.id _ from RingHom.ext pullRing_id,
      Polynomial.map_id, HasRank.swPoly_sum hr h1, hp, h1.swPoly_line, hy] at h3
    rw [hr'.swPoly_congr (hr.join ho h1) hj.symm (Finset.card_insert_of_notMem ha), h3,
      Finset.prod_insert ha, mul_comm]

include hL in
theorem hasRank_orthSum (S : Finset ι) : (orthSum L h S).HasRank S.card :=
  (exists_swPoly_orthSum h hL S).choose

include hL in
/-- The top class of the sum of orthogonal line bundles is the product of the classes. -/
theorem cls_sw_orthSum (S : Finset ι) {r : ℕ} {E : ProjectionBundle X V} (hr : E.HasRank r)
    (hE : E = orthSum L h S) (hS : r = S.card) : cls r (hr.sw r) = ∏ i ∈ S, cls 1 (y i) := by
  obtain ⟨h1, h2⟩ := exists_swPoly_orthSum h hL S
  have h3 := hr.coeff_swPoly (Nat.zero_le r)
  rw [Nat.sub_zero] at h3
  rw [← h3, hr.swPoly_congr h1 hE hS, h2, Polynomial.coeff_zero_prod]
  simp

omit [FiniteDimensional ℝ V] in
/-- If the lines span `V`, then the complement of a partial sum is the sum of the other lines. -/
theorem compl_orthSum [Fintype ι] [DecidableEq ι] (hs : ∀ x v, ∑ i, (L i).pr x v = v)
    (S : Finset ι) : (orthSum L h S).compl = orthSum L h Sᶜ :=
  ext_fiber fun x => Submodule.ext fun v => by
    have h1 : v - ∑ i ∈ S, (L i).pr x v = ∑ i ∈ Sᶜ, (L i).pr x v := by
      rw [sub_eq_iff_eq_add, Finset.sum_compl_add_sum, hs]
    rw [mem_fiber, mem_fiber, compl_pr, orthSum_pr, orthSum_pr, h1]

end OrthSum

/-! ### The splitting -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The product of a nonzero class of the base with the power `x^m` is not zero over the projective
bundle of a bundle of rank `m + 1`. -/
theorem HasRank.pullRing_mul_tautRing_pow_ne_zero {X : Type} [TopologicalSpace X]
    {Q : ProjectionBundle X V} {m : ℕ} (hQ : Q.HasRank (m + 1)) {a : HRing X} (ha : a ≠ 0) :
    pullRing Q.toBase a * Q.tautRing ^ m ≠ 0 := fun h0 => by
  have h1 := hQ.eq_zero_of_eval₂ (q := Polynomial.C a * Polynomial.X ^ m) (fun i hi => by
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]) (by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, h0])
  have h2 := congrArg (fun p => p.coeff m) h1
  simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Polynomial.coeff_zero] at h2
  exact ha h2

/-- **Splitting into orthogonal lines.** Let `Q` be a bundle of rank `m` over `X`, and let `a ≠ 0`
be a class of `X`. There are a space `T` with a map `f : T → X` and mutually orthogonal line bundles
`L₀, …, L_{m-1}` over `T` with sum `f^*Q` and with the classes `y_i` such that `f^*(a) ∏ y_i^i ≠ 0`.
-/
theorem HasRank.exists_lines {m : ℕ} {X : Type} [TopologicalSpace X] {Q : ProjectionBundle X V}
    (hQ : Q.HasRank m) {a : HRing X} (ha : a ≠ 0) :
    ∃ (T : Type) (_ : TopologicalSpace T) (f : C(T, X)) (L : Fin m → ProjectionBundle T V)
      (y : Fin m → H T 1), (∀ i, ∃ hr : (L i).HasRank 1, hr.sw 1 = y i) ∧ Orthogonal L ∧
        (∀ t v, ∑ i, (L i).pr t v = Q.pr (f t) v) ∧
        pullRing f a * ∏ i, cls 1 (y i) ^ (i : ℕ) ≠ 0 := by
  induction m generalizing X with
  | zero =>
    refine ⟨X, inferInstance, .id X, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun t v => ?_, ?_⟩
    · have h1 : Q.fiber t = ⊥ := Submodule.finrank_eq_zero.1 (hQ t)
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact ((Submodule.mem_bot ℝ).1 (h1 ▸ Q.pr_mem t v)).symm
    · rwa [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pullRing_id]
  | succ m ih =>
    obtain ⟨T, _, f, L, y, hL, ho, hs, hne⟩ :=
      ih hQ.tautCompl (hQ.pullRing_mul_tautRing_pow_ne_zero ha)
    let M := Q.tautLine.pullback f
    have hd : ∀ t v, Q.tautCompl.pr (f t) v = Q.pr (Q.toBase (f t)) v - M.pr t v := fun t v => rfl
    -- The lines of the complement are orthogonal to the tautological line.
    have h1 : ∀ i t v, M.pr t ((L i).pr t v) = 0 := fun i t v => by
      have h2 : Q.tautCompl.pr (f t) ((L i).pr t v) = (L i).pr t v := by
        rw [← hs, Finset.sum_eq_single i (fun j _ hj => ho j i hj t v)
          fun h0 => (h0 (Finset.mem_univ _)).elim, (L i).idem]
      have h3 : ∀ w, M.pr t (Q.tautCompl.pr (f t) w) = 0 := fun w => by
        refine ext_inner_right ℝ fun u => ?_
        have h4 : Q.pr (Q.toBase (f t)) (M.pr t u) = M.pr t u :=
          Q.mem_fiber.1 (Q.fiber_tautLine_le (f t) (Q.tautLine.pr_mem (f t) u))
        rw [M.symm, hd, inner_sub_left, Q.symm, h4, M.symm, M.idem, sub_self, inner_zero_left]
      rw [← h2]
      exact h3 _
    have h2 : ∀ i t v, (L i).pr t (M.pr t v) = 0 := fun i t v => ext_inner_right ℝ fun u => by
      rw [(L i).symm, M.symm, h1, inner_zero_right, inner_zero_left]
    let L' : Fin (m + 1) → ProjectionBundle T V := Fin.snoc L M
    let y' : Fin (m + 1) → H T 1 := Fin.snoc y (pull f R 1 Q.taut)
    have hL' : ∀ i, ∃ hr : (L' i).HasRank 1, hr.sw 1 = y' i := by
      refine Fin.lastCases ?_ fun i => ?_
      · simp only [L', y', Fin.snoc_last]
        refine ⟨Q.hasRank_tautLine.pullback f, ?_⟩
        rw [Q.hasRank_tautLine.sw_pullback f]
        exact congrArg _ (sw_lineBundle _ _ _ _)
      · simp only [L', y', Fin.snoc_castSucc]
        exact hL i
    have ho' : Orthogonal L' := by
      intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · exact fun h => (h rfl).elim
      · simp only [L', Fin.snoc_last, Fin.snoc_castSucc]
        exact fun _ => h1 j
      · simp only [L', Fin.snoc_last, Fin.snoc_castSucc]
        exact fun _ => h2 i
      · simp only [L', Fin.snoc_castSucc]
        exact fun hij => ho i j fun h => hij (congrArg _ h)
    refine ⟨T, inferInstance, Q.toBase.comp f, L', y', hL', ho', fun t v => ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [L', Fin.snoc_last, Fin.snoc_castSucc]
      rw [hs, hd, sub_add_cancel]
      rfl
    · rw [Fin.prod_univ_castSucc]
      simp only [y', Fin.snoc_last, Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last]
      rw [map_mul, map_pow] at hne
      intro h0
      refine hne (Eq.trans ?_ h0)
      rw [pullRing_comp, tautRing, pullRing_cls]
      ring

end TopComb.ProjectionBundle
