module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import TopComb.ConfigurationBundle.Basic
public import TopComb.WreathSquare.Bundle

/-!
# The bundle over the unions of two configurations

Let `A_s, B_s : ℝ^d → ℝ^d` be continuous families of injective maps with disjoint images. They give
the map `S × F(ℝ^d, n)/𝔖_n × F(ℝ^d, n')/𝔖_{n'} → F(ℝ^d, n + n')/𝔖_{n+n'}`,
`(s, {pᵢ}, {qⱼ}) ↦ {A_s pᵢ} ∪ {B_s qⱼ}` (`Configuration.pairMap`). The pullback of `ξ_{ℝ^d,n+n'}`
is the external sum of `ξ_{ℝ^d,n}` and `ξ_{ℝ^d,n'}` (`Configuration.pairFiberMap`).

An example is given by the embeddings `x ↦ ±s + σ(x)/2` for a unit vector `s`, where `σ` is a
homeomorphism of `ℝ^d` with the open unit ball (`Configuration.nearMap`).

The map is an analogue of the structure map of the little cubes operad; see Section 2 of P. V. M.
Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module Topology
open TopComb.RegularMaps TopComb.ProjectionBundle
open TopComb.Geometry (Vec Conf UnorderedEuclidean)

namespace TopComb.Configuration

/-! ### Unions of two configurations -/

section Pair

variable {d n n' : ℕ} {S : Type} [TopologicalSpace S] (A B : C(S × Vec d, Vec d))
  (hA : ∀ s, Function.Injective fun x ↦ A (s, x)) (hB : ∀ s, Function.Injective fun x ↦ B (s, x))
  (hAB : ∀ s x y, A (s, x) ≠ B (s, y))

/-- The configuration `(A_s p₁, …, A_s p_n, B_s q₁, …, B_s q_{n'})`. -/
def appendConf : C(S × (Conf d n × Conf d n'), Conf d (n + n')) where
  toFun z := ⟨Fin.append (fun i ↦ A (z.1, z.2.1.1 i)) (fun j ↦ B (z.1, z.2.2.1 j)),
    Fin.append_injective_iff.2 ⟨(hA z.1).comp z.2.1.2, (hB z.1).comp z.2.2.2, fun _ _ ↦ hAB _ _ _⟩⟩
  continuous_toFun := by
    refine (continuous_pi fun i ↦ ?_).subtype_mk _
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact A.continuous.comp (continuous_fst.prodMk ((continuous_apply i).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))
    | right j =>
      simp only [Fin.append_right]
      exact B.continuous.comp (continuous_fst.prodMk ((continuous_apply j).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))

theorem appendConf_castAdd (s : S) (p : Conf d n) (q : Conf d n') (i : Fin n) :
    (appendConf A B hA hB hAB (s, p, q)).1 (Fin.castAdd n' i) = A (s, p.1 i) :=
  Fin.append_left (fun i ↦ A (s, p.1 i)) (fun j ↦ B (s, q.1 j)) i

theorem appendConf_natAdd (s : S) (p : Conf d n) (q : Conf d n') (j : Fin n') :
    (appendConf A B hA hB hAB (s, p, q)).1 (Fin.natAdd n j) = B (s, q.1 j) :=
  Fin.append_right (fun i ↦ A (s, p.1 i)) (fun j ↦ B (s, q.1 j)) j

variable (S d n n') in
/-- The projection `S × (F(ℝ^d, n) × F(ℝ^d, n')) → S × (F(ℝ^d, n)/𝔖_n × F(ℝ^d, n')/𝔖_{n'})`. -/
def pairProj :
    C(S × (Conf d n × Conf d n'), S × (UnorderedEuclidean d n × UnorderedEuclidean d n')) :=
  (ContinuousMap.id S).prodMap ((proj d n).prodMap (proj d n'))

theorem isOpenQuotientMap_pairProj : IsOpenQuotientMap (pairProj d n n' S) :=
  IsOpenQuotientMap.id.prodMap
    ((isOpenQuotientMap_proj d n).prodMap (isOpenQuotientMap_proj d n'))

theorem factorsThrough_appendConf : Function.FactorsThrough
    ((proj d (n + n')).comp (appendConf A B hA hB hAB)) (pairProj d n n' S) :=
    fun ⟨s, p, q⟩ ⟨s', p', q'⟩ h ↦ by
  obtain rfl : s = s' := congrArg Prod.fst h
  obtain ⟨σ, hσ⟩ := proj_eq_iff.1 (congrArg (fun z ↦ z.2.1) h)
  obtain ⟨τ, hτ⟩ := proj_eq_iff.1 (congrArg (fun z ↦ z.2.2) h)
  refine proj_eq_iff.2 ⟨finSumFinEquiv.permCongr (Equiv.sumCongr σ τ), fun i ↦ ?_⟩
  induction i using Fin.addCases with
  | left i =>
    simp only [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
      Sum.map_inl, finSumFinEquiv_apply_left]
    rw [appendConf_castAdd, appendConf_castAdd, hσ]
  | right j =>
    simp only [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
      Sum.map_inr, finSumFinEquiv_apply_right]
    rw [appendConf_natAdd, appendConf_natAdd, hτ]

/-- The map `(s, {pᵢ}, {qⱼ}) ↦ {A_s pᵢ} ∪ {B_s qⱼ}`. -/
def pairMap : C(S × (UnorderedEuclidean d n × UnorderedEuclidean d n'),
    UnorderedEuclidean d (n + n')) :=
  isOpenQuotientMap_pairProj.isQuotientMap.lift _ (factorsThrough_appendConf A B hA hB hAB)

theorem pairMap_proj (s : S) (p : Conf d n) (q : Conf d n') :
    pairMap A B hA hB hAB (s, proj d n p, proj d n' q) =
      proj d (n + n') (appendConf A B hA hB hAB (s, p, q)) :=
  DFunLike.congr_fun (isOpenQuotientMap_pairProj.isQuotientMap.lift_comp _
    (factorsThrough_appendConf A B hA hB hAB)) (s, p, q)

variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {g : Vec d → W} (hg : IsRegular n g) {g' : Vec d → W'} (hg' : IsRegular n' g')
  {g'' : Vec d → W''} (hg'' : IsRegular (n + n') g'')

/-- The family of maps `x ↦ g''(A_s x)`. -/
def compFamily : C(S × Vec d, W'') := (⟨g'', hg''.1⟩ : C(Vec d, W'')).comp A

/-- The linear maps `(∑ vᵢ g(pᵢ), ∑ wⱼ g'(qⱼ)) ↦ ∑ vᵢ g''(A_s pᵢ) + ∑ wⱼ g''(B_s qⱼ)`. -/
def pairOperator : C(S × (UnorderedEuclidean d n × UnorderedEuclidean d n'),
    WithLp 2 (W × W') →L[ℝ] W'') where
  toFun z := (evalMap hg (compFamily A hg'') (z.1, z.2.1)).comp (WithLp.fstL 2 ℝ W W') +
    (evalMap hg' (compFamily B hg'') (z.1, z.2.2)).comp (WithLp.sndL 2 ℝ W W')
  continuous_toFun := by
    refine .add (.clm_comp ((evalMap hg _).continuous.comp ?_) continuous_const)
      (.clm_comp ((evalMap hg' _).continuous.comp ?_) continuous_const) <;> fun_prop

omit [FiniteDimensional ℝ W''] in
theorem pairOperator_apply (s : S) (x : UnorderedEuclidean d n) (y : UnorderedEuclidean d n')
    (w : WithLp 2 (W × W')) : pairOperator A B hg hg' hg'' (s, x, y) w =
      evalMap hg (compFamily A hg'') (s, x) w.fst + evalMap hg' (compFamily B hg'') (s, y) w.snd :=
  rfl

omit [FiniteDimensional ℝ W''] in
theorem pairOperator_regularOp (s : S) (p : Conf d n) (q : Conf d n')
    (v : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n')) :
    pairOperator A B hg hg' hg'' (s, proj d n p, proj d n' q)
        (WithLp.toLp 2 (regularOp hg p v, regularOp hg' q w)) =
      regularOp hg'' (appendConf A B hA hB hAB (s, p, q)) (WithLp.toLp 2 (Fin.append v w)) := by
  rw [pairOperator_apply]
  change evalMap hg _ _ (regularOp hg p v) + evalMap hg' _ _ (regularOp hg' q w) = _
  rw [evalMap_regularOp, evalMap_regularOp, regularOp_apply, Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
  · rw [appendConf_castAdd]
    exact congrArg (· • g'' (A (s, p.1 i))) (Fin.append_left v w i).symm
  · rw [appendConf_natAdd]
    exact congrArg (· • g'' (B (s, q.1 j))) (Fin.append_right v w j).symm

theorem exists_of_mem_fiber_prodSum {p : Conf d n} {q : Conf d n'} {w : WithLp 2 (W × W')}
    (hw : w ∈ ((regularBundle hg).prodSum (regularBundle hg')).fiber (proj d n p, proj d n' q)) :
    ∃ v v', w = WithLp.toLp 2 (regularOp hg p v, regularOp hg' q v') := by
  have h := mem_fiber_prodSum.1 hw
  have h1 : w.fst ∈ (regularBundle hg).fiber (proj d n p) := h.1
  have h2 : w.snd ∈ (regularBundle hg').fiber (proj d n' q) := h.2
  rw [fiber_regularBundle] at h1 h2
  obtain ⟨v, hv⟩ := h1
  obtain ⟨v', hv'⟩ := h2
  exact ⟨v, v', WithLp.ofLp_injective 2 (Prod.ext hv.symm hv'.symm)⟩

theorem pairOperator_mem (s : S) (p : Conf d n) (q : Conf d n') {w : WithLp 2 (W × W')}
    (hw : w ∈ ((regularBundle hg).prodSum (regularBundle hg')).fiber (proj d n p, proj d n' q)) :
    pairOperator A B hg hg' hg'' (s, proj d n p, proj d n' q) w ∈
      (regularBundle hg'').fiber (pairMap A B hA hB hAB (s, proj d n p, proj d n' q)) := by
  obtain ⟨v, v', rfl⟩ := exists_of_mem_fiber_prodSum hg hg' hw
  rw [pairMap_proj, fiber_regularBundle, pairOperator_regularOp A B hA hB hAB]
  exact ⟨_, rfl⟩

omit [FiniteDimensional ℝ W''] in
include hA hB hAB in
theorem pairOperator_injOn (s : S) (p : Conf d n) (q : Conf d n') {w : WithLp 2 (W × W')}
    (hw : w ∈ ((regularBundle hg).prodSum (regularBundle hg')).fiber (proj d n p, proj d n' q))
    (h0 : pairOperator A B hg hg' hg'' (s, proj d n p, proj d n' q) w = 0) : w = 0 := by
  obtain ⟨v, v', rfl⟩ := exists_of_mem_fiber_prodSum hg hg' hw
  rw [pairOperator_regularOp A B hA hB hAB] at h0
  have h4 := (injective_iff_map_eq_zero _).1 (regularOp_injective hg'' _) _ h0
  have h5 (i) : Fin.append v v' i = 0 := congrArg (fun u : EuclideanSpace ℝ _ ↦ u i) h4
  have h6 : v = 0 := PiLp.ext fun i ↦ (Fin.append_left _ _ i).symm.trans (h5 _)
  have h7 : v' = 0 := PiLp.ext fun i ↦ (Fin.append_right _ _ i).symm.trans (h5 _)
  rw [h6, h7, map_zero, map_zero]
  rfl

/-- **The bundle over the unions of two configurations.** The map of the external sum of the bundles
over `F(ℝ^d, n)/𝔖_n` and `F(ℝ^d, n')/𝔖_{n'}` to the bundle over `F(ℝ^d, n + n')/𝔖_{n+n'}`, over the
map `(s, {pᵢ}, {qⱼ}) ↦ {A_s pᵢ} ∪ {B_s qⱼ}`. -/
def pairFiberMap : FiberMap (pairMap (n := n) (n' := n') A B hA hB hAB)
    (((regularBundle hg).prodSum (regularBundle hg')).pullback .snd) (regularBundle hg'') where
  op := pairOperator A B hg hg' hg''
  mem z w hw := by
    obtain ⟨⟨s, p, q⟩, rfl⟩ := isOpenQuotientMap_pairProj.surjective z
    rw [fiber_pullback] at hw
    exact pairOperator_mem A B hA hB hAB hg hg' hg'' s p q hw
  inj z w hw h0 := by
    obtain ⟨⟨s, p, q⟩, rfl⟩ := isOpenQuotientMap_pairProj.surjective z
    rw [fiber_pullback] at hw
    exact pairOperator_injOn A B hA hB hAB hg hg' hg'' s p q hw h0

end Pair

/-! ### The embeddings `x ↦ ±s + σ(x)/2` -/

section Embeddings

variable {d : ℕ}

variable (d) in
/-- The homeomorphism `σ` of `ℝ^d` with the open unit ball, as a map `ℝ^d → ℝ^d`. -/
def ballMap : C(Vec d, Vec d) :=
  ⟨fun x ↦ (Homeomorph.unitBall x : Metric.ball (0 : Vec d) 1),
    continuous_subtype_val.comp Homeomorph.unitBall.continuous⟩

theorem ballMap_injective : Function.Injective (ballMap d) := fun _ _ h ↦
  Homeomorph.unitBall.injective (Subtype.ext h)

theorem norm_ballMap_lt (x : Vec d) : ‖ballMap d x‖ < 1 :=
  mem_ball_zero_iff.1 (Homeomorph.unitBall x : Metric.ball (0 : Vec d) 1).2

variable (d) in
/-- The map `(s, x) ↦ s + σ(x)/2`, where `σ` is the homeomorphism of `ℝ^d` with the open unit
ball. -/
def nearMap : C(Vec d × Vec d, Vec d) :=
  ⟨fun z ↦ z.1 + (2 : ℝ)⁻¹ • ballMap d z.2, by fun_prop⟩

theorem nearMap_apply (s x : Vec d) : nearMap d (s, x) = s + (2 : ℝ)⁻¹ • ballMap d x := rfl

theorem nearMap_injective (s : Vec d) : Function.Injective fun x ↦ nearMap d (s, x) :=
    fun x y h ↦ by
  simp only [nearMap_apply] at h
  exact ballMap_injective (smul_right_injective _ (inv_ne_zero (two_ne_zero (α := ℝ)))
    (add_left_cancel h))

/-- The images of the embeddings for `s` and `-s` are disjoint, if `s` is a unit vector. -/
theorem nearMap_ne {s : Vec d} (hs : ‖s‖ = 1) (x y : Vec d) :
    nearMap d (s, x) ≠ nearMap d (-s, y) := fun h ↦ by
  have hx := norm_ballMap_lt x
  have hy := norm_ballMap_lt y
  have h1 : (2 : ℝ) • s = (2 : ℝ)⁻¹ • (ballMap d y - ballMap d x) := by
    rw [nearMap_apply, nearMap_apply] at h
    rw [smul_sub, two_smul, ← sub_eq_zero]
    rw [← sub_eq_zero] at h
    exact Eq.trans (by abel) h
  have h2 := congrArg norm h1
  rw [norm_smul, norm_smul, hs, Real.norm_ofNat, norm_inv, Real.norm_ofNat] at h2
  have h3 := norm_sub_le (ballMap d y) (ballMap d x)
  linarith

end Embeddings

end TopComb.Configuration
