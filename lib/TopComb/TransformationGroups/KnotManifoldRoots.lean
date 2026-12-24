module

public import TopComb.TransformationGroups.KnotManifoldComplement
public import TopComb.TransformationGroups.SigmaSpaceFixed
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The double covering of a manifold branched along the zeros of a function

For a continuous function `w : Z → ℂ` let `SquareRoot w = {(z, ζ) | ζ² = w(z)}`, with the projection
to `Z`: a two-sheeted covering off the zeros of `w`, with one point over each zero. For the
off-diagonal entry `w` of the Gram family of an `O(n)`-space over the ball this is the double
covering of the sphere branched along the knot, used in Theorem V.11.5 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 291.

* `TopComb.SquareRoot.homeomorph`: `SquareRoot w` is the space `P(w, ℝ)` of pairs of parallel
  vectors of `ℝ`.
* `TopComb.SquareRoot.isLocallyEuclideanAt`: `SquareRoot w` is locally Euclidean of dimension `d` at
  a point over `z` if `Z` is at `z` and `w(z) ≠ 0`.
* `TopComb.isLocallyEuclidean_roots`: `P(w, ℝ)` is locally Euclidean if there is a linear chart at
  every point of the knot.
* `TopComb.KnotChart.isOpenCell_roots`: over the range of a linear chart around a point of the knot,
  `P(w, ℝ)` is an open `(k + 2)`-cell.
-/

@[expose] public section

noncomputable section

open Set Function Topology MulAction Matrix Module TauCeti TopComb.Cech Metric

namespace TopComb

open AlexanderDuality

/-! ### Square roots of a function -/

/-- **The space of square roots of a function** `w : Z → ℂ`: the pairs `(z, ζ)` with
`ζ² = w(z)`. -/
def SquareRoot {Z : Type} [TopologicalSpace Z] (w : C(Z, ℂ)) : Type :=
  {p : Z × ℂ // p.2 ^ 2 = w p.1}

namespace SquareRoot

variable {Z : Type} [TopologicalSpace Z] {w : C(Z, ℂ)}

instance : TopologicalSpace (SquareRoot w) := inferInstanceAs (TopologicalSpace (Subtype _))

instance [T2Space Z] : T2Space (SquareRoot w) := inferInstanceAs (T2Space (Subtype _))

/-- The projection to `Z`. -/
def proj (p : SquareRoot w) : Z := p.1.1

/-- The square root. -/
def root (p : SquareRoot w) : ℂ := p.1.2

theorem root_sq (p : SquareRoot w) : root p ^ 2 = w (proj p) := p.2

theorem continuous_proj : Continuous (proj (w := w)) := continuous_fst.comp continuous_subtype_val

theorem continuous_root : Continuous (root (w := w)) := continuous_snd.comp continuous_subtype_val

theorem ext {p q : SquareRoot w} (h₁ : proj p = proj q) (h₂ : root p = root q) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- **`SquareRoot w ≅ P(w, ℝ)`**: a square root `a + ib` of `w(z)` is a pair `(a, b)` of real
numbers with `a² + b² = |w(z)|`, `a² - b² = Re w(z)` and `2ab = Im w(z)`. -/
def homeomorph : ParallelPairs w ℝ ≃ₜ SquareRoot w where
  toFun p := ⟨(p.1.1, ⟨p.1.2.1, p.1.2.2⟩), by
    obtain ⟨-, h₂, h₃⟩ := p.2
    simp only [Real.norm_eq_abs, sq_abs] at h₂ h₃
    refine Complex.ext ?_ ?_
    · rw [pow_two, Complex.mul_re, ← h₂]
      ring
    · rw [pow_two, Complex.mul_im, ← h₃]
      ring⟩
  invFun p := ⟨(p.1.1, p.1.2.re, p.1.2.im), by
    have h := p.2
    have h₁ : ‖p.1.2‖ ^ 2 = ‖w p.1.1‖ := by rw [← norm_pow, h]
    rw [Complex.sq_norm, Complex.normSq_apply] at h₁
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> simp only [Real.norm_eq_abs, sq_abs]
    · rw [← h₁]
      ring
    · refine Eq.trans ?_ (congrArg Complex.re h)
      rw [pow_two p.1.2, Complex.mul_re]
      ring
    · refine Eq.trans ?_ (congrArg Complex.im h)
      rw [pow_two p.1.2, Complex.mul_im]
      ring⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have hv : Continuous (Subtype.val : ParallelPairs w ℝ → Z × ℝ × ℝ) := continuous_subtype_val
    refine Continuous.subtype_mk ((continuous_fst.comp hv).prodMk ?_) _
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.comp hv)
  continuous_invFun := by
    have h := continuous_root (w := w)
    exact Continuous.subtype_mk (continuous_proj.prodMk
      ((Complex.continuous_re.comp h).prodMk (Complex.continuous_im.comp h))) _

instance [CompactSpace Z] : CompactSpace (SquareRoot w) := homeomorph.compactSpace

theorem re_sqrt_pos {x : ℂ} (hx : x ∈ Complex.slitPlane) : 0 < (x ^ (2⁻¹ : ℂ)).re := by
  rw [Complex.cpow_inv_two_re]
  refine Real.sqrt_pos.2 (half_pos ?_)
  rcases Complex.mem_slitPlane_iff.1 hx with h | h
  · exact add_pos_of_nonneg_of_pos (norm_nonneg _) h
  · linarith [neg_le_abs x.re, Complex.abs_re_lt_norm.2 h]

theorem sq_mem_slitPlane {t : ℂ} (ht : 0 < t.re) : t ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, pow_two, Complex.mul_re, Complex.mul_im]
  by_cases h : t.im = 0
  · left
    rw [h]
    nlinarith
  · right
    intro h'
    have : t.re * t.im = 0 := by linarith
    exact (mul_ne_zero ht.ne' h) this

/-- **`SquareRoot w` is locally Euclidean off the zeros of `w`**, if `Z` is. -/
theorem isLocallyEuclideanAt {d : ℕ} {p : SquareRoot w} (hp : w (proj p) ≠ 0)
    (hZ : IsLocallyEuclideanAt (proj p) d) : IsLocallyEuclideanAt p d := by
  have hr : root p ≠ 0 := fun h => hp (by rw [← root_sq, h, zero_pow two_ne_zero])
  let O : Set Z := {z | w z / root p ^ 2 ∈ Complex.slitPlane}
  have hO : IsOpen O := Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hroot (z : Z) :
      (root p * (w z / root p ^ 2) ^ (2⁻¹ : ℂ)) ^ 2 = w z := by
    have h := Complex.cpow_nat_inv_pow (w z / root p ^ 2) two_ne_zero
    rw [Nat.cast_ofNat] at h
    rw [mul_pow, h, mul_div_cancel₀ _ (pow_ne_zero 2 hr)]
  let s : O → SquareRoot w := fun z => ⟨(z.1, root p * (w z / root p ^ 2) ^ (2⁻¹ : ℂ)), hroot z⟩
  have hs : Continuous s := by
    refine Continuous.subtype_mk (continuous_subtype_val.prodMk (continuous_const.mul ?_)) _
    refine continuous_iff_continuousAt.2 fun z => ?_
    exact ContinuousAt.cpow (by fun_prop) continuousAt_const z.2
  have hse : IsEmbedding s := .of_comp hs continuous_proj .subtypeVal
  have hrange : range s = {q | 0 < (root q / root p).re} := by
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      change 0 < (root p * _ / root p).re
      rw [mul_div_cancel_left₀ _ hr]
      exact re_sqrt_pos z.2
    · intro hq
      have h₁ : w (proj q) / root p ^ 2 = (root q / root p) ^ 2 := by rw [← root_sq, div_pow]
      refine ⟨⟨proj q, ?_⟩, ext rfl ?_⟩
      · change _ ∈ Complex.slitPlane
        rw [h₁]
        exact sq_mem_slitPlane hq
      · change root p * (w (proj q) / root p ^ 2) ^ (2⁻¹ : ℂ) = root q
        rw [h₁, Complex.sq_cpow_two_inv hq, mul_div_cancel₀ _ hr]
  have hso : IsOpenEmbedding s := ⟨hse, by
    rw [hrange]
    have := continuous_root (w := w)
    exact isOpen_lt continuous_const (Complex.continuous_re.comp (by fun_prop))⟩
  have hpO : p ∈ range s := by
    rw [hrange]
    change 0 < (root p / root p).re
    rw [div_self hr]
    exact one_pos
  obtain ⟨z, hz⟩ := hpO
  have hz' : (z : Z) = proj p := congrArg proj hz
  rw [← hz'] at hZ
  exact hz ▸ (IsLocallyEuclideanAt.of_map hO.isOpenEmbedding_subtypeVal hZ).map hso

end SquareRoot

/-! ### The charts at the points of the knot -/

namespace KnotChart

variable {n : ℕ} (hn : 2 ≤ n) {X : Type} [TopologicalSpace X]
  {S : C(X, gramCone)} {B A : Set X} {k : ℕ} (φ : KnotChart n S B A k)

/-- The vector `(a, 0, …, 0)` of `ℝⁿ`. -/
def axis (a : ℝ) : EuclideanSpace ℝ (Fin n) := a • sigmaE0 hn

/-- The first coordinate. -/
def coord (v : EuclideanSpace ℝ (Fin n)) : ℝ := v ⟨0, by omega⟩

theorem coord_axis (a : ℝ) : coord hn (axis hn a) = a := by
  simp [coord, axis]

theorem continuous_coord : Continuous (coord hn) := by
  unfold coord
  fun_prop

theorem norm_axis (a : ℝ) : ‖axis hn a‖ = ‖a‖ := by
  simp [axis, norm_smul]

theorem continuous_axis : Continuous (axis hn) := continuous_id.smul continuous_const

/-- **The vectors `(a, 0, …, 0)` are the vectors fixed by `O(n - 1)`.** -/
theorem forall_smul_eq_iff_axis (v : EuclideanSpace ℝ (Fin n)) :
    (∀ g ∈ orthogonalStabilizer n 1, g • v = v) ↔ axis hn (coord hn v) = v := by
  rw [forall_smul_eq_iff]
  constructor
  · intro h
    ext i
    by_cases hi : i = ⟨0, by omega⟩
    · rw [hi]
      exact coord_axis hn _
    · rw [h i (Nat.one_le_iff_ne_zero.2 fun h => hi (Fin.ext h))]
      simp [axis, hi]
  · intro h i hi
    have hi' : i ≠ ⟨0, by omega⟩ := fun h => by
      rw [h] at hi
      exact absurd hi (Nat.not_succ_le_zero 0)
    rw [← h]
    simp [axis, hi']

/-- The pair `((a, 0, …, 0), (b, 0, …, 0))`. -/
def axisPair (x : ℝ × ℝ) : FramePair n := (axis hn x.1, axis hn x.2)

theorem isEmbedding_axisPair : IsEmbedding (axisPair hn) := by
  refine .of_comp (g := fun F : FramePair n => (coord hn F.1, coord hn F.2)) ?_ ?_ ?_
  · exact ((continuous_axis hn).comp continuous_fst).prodMk
      ((continuous_axis hn).comp continuous_snd)
  · exact ((continuous_coord hn).comp continuous_fst).prodMk
      ((continuous_coord hn).comp continuous_snd)
  · convert (IsEmbedding.id : IsEmbedding (id : ℝ × ℝ → ℝ × ℝ)) using 1
    exact funext fun x => Prod.ext (coord_axis hn _) (coord_axis hn _)

/-- Pairs of multiples of one vector have a Gram matrix `(r, w)` with `|w| = r`. -/
theorem norm_pairGram_axisPair (x : ℝ × ℝ) :
    ‖(pairGram (axisPair hn x)).2‖ = (pairGram (axisPair hn x)).1 := by
  have h : pairGram (axisPair hn x) =
      (x.1 ^ 2 + x.2 ^ 2, ⟨x.1 ^ 2 - x.2 ^ 2, 2 * (x.1 * x.2)⟩) := by
    rw [pairGram, axisPair, norm_axis, norm_axis, axis, axis, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp
  rw [h]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [Complex.sq_norm, Complex.normSq_mk]
  ring

theorem mem_range_axisPair_iff (F : FramePair n) :
    F ∈ range (axisPair hn) ↔
      orthogonalStabilizer n 1 ≤ stabilizer (orthogonalGroup (Fin n) ℝ) F := by
  have h : orthogonalStabilizer n 1 ≤ stabilizer (orthogonalGroup (Fin n) ℝ) F ↔
      (∀ g ∈ orthogonalStabilizer n 1, g • F.1 = F.1) ∧
        ∀ g ∈ orthogonalStabilizer n 1, g • F.2 = F.2 :=
    ⟨fun h => ⟨fun g hg => congrArg Prod.fst (mem_stabilizer_iff.1 (h hg)),
      fun g hg => congrArg Prod.snd (mem_stabilizer_iff.1 (h hg))⟩,
      fun h g hg => mem_stabilizer_iff.2 (Prod.ext (h.1 g hg) (h.2 g hg))⟩
  rw [h, forall_smul_eq_iff_axis hn, forall_smul_eq_iff_axis hn]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨congrArg _ (coord_axis hn _), congrArg _ (coord_axis hn _)⟩
  · exact fun h => ⟨(coord hn F.1, coord hn F.2), Prod.ext h.1 h.2⟩

variable (hbd : ∀ y ∈ B, ‖(S y).1.2‖ = (S y).1.1)

/-- **The pairs of real numbers in `W(S)`**: `(b, (a, a')) ↦ (b, (a, 0, …, 0), (a', 0, …, 0))`. -/
def axisMap (p : ParallelPairs (GramSpace.offDiag S B) ℝ) : GramSpace hn S :=
  ((GramSpace.boundaryHomeomorph (hn := hn) hbd).symm ⟨(p.1.1, axisPair hn p.1.2), by
    have h := p.2
    change ‖axis hn _‖ ^ 2 + ‖axis hn _‖ ^ 2 = _ ∧ ‖axis hn _‖ ^ 2 - ‖axis hn _‖ ^ 2 = _ ∧
      ‖axis hn _ + axis hn _‖ ^ 2 - ‖axis hn _‖ ^ 2 - ‖axis hn _‖ ^ 2 = _
    have ha : axis hn p.1.2.1 + axis hn p.1.2.2 = axis hn (p.1.2.1 + p.1.2.2) :=
      (add_smul _ _ _).symm
    rw [ha, norm_axis, norm_axis, norm_axis]
    exact h⟩).1

theorem isEmbedding_axisMap : IsEmbedding (axisMap hn hbd) := by
  have hv : Continuous (Subtype.val :
      ParallelPairs (GramSpace.offDiag S B) ℝ → _) := continuous_subtype_val
  have hc : Continuous (axisMap hn hbd) := by
    refine continuous_subtype_val.comp
      ((GramSpace.boundaryHomeomorph (hn := hn) hbd).symm.continuous.comp
        (Continuous.subtype_mk ?_ _))
    exact (continuous_fst.comp hv).prodMk
      ((isEmbedding_axisPair hn).continuous.comp (continuous_snd.comp hv))
  refine .of_comp (g := fun q => (Pullback.fst _ q, (coord hn (Pullback.snd _ q).1,
    coord hn (Pullback.snd _ q).2))) hc ?_ ?_
  · have h₂ := (Pullback.snd (gramOrbitMap hn S)).continuous
    exact (Pullback.fst _).continuous.prodMk
      (((continuous_coord hn).comp (continuous_fst.comp h₂)).prodMk
        ((continuous_coord hn).comp (continuous_snd.comp h₂)))
  · have h : IsEmbedding fun p : ParallelPairs (GramSpace.offDiag S B) ℝ => ((p.1.1 : X), p.1.2) :=
      (IsEmbedding.subtypeVal.prodMap .id).comp .subtypeVal
    convert h using 1
    exact funext fun x => Prod.ext rfl (Prod.ext (coord_axis hn _) (coord_axis hn _))

theorem range_axisMap : range (axisMap hn hbd) =
    {q | Pullback.fst _ q ∈ B ∧ Pullback.snd _ q ∈ range (axisPair hn)} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1.1.2, p.1.2, rfl⟩
  · rintro ⟨hq, x, hx⟩
    have h := (GramSpace.boundaryHomeomorph (hn := hn) hbd ⟨q, hq⟩).2
    change ‖(Pullback.snd _ q).1‖ ^ 2 + ‖(Pullback.snd _ q).2‖ ^ 2 = _ ∧
      ‖(Pullback.snd _ q).1‖ ^ 2 - ‖(Pullback.snd _ q).2‖ ^ 2 = _ ∧
      ‖(Pullback.snd _ q).1 + (Pullback.snd _ q).2‖ ^ 2 - ‖(Pullback.snd _ q).1‖ ^ 2 -
        ‖(Pullback.snd _ q).2‖ ^ 2 = _ at h
    have ha : axis hn x.1 + axis hn x.2 = axis hn (x.1 + x.2) := (add_smul _ _ _).symm
    rw [← hx, axisPair, ha, norm_axis, norm_axis, norm_axis] at h
    exact ⟨⟨(⟨_, hq⟩, x), h⟩, Pullback.ext rfl hx⟩

/-- **Cells in a subspace**: let `ι : N → W` be an embedding and `t : E → W` an open embedding. If
`t⁻¹(ι(N))` is the image of a vector space under an embedding, `ι⁻¹(t(E))` is an open cell. -/
theorem isOpenCell_preimage_range {E E' N W : Type*} [TopologicalSpace E] [TopologicalSpace N]
    [TopologicalSpace W] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {ι : N → W} (hι : IsEmbedding ι) {t : E → W} (ht : IsOpenEmbedding t) {α : E' → E}
    (hα : IsEmbedding α) (hr : range α = t ⁻¹' range ι) {d : ℕ} (hd : finrank ℝ E' = d) :
    IsOpenCell d (ι ⁻¹' range t) := by
  have hmem (x : E') : t (α x) ∈ range ι := hr.le ⟨x, rfl⟩
  let g : E' → N := fun x => hι.toHomeomorph.symm ⟨t (α x), hmem x⟩
  have hg (x : E') : ι (g x) = t (α x) :=
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨t (α x), hmem x⟩)
  have hge : IsEmbedding g := hι.toHomeomorph.symm.isEmbedding.comp
    (.of_comp ((ht.continuous.comp hα.continuous).subtype_mk _) continuous_subtype_val
      (ht.isEmbedding.comp hα))
  have hgr : range g = ι ⁻¹' range t := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨α x, (hg x).symm⟩
    · rintro ⟨e, he⟩
      obtain ⟨x, rfl⟩ : e ∈ range α := hr.ge ⟨y, he.symm⟩
      exact ⟨x, hι.injective ((hg x).trans he)⟩
  rw [← hgr]
  exact isOpenCell_range_of_finrank hd
    ⟨hge, hgr ▸ ht.isOpen_range.preimage hι.continuous⟩

include hn in
/-- **The branched double covering over a linear chart** is an open `(k + 2)`-cell. -/
theorem isOpenCell_roots [T2Space X] (h : IsGramFamily B A S) :
    IsOpenCell (k + 2) {p : ParallelPairs (GramSpace.offDiag S B) ℝ |
      ((ParallelPairs.base _ _ p : B) : X) ∈ range φ.j} := by
  have hbd : ∀ y ∈ B, ‖(S y).1.2‖ = (S y).1.1 := fun y hy => h.boundary y hy
  have hc := isOpenCell_preimage_range (isEmbedding_axisMap hn hbd) (φ.isOpenEmbedding_total hn h)
    (α := Prod.map id (axisPair hn)) (IsEmbedding.id.prodMap (isEmbedding_axisPair hn))
    (d := k + 2) ?_ (by
      rw [finrank_prod, finrank_prod, finrank_euclideanSpace_fin, finrank_self])
  · rw [φ.range_total hn] at hc
    exact hc
  · rw [range_axisMap]
    ext ⟨u, F⟩
    have e : φ.total hn (u, F) ∈ {q | Pullback.fst _ q ∈ B ∧
        Pullback.snd _ q ∈ range (axisPair hn)} ↔
        φ.j (u, gram F) ∈ B ∧ φ.μ (u, F) ∈ range (axisPair hn) := Iff.rfl
    rw [mem_preimage, e, mem_range_axisPair_iff, φ.stabilizer_μ hn h, ← mem_range_axisPair_iff hn]
    constructor
    · rintro ⟨⟨u, x⟩, hx⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      exact ⟨(φ.mem_boundary_iff _).2 (norm_pairGram_axisPair hn x), x, rfl⟩
    · rintro ⟨-, x, hx⟩
      exact ⟨(u, x), Prod.ext rfl hx⟩

end KnotChart

/-- **The branched double covering is a manifold**: if `B` is locally Euclidean of dimension
`k + 2` and there is a linear chart at every point of `A`, then `P(w, ℝ)` is locally Euclidean of
dimension `k + 2`. -/
theorem isLocallyEuclidean_roots {n : ℕ} (hn : 2 ≤ n) {X : Type} [TopologicalSpace X] [T2Space X]
    {S : C(X, gramCone)} {B A : Set X} {k : ℕ} (h : IsGramFamily B A S)
    (hB : IsLocallyEuclidean (k + 2) B)
    (hφ : ∀ a ∈ A, ∃ φ : KnotChart n S B A k, a ∈ range φ.j) :
    IsLocallyEuclidean (k + 2) (ParallelPairs (GramSpace.offDiag S B) ℝ) := fun p => by
  by_cases hp : (p.1.1 : X) ∈ A
  · obtain ⟨φ, hφ⟩ := hφ _ hp
    exact ⟨_, φ.isOpenCell_roots hn h, hφ⟩
  · have hw : GramSpace.offDiag S B p.1.1 ≠ 0 := fun h₀ => (h.pos _ hp).ne' (by
      rw [← h.boundary _ p.1.1.2]
      exact norm_eq_zero.2 h₀)
    obtain ⟨ψ, hψ, hpψ⟩ := IsLocallyEuclideanAt.of_map
      (SquareRoot.homeomorph (w := GramSpace.offDiag S B)).isOpenEmbedding
      (SquareRoot.isLocallyEuclideanAt (p := SquareRoot.homeomorph p) hw
        (isLocallyEuclidean_iff.1 hB p.1.1))
    exact ⟨_, isOpenCell_range_of_finrank finrank_euclideanSpace_fin hψ, hpψ⟩

end TopComb
