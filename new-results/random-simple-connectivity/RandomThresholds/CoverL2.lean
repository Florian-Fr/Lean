import RandomThresholds.PermutationCover
import RandomThresholds.InfiniteSpectral
import Mathlib.Analysis.InnerProductSpace.l2Space

open BigOperators Finset
open scoped lp ENNReal
noncomputable section

namespace RandomThresholds.CoverL2
open SpectralSection PermutationCover InfiniteSpectral

variable {V I : Type*}

abbrev H (V I : Type*) := lp (fun _ : V × I => ℂ) 2

variable (t : V → V → V → ℝ) (A : Transport (I := I) t)

section Blocks
variable [DecidableEq V]

def blockShift (u v : V) : V × I ≃ V × I :=
  Equiv.prodCongr (Equiv.swap u v) (A.perm u v)

theorem blockShift_apply_left (u v : V) (x : V × I) (hx : x.1 = u) :
    blockShift t A u v x = (v, A.perm u v x.2) := by
  rcases x with ⟨x,i⟩
  simp_all [blockShift, Prod.map]

def blockFunction (u v : V) (f : H V I) (x : V × I) : ℂ :=
  if x.1 = u then f (v, A.perm u v x.2) else 0

theorem block_memℓp (u v : V) (f : H V I) : Memℓp (blockFunction t A u v f) 2 := by
  have hs := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hR : Summable (fun x : V × I => ‖f (blockShift t A u v x)‖ ^ (2:ℝ≥0∞).toReal) :=
    (blockShift t A u v).summable_iff.mpr hs
  apply memℓp_gen
  apply Summable.of_nonneg_of_le (fun x => Real.rpow_nonneg (norm_nonneg _) _) _ hR
  intro x
  by_cases hx : x.1 = u
  · simp [blockFunction, blockShift_apply_left t A u v x hx, hx]
  · simp [blockFunction, hx]

def blockLinear (u v : V) : H V I →ₗ[ℂ] H V I where
  toFun f := ⟨blockFunction t A u v f, block_memℓp t A u v f⟩
  map_add' f g := by
    apply lp.ext
    funext x
    change blockFunction t A u v (f+g) x = blockFunction t A u v f x + blockFunction t A u v g x
    by_cases hx : x.1 = u <;> simp [blockFunction, hx]
  map_smul' c f := by
    apply lp.ext
    funext x
    by_cases hx : x.1 = u <;> simp [blockFunction, hx]

theorem blockLinear_apply (u v : V) (f : H V I) (x : V × I) :
    blockLinear t A u v f x = blockFunction t A u v f x := rfl

theorem block_norm (u v : V) (f : H V I) :
    ‖blockLinear t A u v f‖ ≤ ‖f‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hL := (lp.memℓp (blockLinear t A u v f)).summable hp
  have hs := (lp.memℓp f).summable hp
  have hR : Summable (fun x : V × I => ‖f (blockShift t A u v x)‖ ^ (2:ℝ≥0∞).toReal) :=
    (blockShift t A u v).summable_iff.mpr hs
  have hle := Summable.tsum_le_tsum (fun x : V × I => show
    ‖blockLinear t A u v f x‖ ^ (2:ℝ≥0∞).toReal ≤
    ‖f (blockShift t A u v x)‖ ^ (2:ℝ≥0∞).toReal from by
      rw [blockLinear_apply]
      by_cases hx : x.1 = u
      · simp [blockFunction, blockShift_apply_left t A u v x hx, hx]
      · simp [blockFunction, hx]) hL hR
  rw [(blockShift t A u v).tsum_eq (fun (x : V × I) => ‖f x‖ ^ (2:ℝ≥0∞).toReal)] at hle
  rw [← lp.norm_rpow_eq_tsum hp, ← lp.norm_rpow_eq_tsum hp] at hle
  norm_num at hle
  nlinarith [norm_nonneg (blockLinear t A u v f), norm_nonneg f]

def blockCLM (u v : V) : H V I →L[ℂ] H V I :=
  (blockLinear t A u v).mkContinuous 1 fun f => by simpa using block_norm t A u v f

@[simp] theorem blockCLM_apply (u v : V) (f : H V I) (x : V × I) :
    blockCLM t A u v f x = blockFunction t A u v f x := rfl


theorem block_adjoint (u v : V) (f g : H V I) :
    inner ℂ (blockCLM t A u v f) g = inner ℂ f (blockCLM t A v u g) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  calc
    _ = ∑' x, inner ℂ (f (blockShift t A u v x))
      (blockCLM t A v u g (blockShift t A u v x)) := by
      apply tsum_congr
      intro x
      rw [blockCLM_apply, blockCLM_apply]
      by_cases hx : x.1 = u
      · rw [blockShift_apply_left t A u v x hx]
        simp only [blockFunction, hx, ite_true, A.inv u v, Equiv.symm_apply_apply]
        obtain ⟨j,i⟩ := x
        simp_all
      · have hx' : (blockShift t A u v x).1 ≠ v := by
          intro he
          apply hx
          apply (Equiv.swap u v).injective
          rw [Equiv.swap_apply_left]
          exact he
        simp [blockFunction, hx, hx']
    _ = _ := (blockShift t A u v).tsum_eq (fun x : V × I => inner ℂ (f x) (blockCLM t A v u g x))

end Blocks

section Operator

variable [Fintype V] [DecidableEq V]

/-- Bounded weighted normalized adjacency on ℓ² of all lifted vertices.
    A finite sum of partial isometries (one for each ordered base pair). -/
def adjacency : H V I →L[ℂ] H V I :=
  ∑ u, ∑ v, ((normalizedMatrix (edgeWeight t) u v : ℝ) : ℂ) • blockCLM t A u v

theorem adjacency_apply (f : H V I) (x : V × I) :
    adjacency t A f x =
      ∑ v, ((normalizedMatrix (edgeWeight t) x.1 v : ℝ) : ℂ) *
        f (v, A.perm x.1 v x.2) := by
  classical
  unfold adjacency
  simp only [sum_apply, lp.coeFn_sum, Finset.sum_apply, smul_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, blockCLM_apply, blockFunction, mul_ite, mul_zero]
  rw [sum_comm]
  simp


theorem adjacency_symmetric
    (hs : ∀ u v z, t u v z = t v u z) :
    ((adjacency t A : H V I →L[ℂ] H V I) : H V I →ₗ[ℂ] H V I).IsSymmetric := by
  intro f g
  unfold adjacency
  simp only [ContinuousLinearMap.coe_coe, sum_apply, sum_inner, inner_sum, smul_apply,
    inner_smul_left, inner_smul_right]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  rw [block_adjoint t A u v f g]
  have h := edgeWeight_symm t hs u v
  unfold normalizedMatrix
  rw [h, mul_comm (Real.sqrt (vertexWeight (edgeWeight t) u))]
  simp

theorem adjacency_selfAdjoint
    (hs : ∀ u v z, t u v z = t v u z) : IsSelfAdjoint (adjacency t A) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (adjacency_symmetric t A hs)


/-- Trivial transport, used for diagonal operators on the base coordinate. -/
def identityTransport : Transport (I := I) t where
  perm _ _ := Equiv.refl I
  inv _ _ := rfl
  cocycle _ _ _ _ _ := rfl

def baseScale (b : V → ℝ) : H V I →L[ℂ] H V I :=
  ∑ u, (b u : ℂ) • blockCLM t (identityTransport t) u u

theorem baseScale_apply (b : V → ℝ) (f : H V I) (x : V × I) :
    baseScale (I:=I) t b f x = (b x.1 : ℂ) * f x := by
  classical
  unfold baseScale
  simp only [sum_apply, lp.coeFn_sum, Finset.sum_apply, smul_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, blockCLM_apply, blockFunction, identityTransport,
    Equiv.refl_apply, mul_ite, mul_zero]
  simp [Prod.mk.eta]

def coor (f : H V I) : H V I :=
  baseScale t (fun u => (Real.sqrt (vertexWeight (edgeWeight t) u))⁻¹) f

theorem coor_apply (f : H V I) (x : V × I) :
    coor t f x = f x / (Real.sqrt (vertexWeight (edgeWeight t) x.1) : ℂ) := by
  unfold coor
  rw [baseScale_apply, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

theorem coor_recover (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u) (f : H V I)
    (x : V × I) :
    f x = (Real.sqrt (vertexWeight (edgeWeight t) x.1) : ℂ) * coor t f x := by
  rw [coor_apply]
  field_simp [(Real.sqrt_pos.2 (hp x.1)).ne']

theorem adjacency_coor (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u) (f : H V I)
    (x : V × I) :
    adjacency t A f x =
      (∑ v, (edgeWeight t x.1 v : ℂ) * coor t f (v, A.perm x.1 v x.2)) /
        (Real.sqrt (vertexWeight (edgeWeight t) x.1) : ℂ) := by
  rw [adjacency_apply]
  simp only [normalizedMatrix, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro v _
  rw [coor_apply]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv]
  have hu := (Real.sqrt_pos.2 (hp x.1)).ne'
  have hv := (Real.sqrt_pos.2 (hp v)).ne'
  field_simp [hu, hv]

omit [Fintype V] in theorem block_comp (u v z : V) (ht : t u v z ≠ 0) (g : H V I) :
    blockCLM t A v u (blockCLM t A u z g) = blockCLM t A v z g := by
  apply lp.ext
  funext x
  rw [blockCLM_apply, blockCLM_apply]
  by_cases hx : x.1 = v
  · simp only [blockFunction, hx, ite_true, blockCLM_apply]
    change g (z, A.perm u z (A.perm v u x.2)) = g (z, A.perm v z x.2)
    have h := A.cocycle u v z ht (A.perm v u x.2)
    rw [A.inv u v, Equiv.apply_symm_apply] at h
    rw [A.inv u v, ← h]
  · simp [blockFunction, hx]

omit [Fintype V] in theorem transport_norm_block (u v : V) (g : H V I) :
    inner ℂ (blockCLM t A u v g) (blockCLM t A u v g) =
      inner ℂ g (blockCLM t (identityTransport t) v v g) := by
  rw [block_adjoint t A u v g (blockCLM t A u v g)]
  congr 1
  apply lp.ext
  funext x
  rw [blockCLM_apply, blockCLM_apply]
  by_cases hx : x.1 = v
  · simp [blockFunction, hx, identityTransport, A.inv u v]
  · simp [blockFunction, hx]


theorem inner_block_coor (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (f : H V I) (u v : V) :
    inner ℂ f (blockCLM t A u v f) =
      ((Real.sqrt (vertexWeight (edgeWeight t) u) * Real.sqrt (vertexWeight (edgeWeight t) v) : ℝ) : ℂ) *
        inner ℂ (coor t f) (blockCLM t A u v (coor t f)) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro x
  rw [blockCLM_apply, blockCLM_apply]
  by_cases hx : x.1 = u
  · simp only [blockFunction, hx, ite_true, Complex.ofReal_mul]
    nth_rw 1 [coor_recover t hp f x, coor_recover t hp f (v,A.perm u v x.2)]
    simp only [hx, ← smul_eq_mul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    ring
  · simp [blockFunction, hx]

theorem inner_adjacency_coor (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (f : H V I) :
    inner ℂ f (adjacency t A f) =
      ∑ u, ∑ v, (edgeWeight t u v : ℂ) * inner ℂ (coor t f) (blockCLM t A u v (coor t f)) := by
  unfold adjacency
  simp only [sum_apply, inner_sum, smul_apply, inner_smul_right]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [inner_block_coor t A hp f u v]
  unfold normalizedMatrix
  push_cast
  field_simp [(Real.sqrt_pos.2 (hp u)).ne', (Real.sqrt_pos.2 (hp v)).ne']

def diagBlock (u : V) (g : H V I) : H V I :=
  blockCLM t (identityTransport t) u u g

omit [Fintype V] in theorem diagBlock_apply (u : V) (g : H V I) (x : V × I) :
    diagBlock t u g x = if x.1 = u then g x else 0 := by
  rw [diagBlock, blockCLM_apply]
  by_cases hx : x.1 = u
  · rcases x with ⟨j,i⟩
    change j = u at hx
    subst j
    simp [blockFunction, identityTransport]
  · simp [blockFunction, hx]

theorem sum_diagBlock (g : H V I) : (∑ u, diagBlock t u g) = g := by
  apply lp.ext
  funext x
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp [diagBlock_apply]

theorem inner_self_coor (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (f : H V I) :
    inner ℂ f f =
      ∑ u, (vertexWeight (edgeWeight t) u : ℂ) * inner ℂ (coor t f) (diagBlock t u (coor t f)) := by
  -- Replace only the second argument by the diagonal splitting.
  have hh : inner ℂ f f = ∑ u, inner ℂ f (diagBlock t u f) := by
    rw [← inner_sum, sum_diagBlock]
  rw [hh]
  apply sum_congr rfl
  intro u _
  rw [diagBlock, diagBlock, inner_block_coor t (identityTransport t) hp f]
  rw [← pow_two, Real.sq_sqrt (hp u).le]

omit [Fintype V] in theorem inner_diagBlock_block (u v : V) (g : H V I) :
    inner ℂ (diagBlock t u g) (blockCLM t A u v g) =
      inner ℂ g (blockCLM t A u v g) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro x
  rw [diagBlock_apply, blockCLM_apply]
  by_cases hx : x.1 = u <;> simp [hx, blockFunction]

omit [Fintype V] in theorem inner_norm_diagBlock (u : V) (g : H V I) :
    inner ℂ (diagBlock t u g) (diagBlock t u g) = inner ℂ g (diagBlock t u g) :=
  inner_diagBlock_block t (identityTransport t) u u g


/-- Real part of the complex ℓ² inner product. -/
def reInner (f g : H V I) : ℝ := (inner ℂ f g).re

omit [Fintype V] [DecidableEq V] in theorem reInner_tsum (f g : H V I) :
    reInner f g = ∑' x, (inner ℂ (f x) (g x)).re := by
  unfold reInner
  rw [lp.inner_eq_tsum]
  exact Complex.reCLM.map_tsum (lp.summable_inner f g)

omit [Fintype V] [DecidableEq V] in theorem summable_reInner (f g : H V I) :
    Summable (fun x => (inner ℂ (f x) (g x)).re) :=
  Complex.reCLM.summable (lp.summable_inner f g)

omit [Fintype V] [DecidableEq V] in theorem reInner_self (f : H V I) : reInner f f = ‖f‖^2 := by
  unfold reInner
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm

omit [Fintype V] [DecidableEq V] in theorem reInner_symm (f g : H V I) : reInner f g = reInner g f := by
  unfold reInner
  exact inner_re_symm (𝕜 := ℂ) f g

omit [DecidableEq V] in theorem scalar_complex_rayleigh (w : V → V → ℝ) (lam : ℝ)
    (_hm : mass w ≠ 0)
    (h : ∀ f : V → ℝ, energy w f ≤ lam * weightedNormSq w f +
      (1-lam) / mass w * (weightedMeanNum w f)^2)
    (f : V → ℂ) :
    (∑ u, ∑ v, w u v * (inner ℂ (f u) (f v)).re) ≤
      lam * (∑ u, vertexWeight w u * (inner ℂ (f u) (f u)).re) +
      (1-lam) / mass w * (inner ℂ (∑ v, (vertexWeight w v : ℂ)*f v)
        (∑ v, (vertexWeight w v : ℂ)*f v)).re := by
  have hxy (a b : ℂ) : (inner ℂ a b).re = a.re*b.re + a.im*b.im := by
    rw [RCLike.inner_apply', Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hr := h (fun u => (f u).re)
  have hi := h (fun u => (f u).im)
  unfold energy weightedNormSq weightedMeanNum at hr hi
  simp only [hxy, mul_add, sum_add_distrib, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero]
  simp only [← pow_two, ← mul_assoc]
  linarith only [hr, hi]


private theorem tsum_finset_sum' {X Y : Type*} (s : Finset X) (f : X → Y → ℝ)
    (hf : ∀ u ∈ s, Summable (f u)) :
    (∑' y, ∑ u ∈ s, f u y) = ∑ u ∈ s, ∑' y, f u y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' := hf a (mem_insert_self a s)
    have hs : ∀ u ∈ s, Summable (f u) := fun u hu => hf u (mem_insert_of_mem hu)
    simp only [sum_insert ha]
    rw [Summable.tsum_add ha' (summable_sum hs), ih hs]

omit [DecidableEq V] in theorem hilbert_link_rayleigh (w : V → V → ℝ) (lam : ℝ)
    (hm : mass w ≠ 0)
    (h : ∀ f : V → ℝ, energy w f ≤ lam * weightedNormSq w f +
      (1-lam) / mass w * (weightedMeanNum w f)^2)
    (F : V → H V I) :
    (∑ u, ∑ v, w u v * reInner (F u) (F v)) ≤
      lam * (∑ u, vertexWeight w u * reInner (F u) (F u)) +
      (1-lam) / mass w * reInner (∑ v, (vertexWeight w v : ℂ) • F v)
        (∑ v, (vertexWeight w v : ℂ) • F v) := by
  let S := ∑ v, (vertexWeight w v : ℂ) • F v
  have hs : ∀ x : V × I, S x = ∑ v, (vertexWeight w v : ℂ) * F v x := by
    intro x
    unfold S
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hL : Summable (fun x : V × I => ∑ u, ∑ v, w u v * (inner ℂ (F u x) (F v x)).re) :=
    summable_sum fun u _ => summable_sum fun v _ =>
      (summable_reInner (F u) (F v)).mul_left _
  have hN : Summable (fun x : V × I => ∑ u, vertexWeight w u * (inner ℂ (F u x) (F u x)).re) :=
    summable_sum fun u _ => (summable_reInner (F u) (F u)).mul_left _
  have hS := summable_reInner S S
  have hR := (hN.mul_left lam).add (hS.mul_left ((1-lam)/mass w))
  have hb := Summable.tsum_le_tsum (fun x => by
      have hx := scalar_complex_rayleigh w lam hm h (fun u => F u x)
      rw [← hs x] at hx
      exact hx) hL hR
  rw [Summable.tsum_add (hN.mul_left lam) (hS.mul_left ((1-lam)/mass w)),
    tsum_mul_left, tsum_mul_left] at hb
  have hLeft : (∑' x : V × I, ∑ u, ∑ v, w u v * (inner ℂ (F u x) (F v x)).re) =
      ∑ u, ∑ v, w u v * reInner (F u) (F v) := by
    rw [tsum_finset_sum' univ _ (fun u _ => summable_sum fun v _ => (summable_reInner (F u) (F v)).mul_left _)]
    apply sum_congr rfl
    intro u _
    rw [tsum_finset_sum' univ _ (fun v _ => (summable_reInner (F u) (F v)).mul_left _)]
    apply sum_congr rfl
    intro v _
    rw [tsum_mul_left, ← reInner_tsum]
  have hNorm : (∑' x : V × I, ∑ u, vertexWeight w u * (inner ℂ (F u x) (F u x)).re) =
      ∑ u, vertexWeight w u * reInner (F u) (F u) := by
    rw [tsum_finset_sum' univ _ (fun u _ => (summable_reInner (F u) (F u)).mul_left _)]
    exact sum_congr rfl fun u _ => by rw [tsum_mul_left, ← reInner_tsum]
  rw [hLeft, hNorm, ← reInner_tsum] at hb
  exact hb


theorem reInner_adjacency_coor (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (f : H V I) :
    reInner f (adjacency t A f) =
      ∑ u, ∑ v, edgeWeight t u v * reInner (coor t f) (blockCLM t A u v (coor t f)) := by
  unfold reInner
  rw [inner_adjacency_coor t A hp f]
  simp [Complex.re_sum, Complex.mul_re]

theorem reInner_self_coor (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (f : H V I) :
    reInner f f =
      ∑ u, vertexWeight (edgeWeight t) u * reInner (coor t f) (diagBlock t u (coor t f)) := by
  unfold reInner
  rw [inner_self_coor t hp f]
  simp [Complex.re_sum, Complex.mul_re]

theorem sum_norm_diag (g : H V I) :
    (∑ u, reInner (diagBlock t u g) (diagBlock t u g)) = reInner g g := by
  unfold reInner
  simp_rw [inner_norm_diagBlock]
  rw [← Complex.re_sum, ← inner_sum, sum_diagBlock]

theorem sum_link_blocks (g : H V I)
    (hc : ∀ u v z, t u v z = t v z u) :
    (∑ u, ∑ v, ∑ z, t u v z * reInner (blockCLM t A u v g) (blockCLM t A u z g)) =
      ∑ v, ∑ z, edgeWeight t v z * reInner g (blockCLM t A v z g) := by
  calc
    _ = ∑ u, ∑ v, ∑ z, t u v z * reInner g (blockCLM t A v z g) := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro z _
      by_cases ht : t u v z = 0
      · simp [ht]
      · unfold reInner
        rw [block_adjoint, block_comp t A u v z ht]
    _ = ∑ v, ∑ u, ∑ z, t u v z * reInner g (blockCLM t A v z g) := sum_comm
    _ = ∑ v, ∑ z, ∑ u, t u v z * reInner g (blockCLM t A v z g) := by
      exact sum_congr rfl fun v _ => sum_comm
    _ = _ := by
      unfold edgeWeight
      apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro z _
      rw [sum_mul]
      exact sum_congr rfl fun u _ => by rw [hc]

theorem sum_link_norm_blocks (g : H V I)
    (hs : ∀ u v z, t u v z = t v u z) :
    (∑ u, ∑ v, edgeWeight t u v * reInner (blockCLM t A u v g) (blockCLM t A u v g)) =
      ∑ v, vertexWeight (edgeWeight t) v * reInner g (diagBlock t v g) := by
  unfold reInner
  simp_rw [transport_norm_block]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  unfold vertexWeight diagBlock
  rw [sum_mul]
  exact sum_congr rfl fun u _ => by rw [edgeWeight_symm t hs u v]

def weightedBlockMean (u : V) (g : H V I) : H V I :=
  ∑ v, (edgeWeight t u v : ℂ) • blockCLM t A u v g

theorem weightedBlockMean_eq (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (u : V) (f : H V I) :
    weightedBlockMean t A u (coor t f) =
      (Real.sqrt (vertexWeight (edgeWeight t) u) : ℂ) • diagBlock t u (adjacency t A f) := by
  apply lp.ext
  funext x
  unfold weightedBlockMean
  rw [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    diagBlock_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, blockCLM_apply, blockFunction]
  by_cases hx : x.1 = u
  · simp only [hx, ite_true]
    rw [adjacency_coor t A hp f x, hx]
    field_simp [(Real.sqrt_pos.2 (hp u)).ne']
  · simp [hx]

theorem sum_link_mean_blocks (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (f : H V I) :
    (∑ u, (1 : ℝ) / vertexWeight (edgeWeight t) u *
      reInner (weightedBlockMean t A u (coor t f)) (weightedBlockMean t A u (coor t f))) =
      reInner (adjacency t A f) (adjacency t A f) := by
  rw [← sum_norm_diag t (adjacency t A f)]
  apply sum_congr rfl
  intro u _
  rw [weightedBlockMean_eq t A hp u f, reInner_self, reInner_self, norm_smul]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_pow, Real.sq_sqrt (hp u).le]
  field_simp [(hp u).ne']

theorem infinite_link_rayleigh
    (lam : ℝ)
    (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (hs : ∀ u v z, t u v z = t v u z)
    (hc : ∀ u v z, t u v z = t u z v)
    (hl : ∀ u f, weightedMeanNum (t u) f = 0 →
      energy (t u) f ≤ lam * weightedNormSq (t u) f)
    (f : H V I) :
    reInner f (adjacency t A f) ≤ lam * reInner f f +
      (1-lam) * reInner (adjacency t A f) (adjacency t A f) := by
  have hcyc : ∀ u v z, t u v z = t v z u := fun u v z => (hs u v z).trans (hc v u z)
  let g := coor t f
  have h0 (u : V) (phi : V → ℝ) :
      energy (t u) phi ≤ lam * weightedNormSq (t u) phi +
        (1-lam) / mass (t u) * (weightedMeanNum (t u) phi)^2 := by
    have h := centered_to_full_rayleigh (t u) lam (hc u) (hp u).ne' (hl u) phi
    have he : (1-lam) * mass (t u) * (weightedMeanNum (t u) phi / mass (t u))^2 =
      (1-lam) / mass (t u) * (weightedMeanNum (t u) phi)^2 := by
      field_simp [show mass (t u) ≠ 0 from (hp u).ne']
    rw [he] at h
    exact h
  have hlift (u : V) := hilbert_link_rayleigh (t u) lam (hp u).ne' (h0 u)
      (fun v => blockCLM t A u v g)
  have hsum := sum_le_sum (s := (univ : Finset V)) fun u _ => hlift u
  change (∑ u, ∑ v, ∑ z, t u v z * reInner (blockCLM t A u v g) (blockCLM t A u z g)) ≤
    ∑ u, (lam * (∑ v, edgeWeight t u v * reInner (blockCLM t A u v g) (blockCLM t A u v g)) +
      (1-lam) / vertexWeight (edgeWeight t) u *
        reInner (weightedBlockMean t A u g) (weightedBlockMean t A u g)) at hsum
  rw [sum_link_blocks t A g hcyc, sum_add_distrib, ← mul_sum, sum_link_norm_blocks t A g hs] at hsum
  have hmean : (∑ u, (1-lam) / vertexWeight (edgeWeight t) u *
        reInner (weightedBlockMean t A u g) (weightedBlockMean t A u g)) =
      (1-lam) * reInner (adjacency t A f) (adjacency t A f) := by
    rw [← sum_link_mean_blocks t A hp f, mul_sum]
    exact sum_congr rfl fun u _ => by ring
  rw [hmean] at hsum
  rw [reInner_adjacency_coor t A hp f, reInner_self_coor t hp f]
  exact hsum


theorem infinite_dirichlet
    (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (hs : ∀ u v z, t u v z = t v u z)
    (f : H V I) :
    (∑ u, ∑ v, edgeWeight t u v *
        ‖diagBlock t u (coor t f) - blockCLM t A u v (coor t f)‖^2) =
      2 * (reInner f f - reInner f (adjacency t A f)) := by
  let g := coor t f
  have h1 : (∑ u, ∑ v, edgeWeight t u v * reInner g (diagBlock t u g)) = reInner f f := by
    rw [reInner_self_coor t hp f]
    apply sum_congr rfl
    intro u _
    unfold vertexWeight
    rw [sum_mul]
  have h2 : (∑ u, ∑ v, edgeWeight t u v * reInner (blockCLM t A u v g) (blockCLM t A u v g)) =
      reInner f f := by
    rw [sum_link_norm_blocks t A g hs, reInner_self_coor t hp f]
  have h3 : (∑ u, ∑ v, edgeWeight t u v * reInner g (blockCLM t A u v g)) =
      reInner f (adjacency t A f) := (reInner_adjacency_coor t A hp f).symm
  calc
    _ = ∑ u, ∑ v, (edgeWeight t u v * reInner g (diagBlock t u g) -
          2 * (edgeWeight t u v * reInner g (blockCLM t A u v g)) +
          edgeWeight t u v * reInner (blockCLM t A u v g) (blockCLM t A u v g)) := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      rw [norm_sub_sq (𝕜 := ℂ), ← reInner_self, ← reInner_self]
      change _ * (reInner (diagBlock t u g) (diagBlock t u g) -
        2 * reInner (diagBlock t u g) (blockCLM t A u v g) +
        reInner (blockCLM t A u v g) (blockCLM t A u v g)) = _
      unfold reInner
      rw [inner_norm_diagBlock, inner_diagBlock_block]
      ring
    _ = reInner f f - 2 * reInner f (adjacency t A f) + reInner f f := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2, h3]
    _ = _ := by ring

theorem adjacency_re_le
    (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (ht : ∀ u v z, 0 ≤ t u v z)
    (hs : ∀ u v z, t u v z = t v u z)
    (f : H V I) :
    reInner f (adjacency t A f) ≤ reInner f f := by
  have h := infinite_dirichlet t A hp hs f
  have hn : 0 ≤ (∑ u, ∑ v, edgeWeight t u v *
        ‖diagBlock t u (coor t f) - blockCLM t A u v (coor t f)‖^2) :=
    sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (sum_nonneg fun z _ => ht u v z) (sq_nonneg _)
  linarith only [h, hn]

/-- Connectivity of the actual positive-weight lifted graph. -/
def CoverConnected : Prop :=
  ∀ x y : V × I, Relation.ReflTransGen
    (fun x y => 0 < edgeWeight t x.1 y.1 ∧ y.2 = A.perm x.1 y.1 x.2) x y

theorem infinite_cover_no_fixed [Infinite I]
    (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (ht : ∀ u v z, 0 ≤ t u v z)
    (hs : ∀ u v z, t u v z = t v u z)
    (hc : CoverConnected t A)
    (f : H V I) (hf : adjacency t A f = f) :
    f = 0 := by
  let g := coor t f
  have h := infinite_dirichlet t A hp hs f
  rw [hf, sub_self, mul_zero] at h
  have hw : ∀ u v, 0 ≤ edgeWeight t u v := fun u v => sum_nonneg fun z _ => ht u v z
  have hlocal : ∀ x y : V × I,
      0 < edgeWeight t x.1 y.1 ∧ y.2 = A.perm x.1 y.1 x.2 → g x = g y := by
    intro x y hy
    have hrow := (sum_eq_zero_iff_of_nonneg (fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (hw u v) (sq_nonneg _))).mp h x.1 (mem_univ _)
    have hentry := (sum_eq_zero_iff_of_nonneg (fun v _ =>
      mul_nonneg (hw x.1 v) (sq_nonneg _))).mp hrow y.1 (mem_univ _)
    rcases mul_eq_zero.mp hentry with hwrong | hzero
    · exact False.elim (hy.1.ne' hwrong)
    have hn : ‖diagBlock t x.1 g - blockCLM t A x.1 y.1 g‖ = 0 := by
      simpa only [pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)] using hzero
    have he := sub_eq_zero.mp (norm_eq_zero.mp hn)
    have hv := congrArg (fun h : H V I => h x) he
    rw [diagBlock_apply, blockCLM_apply] at hv
    simp only [blockFunction, ite_true] at hv
    obtain ⟨v,j⟩ := y
    have hj : j = A.perm x.1 v x.2 := hy.2
    rw [hj]
    exact hv
  have hall : ∀ x y : V × I, g x = g y := by
    intro x y
    induction hc x y with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (hlocal _ _ hstep)
  apply lp.ext
  funext x
  have hg0 : g x = 0 := by
    by_contra hn
    have hsum := (lp.memℓp g).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have hinj : Function.Injective (fun i : I => (x.1,i)) := fun i j h => congrArg Prod.snd h
    have hI := hsum.comp_injective hinj
    have hconst : Summable (fun _ : I => ‖g x‖ ^ (2:ℝ≥0∞).toReal) := by
      simpa only [Function.comp_def, hall (x.1,_) x] using hI
    have hpos : 0 < ‖g x‖ ^ (2:ℝ≥0∞).toReal := Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _
    exact Set.infinite_univ (Set.Finite.of_summable_const hpos hconst)
  rw [coor_recover t hp f x]
  change _ * g x = 0
  simp [hg0]


theorem adjacency_le_one
    (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (ht : ∀ u v z, 0 ≤ t u v z)
    (hs : ∀ u v z, t u v z = t v u z) :
    adjacency t A ≤ algebraMap ℝ (H V I →L[ℂ] H V I) 1 := by
  rw [ContinuousLinearMap.le_def]
  constructor
  · intro x y
    change inner ℂ ((algebraMap ℝ (H V I →L[ℂ] H V I) 1 - adjacency t A) x) y =
      inner ℂ x ((algebraMap ℝ (H V I →L[ℂ] H V I) 1 - adjacency t A) y)
    simp only [sub_apply, ContinuousLinearMap.algebraMap_apply, one_smul, inner_sub_left, inner_sub_right]
    have hxy := adjacency_symmetric t A hs x y
    exact congrArg (fun z => inner ℂ x y - z) hxy
  · intro f
    have h := adjacency_re_le t A hp ht hs f
    change 0 ≤ (inner ℂ ((algebraMap ℝ (H V I →L[ℂ] H V I) 1 - adjacency t A) f) f).re
    rw [sub_apply, ContinuousLinearMap.algebraMap_apply, one_smul, inner_sub_left, Complex.sub_re]
    rw [← reInner, ← reInner, reInner_symm (adjacency t A f) f]
    linarith

theorem adjacency_polynomial_bound
    (lam : ℝ)
    (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (hs : ∀ u v z, t u v z = t v u z)
    (hc : ∀ u v z, t u v z = t u z v)
    (hl : ∀ u f, weightedMeanNum (t u) f = 0 →
      energy (t u) f ≤ lam * weightedNormSq (t u) f) :
    adjacency t A ≤ algebraMap ℝ (H V I →L[ℂ] H V I) lam + (1-lam) • (adjacency t A)^2 := by
  rw [ContinuousLinearMap.le_def]
  constructor
  · intro x y
    let T := adjacency t A
    change inner ℂ ((algebraMap ℝ (H V I →L[ℂ] H V I) lam + (1-lam) • T^2 - T) x) y =
      inner ℂ x ((algebraMap ℝ (H V I →L[ℂ] H V I) lam + (1-lam) • T^2 - T) y)
    have hxy : inner ℂ (T x) y = inner ℂ x (T y) := adjacency_symmetric t A hs x y
    have hxy2 : inner ℂ (T (T x)) y = inner ℂ x (T (T y)) :=
      (adjacency_symmetric t A hs (T x) y).trans (adjacency_symmetric t A hs x (T y))
    simp only [sub_apply, add_apply, ContinuousLinearMap.algebraMap_apply, smul_apply, pow_two,
      mul_apply_eq_comp, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, inner_smul_right, hxy, hxy2]
    simp
  · intro f
    have h := infinite_link_rayleigh t A lam hp hs hc hl f
    change 0 ≤ (inner ℂ ((algebraMap ℝ (H V I →L[ℂ] H V I) lam +
      (1-lam) • (adjacency t A)^2 - adjacency t A) f) f).re
    simp only [sub_apply, add_apply,
      ContinuousLinearMap.algebraMap_apply, smul_apply, pow_two, mul_apply_eq_comp,
      inner_sub_left, inner_add_left, Complex.sub_re, Complex.add_re,
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, Complex.conj_re, Complex.conj_im,
      Complex.mul_re]
    have hT := adjacency_symmetric t A hs (adjacency t A f) f
    change inner ℂ (adjacency t A (adjacency t A f)) f = inner ℂ (adjacency t A f) (adjacency t A f) at hT
    rw [hT, ← reInner, ← reInner, ← reInner, reInner_symm (adjacency t A f) f]
    change 0 ≤ (lam * reInner f f - -(0:ℝ) * (inner ℂ f f).im) +
      ((1-lam) * reInner (adjacency t A f) (adjacency t A f) -
        -(0:ℝ) * (inner ℂ (adjacency t A f) (adjacency t A f)).im) -
      reInner f (adjacency t A f)
    linarith

/-- Actual normalized adjacency of a connected infinite-sheet transport cover
    satisfies the spectral descent gap without any fixed-vector assumption. -/
theorem infinite_transport_gap [Infinite I]
    (lam : ℝ)
    (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (ht : ∀ u v z, 0 ≤ t u v z)
    (hs : ∀ u v z, t u v z = t v u z)
    (hc : ∀ u v z, t u v z = t u z v)
    (hconn : CoverConnected t A)
    (hlam : 0 ≤ lam) (hlam' : lam < (1/2 : ℝ))
    (hl : ∀ u f, weightedMeanNum (t u) f = 0 →
      energy (t u) f ≤ lam * weightedNormSq (t u) f) :
    adjacency t A ≤ algebraMap ℝ (H V I →L[ℂ] H V I) (lam / (1-lam)) :=
  no_fixed_spectral_gap (adjacency t A) (adjacency_selfAdjoint t A hs) lam hlam hlam'
    (adjacency_le_one t A hp ht hs) (adjacency_polynomial_bound t A lam hp hs hc hl)
    (infinite_cover_no_fixed t A hp ht hs hconn)


section Section

variable [DecidableEq I]

/-- Weighted indicator of the section in the ordinary ℓ² coordinate system.
    It is a genuinely finite-support vector for an arbitrary sheet type. -/
def sectionVec (s : V → I) : H V I :=
  ∑ u, lp.single 2 (u,s u) (Real.sqrt (vertexWeight (edgeWeight t) u) : ℂ)

theorem sectionVec_apply (s : V → I) (x : V × I) :
    sectionVec t s x =
      if x.2 = s x.1 then (Real.sqrt (vertexWeight (edgeWeight t) x.1) : ℂ) else 0 := by
  classical
  unfold sectionVec
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_single, Pi.single_apply]
  obtain ⟨u,i⟩ := x
  simp only [Prod.mk.injEq]
  by_cases hi : i = s u
  · have hh : ∀ j : V, (u=j ∧ s u = s j) ↔ u=j := by intro j; constructor; exact And.left; intro h; subst j; exact ⟨rfl,rfl⟩
    simp [hi, hh]
  · have hh : ∀ j : V, ¬(u = j ∧ i = s j) := by
      intro j
      rintro ⟨rfl,h⟩
      exact hi h
    simp [hi, hh]

theorem section_coor (s : V → I) (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u) (x : V × I) :
    coor t (sectionVec t s) x = if x.2 = s x.1 then 1 else 0 := by
  rw [coor_apply, sectionVec_apply]
  by_cases h : x.2 = s x.1
  · simp [h, (Real.sqrt_pos.2 (hp x.1)).ne']
  · simp [h]

theorem sectionVec_inner (s : V → I) (g : H V I) :
    inner ℂ (sectionVec t s) g =
      ∑ u, (Real.sqrt (vertexWeight (edgeWeight t) u) : ℂ) * g (u,s u) := by
  unfold sectionVec
  rw [sum_inner]
  apply sum_congr rfl
  intro u _
  rw [lp.inner_single_left, RCLike.inner_apply']
  simp

theorem sectionVec_norm (s : V → I) (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u) :
    reInner (sectionVec t s) (sectionVec t s) = mass (edgeWeight t) := by
  unfold reInner mass
  rw [sectionVec_inner]
  simp only [sectionVec_apply, ite_true, Complex.re_sum]
  apply sum_congr rfl
  intro u _
  rw [← Complex.ofReal_mul, Complex.ofReal_re, ← pow_two, Real.sq_sqrt (hp u).le]

theorem sectionVec_energy (s : V → I) (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u) :
    reInner (sectionVec t s) (adjacency t A (sectionVec t s)) =
      ∑ u, ∑ v, liftEdge t A (u,s u) (v,s v) := by
  unfold reInner
  rw [sectionVec_inner]
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro u _
  rw [adjacency_coor t A hp (sectionVec t s) (u,s u)]
  simp only [section_coor t s hp]
  have hu : (Real.sqrt (vertexWeight (edgeWeight t) u) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (hp u)).ne'
  have he : ((Real.sqrt (vertexWeight (edgeWeight t) u) : ℂ) *
      ((∑ v, (edgeWeight t u v : ℂ) * if A.perm u v (s u) = s v then 1 else 0) /
      (Real.sqrt (vertexWeight (edgeWeight t) u) : ℂ))) =
      (∑ v, (edgeWeight t u v : ℂ) * if A.perm u v (s u) = s v then 1 else 0) := by
    field_simp
  change _ = ∑ v, liftEdge t A (u,s u) (v,s v)
  rw [he, Complex.re_sum]
  apply sum_congr rfl
  intro v _
  unfold liftEdge
  by_cases h : s v = A.perm u v (s u)
  · simp [h]
  · simp [h, Ne.symm h]

/-- The infinite-sheet section estimate for the actual complex Hilbert-space
    normalized adjacency constructed above.  All assumptions are on the
    finite base graph's weights and links, and connectivity of the lift. -/
theorem infinite_transport_section [Infinite I]
    (s : V → I) (lam : ℝ)
    (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (ht : ∀ u v z, 0 ≤ t u v z)
    (hs : ∀ u v z, t u v z = t v u z)
    (hc : ∀ u v z, t u v z = t u z v)
    (hconn : CoverConnected t A)
    (hlam : 0 ≤ lam) (hlam' : lam < (1/2 : ℝ))
    (hl : ∀ u f, weightedMeanNum (t u) f = 0 →
      energy (t u) f ≤ lam * weightedNormSq (t u) f) :
    (∑ u, ∑ v, liftEdge t A (u,s u) (v,s v)) ≤
      (lam / (1-lam)) * mass (edgeWeight t) := by
  have h := infinite_transport_gap t A lam hp ht hs hc hconn hlam hlam' hl
  rw [ContinuousLinearMap.le_def] at h
  have hq := h.re_inner_nonneg_left (sectionVec t s)
  change 0 ≤ (inner ℂ ((algebraMap ℝ (H V I →L[ℂ] H V I) (lam / (1-lam)) -
    adjacency t A) (sectionVec t s)) (sectionVec t s)).re at hq
  simp only [sub_apply, ContinuousLinearMap.algebraMap_apply, inner_sub_left, Complex.sub_re,
    RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, Complex.conj_re, Complex.conj_im,
    Complex.mul_re] at hq
  rw [← reInner, ← reInner, reInner_symm (adjacency t A (sectionVec t s)) (sectionVec t s),
    sectionVec_energy t A s hp, sectionVec_norm t s hp] at hq
  change 0 ≤ lam / (1-lam) * mass (edgeWeight t) -
    -(0:ℝ) * (inner ℂ (sectionVec t s) (sectionVec t s)).im -
    (∑ u, ∑ v, liftEdge t A (u,s u) (v,s v)) at hq
  linarith

end Section
end Operator
end RandomThresholds.CoverL2
