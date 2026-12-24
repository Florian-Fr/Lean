/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Topology.Algebra.UnitaryGroup
public import TopComb.TransformationGroups.SmoothBundles.InverseSquareRoot
public import TopComb.TransformationGroups.VectorBundleSum.InnerProduct
public import TopComb.TransformationGroups.VectorBundle.Probes

/-!
# The orthonormal frames of a hermitian vector bundle

Let `E → X` be a complex `Γ`-vector bundle with an invariant inner product `m`. The space
`OrthonormalFrame m n` consists of the orthonormal families of `n` vectors in the fibres of `E`. It
carries commuting actions of `Γ` and of the unitary group `U(n)`; the matrix `u` maps the family
`(b_j)` to `(∑ᵢ (u⁻¹)_{ij} b_i)_j`.

Each linearly independent family `b` in a fibre has a *polar frame*, the orthonormal family obtained
from `b` by the inverse square root of its Gram matrix. It depends continuously on `b` and is
compatible with the actions of `Γ` and `U(n)`, `OrthonormalFrame.polar`. In this way maps between
bundles which are isomorphisms on the fibres induce maps between the spaces of frames.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Bundle Matrix
open scoped ComplexOrder

namespace TopComb

open LinearBundle

universe u u' v t

/-! ### Linear combinations and Gram matrices -/

section Gram

variable {n : ℕ} {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- The family `(∑ᵢ A_{ij} b_i)_j` for a matrix `A` and a family `b` of vectors. -/
def frameComb (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → W) (j : Fin n) : W :=
  ∑ i, A i j • b i

theorem frameComb_one (b : Fin n → W) : frameComb 1 b = b := by
  ext j
  simp [frameComb, Matrix.one_apply]

theorem frameComb_mul (A A' : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → W) :
    frameComb (A * A') b = frameComb A' (frameComb A b) := by
  ext j
  simp only [frameComb, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul, mul_comm]

theorem map_frameComb (L : W →ₗ[ℂ] W') (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → W) (j : Fin n) :
    L (frameComb A b j) = frameComb A (fun i => L (b i)) j := by
  simp only [frameComb, map_sum, map_smul]

end Gram

namespace EquivariantVectorBundle.InvariantInnerProduct

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] {X : Type u} [TopologicalSpace X]
  [MulAction Γ X] [ContinuousSMul Γ X] {E : EquivariantVectorBundle.{u, v, 0, t} ℂ Γ X}
  (m : E.InvariantInnerProduct) {n : ℕ}

/-- The Gram matrix of a family of vectors in a fibre. -/
def gram {x : X} (b : Fin n → E.Fiber x) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => m.inner (b i) (b j)

theorem inner_sum_right {x : X} (v : E.Fiber x) (a : Fin n → ℂ) (b : Fin n → E.Fiber x) :
    m.inner v (∑ i, a i • b i) = ∑ i, a i * m.inner v (b i) := by
  have h := map_sum (m.innerForm v) (fun i => a i • b i) Finset.univ
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact m.inner_smul_right (a i) v (b i)

theorem inner_sum_left {x : X} (v : E.Fiber x) (a : Fin n → ℂ) (b : Fin n → E.Fiber x) :
    m.inner (∑ i, a i • b i) v = ∑ i, star (a i) * m.inner (b i) v := by
  rw [← m.conj_symm, inner_sum_right, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, m.conj_symm]
  rfl

theorem gram_frameComb {x : X} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → E.Fiber x) :
    m.gram (frameComb A b) = Aᴴ * m.gram b * A := by
  ext j k
  simp only [gram, Matrix.of_apply, frameComb, Matrix.mul_apply, Matrix.conjTranspose_apply,
    inner_sum_right, inner_sum_left, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _, Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The Gram matrix of a linearly independent family is positive definite. -/
theorem posDef_gram {x : X} {b : Fin n → E.Fiber x} (hb : LinearIndependent ℂ b) :
    (m.gram b).PosDef := by
  have hs (a : Fin n → ℂ) : star a ⬝ᵥ (m.gram b *ᵥ a) =
      m.inner (∑ i, a i • b i) (∑ i, a i • b i) := by
    rw [inner_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum_right]
    refine congrArg (star (a i) * ·) ?_
    change ∑ j, m.inner (b i) (b j) * a j = _
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun a ha => ?_
  · ext i j
    exact m.conj_symm (b i) (b j)
  · rw [hs]
    set v := ∑ i, a i • b i with hv
    have hv0 : v ≠ 0 := fun h0 => ha (funext (Fintype.linearIndependent_iff.1 hb a h0))
    have h1 : 0 ≤ (m.inner v v).re := (m.core x).re_inner_nonneg v
    have h2 : (m.inner v v).im = 0 := by
      have := congrArg Complex.im (m.conj_symm v v)
      rw [Complex.conj_im] at this
      linarith
    have h3 : m.inner v v ≠ 0 := fun h0 => hv0 (m.eq_zero_of_inner_self h0)
    refine Complex.pos_iff.2 ⟨lt_of_le_of_ne h1 fun h0 => h3 (Complex.ext h0.symm h2), h2.symm⟩

/-- A family with Gram matrix `1` is linearly independent. -/
theorem linearIndependent_of_gram {x : X} {b : Fin n → E.Fiber x} (hb : m.gram b = 1) :
    LinearIndependent ℂ b := by
  refine Fintype.linearIndependent_iff.2 fun a ha j => ?_
  have h1 := m.inner_sum_right (b j) a b
  rw [ha, m.inner_zero_right] at h1
  have h2 (i : Fin n) : m.inner (b j) (b i) = if j = i then 1 else 0 := by
    have := congrFun (congrFun hb j) i
    rwa [Matrix.one_apply] at this
  simpa [h2] using h1.symm

end EquivariantVectorBundle.InvariantInnerProduct

/-! ### The space of orthonormal frames -/

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] {X : Type u} [TopologicalSpace X]
  [MulAction Γ X] [ContinuousSMul Γ X] {E : EquivariantVectorBundle.{u, v, 0, t} ℂ Γ X}

/-- The orthonormal families of `n` vectors in the fibres of a complex vector bundle with an
invariant inner product. -/
structure OrthonormalFrame (m : E.InvariantInnerProduct) (n : ℕ) where
  /-- The base point. -/
  base : X
  /-- The vectors in the fibre over the base point. -/
  vec : Fin n → E.Fiber base
  gram_vec : m.gram vec = 1

namespace OrthonormalFrame

variable {m : E.InvariantInnerProduct} {n : ℕ}

/-- The vectors of a frame, as points of the total space. -/
def point (q : OrthonormalFrame m n) (i : Fin n) : E.Total :=
  ⟨q.base, q.vec i⟩

theorem ext_point {q q' : OrthonormalFrame m n} (h : q.base = q'.base)
    (h' : ∀ i, q.point i = q'.point i) : q = q' := by
  obtain ⟨x, b, hb⟩ := q
  obtain ⟨x', b', hb'⟩ := q'
  obtain rfl : x = x' := h
  obtain rfl : b = b' := funext fun i => TotalSpace.mk_injective (F := Unit) x (h' i)
  rfl

/-- The topology of the space of frames as a subspace of `X × Eⁿ`. -/
instance : TopologicalSpace (OrthonormalFrame m n) :=
  .induced (fun q => (q.base, q.point)) inferInstance

theorem isEmbedding_point :
    IsEmbedding fun q : OrthonormalFrame m n => (q.base, q.point) :=
  ⟨⟨rfl⟩, fun _ _ h => ext_point (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h))⟩

theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {T : Z → OrthonormalFrame m n} :
    Continuous T ↔ (Continuous fun z => (T z).base) ∧ ∀ i, Continuous fun z => (T z).point i := by
  rw [isEmbedding_point.continuous_iff, continuous_prodMk]
  exact and_congr_right fun _ => continuous_pi_iff

theorem continuous_base : Continuous (base : OrthonormalFrame m n → X) :=
  (continuous_iff.1 continuous_id).1

theorem continuous_point (i : Fin n) : Continuous fun q : OrthonormalFrame m n => q.point i :=
  (continuous_iff.1 continuous_id).2 i

/-- The linear map `ℂⁿ → E_x`, `a ↦ ∑ᵢ a_i b_i`, of a frame `b`. -/
def linearMap (q : OrthonormalFrame m n) : (Fin n → ℂ) →ₗ[ℂ] E.Fiber q.base :=
  Fintype.linearCombination ℂ q.vec

theorem linearMap_apply (q : OrthonormalFrame m n) (a : Fin n → ℂ) :
    q.linearMap a = ∑ i, a i • q.vec i :=
  rfl

theorem linearIndependent (q : OrthonormalFrame m n) : LinearIndependent ℂ q.vec :=
  m.linearIndependent_of_gram q.gram_vec

theorem bijective_linearMap (q : OrthonormalFrame m n)
    (hE : Module.finrank ℂ (E.Fiber q.base) = n) : Function.Bijective q.linearMap := by
  have h1 : Function.Injective q.linearMap :=
    linearIndependent_iff_injective_fintypeLinearCombination.1 q.linearIndependent
  exact ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_fin_fun, hE])).1 h1⟩

/-! ### The action of the unitary group -/

theorem gram_frameComb_unitary {x : X} {b : Fin n → E.Fiber x} (hb : m.gram b = 1)
    (u : unitaryGroup (Fin n) ℂ) : m.gram (frameComb (u : Matrix (Fin n) (Fin n) ℂ) b) = 1 := by
  rw [m.gram_frameComb, hb, mul_one]
  exact Matrix.mem_unitaryGroup_iff'.1 u.2

/-- The unitary group acts on the frames by `(u b)_j = ∑ᵢ (u⁻¹)_{ij} b_i`. -/
instance : MulAction (unitaryGroup (Fin n) ℂ) (OrthonormalFrame m n) where
  smul u q := ⟨q.base, frameComb ((u⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) q.vec,
    gram_frameComb_unitary q.gram_vec _⟩
  one_smul q := ext_point rfl fun i => congrArg (TotalSpace.mk q.base) (by
    change frameComb ((1⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) q.vec i = _
    rw [inv_one]
    exact congrFun (frameComb_one q.vec) i)
  mul_smul u u' q := ext_point rfl fun i => congrArg (TotalSpace.mk q.base) (by
    change frameComb (((u * u')⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) q.vec i = _
    rw [_root_.mul_inv_rev]
    exact congrFun (frameComb_mul _ _ q.vec) i)

@[simp]
theorem base_unitary_smul (u : unitaryGroup (Fin n) ℂ) (q : OrthonormalFrame m n) :
    (u • q).base = q.base :=
  rfl

theorem vec_unitary_smul (u : unitaryGroup (Fin n) ℂ) (q : OrthonormalFrame m n) :
    (u • q).vec = frameComb ((u⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) q.vec :=
  rfl

/-- The linear map of the frame `u b` is the composition of the linear map of `b` with `u⁻¹`. -/
theorem linearMap_unitary_smul (u : unitaryGroup (Fin n) ℂ) (q : OrthonormalFrame m n)
    (a : Fin n → ℂ) : (u • q).linearMap ((u : Matrix (Fin n) (Fin n) ℂ) *ᵥ a) = q.linearMap a := by
  rw [linearMap_apply, linearMap_apply, vec_unitary_smul]
  change ∑ j, ((u : Matrix (Fin n) (Fin n) ℂ) *ᵥ a) j • frameComb
    ((u⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) q.vec j = _
  simp only [frameComb, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_smul, ← Finset.sum_smul]
  refine congrArg (· • q.vec i) ?_
  have h1 : ((u⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ
      ((u : Matrix (Fin n) (Fin n) ℂ) *ᵥ a) = a := by
    rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
      Matrix.one_mulVec]
  refine Eq.trans ?_ (congrFun h1 i)
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem eq_one_of_unitary_smul_eq {u : unitaryGroup (Fin n) ℂ} {q : OrthonormalFrame m n}
    (h : u • q = q) : u = 1 := by
  have h1 (a : Fin n → ℂ) : (u : Matrix (Fin n) (Fin n) ℂ) *ᵥ a = a := by
    have h2 (q' : OrthonormalFrame m n) (hq : q' = q) (c : Fin n → ℂ)
        (hc : (⟨q'.base, q'.linearMap c⟩ : E.Total) = ⟨q.base, q.linearMap a⟩) : c = a := by
      subst hq
      exact linearIndependent_iff_injective_fintypeLinearCombination.1 q'.linearIndependent
        (TotalSpace.mk_injective (F := Unit) _ hc)
    exact h2 _ h _ (congrArg (TotalSpace.mk q.base) (q.linearMap_unitary_smul u a))
  refine Subtype.ext (Matrix.ext_of_mulVec_single fun i => ?_)
  rw [h1]
  exact (Matrix.one_mulVec _).symm

/-- Two frames of a fibre of dimension `n` differ by a unitary matrix. -/
theorem exists_unitary_smul_eq (hE : ∀ x, Module.finrank ℂ (E.Fiber x) = n)
    {q q' : OrthonormalFrame m n} (h : q.base = q'.base) :
    ∃ u : unitaryGroup (Fin n) ℂ, u • q = q' := by
  obtain ⟨x, b, hb⟩ := q
  obtain ⟨x', b', hb'⟩ := q'
  obtain rfl : x = x' := h
  choose a ha using fun j => ((⟨x, b, hb⟩ : OrthonormalFrame m n).bijective_linearMap (hE x)).2
    (b' j)
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => a j i
  have hA : frameComb A b = b' := funext ha
  have h1 := m.gram_frameComb A b
  rw [hA, hb, hb', mul_one] at h1
  let u : unitaryGroup (Fin n) ℂ := ⟨A, Matrix.mem_unitaryGroup_iff'.2 h1.symm⟩
  refine ⟨u⁻¹, ext_point rfl fun i => congrArg (TotalSpace.mk x) ?_⟩
  change frameComb ((u⁻¹⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) b i = b' i
  rw [inv_inv]
  exact congrFun hA i

instance : ContinuousSMul (unitaryGroup (Fin n) ℂ) (OrthonormalFrame m n) := by
  let Z := unitaryGroup (Fin n) ℂ × OrthonormalFrame m n
  have h1 : Continuous fun z : Z => z.2.base := continuous_base.comp continuous_snd
  have h2 (i j : Fin n) : Continuous fun z : Z =>
      ((z.1⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j := by
    have h3 : Continuous fun z : Z => z.1⁻¹ := continuous_fst.inv
    have h4 : Continuous fun u : unitaryGroup (Fin n) ℂ => (u : Matrix (Fin n) (Fin n) ℂ) i j :=
      continuous_subtype_val.matrix_elem i j
    exact h4.comp h3
  refine ⟨continuous_iff.2 ⟨h1, fun j => ?_⟩⟩
  exact E.continuous_sum Finset.univ h1 (fun i z => _) (fun i _ => h2 i j)
    (fun i z => z.2.vec i) fun i _ => (continuous_point i).comp continuous_snd

/-! ### The action of the group `Γ` -/

/-- The linear isomorphism `E_x ≅ E_{γ x}` given by the translation with `γ`. -/
def translate (E : EquivariantVectorBundle.{u, v, 0, t} ℂ Γ X) (γ : Γ) (x : X) :
    E.Fiber x ≃ₗ[ℂ] E.Fiber (γ • x) :=
  (E.linearEquivAt_smul γ x).choose

omit [ContinuousSMul Γ X] in
theorem smul_mk_translate (γ : Γ) (x : X) (v : E.Fiber x) :
    γ • (⟨x, v⟩ : E.Total) = ⟨γ • x, translate E γ x v⟩ :=
  (E.linearEquivAt_smul γ x).choose_spec v

theorem gram_translate {x : X} (γ : Γ) (b : Fin n → E.Fiber x) :
    m.gram (fun i => translate E γ x (b i)) = m.gram b := by
  ext i j
  exact m.inner_of_smul_eq (smul_mk_translate γ x _) (smul_mk_translate γ x _)

/-- The action of `Γ` on the frames, `(γ b)_i = γ b_i`. -/
instance : MulAction Γ (OrthonormalFrame m n) where
  smul γ q := ⟨γ • q.base, fun i => translate E γ q.base (q.vec i),
    (gram_translate γ q.vec).trans q.gram_vec⟩
  one_smul q := ext_point (one_smul Γ q.base) fun i =>
    (smul_mk_translate 1 q.base (q.vec i)).symm.trans (one_smul Γ _)
  mul_smul γ δ q := ext_point (mul_smul γ δ q.base) fun i => by
    refine (smul_mk_translate (γ * δ) q.base (q.vec i)).symm.trans ?_
    rw [mul_smul, smul_mk_translate δ]
    exact smul_mk_translate γ _ _

@[simp]
theorem base_smul (γ : Γ) (q : OrthonormalFrame m n) : (γ • q).base = γ • q.base :=
  rfl

theorem point_smul (γ : Γ) (q : OrthonormalFrame m n) (i : Fin n) :
    (γ • q).point i = γ • q.point i :=
  (smul_mk_translate γ q.base (q.vec i)).symm

theorem mk_linearMap_smul (γ : Γ) (q : OrthonormalFrame m n) (a : Fin n → ℂ) :
    (⟨γ • q.base, (γ • q).linearMap a⟩ : E.Total) = γ • ⟨q.base, q.linearMap a⟩ := by
  rw [smul_mk_translate]
  refine congrArg (TotalSpace.mk _) ?_
  rw [linearMap_apply, linearMap_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm

instance : ContinuousSMul Γ (OrthonormalFrame m n) := by
  refine ⟨continuous_iff.2 ⟨continuous_fst.smul (continuous_base.comp continuous_snd),
    fun i => ?_⟩⟩
  simp only [point_smul]
  exact continuous_fst.smul ((continuous_point i).comp continuous_snd)

/-- The two actions commute. -/
theorem smul_unitary_smul (γ : Γ) (u : unitaryGroup (Fin n) ℂ) (q : OrthonormalFrame m n) :
    γ • (u • q) = u • (γ • q) :=
  ext_point rfl fun i => congrArg (TotalSpace.mk (γ • q.base))
    (map_frameComb (translate E γ q.base).toLinearMap _ q.vec i)

/-! ### Polar frames -/

variable (m) in
/-- **The polar frame** of a linearly independent family in a fibre: the orthonormal family obtained
from `b` by the inverse square root of the Gram matrix. -/
def polar (x : X) (b : Fin n → E.Fiber x) (hb : LinearIndependent ℂ b) : OrthonormalFrame m n where
  base := x
  vec := frameComb (inverseSqrt (m.gram b)) b
  gram_vec := by
    rw [m.gram_frameComb]
    exact conjTranspose_inverseSqrt_mul (m.posDef_gram hb)

@[simp]
theorem base_polar (x : X) (b : Fin n → E.Fiber x) (hb : LinearIndependent ℂ b) :
    (polar m x b hb).base = x :=
  rfl

/-- An orthonormal frame is its own polar frame. -/
theorem polar_vec (q : OrthonormalFrame m n) : polar m q.base q.vec q.linearIndependent = q := by
  refine ext_point rfl fun i => congrArg (TotalSpace.mk q.base) ?_
  change frameComb (inverseSqrt (m.gram q.vec)) q.vec i = _
  rw [q.gram_vec, inverseSqrt_one, frameComb_one]

theorem polar_congr {x x' : X} {b : Fin n → E.Fiber x} {b' : Fin n → E.Fiber x'}
    (hb : LinearIndependent ℂ b) (hb' : LinearIndependent ℂ b') (hx : x = x')
    (h : ∀ i, (⟨x, b i⟩ : E.Total) = ⟨x', b' i⟩) : polar m x b hb = polar m x' b' hb' := by
  subst hx
  obtain rfl : b = b' := funext fun i => TotalSpace.mk_injective (F := Unit) x (h i)
  rfl

/-- The polar frame depends continuously on the family. -/
theorem continuous_polar {Z : Type*} [TopologicalSpace Z] {r : Z → X} (hr : Continuous r)
    {b : ∀ z, Fin n → E.Fiber (r z)} (hb : ∀ z, LinearIndependent ℂ (b z))
    (hc : ∀ i, Continuous fun z => (⟨r z, b z i⟩ : E.Total)) :
    Continuous fun z => polar m (r z) (b z) (hb z) := by
  have h1 : Continuous fun z => m.gram (b z) := by
    refine continuous_matrix fun i j => ?_
    exact continuousOn_univ.1 (m.continuousOn_inner hr.continuousOn (hc i).continuousOn
      (hc j).continuousOn)
  have h2 := continuous_inverseSqrt h1 fun z => m.posDef_gram (hb z)
  refine continuous_iff.2 ⟨hr, fun j => ?_⟩
  exact E.continuous_sum Finset.univ hr (fun i z => inverseSqrt (m.gram (b z)) i j)
    (fun i _ => (continuous_apply_apply i j).comp h2) (fun i z => b z i) fun i _ => hc i

omit [ContinuousSMul Γ X] in
theorem linearIndependent_frameComb {x : X} {b : Fin n → E.Fiber x} (hb : LinearIndependent ℂ b)
    (u : unitaryGroup (Fin n) ℂ) :
    LinearIndependent ℂ (frameComb (u : Matrix (Fin n) (Fin n) ℂ) b) := by
  refine Fintype.linearIndependent_iff.2 fun a ha => ?_
  have h1 : ∑ i, ((u : Matrix (Fin n) (Fin n) ℂ) *ᵥ a) i • b i = 0 := by
    rw [← ha]
    simp only [frameComb, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_smul, ← Finset.sum_smul]
    refine congrArg (· • b i) ?_
    change ∑ j, u.1 i j * a j = _
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 : (u : Matrix (Fin n) (Fin n) ℂ) *ᵥ a = 0 :=
    funext (Fintype.linearIndependent_iff.1 hb _ h1)
  have h3 := congrArg (fun c => (u : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ c) h2
  beta_reduce at h3
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero,
    show (u : Matrix (Fin n) (Fin n) ℂ)ᴴ * (u : Matrix (Fin n) (Fin n) ℂ) = 1 from
      Matrix.mem_unitaryGroup_iff'.1 u.2, Matrix.one_mulVec] at h3
  exact congrFun h3

/-- Polar frames are compatible with the action of the unitary group. -/
theorem polar_frameComb {x : X} {b : Fin n → E.Fiber x} (hb : LinearIndependent ℂ b)
    (u : unitaryGroup (Fin n) ℂ) :
    polar m x (frameComb ((u⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) b)
      (linearIndependent_frameComb hb u⁻¹) = u • polar m x b hb := by
  refine ext_point rfl fun i => congrArg (TotalSpace.mk x) ?_
  change frameComb _ (frameComb _ b) i = frameComb _ (frameComb _ b) i
  rw [m.gram_frameComb, inverseSqrt_conj (m.posDef_gram hb) (u⁻¹).2, ← frameComb_mul,
    ← frameComb_mul, ← mul_assoc, ← mul_assoc,
    show ((u⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      ((u⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 from
        Matrix.mem_unitaryGroup_iff.1 (u⁻¹).2, one_mul]

/-- Polar frames are compatible with the action of `Γ`. -/
theorem polar_translate (γ : Γ) {x : X} {b : Fin n → E.Fiber x} (hb : LinearIndependent ℂ b) :
    polar m (γ • x) (fun i => translate E γ x (b i))
      (hb.map' (translate E γ x).toLinearMap (translate E γ x).ker) = γ • polar m x b hb := by
  refine ext_point rfl fun i => congrArg (TotalSpace.mk (γ • x)) ?_
  change frameComb _ _ i = translate E γ x (frameComb _ b i)
  rw [gram_translate]
  exact (map_frameComb (translate E γ x).toLinearMap _ b i).symm

end OrthonormalFrame

end TopComb
