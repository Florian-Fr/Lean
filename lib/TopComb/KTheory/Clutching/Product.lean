module

public import TopComb.KTheory.Clutching.Construction
public import TopComb.KTheory.Clutching.Class

@[expose] public section

/-!
# Sums and products of clutched bundles over `X × S²`

Atiyah, *K-Theory*, §2.2; Atiyah–Bott, *On the periodicity theorem for complex vector bundles*
(1964), §2. We compute the classes of standard clutchings `clutch G` in `K(X × S²)`.

* `TopComb.KTheory.ClutchPath.equivalent_of_reindex`, `TopComb.KTheory.clutch_reindex`:
  reindexing a clutching path does not change its class;
* `TopComb.KTheory.ClutchPath.kron`, `ClutchPath.kron_idem`: Kronecker products of clutching
  paths;
* `TopComb.KTheory.toK_clutch_diag`: the clutching of `diag(G, G')` has class
  `[clutch G] + [clutch G']`;
* `TopComb.KTheory.toK_clutch_one`: the clutching of the identity is trivial;
* `TopComb.KTheory.toK_clutch_mul`: `[clutch (G G')] + n = [clutch G] + [clutch G']`, by a
  rotation homotopy from `diag(G G', 1)` to `diag(G, G')`;
* `TopComb.KTheory.toK_clutch_constMul`: multiplying a clutching function on the left by an
  invertible family independent of the circle coordinate does not change the class;
* `TopComb.KTheory.bottK`: the class `[H]` of the Hopf bundle, clutched by `z`;
* `TopComb.KTheory.toK_mul_bottK`: `[c] [H]` for an arbitrary clutching path `c`, computed by
  reducing the Kronecker product of `c` with the Hopf clutching to a trivial bundle;
* `TopComb.KTheory.toK_clutch_circSmul`, `toK_clutch_pow_smul`: `[clutch (zⁿ G)] = [clutch G] [H]ⁿ`;
* `TopComb.KTheory.bottK_sub_one_sq`: `([H] - 1)² = 0`;
* `TopComb.KTheory.toK_clutch_projLoop`: the clutching by `z Q + (1 - Q)` of an idempotent family
  `Q` on `X` has class `[Q] [H] + [1 - Q]`.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix
open scoped Kronecker

variable {X : Type} [TopologicalSpace X]
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-! ### Reindexing -/

section Submatrix

variable {m n : Type} [Fintype m] [Fintype n] (M N : Matrix n n ℂ) (σ : m ≃ n)

omit [Fintype m] in
theorem mul_submatrix_id_equiv : M * N.submatrix id σ = (M * N).submatrix id σ := by
  ext i j; simp [Matrix.mul_apply]

omit [Fintype m] in
theorem submatrix_equiv_id_mul : M.submatrix σ id * N = (M * N).submatrix σ id := by
  ext i j; simp [Matrix.mul_apply]

theorem submatrix_id_equiv_mul_submatrix_equiv_id :
    M.submatrix id σ * N.submatrix σ id = M * N := by
  simp [submatrix_mul_equiv M N id σ id]

omit [Fintype m] in
theorem submatrix_equiv_id_mul_submatrix_id_equiv :
    M.submatrix σ id * N.submatrix id σ = (M * N).submatrix σ σ := by
  ext i j; simp [Matrix.mul_apply]

theorem submatrix_id_equiv_mul_submatrix_equiv :
    M.submatrix id σ * N.submatrix σ σ = (M * N).submatrix id σ :=
  submatrix_mul_equiv M N id σ σ

theorem submatrix_equiv_mul_submatrix_equiv_id :
    M.submatrix σ σ * N.submatrix σ id = (M * N).submatrix σ id :=
  submatrix_mul_equiv M N σ σ id

end Submatrix

namespace ClutchPath

variable [CompactSpace X] [T2Space X]

/-- **Reindexing.** A clutching path whose bases and clutching function are obtained from those of
another one by a bijection of the index sets has an equivalent family. -/
theorem equivalent_of_reindex (c : ClutchPath X α) (c' : ClutchPath X β) (σ : α ≃ β)
    (h₀ : ∀ x, c.base₀ x = (c'.base₀ x).submatrix σ σ)
    (h₁ : ∀ x, c.base₁ x = (c'.base₁ x).submatrix σ σ)
    (hF : ∀ x z, c.path (x, 1, z) = (c'.path (x, 1, z)).submatrix σ σ) :
    c.idem.Equivalent c'.idem := by
  have hpair : ∀ (Q : IdemFamily X β) (Q' : IdemFamily X α), (∀ x, Q' x = (Q x).submatrix σ σ) →
      ∀ x, IsEquivPair (Q' x) (Q x) ((Q x).submatrix id σ) ((Q x).submatrix σ id) := by
    intro Q Q' hQ x
    rw [hQ x]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [submatrix_id_equiv_mul_submatrix_equiv_id, Q.mul_self]
    · rw [submatrix_equiv_id_mul_submatrix_id_equiv, Q.mul_self]
    · rw [mul_submatrix_id_equiv, Q.mul_self]
    · rw [submatrix_id_equiv_mul_submatrix_equiv, Q.mul_self]
    · rw [submatrix_equiv_mul_submatrix_equiv_id, Q.mul_self]
    · rw [submatrix_equiv_id_mul, Q.mul_self]
  refine c.equivalent_of_intertwine c'
    ⟨fun x => (c'.base₀ x).submatrix id σ, c'.base₀.continuous.matrix_submatrix _ _⟩
    ⟨fun x => (c'.base₁ x).submatrix id σ, c'.base₁.continuous.matrix_submatrix _ _⟩
    ⟨fun x => (c'.base₀ x).submatrix σ id, c'.base₀.continuous.matrix_submatrix _ _⟩
    ⟨fun x => (c'.base₁ x).submatrix σ id, c'.base₁.continuous.matrix_submatrix _ _⟩
    (hpair c'.base₀ c.base₀ h₀) (hpair c'.base₁ c.base₁ h₁) (fun x z => ?_)
  simp only [ContinuousMap.coe_mk]
  rw [hF, mul_submatrix_id_equiv, submatrix_id_equiv_mul_submatrix_equiv, c'.path_one]

/-! ### Kronecker products -/

omit [CompactSpace X] [T2Space X] in
/-- The Kronecker product of clutching paths. -/
def kron (c : ClutchPath X α) (d : ClutchPath X β) : ClutchPath X (α × β) where
  base₀ := c.base₀.kron d.base₀
  base₁ := c.base₁.kron d.base₁
  path := ⟨fun p => c.path p ⊗ₖ d.path p,
    MvNEquiv.continuous_kronecker c.path.continuous d.path.continuous⟩
  det_ne_zero p := by
    simp only [ContinuousMap.coe_mk, det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ (c.det_ne_zero p)) (pow_ne_zero _ (d.det_ne_zero p))
  path_zero x z := by simp [c.path_zero, d.path_zero]
  path_one x z := by
    simp only [ContinuousMap.coe_mk, IdemFamily.kron_apply]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, c.path_one, d.path_one]

omit [CompactSpace X] [T2Space X] in
theorem kron_path (c : ClutchPath X α) (d : ClutchPath X β) (p : X × unitInterval × Circle) :
    (c.kron d).path p = c.path p ⊗ₖ d.path p := rfl

theorem kron_idem (c : ClutchPath X α) (d : ClutchPath X β) :
    (c.kron d).idem = c.idem.kron d.idem := by
  ext1 q
  obtain ⟨p, rfl⟩ := suspMap_surjective q
  simp only [idem_suspMap, IdemFamily.kron_apply, cyl_apply]
  change c.path p ⊗ₖ d.path p * (c.base₀ p.1 ⊗ₖ d.base₀ p.1) * (c.path p ⊗ₖ d.path p)⁻¹ = _
  rw [inv_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

end ClutchPath

/-! ### Classes of standard clutchings -/

theorem clutch_congr {G G' : C(X × Circle, Matrix α α ℂ)} (h : G = G') (hG : ∀ p, (G p).det ≠ 0)
    (hG' : ∀ p, (G' p).det ≠ 0) : clutch G hG = clutch G' hG' := by
  subst h; rfl

variable [CompactSpace X] [T2Space X]

/-- Reindexing a clutching function by a bijection does not change the clutched family up to
equivalence. -/
theorem clutch_reindex (G : C(X × Circle, Matrix β β ℂ)) (hG : ∀ p, (G p).det ≠ 0) (σ : α ≃ β)
    (G' : C(X × Circle, Matrix α α ℂ)) (hG' : ∀ p, (G' p).det ≠ 0)
    (h : ∀ p, G' p = (G p).submatrix σ σ) :
    (clutch G' hG').idem.Equivalent (clutch G hG).idem := by
  have hb : ∀ x : X, trivBase X α x = (trivBase X β x).submatrix (Equiv.sumCongr σ σ)
      (Equiv.sumCongr σ σ) := fun x => by
    ext (i | i) (j | j) <;> simp [trivBase, Matrix.one_apply]
  refine ClutchPath.equivalent_of_reindex _ _ (Equiv.sumCongr σ σ) hb hb fun x z => ?_
  rw [clutch_path_one, clutch_path_one, h, inv_submatrix_equiv]
  ext (i | i) (j | j) <;> simp

omit [CompactSpace X] [T2Space X] in
/-- The block-diagonal clutching function `diag(G, G')`. -/
def diagFun (G : C(X × Circle, Matrix α α ℂ)) (G' : C(X × Circle, Matrix β β ℂ)) :
    C(X × Circle, Matrix (α ⊕ β) (α ⊕ β) ℂ) :=
  ⟨fun p => fromBlocks (G p) 0 0 (G' p), Continuous.matrix_fromBlocks G.continuous
    continuous_const continuous_const G'.continuous⟩

omit [CompactSpace X] [T2Space X] in
theorem diagFun_det_ne_zero {G : C(X × Circle, Matrix α α ℂ)} {G' : C(X × Circle, Matrix β β ℂ)}
    (hG : ∀ p, (G p).det ≠ 0) (hG' : ∀ p, (G' p).det ≠ 0) (p : X × Circle) :
    (diagFun G G' p).det ≠ 0 := by
  simp only [diagFun, ContinuousMap.coe_mk, det_fromBlocks_zero₁₂]
  exact mul_ne_zero (hG p) (hG' p)

/-- **Additivity of clutching**: the clutching of `diag(G, G')` is equivalent to the sum of the
clutchings of `G` and `G'`. -/
theorem equivalent_clutch_diag (G : C(X × Circle, Matrix α α ℂ))
    (G' : C(X × Circle, Matrix β β ℂ)) (hG : ∀ p, (G p).det ≠ 0) (hG' : ∀ p, (G' p).det ≠ 0) :
    (clutch (diagFun G G') (diagFun_det_ne_zero hG hG')).idem.Equivalent
      ((clutch G hG).blockDiag (clutch G' hG')).idem := by
  refine ClutchPath.equivalent_of_reindex _ _ (Equiv.sumSumSumComm α β α β) (fun x => ?_)
    (fun x => ?_) (fun x z => ?_)
  · ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [trivBase, ClutchPath.blockDiag, clutch, Matrix.one_apply]
  · ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [trivBase, ClutchPath.blockDiag, clutch, Matrix.one_apply]
  · change (clutch (diagFun G G') _).path (x, 1, z) =
      (fromBlocks ((clutch G hG).path (x, 1, z)) 0 0 ((clutch G' hG').path (x, 1, z))).submatrix
        _ _
    rw [clutch_path_one, clutch_path_one, clutch_path_one]
    simp only [diagFun, ContinuousMap.coe_mk]
    rw [ClutchPath.inv_fromBlocks_diag (hG _) (hG' _)]
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp

theorem toK_clutch_diag (G : C(X × Circle, Matrix α α ℂ))
    (G' : C(X × Circle, Matrix β β ℂ)) (hG : ∀ p, (G p).det ≠ 0) (hG' : ∀ p, (G' p).det ≠ 0) :
    (clutch (diagFun G G') (diagFun_det_ne_zero hG hG')).idem.toK =
      (clutch G hG).idem.toK + (clutch G' hG').idem.toK := by
  rw [(equivalent_clutch_diag G G' hG hG').toK_eq, ClutchPath.blockDiag_idem,
    IdemFamily.toK_blockDiag]

omit [CompactSpace X] [T2Space X] in
theorem toK_trivBase : (trivBase X α).toK = (Fintype.card α : K X) := by
  rw [trivBase, IdemFamily.toK_blockDiag, IdemFamily.toK_one, IdemFamily.toK_zero, add_zero]

/-- The clutching of the identity is the trivial bundle. -/
theorem toK_clutch_one (h : ∀ p, ((1 : C(X × Circle, Matrix α α ℂ)) p).det ≠ 0) :
    (clutch 1 h).idem.toK = (Fintype.card α : K (X × Sphere2)) := by
  have e : (clutch 1 h).idem = (trivBase X α).comp ⟨Prod.fst, continuous_fst⟩ := by
    ext1 q
    obtain ⟨⟨x, t, z⟩, rfl⟩ := suspMap_surjective q
    rw [ClutchPath.idem_suspMap, ClutchPath.cyl_apply]
    change rotPath ((1 : C(X × Circle, Matrix α α ℂ)) (x, z)) (invFamily 1 h (x, z)) _ *
      trivBase X α x * (rotPath _ _ _)⁻¹ = trivBase X α x
    have h1 : rotPath (1 : Matrix α α ℂ) 1 (Real.pi * t / 2) = 1 := by
      rw [rotPath, fromBlocks_one, Matrix.mul_one, Matrix.one_mul, rotMat_mul_rotMat_neg]
    simp only [invFamily_apply, ContinuousMap.one_apply, inv_one, h1, Matrix.one_mul,
      Matrix.mul_one]
  rw [e, IdemFamily.toK_comp, toK_trivBase, map_natCast]

/-! ### Products and the Bott class -/

omit [CompactSpace X] [T2Space X] in
theorem det_rotPath (A B : Matrix α α ℂ) (θ : ℝ) : (rotPath A B θ).det = A.det * B.det := by
  have hR : (rotMat α θ).det * (rotMat α (-θ)).det = 1 := by
    rw [← det_mul, rotMat_mul_rotMat_neg, det_one]
  simp only [rotPath, det_mul, det_fromBlocks_zero₁₂, det_one, mul_one]
  linear_combination (A.det * B.det) * hR

/-- **Multiplicativity of clutching**: `[clutch (G G')] + n = [clutch G] + [clutch G']`, by the
rotation homotopy `diag(G, 1) R(θ) diag(G', 1) R(-θ)` from `diag(G G', 1)` to `diag(G, G')`. -/
theorem toK_clutch_mul (G G' : C(X × Circle, Matrix α α ℂ)) (hG : ∀ p, (G p).det ≠ 0)
    (hG' : ∀ p, (G' p).det ≠ 0) (hGG' : ∀ p, ((G * G') p).det ≠ 0) :
    (clutch (G * G') hGG').idem.toK + Fintype.card α =
      (clutch G hG).idem.toK + (clutch G' hG').idem.toK := by
  have h1 : ∀ p, ((1 : C(X × Circle, Matrix α α ℂ)) p).det ≠ 0 := fun p => by simp
  let H : C(unitInterval × X × Circle, Matrix (α ⊕ α) (α ⊕ α) ℂ) :=
    ⟨fun q => rotPath (G q.2) (G' q.2) (Real.pi * q.1 / 2), by
      unfold rotPath
      have hθ : Continuous fun q : unitInterval × X × Circle => Real.pi * (q.1 : ℝ) / 2 := by
        fun_prop
      exact (((Continuous.matrix_fromBlocks (G.continuous.comp continuous_snd) continuous_const
        continuous_const continuous_const).matrix_mul (continuous_rotMat.comp hθ)).matrix_mul
        (Continuous.matrix_fromBlocks (G'.continuous.comp continuous_snd) continuous_const
          continuous_const continuous_const)).matrix_mul (continuous_rotMat.comp hθ.neg)⟩
  have hH : ∀ q, (H q).det ≠ 0 := fun q => by
    change (rotPath _ _ _).det ≠ 0
    rw [det_rotPath]
    exact mul_ne_zero (hG _) (hG' _)
  have hhom := clutch_homotopic H hH (fun p => hH _) (fun p => hH _)
  have e0 : H.comp ⟨fun p => (0, p), by fun_prop⟩ = diagFun (G * G') 1 := by
    ext1 p
    change rotPath _ _ (Real.pi * ((0 : unitInterval) : ℝ) / 2) = _
    simp [rotPath, rotMat_zero, fromBlocks_multiply, diagFun]
  have e1 : H.comp ⟨fun p => (1, p), by fun_prop⟩ = diagFun G G' := by
    ext1 p
    change rotPath _ _ (Real.pi * ((1 : unitInterval) : ℝ) / 2) = _
    rw [Set.Icc.coe_one, mul_one, rotPath_pi_div_two]
    rfl
  rw [clutch_congr e0 _ (diagFun_det_ne_zero hGG' h1),
    clutch_congr e1 _ (diagFun_det_ne_zero hG hG')] at hhom
  rw [← toK_clutch_diag G G' hG hG', ← hhom.toK_eq, toK_clutch_diag (G * G') 1 hGG' h1,
    toK_clutch_one h1]

/-- Left multiplication of a clutching function by an invertible family independent of the
circle coordinate does not change the class. -/
theorem toK_clutch_constMul (C : C(X, Matrix α α ℂ)) (hC : ∀ x, (C x).det ≠ 0)
    (G G' : C(X × Circle, Matrix α α ℂ)) (hG : ∀ p, (G p).det ≠ 0)
    (hG' : ∀ p, (G' p).det ≠ 0) (h : ∀ p, G' p = C p.1 * G p) :
    (clutch G' hG').idem.toK = (clutch G hG).idem.toK := by
  refine (ClutchPath.equivalent_of_intertwine (clutch G hG) (clutch G' hG')
    (trivBase X α).toFun
    ⟨fun x => fromBlocks (C x) 0 0 0, Continuous.matrix_fromBlocks C.continuous
      continuous_const continuous_const continuous_const⟩
    (trivBase X α).toFun
    ⟨fun x => fromBlocks (C x)⁻¹ 0 0 0, Continuous.matrix_fromBlocks
      (invFamily C hC).continuous continuous_const continuous_const continuous_const⟩
    (fun x => ?_) (fun x => ?_) (fun x z => ?_)).toK_eq.symm
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [clutch, trivBase, fromBlocks_multiply]
  · have h1 := mul_inv_of_det_ne_zero (hC x)
    have h2 := inv_mul_of_det_ne_zero (hC x)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [clutch, trivBase, fromBlocks_multiply, h1, h2]
  · rw [clutch_path_one, clutch_path_one, h]
    simp [trivBase, fromBlocks_multiply]

namespace IdemFamily

omit [T2Space X] in
theorem toK_compl (e : IdemFamily X α) :
    e.compl.toK = (Fintype.card α : K X) - e.toK := by
  have h : (e.blockDiag e.compl).Equivalent (IdemFamily.one X α) := by
    refine ⟨⟨fun x => fromCols (e x) (1 - e x),
        continuous_fromCols e.continuous (continuous_const.sub e.continuous)⟩,
      ⟨fun x => fromRows (e x) (1 - e x),
        continuous_fromRows e.continuous (continuous_const.sub e.continuous)⟩,
      fun x => ⟨?_, ?_⟩⟩
    · simp only [ContinuousMap.coe_mk, fromCols_mul_fromRows, e.mul_self,
        one_sub_mul_one_sub_of_idem (e.mul_self x), one_apply]
      abel
    · simp only [ContinuousMap.coe_mk, fromRows_mul_fromCols, e.mul_self,
        one_sub_mul_one_sub_of_idem (e.mul_self x), mul_one_sub_self (e.mul_self x),
        one_sub_self_mul (e.mul_self x), blockDiag_apply, compl_apply]
  have := h.toK_eq
  rw [toK_blockDiag, toK_one] at this
  rw [← this]
  ring

end IdemFamily

/-! ### The Bott class and twisting by the coordinate -/

omit [CompactSpace X] [T2Space X] in
/-- The clutching function `z` of the Hopf bundle `H` on `S²`, over `X`. -/
def bottFun (X : Type) [TopologicalSpace X] : C(X × Circle, Matrix Unit Unit ℂ) :=
  ⟨fun p => (p.2 : ℂ) • (1 : Matrix Unit Unit ℂ), by fun_prop⟩

omit [CompactSpace X] [T2Space X] in
theorem bottFun_det_ne_zero (p : X × Circle) : (bottFun X p).det ≠ 0 := by
  simp [bottFun]

omit [CompactSpace X] [T2Space X] in
/-- The clutching path of the Hopf bundle over `X × S²`. -/
def bottClutch (X : Type) [TopologicalSpace X] : ClutchPath X (Unit ⊕ Unit) :=
  clutch (bottFun X) bottFun_det_ne_zero

/-- The class `[H]` of the Hopf bundle pulled back to `X × S²`. -/
def bottK (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] : K (X × Sphere2) :=
  (bottClutch X).idem.toK

/-- `β ⊕ β ≃ β × (Unit ⊕ Unit)`. -/
def sumEquivProdTwo (β : Type) : β ⊕ β ≃ β × (Unit ⊕ Unit) where
  toFun := Sum.elim (fun i => (i, Sum.inl ())) (fun i => (i, Sum.inr ()))
  invFun := fun p => Sum.elim (fun _ => Sum.inl p.1) (fun _ => Sum.inr p.1) p.2
  left_inv x := by cases x <;> rfl
  right_inv := by rintro ⟨i, u | u⟩ <;> rfl

omit [Fintype β] [DecidableEq β] in
@[simp]
theorem sumEquivProdTwo_inl (i : β) : sumEquivProdTwo β (Sum.inl i) = (i, Sum.inl ()) := rfl

omit [Fintype β] [DecidableEq β] in
@[simp]
theorem sumEquivProdTwo_inr (i : β) : sumEquivProdTwo β (Sum.inr i) = (i, Sum.inr ()) := rfl

theorem reduceFun_kron_bott (A F Q : Matrix β β ℂ) (z : ℂ) :
    fromBlocks (reduceFun Q (z • F) A) 0 0 1 =
      (reduceFun (Q ⊗ₖ fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 0)
        (F ⊗ₖ fromBlocks (z • (1 : Matrix Unit Unit ℂ)) 0 0 (z • 1)⁻¹)
        (A ⊗ₖ 1)).submatrix (sumEquivProdTwo β) (sumEquivProdTwo β) := by
  simp only [reduceFun, inv_kronecker, inv_one, ← mul_kronecker_mul, Matrix.one_mul,
    fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.smul_mul,
    Matrix.mul_smul]
  ext (i | i) (j | j) <;>
    simp [Matrix.one_apply, mul_comm]

namespace ClutchPath

omit [CompactSpace X] [T2Space X] in
/-- The clutching function `U⁻¹ (z F) Q₀ + (1 - Q₀)` of a clutching path twisted by the
coordinate `z`. -/
def twistFun (c : ClutchPath X β) : C(X × Circle, Matrix β β ℂ) :=
  ⟨fun p => reduceFun (c.base₀ p.1) ((p.2 : ℂ) • c.path (p.1, 1, p.2)) (c.endPt p.1), by
    unfold reduceFun
    have hU := (invFamily c.endPt fun x => c.det_ne_zero _).continuous
    refine Continuous.add (Continuous.matrix_mul (Continuous.matrix_mul (hU.comp continuous_fst)
      ((by fun_prop : Continuous fun p : X × Circle => (p.2 : ℂ)).smul
        (c.path.continuous.comp (by fun_prop)))) (c.base₀.continuous.comp continuous_fst)) ?_
    exact continuous_const.sub (c.base₀.continuous.comp continuous_fst)⟩

omit [CompactSpace X] [T2Space X] in
theorem twistFun_det_ne_zero (c : ClutchPath X β) (p : X × Circle) :
    (c.twistFun p).det ≠ 0 := by
  refine det_ne_zero_of_mul_eq_one (reduceFun_mul (c.base₀.mul_self p.1) ?_ (c.det_ne_zero _)
    ?_ (c.path_one _ _))
  · rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Circle.coe_ne_zero _)) (c.det_ne_zero _)
  · rw [Matrix.smul_mul, Matrix.mul_smul, c.path_one]

end ClutchPath

/-- **Twisting by the Bott class.** For a clutching path `c` with bases `Q₀`, `Q₁` and clutching
function `F`, `[c] [H] + n = [clutch (U⁻¹ (z F) Q₀ + 1 - Q₀)] + [Q₀]`, where `U = F(·, 1)`. -/
theorem toK_mul_bottK (c : ClutchPath X β) :
    c.idem.toK * bottK X + (Fintype.card β : K (X × Sphere2)) =
      (clutch c.twistFun c.twistFun_det_ne_zero).idem.toK +
        pull ⟨Prod.fst, continuous_fst⟩ c.base₀.toK := by
  have h1 : ∀ p, ((1 : C(X × Circle, Matrix β β ℂ)) p).det ≠ 0 := fun p => by simp
  set d := c.kron (bottClutch X) with hd
  have hk : d.idem.toK = c.idem.toK * bottK X := by
    rw [hd, ClutchPath.kron_idem, IdemFamily.toK_kron]
    rfl
  have hr := (d.equivalent_clutch_reduce).toK_eq
  rw [ClutchPath.blockDiag_idem, IdemFamily.toK_blockDiag, ClutchPath.const_idem,
    IdemFamily.toK_comp, IdemFamily.toK_compl] at hr
  have hb : d.base₀.toK = c.base₀.toK := by
    change (c.base₀.kron (trivBase X Unit)).toK = _
    rw [IdemFamily.toK_kron, toK_trivBase]
    simp
  have hσ := (clutch_reindex d.reduceClutchFun d.reduceClutchFun_det_ne_zero (sumEquivProdTwo β)
    (diagFun c.twistFun 1) (diagFun_det_ne_zero c.twistFun_det_ne_zero h1)
    (fun p => ?_)).toK_eq
  · rw [toK_clutch_diag c.twistFun 1 c.twistFun_det_ne_zero h1, toK_clutch_one h1] at hσ
    rw [hb, hk, map_sub, map_natCast] at hr
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one] at hr
    linear_combination hr - hσ
  · obtain ⟨x, z⟩ := p
    change fromBlocks (c.twistFun (x, z)) 0 0 1 = (reduceFun (c.base₀ x ⊗ₖ trivBase X Unit x)
      (c.path (x, 1, z) ⊗ₖ (bottClutch X).path (x, 1, z))
      (c.endPt x ⊗ₖ (bottClutch X).path (x, 1, 1))).submatrix _ _
    rw [bottClutch, clutch_path_one, clutch_path_one]
    simp only [bottFun, ContinuousMap.coe_mk, Circle.coe_one, one_smul, inv_one, fromBlocks_one,
      trivBase, IdemFamily.blockDiag_apply, IdemFamily.one_apply, IdemFamily.zero_apply]
    exact reduceFun_kron_bott _ _ _ _

omit [CompactSpace X] [T2Space X] in
/-- The clutching function `z G`. -/
def circSmul (G : C(X × Circle, Matrix α α ℂ)) : C(X × Circle, Matrix α α ℂ) :=
  ⟨fun p => (p.2 : ℂ) • G p, by fun_prop⟩

omit [CompactSpace X] [T2Space X] in
theorem circSmul_det_ne_zero {G : C(X × Circle, Matrix α α ℂ)} (hG : ∀ p, (G p).det ≠ 0)
    (p : X × Circle) : (circSmul G p).det ≠ 0 := by
  simp only [circSmul, ContinuousMap.coe_mk, det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Circle.coe_ne_zero _)) (hG p)

/-- **Twisting a standard clutching by `z` multiplies its class by `[H]`.** -/
theorem toK_clutch_circSmul (G : C(X × Circle, Matrix α α ℂ)) (hG : ∀ p, (G p).det ≠ 0) :
    (clutch (circSmul G) (circSmul_det_ne_zero hG)).idem.toK =
      (clutch G hG).idem.toK * bottK X := by
  have h1 : ∀ p, ((1 : C(X × Circle, Matrix α α ℂ)) p).det ≠ 0 := fun p => by simp
  have h := toK_mul_bottK (clutch G hG)
  have hb : pull ⟨Prod.fst, continuous_fst⟩ (clutch G hG).base₀.toK =
      (Fintype.card α : K (X × Sphere2)) := by
    change pull _ (trivBase X α).toK = _
    rw [toK_trivBase, map_natCast]
  let G₁ : C(X, Matrix α α ℂ) := G.comp ⟨fun x => (x, 1), by fun_prop⟩
  have hG₁ : ∀ x, (G₁ x).det ≠ 0 := fun x => hG _
  let K' : C(X × Circle, Matrix α α ℂ) :=
    ⟨fun p => (G₁ p.1)⁻¹ * circSmul G p,
      ((invFamily G₁ hG₁).continuous.comp continuous_fst).matrix_mul (circSmul G).continuous⟩
  have hK' : ∀ p, (K' p).det ≠ 0 := fun p => by
    change ((G₁ p.1)⁻¹ * circSmul G p).det ≠ 0
    rw [det_mul]
    exact mul_ne_zero (det_ne_zero_of_mul_eq_one (inv_mul_of_det_ne_zero (hG₁ _)))
      (circSmul_det_ne_zero hG p)
  have ht : (clutch G hG).twistFun = diagFun K' 1 := by
    ext1 ⟨x, z⟩
    simp only [ClutchPath.twistFun, ClutchPath.endPt, diagFun, ContinuousMap.coe_mk,
      ContinuousMap.comp_apply, reduceFun, K', circSmul]
    rw [clutch_path_one, clutch_path_one, ClutchPath.inv_fromBlocks_diag (hG _)
      (det_ne_zero_of_mul_eq_one (inv_mul_of_det_ne_zero (hG _))),
      show (clutch G hG).base₀.toFun x = fromBlocks 1 0 0 0 from rfl]
    ext (i | i) (j | j) <;>
      simp [fromBlocks_multiply, Matrix.one_apply, G₁]
  rw [clutch_congr ht _ (diagFun_det_ne_zero hK' h1), toK_clutch_diag _ _ hK' h1,
    toK_clutch_one h1, hb] at h
  rw [toK_clutch_constMul G₁ hG₁ K' (circSmul G) hK' (circSmul_det_ne_zero hG) (fun p => by
    change (circSmul G) p = G₁ p.1 * ((G₁ p.1)⁻¹ * circSmul G p)
    rw [← Matrix.mul_assoc, mul_inv_of_det_ne_zero (hG₁ _), Matrix.one_mul])]
  simp only [Fintype.card_sum, Nat.cast_add] at h
  linear_combination -h

/-- **Twisting by `z` repeatedly**: `[clutch (zⁿ G)] = [clutch G] [H]ⁿ`. -/
theorem toK_clutch_pow_smul (G : C(X × Circle, Matrix α α ℂ)) (hG : ∀ p, (G p).det ≠ 0)
    (n : ℕ) (G' : C(X × Circle, Matrix α α ℂ)) (hG' : ∀ p, (G' p).det ≠ 0)
    (h : ∀ p, G' p = (p.2 : ℂ) ^ n • G p) :
    (clutch G' hG').idem.toK = (clutch G hG).idem.toK * bottK X ^ n := by
  induction n generalizing G' with
  | zero =>
    rw [clutch_congr (G' := G) (ContinuousMap.ext fun p => by simp [h]) hG' hG]
    simp
  | succ n ih =>
    let Gn : C(X × Circle, Matrix α α ℂ) := ⟨fun p => (p.2 : ℂ) ^ n • G p, by fun_prop⟩
    have hGn : ∀ p, (Gn p).det ≠ 0 := fun p => by
      simp only [Gn, ContinuousMap.coe_mk, det_smul]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (Circle.coe_ne_zero _))) (hG p)
    rw [clutch_congr (G' := circSmul Gn) (ContinuousMap.ext fun p => by
      simp [h, Gn, circSmul, pow_succ', mul_smul]) hG' (circSmul_det_ne_zero hGn),
      toK_clutch_circSmul Gn hGn, ih Gn hGn fun p => rfl, pow_succ]
    ring

/-- **The relation of the Bott class**: `([H] - 1)² = 0`. -/
theorem bottK_sub_one_sq : (bottK X - 1) ^ 2 = 0 := by
  have hbb : ∀ p, ((bottFun X * bottFun X) p).det ≠ 0 := fun p => by
    rw [ContinuousMap.mul_apply, det_mul]
    exact mul_ne_zero (bottFun_det_ne_zero p) (bottFun_det_ne_zero p)
  have h2 := toK_clutch_mul (bottFun X) (bottFun X) bottFun_det_ne_zero bottFun_det_ne_zero hbb
  have h1 := toK_clutch_circSmul (bottFun X) bottFun_det_ne_zero
  rw [clutch_congr (G' := bottFun X * bottFun X) (ContinuousMap.ext fun p => by
    simp [circSmul, bottFun, smul_smul]) _ hbb] at h1
  change _ = bottK X * bottK X at h1
  change _ + _ = bottK X + bottK X at h2
  rw [h1] at h2
  simp only [Fintype.card_unit, Nat.cast_one] at h2
  linear_combination h2

/-- The clutching function `z Q + (1 - Q)` of an idempotent family `Q` on `X`. -/
def projLoop (Q : IdemFamily X α) : C(X × Circle, Matrix α α ℂ) :=
  (ClutchPath.const Q).twistFun

omit [CompactSpace X] [T2Space X] in
theorem projLoop_apply (Q : IdemFamily X α) (p : X × Circle) :
    projLoop Q p = (p.2 : ℂ) • Q p.1 + (1 - Q p.1) := by
  simp [projLoop, ClutchPath.twistFun, reduceFun, ClutchPath.const, ClutchPath.endPt]

/-- **The clutching of an idempotent family by `z`** has class `[Q] [H] + [1 - Q]`. -/
theorem toK_clutch_projLoop (Q : IdemFamily X α) :
    (clutch (projLoop Q) (ClutchPath.const Q).twistFun_det_ne_zero).idem.toK =
      pull ⟨Prod.fst, continuous_fst⟩ Q.toK * bottK X +
        pull ⟨Prod.fst, continuous_fst⟩ Q.compl.toK := by
  unfold projLoop
  have h := toK_mul_bottK (ClutchPath.const Q)
  rw [ClutchPath.const_idem, IdemFamily.toK_comp] at h
  rw [IdemFamily.toK_compl, map_sub, map_natCast]
  change _ + _ = _ + pull _ Q.toK at h
  linear_combination -h

end TopComb.KTheory
