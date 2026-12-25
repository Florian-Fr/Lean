module

public import TopComb.ConfigurationBundle.InverseBundles
public import TopComb.RegularMaps.Complex

/-!
# Maps of configuration spaces to Stiefel manifolds

Let `F(X, k)` be the space of `k` pairwise distinct points of a space `X`, with the action of the
symmetric group `𝔖_k`, and let `V_k(𝕜^N)` be the space of the linearly independent `k`-tuples in
`𝕜^N`, `𝕜 = ℝ` or `𝕜 = ℂ`. The bundle `ξ_{X,k}` over `F(X, k)/𝔖_k` has the total space
`F(X, k) ×_{𝔖_k} 𝕜^k`.

* `InverseBundle.exists_equivariant_linearIndependent_iff`: there is an `𝔖_k`-equivariant map
  `F(X, k) → V_k(𝕜^N)` if and only if `ξ_{X,k}` has an inverse of rank `N - k`. This is Lemma 5.3 of
  P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology
  of configuration spaces mod 2* (2021), arXiv:2004.12350.
* `InverseBundle.hasInverse_of_isComplexRegular`: a complex `k`-regular map `X → ℂ^N` gives a
  complex inverse of rank `N - k` of `ξ_{X,k}`, and
  `InverseBundle.hasInverse_of_isComplexSkew`: a complex `l`-skew map `E → W`, `dim_ℂ E = d`,
  `dim_ℂ W = N`, gives a complex inverse of rank `N + 1 - (d + 1) l` of the sum of `d + 1` copies of
  `ξ_{E,l}`. This is Lemma 5.25 there.
-/

@[expose] public section

noncomputable section

open Topology Module
open TopComb.RegularMaps

namespace TopComb.InverseBundle

/-! ### Permutations of the coordinates -/

section Coordinates

variable {𝕜 : Type} [RCLike 𝕜] {G P : Type*} [Group G] [TopologicalSpace P] [MulAction G P]
  {ι : Type} [Fintype ι] {F : Type} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

variable (𝕜) in
/-- The action of a group `G` on `𝕜^ι` by permutations of the coordinates. -/
def permutedRep (a : G →* Equiv.Perm ι) : Representation 𝕜 G (EuclideanSpace 𝕜 ι) where
  toFun g := (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (a g)).toLinearEquiv.toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

theorem permutedRep_apply (a : G →* Equiv.Perm ι) (g : G) (u : EuclideanSpace 𝕜 ι) (i : ι) :
    permutedRep 𝕜 a g u (a g i) = u i := by
  change u ((a g).symm (a g i)) = u i
  rw [Equiv.symm_apply_apply]

/-- Linearly independent vectors `v_i(p)`, `i ∈ ι`, with `v_{gi}(gp) = v_i(p)` give the equivariant
family of linear maps `u ↦ ∑ uᵢ vᵢ(p)`. -/
def EquivariantFrame.ofVectors (a : G →* Equiv.Perm ι) (v : C(P, ι → F))
    (hv : ∀ p, LinearIndependent 𝕜 (v p)) (ha : ∀ g p i, v (g • p) (a g i) = v p i) :
    EquivariantFrame P F (permutedRep 𝕜 a) where
  op := ⟨fun p ↦ ∑ i, (EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).smulRight (v p i), by
    refine continuous_clm_apply.2 fun u ↦ ?_
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
    exact continuous_finsetSum _ fun i _ ↦
      continuous_const.smul ((continuous_apply i).comp v.continuous)⟩
  injective p := (injective_iff_map_eq_zero _).2 fun u hu ↦ by
    refine PiLp.ext fun i ↦ Fintype.linearIndependent_iff.1 (hv p) u ?_ i
    simpa [sum_apply] using hu
  op_smul g p u := by
    simp only [ContinuousMap.coe_mk, sum_apply,
      ContinuousLinearMap.smulRight_apply]
    refine (Equiv.sum_comp (a g) _).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [ha]
    exact congrArg (· • v p i) (permutedRep_apply a g u i)

variable [DecidableEq ι]

/-- The images of the unit vectors under an equivariant family of injective linear maps. -/
def EquivariantFrame.vectors {a : G →* Equiv.Perm ι} (T : EquivariantFrame P F (permutedRep 𝕜 a)) :
    C(P, ι → F) :=
  ⟨fun p i ↦ T.op p (EuclideanSpace.single i 1),
    continuous_pi fun _ ↦ T.op.continuous.clm_apply continuous_const⟩

theorem EquivariantFrame.linearIndependent_vectors {a : G →* Equiv.Perm ι}
    (T : EquivariantFrame P F (permutedRep 𝕜 a)) (p : P) : LinearIndependent 𝕜 (T.vectors p) :=
  (show T.vectors p = (T.op p).toLinearMap ∘ (EuclideanSpace.basisFun ι 𝕜).toBasis by
    funext i
    simp [vectors]) ▸ (EuclideanSpace.basisFun ι 𝕜).toBasis.linearIndependent.map'
      (T.op p).toLinearMap (LinearMap.ker_eq_bot.2 (T.injective p))

theorem EquivariantFrame.vectors_smul {a : G →* Equiv.Perm ι}
    (T : EquivariantFrame P F (permutedRep 𝕜 a)) (g : G) (p : P) (i : ι) :
    T.vectors (g • p) (a g i) = T.vectors p i := by
  refine (congrArg (T.op (g • p)) ?_).trans (T.op_smul g p (EuclideanSpace.single i 1))
  refine PiLp.ext fun j ↦ ?_
  obtain ⟨j, rfl⟩ := (a g).surjective j
  rw [permutedRep_apply]
  simp

end Coordinates

/-! ### Configuration spaces -/

/-- **The space `F(X, k)`** of `k` pairwise distinct points of a space `X`. -/
def OrderedConfiguration (X : Type*) (k : ℕ) : Type _ := {x : Fin k → X // Function.Injective x}

namespace OrderedConfiguration

variable {X : Type*} {k : ℕ}

instance [TopologicalSpace X] : TopologicalSpace (OrderedConfiguration X k) :=
  inferInstanceAs (TopologicalSpace {x : Fin k → X // Function.Injective x})

/-- The points of a configuration. -/
def point (x : OrderedConfiguration X k) (i : Fin k) : X := x.1 i

theorem point_injective (x : OrderedConfiguration X k) : Function.Injective x.point := x.2

theorem continuous_point [TopologicalSpace X] (i : Fin k) :
    Continuous fun x : OrderedConfiguration X k ↦ x.point i :=
  (continuous_apply i).comp continuous_subtype_val

/-- The symmetric group acts on `F(X, k)` by `(σ x)ᵢ = x_{σ⁻¹(i)}`. -/
instance : MulAction (Equiv.Perm (Fin k)) (OrderedConfiguration X k) where
  smul σ x := ⟨x.1 ∘ σ.symm, x.2.comp σ.symm.injective⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem point_smul (σ : Equiv.Perm (Fin k)) (x : OrderedConfiguration X k) (i : Fin k) :
    (σ • x).point i = x.point (σ.symm i) := rfl

theorem point_smul_apply (σ : Equiv.Perm (Fin k)) (x : OrderedConfiguration X k) (i : Fin k) :
    (σ • x).point (σ i) = x.point i := by rw [point_smul, Equiv.symm_apply_apply]

instance [TopologicalSpace X] :
    ContinuousConstSMul (Equiv.Perm (Fin k)) (OrderedConfiguration X k) :=
  ⟨fun σ ↦ Continuous.subtype_mk (continuous_pi fun i ↦
    OrderedConfiguration.continuous_point (σ.symm i)) _⟩

end OrderedConfiguration

variable (𝕜 : Type) [RCLike 𝕜]

/-- The action of `𝔖_k` on `𝕜^k` by permutations of the coordinates. The space
`F(X, k) ×_{𝔖_k} 𝕜^k` is the total space of the bundle `ξ_{X,k}`. -/
def coordinateRep (k : ℕ) :
    Representation 𝕜 (Equiv.Perm (Fin k)) (EuclideanSpace 𝕜 (Fin k)) :=
  permutedRep 𝕜 (MonoidHom.id _)

/-- The action of `𝔖_k` on `(𝕜^k)^m` by permutations of the coordinates in each of the `m` factors.
The space `F(X, k) ×_{𝔖_k} (𝕜^k)^m` is the total space of the sum of `m` copies of `ξ_{X,k}`. -/
def coordinateRepCopies (m k : ℕ) :
    Representation 𝕜 (Equiv.Perm (Fin k)) (EuclideanSpace 𝕜 (Fin m × Fin k)) :=
  permutedRep 𝕜
    { toFun := fun σ ↦ (Equiv.refl (Fin m)).prodCongr σ
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

variable {𝕜}

/-- **Equivariant maps to Stiefel manifolds and inverse bundles**: Lemma 5.3 of arXiv:2004.12350.
There is an `𝔖_k`-equivariant map `F(X, k) → V_k(𝕜^N)` to the space of the linearly independent
`k`-tuples in `𝕜^N` if and only if the bundle `ξ_{X,k}` has an inverse of rank `N - k`. -/
theorem exists_equivariant_linearIndependent_iff (X : Type*) [TopologicalSpace X] (k N : ℕ) :
    (∃ f : C(OrderedConfiguration X k,
        {v : Fin k → EuclideanSpace 𝕜 (Fin N) // LinearIndependent 𝕜 v}),
      ∀ (σ : Equiv.Perm (Fin k)) x i, (f (σ • x)).1 i = (f x).1 (σ.symm i)) ↔
    HasInverse (OrderedConfiguration X k) (EuclideanSpace 𝕜 (Fin N)) (coordinateRep 𝕜 k)
      (N - k) := by
  have h := nonempty_equivariantFrame_iff (P := OrderedConfiguration X k)
    (F := EuclideanSpace 𝕜 (Fin N)) (ρ := coordinateRep 𝕜 k)
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
  rw [← h]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨.ofVectors _ ⟨fun x ↦ (f x).1, continuous_subtype_val.comp f.continuous⟩
      (fun x ↦ (f x).2) fun σ x i ↦ (hf σ x (σ i)).trans (by rw [Equiv.symm_apply_apply]; rfl)⟩
  · rintro ⟨T⟩
    refine ⟨⟨fun x ↦ ⟨T.vectors x, T.linearIndependent_vectors x⟩,
      T.vectors.continuous.subtype_mk _⟩, fun σ x i ↦ ?_⟩
    obtain ⟨i, rfl⟩ := σ.surjective i
    rw [Equiv.symm_apply_apply]
    exact T.vectors_smul σ x i

/-- **Complex regular maps and inverse bundles**: Lemma 5.25 (1) of arXiv:2004.12350. A complex
`k`-regular map `X → ℂ^N` gives a complex inverse of rank `N - k` of the bundle `ξ_{X,k}`. -/
theorem hasInverse_of_isComplexRegular {X : Type*} [TopologicalSpace X] {k N : ℕ}
    {f : X → EuclideanSpace ℂ (Fin N)} (hf : IsComplexRegular k f) :
    HasInverse (OrderedConfiguration X k) (EuclideanSpace ℂ (Fin N)) (coordinateRep ℂ k)
      (N - k) :=
  (exists_equivariant_linearIndependent_iff X k N).1
    ⟨⟨fun x ↦ ⟨fun i ↦ f (x.point i), hf.2 _ x.point_injective⟩,
      (continuous_pi fun i ↦ hf.1.comp (OrderedConfiguration.continuous_point i)).subtype_mk _⟩,
      fun _ _ _ ↦ rfl⟩

/-- For a complex `l`-skew map the vectors `(1, f(yᵢ))` and `(0, df_{yᵢ}(e_s))`, for `l` distinct
points `yᵢ` and a basis `e_s`, are linearly independent. -/
theorem linearIndependent_complexJet {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {l d : ℕ} {f : E → W} (hf : IsComplexSkew l f)
    (B : Basis (Fin d) ℂ E) {y : Fin l → E} (hy : Function.Injective y) :
    LinearIndependent ℂ fun j : Fin (d + 1) × Fin l ↦ complexJet hf.1 B (y j.2) j.1 := by
  refine Fintype.linearIndependent_iff.2 fun u hu ↦ ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ] at hu
  have h1 := congrArg (WithLp.fstL 2 ℂ ℂ W) hu
  have h2 := congrArg (WithLp.sndL 2 ℂ ℂ W) hu
  have a1 (i : Fin l) : WithLp.fstL 2 ℂ ℂ W (complexJet hf.1 B (y i) 0) = 1 := rfl
  have a2 (i : Fin l) : WithLp.sndL 2 ℂ ℂ W (complexJet hf.1 B (y i) 0) = f (y i) := rfl
  have a3 (s : Fin d) (i : Fin l) :
      WithLp.fstL 2 ℂ ℂ W (complexJet hf.1 B (y i) s.succ) = 0 := rfl
  have a4 (s : Fin d) (i : Fin l) :
      WithLp.sndL 2 ℂ ℂ W (complexJet hf.1 B (y i) s.succ) = fderiv ℂ f (y i) (B s) := rfl
  simp only [map_add, map_sum, map_smul, map_zero, a1, a2, a3, a4, smul_eq_mul, mul_one, mul_zero,
    Finset.sum_const_zero, add_zero] at h1 h2
  obtain ⟨h3, h4⟩ := hf.2 y hy (fun i ↦ u (0, i)) (fun i ↦ ∑ s : Fin d, u (s.succ, i) • B s) h1 (by
    rw [Finset.sum_add_distrib, ← h2]
    congr 1
    simp only [map_sum, map_smul]
    exact Finset.sum_comm)
  rintro ⟨s, i⟩
  induction s using Fin.cases with
  | zero => exact congrFun h3 i
  | succ s => exact Fintype.linearIndependent_iff.1 B.linearIndependent _ (congrFun h4 i) s

/-- **Complex skew maps and inverse bundles**: Lemma 5.25 (2) of arXiv:2004.12350. A complex
`l`-skew map `E → W`, `dim_ℂ E = d`, `dim_ℂ W = N`, gives a complex inverse of rank
`N - (d + 1) l + 1` of the sum of `d + 1` copies of the bundle `ξ_{E,l}`. -/
theorem hasInverse_of_isComplexSkew {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {l d N : ℕ} (hd : finrank ℂ E = d) (hN : finrank ℂ W = N) {f : E → W}
    (hf : IsComplexSkew l f) :
    HasInverse (OrderedConfiguration E l) (EuclideanSpace ℂ (Fin (N + 1)))
      (coordinateRepCopies ℂ (d + 1) l) (N + 1 - (d + 1) * l) := by
  let B : Basis (Fin d) ℂ E := finBasisOfFinrankEq ℂ E hd
  let b : WithLp 2 (ℂ × W) ≃L[ℂ] EuclideanSpace ℂ (Fin (N + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, (WithLp.linearEquiv 2 ℂ (ℂ × W)).finrank_eq, finrank_prod,
        finrank_self, hN, add_comm])
  have h := (EquivariantFrame.ofVectors (𝕜 := ℂ) (P := OrderedConfiguration E l)
    (F := EuclideanSpace ℂ (Fin (N + 1)))
    { toFun := fun σ : Equiv.Perm (Fin l) ↦ (Equiv.refl (Fin (d + 1))).prodCongr σ
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
    ⟨fun x j ↦ b (complexJet hf.1 B (x.point j.2) j.1), continuous_pi fun j ↦
      b.continuous.comp ((PiLp.continuous_apply 2 _ j.1).comp
        ((complexJet hf.1 B).continuous.comp (OrderedConfiguration.continuous_point j.2)))⟩
    (fun x ↦ (linearIndependent_complexJet hf B x.point_injective).map' b.toLinearEquiv.toLinearMap
      b.toLinearEquiv.ker)
    fun σ x j ↦ congrArg (fun y ↦ b (complexJet hf.1 B y j.1))
      (OrderedConfiguration.point_smul_apply σ x j.2)).hasInverse
  rwa [finrank_euclideanSpace_fin, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h

end TopComb.InverseBundle
