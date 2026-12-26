module

public import TopComb.ChernCharacter.SplittingPrinciple
public import TopComb.ChernClasses.KTheoryBundles

/-!
# The power sums of a tensor product

For complex vector bundles `E`, `F` over a space `X`, given as families of projections, the power
sums of the tensor product are `s_k(E ⊗ F) = ∑ binom(k, i) s_i(E) s_{k-i}(F)`. After a map that is
injective in cohomology, `E` is a sum of line bundles `L`, and for `F ⊗ L` this is the formula
`Twisting.evenPowerSum_eq`.

* `ComplexProjectionBundle.HasRank.evenPowerSum_tensor`: **the power sums of `E ⊗ F`**;
* `KTheory.Proj.kronMap`: the bundle of a Kronecker product of families of projection matrices is
  the tensor product of the bundles, with `KTheory.Proj.evenPowerSum_kron`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Matrix Module
open scoped Kronecker TensorProduct

namespace TopComb

namespace ComplexProjectionBundle

variable {X V W : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {E : ComplexProjectionBundle X V} {F : ComplexProjectionBundle X W} {r s : ℕ}

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] in
/-- The power sums do not depend on the name of the rank. -/
theorem HasRank.evenPowerSum_congr {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {E : ComplexProjectionBundle X V} (K : Type) [CommRing K]
    (hr : E.HasRank r) (hs : E.HasRank s) (k : ℕ) :
    hr.evenPowerSum K k = hs.evenPowerSum K k :=
  congrArg (CircleSigns.powerSum · k) (hr.chernPoly_congr K hs)

/-- Bundles that are identified by a fibrewise injective map have the same power sums. -/
theorem FiberMap.evenPowerSum_eq_of_id (φ : FiberMap (.id X) E F) (K : Type) [CommRing K]
    (hr : E.HasRank r) (hs : F.HasRank r) (k : ℕ) :
    hr.evenPowerSum K k = hs.evenPowerSum K k :=
  congrArg (CircleSigns.powerSum · k) (φ.chernPoly_eq_of_id K hr hs)

/-- The twisting `(w, l) ↦ l ⊗ w`, which identifies `L ⊗ F` with `F ⊗ L` for a line bundle `L`. -/
def tensorTwistingSwap (L : ComplexProjectionBundle X V) (F : ComplexProjectionBundle X W) :
    Twisting F L (L.tensor F) where
  op := .const X (TensorProduct.mkL ℂ V W).flip
  mem _ _ hv _ hl := L.tmul_mem_tensor F hl hv
  inj _ v _ l _ h := by
    have h₁ : ‖l ⊗ₜ[ℂ] v‖ = 0 := norm_eq_zero.2 h
    rw [TensorProduct.norm_tmul, mul_eq_zero, norm_eq_zero, norm_eq_zero] at h₁
    exact h₁.symm

theorem IsLineSum.evenPowerSum_tensor {L : Fin r → ComplexProjectionBundle X V}
    (h : IsLineSum E L) (K : Type) [CommRing K] (hr : E.HasRank r) (hs : F.HasRank s) (k : ℕ) :
    (hr.tensor hs).evenPowerSum K k = ∑ i ∈ Finset.range (k + 1),
      k.choose i * hr.evenPowerSum K i * hs.evenPowerSum K (k - i) := by
  have hF (i : Fin r) : ((L i).tensor F).HasRank s := by
    have := (h.hasRank_one i).tensor hs
    rwa [one_mul] at this
  rw [(h.toIsOrthogonalSum.tensor F).evenPowerSum_eq K hF]
  simp only [((L _).tensorTwistingSwap F).evenPowerSum_eq K hs (h.hasRank_one _) (hF _) k]
  rw [Finset.sum_comm, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show k + 1 - 1 - i = k - i by omega, ← Finset.mul_sum, Nat.sub_sub_self hi',
    Nat.choose_symm hi', h.evenPowerSum_eq K hr]
  ring

/-- **The power sums of a tensor product**: `s_k(E ⊗ F) = ∑ binom(k, i) s_i(E) s_{k-i}(F)`. -/
theorem HasRank.evenPowerSum_tensor (K : Type) [CommRing K] (hr : E.HasRank r)
    (hs : F.HasRank s) (k : ℕ) :
    (hr.tensor hs).evenPowerSum K k = ∑ i ∈ Finset.range (k + 1),
      k.choose i * hr.evenPowerSum K i * hs.evenPowerSum K (k - i) := by
  obtain ⟨Y, _, f, L, hf, hL⟩ := hr.exists_isLineSum
  refine hf.evenMap_injective K ?_
  rw [map_sum]
  simp only [map_mul, map_natCast, ← (FiberMap.ofPullback E f).evenPowerSum_eq K (hr.pullback f) hr,
    ← (FiberMap.ofPullback F f).evenPowerSum_eq K (hs.pullback f) hs,
    ← (FiberMap.ofPullback (E.tensor F) f).evenPowerSum_eq K ((hr.tensor hs).pullback f)
      (hr.tensor hs)]
  exact hL.evenPowerSum_tensor K (hr.pullback f) (hs.pullback f) k

end ComplexProjectionBundle

namespace KTheory

open ComplexProjectionBundle

variable {X : Type} [TopologicalSpace X] {N M : ℕ}

/-- The linear map `ℂ^N ⊗ ℂ^M → ℂ^{NM}`. -/
def tensorOp (N M : ℕ) : EuclideanSpace ℂ (Fin N) ⊗[ℂ] EuclideanSpace ℂ (Fin M) →L[ℂ]
    EuclideanSpace ℂ (Fin (N * M)) :=
  LinearMap.toContinuousLinearMap (TensorProduct.lift
    ((ContinuousLinearMap.coeLM ℂ).comp (kronOp N M).toLinearMap))

theorem tensorOp_tmul (v : EuclideanSpace ℂ (Fin N)) (w : EuclideanSpace ℂ (Fin M)) :
    tensorOp N M (v ⊗ₜ[ℂ] w) = kronOp N M v w := TensorProduct.lift.tmul _ _

theorem tensorOp_injective : Function.Injective (tensorOp N M) := by
  have h : Function.Surjective (tensorOp N M).toLinearMap := by
    rw [← LinearMap.range_eq_top, ← top_le_iff,
      ← (EuclideanSpace.basisFun (Fin (N * M)) ℂ).toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    refine ⟨EuclideanSpace.single a 1 ⊗ₜ[ℂ] EuclideanSpace.single b 1, ?_⟩
    refine (tensorOp_tmul _ _).trans (PiLp.ext fun j ↦ ?_)
    obtain ⟨⟨c, d⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [kronOp_apply]
    simp [Prod.ext_iff, ite_and]
    split_ifs <;> rfl
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 h
  rw [finrank_tensorProduct, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin]

/-- The bundle of a Kronecker product is the tensor product of the bundles. -/
def Proj.kronMap (P : Proj X N) (Q : Proj X M) :
    FiberMap (.id X) (P.toBundle.tensor Q.toBundle) (P.kron Q).toBundle where
  op := .const X (tensorOp N M)
  mem x t ht := by
    have key (t) : tensorOp N M ((P.toBundle.tensor Q.toBundle).pr x t) ∈
        (P.kron Q).toBundle.fiber x := by
      induction t using TensorProduct.inductionOn with
      | tmul v w =>
        have h : (P.toBundle.tensor Q.toBundle).pr x (v ⊗ₜ[ℂ] w) =
          P.toBundle.pr x v ⊗ₜ[ℂ] Q.toBundle.pr x w := rfl
        rw [h, tensorOp_tmul]
        exact (P.kronTwisting Q).mem x _ (P.toBundle.pr_mem x v) _ (Q.toBundle.pr_mem x w)
      | add s t hs ht => rw [map_add, map_add]; exact Submodule.add_mem _ hs ht
    have h := key t
    rwa [(mem_fiber _).1 ht] at h
  inj _ _ _ h := tensorOp_injective (h.trans (map_zero _).symm)

/-- **The power sums of a Kronecker product.** -/
theorem Proj.evenPowerSum_kron (R : Type) [CommRing R] (P : Proj X N) (Q : Proj X M) {r s t : ℕ}
    (hr : P.toBundle.HasRank r) (hs : Q.toBundle.HasRank s) (ht : (P.kron Q).toBundle.HasRank t)
    (k : ℕ) : ht.evenPowerSum R k = ∑ i ∈ Finset.range (k + 1),
      k.choose i * hr.evenPowerSum R i * hs.evenPowerSum R (k - i) := by
  have h : (P.kron Q).toBundle.HasRank (r * s) := fun x ↦ by
    rw [Proj.finrank_fiber_toBundle, Proj.rank_kron, ← Proj.finrank_fiber_toBundle,
      ← Proj.finrank_fiber_toBundle, hr x, hs x]
  rw [ht.evenPowerSum_congr R h, ← (P.kronMap Q).evenPowerSum_eq_of_id R (hr.tensor hs) h,
    hr.evenPowerSum_tensor R hs]

end KTheory

end TopComb
