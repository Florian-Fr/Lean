/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.TransformationGroups.BundleExercises.FixedPointComponents
public import TopComb.TransformationGroups.SmoothBundles.VectorBundleClassification
public import TopComb.TransformationGroups.VectorBundle.Slices
public import TopComb.TransformationGroups.VectorBundleSum.FiniteType
public import Mathlib.RepresentationTheory.Intertwining

/-!
# Homomorphisms to unitary groups and representations

Let `K` be a compact Lie group. The continuous homomorphisms `K → U(n)`, up to conjugation, are the
`n`-dimensional complex representations of `K`, up to isomorphism:

* `nonempty_unitaryHomRep_equiv_iff`: `ρ, σ : K → U(n)` are conjugate if and only if the
  representations on `ℂⁿ` are isomorphic;
* `exists_unitaryHomRep_equiv`: every continuous `n`-dimensional representation is isomorphic to the
  representation of a homomorphism `K → U(n)`.

For the second statement the homomorphism is read off from the orthonormal frames of the bundle
`V → {*}`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Bundle Matrix

open scoped ComplexOrder ContDiff Manifold

namespace TopComb

open LinearBundle TwistedBundle EquivariantVectorBundle

universe t

section Conjugate

variable {K : Type*} [Group K] [TopologicalSpace K] {n : ℕ}

/-- The representation on `ℂⁿ` of a continuous homomorphism `K → U(n)`. -/
def unitaryHomRep (ρ : K →ₜ* unitaryGroup (Fin n) ℂ) : Representation ℂ K (Fin n → ℂ) :=
  (unitaryRep n).comp ρ.toMonoidHom

@[simp]
theorem unitaryHomRep_apply (ρ : K →ₜ* unitaryGroup (Fin n) ℂ) (k : K) (a : Fin n → ℂ) :
    unitaryHomRep ρ k a = (ρ k : Matrix (Fin n) (Fin n) ℂ) *ᵥ a :=
  rfl

theorem continuous_unitaryHomRep (ρ : K →ₜ* unitaryGroup (Fin n) ℂ) :
    Continuous fun q : K × (Fin n → ℂ) => unitaryHomRep ρ q.1 q.2 :=
  (continuous_unitaryRep n).comp (((map_continuous ρ).comp continuous_fst).prodMk continuous_snd)

/-- An invertible matrix which intertwines two unitary homomorphisms can be replaced by a unitary
one, by polar decomposition. -/
theorem exists_unitary_conj {ρ σ : K →ₜ* unitaryGroup (Fin n) ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : Function.Injective A.mulVec)
    (h : ∀ k, A * (ρ k : Matrix (Fin n) (Fin n) ℂ) = (σ k : Matrix (Fin n) (Fin n) ℂ) * A) :
    ∃ c : unitaryGroup (Fin n) ℂ, ∀ k, σ k = c * ρ k * c⁻¹ := by
  have hS : (Aᴴ * A).PosDef := Matrix.PosDef.conjTranspose_mul_self A hA
  have hR := conjTranspose_inverseSqrt_mul hS
  let R := inverseSqrt (Aᴴ * A)
  have hc : (A * R)ᴴ * (A * R) = 1 := by
    rw [Matrix.conjTranspose_mul, ← hR]
    simp only [R, Matrix.mul_assoc]
  have hcomm (k : K) : (ρ k : Matrix (Fin n) (Fin n) ℂ) * R = R * ρ k := by
    have h1 : (ρ k : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Aᴴ * A) * ρ k = Aᴴ * A := by
      calc _ = (A * ρ k : Matrix (Fin n) (Fin n) ℂ)ᴴ * (A * ρ k) := by
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = Aᴴ * ((σ k : Matrix (Fin n) (Fin n) ℂ)ᴴ * σ k) * A := by
            rw [h, Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [show (σ k : Matrix (Fin n) (Fin n) ℂ)ᴴ * σ k = 1 from
              Matrix.mem_unitaryGroup_iff'.1 (σ k).2, Matrix.mul_one]
    have h2 := inverseSqrt_conj hS (ρ k).2
    rw [h1] at h2
    have h3 : (ρ k : Matrix (Fin n) (Fin n) ℂ) * (ρ k : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.1 (ρ k).2
    change (ρ k : Matrix (Fin n) (Fin n) ℂ) * inverseSqrt (Aᴴ * A) = _
    rw [h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, Matrix.one_mul]
  let c : unitaryGroup (Fin n) ℂ := ⟨A * R, Matrix.mem_unitaryGroup_iff'.2 hc⟩
  refine ⟨c, fun k => eq_mul_inv_of_mul_eq (Subtype.ext ?_)⟩
  change (σ k : Matrix (Fin n) (Fin n) ℂ) * (A * R) = A * R * ρ k
  rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]

/-- **Conjugate homomorphisms and isomorphic representations.** Two continuous homomorphisms
`K → U(n)` are conjugate if and only if the representations on `ℂⁿ` are isomorphic. -/
theorem nonempty_unitaryHomRep_equiv_iff {ρ σ : K →ₜ* unitaryGroup (Fin n) ℂ} :
    Nonempty ((unitaryHomRep ρ).Equiv (unitaryHomRep σ)) ↔
      ∃ c : unitaryGroup (Fin n) ℂ, ∀ k, σ k = c * ρ k * c⁻¹ := by
  constructor
  · rintro ⟨e⟩
    let A := LinearMap.toMatrix' e.toLinearEquiv.toLinearMap
    have hA (a : Fin n → ℂ) : A *ᵥ a = e a := LinearMap.toMatrix'_mulVec _ a
    refine exists_unitary_conj (A := A) (fun a b hab => ?_) fun k => ?_
    · exact e.toLinearEquiv.injective ((hA a).symm.trans (hab.trans (hA b)))
    · refine Matrix.ext_of_mulVec_single fun i => ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA, hA]
      exact LinearMap.congr_fun (e.isIntertwining' k) (Pi.single i 1)
  · rintro ⟨c, hc⟩
    refine ⟨.mk (LinearEquiv.ofLinearMap (unitaryRep n c) (unitaryRep n c⁻¹) ?_ ?_) fun k => ?_⟩
    · exact (map_mul (unitaryRep n) c c⁻¹).symm.trans (by rw [mul_inv_cancel, map_one]; rfl)
    · exact (map_mul (unitaryRep n) c⁻¹ c).symm.trans (by rw [inv_mul_cancel, map_one]; rfl)
    · refine (map_mul (unitaryRep n) c (ρ k)).symm.trans (Eq.trans ?_
        (map_mul (unitaryRep n) (σ k) c))
      rw [hc, inv_mul_cancel_right]

end Conjugate

section Unitarization

variable {K : Type t} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {n : ℕ}

omit [IsTopologicalGroup K] [CompactSpace K] in
/-- If `k ∈ K` acts on a frame as `u⁻¹`, then the frame is a map from `ℂⁿ` for which the action of
`u` on `ℂⁿ` corresponds to the action of `k`. -/
theorem OrthonormalFrame.mk_linearMap_unitaryHomRep {X : Type*} [TopologicalSpace X]
    [MulAction K X] [ContinuousSMul K X] {E : EquivariantVectorBundle ℂ K X}
    {m : E.InvariantInnerProduct} (x : OrthonormalFrame m n)
    {k : K} (u : unitaryGroup (Fin n) ℂ) (h : k • x = u⁻¹ • x) (a : Fin n → ℂ) :
    (⟨x.base, x.linearMap ((u : Matrix (Fin n) (Fin n) ℂ) *ᵥ a)⟩ : E.Total) =
      k • ⟨x.base, x.linearMap a⟩ := by
  refine Eq.trans ?_ (mk_linearMap_smul k x a)
  change _ = (⟨(k • x).base, (k • x).linearMap a⟩ : E.Total)
  rw [h]
  refine congrArg (TotalSpace.mk x.base) ?_
  have h1 : a = ((u⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ
      ((u : Matrix (Fin n) (Fin n) ℂ) *ᵥ a) := by
    rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
      Matrix.one_mulVec]
  exact (x.linearMap_unitary_smul u⁻¹ _).symm.trans (congrArg _ h1.symm)

/-- **Representations are unitary.** Every continuous `n`-dimensional complex representation of a
compact Lie group is isomorphic to the representation of a homomorphism to `U(n)`. -/
theorem exists_unitaryHomRep_equiv (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V] (hV : Module.finrank ℂ V = n)
    (τ : Representation ℂ K V) (hτ : Continuous fun q : K × V => τ q.1 q.2) :
    ∃ ρ : K →ₜ* unitaryGroup (Fin n) ℂ, Nonempty ((unitaryHomRep ρ).Equiv τ) := by
  let : DistribMulAction K V := DistribMulAction.compHom V τ
  have : SMulCommClass K ℂ V := ⟨fun k c v => map_smul (τ k) c v⟩
  have : ContinuousSMul K V := ⟨hτ⟩
  have : T2Space K := hK.1
  let E : EquivariantVectorBundle ℂ K PUnit.{t + 1} := trivial ℂ K PUnit.{t + 1} V
  have hE (x) : Module.finrank ℂ (E.Fiber x) = n := hV
  have hn : E.IsNumerable := by
    obtain ⟨_, d, cs, hL⟩ := hK
    let _ := cs
    have : LieGroup (𝓡 d) ∞ K := hL
    exact IsLocallyTrivial.isNumerable (E.isLocallyTrivial_of_lieGroup (𝓡 d))
  obtain ⟨m⟩ := hn.exists_invariantInnerProduct (hasLocalSection_of_isFiniteDimRealLieGroup hK)
  have h := OrthonormalFrame.isTwistedBundle (m := m) hK hn hE
  obtain ⟨x, -⟩ := h.principal.surjective PUnit.unit
  obtain ⟨ρ, hρ⟩ := h.exists_homomorphism (x := x) fun _ => rfl
  refine ⟨ρ, ⟨.mk (LinearEquiv.ofBijective x.linearMap (x.bijective_linearMap (hE _))) fun k => ?_⟩⟩
  refine LinearMap.ext fun a => TotalSpace.mk_injective (F := Unit) (E := E.Fiber) x.base ?_
  exact OrthonormalFrame.mk_linearMap_unitaryHomRep x (ρ k) (hρ k) a

end Unitarization

end TopComb
