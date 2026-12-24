module

public import TopComb.KTheory.UnitaryHomotopyGroups
public import TopComb.KTheory.HopfInvariant.BottClasses

@[expose] public section

/-!
# The homotopy groups of the unitary groups in odd degrees

* `TopComb.KTheory.exists_sphereDegree`: there is a homomorphism `K(S^V) → ℤ` whose kernel consists
  of the multiples of the unit, for a complex vector space `V`;
* `TopComb.exists_injective_homotopyGroup_unitaryGroup`: `π_k(U(N), 1)`, `k = 2n - 1`, `1 ≤ n ≤ N`,
  is isomorphic to a subgroup of `ℤ`.

The class of a map `f : S^{2n-1} → U(N)` is mapped to the class in `K(S^{2n})` of the bundle with
clutching function `f`. This is the injective half of the theorem of Bott on the stable homotopy
groups of the unitary groups.

Reference: M. F. Atiyah, *K-theory*, Section 2.3 and Lemma 2.4.6.
-/

noncomputable section

open Set Topology CategoryTheory Function Matrix Module
open Metric (sphere)
open Algebra (GrothendieckAddGroup)
open scoped unitInterval Topology.Homotopy OnePoint

namespace TopComb

namespace KTheory

/-- A homomorphism `K(S^V) → ℤ` whose kernel consists of the multiples of the unit: the coefficient
of the Bott class. -/
theorem exists_sphereDegree (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] :
    ∃ φ : K (OnePoint V) →+ ℤ, ∀ a, φ a = 0 → ∃ m : ℤ, a = m := by
  have h : ∀ a : K (OnePoint V), ∃ m : ℤ, a - (K.rankAt (∞ : OnePoint V) a : ℤ) =
      m • sphereBottK V := fun a => exists_eq_smul_sphereBottK (by
    rw [map_sub, map_intCast, Int.cast_id, sub_self])
  choose c hc using h
  refine ⟨⟨⟨c, ?_⟩, fun a b => ?_⟩, fun a ha => ⟨K.rankAt (∞ : OnePoint V) a, ?_⟩⟩
  · refine smul_sphereBottK_injective (V := V) ?_
    change c 0 • _ = (0 : ℤ) • sphereBottK V
    rw [← hc, map_zero, Int.cast_zero, sub_self, zero_smul]
  · refine smul_sphereBottK_injective (V := V) ?_
    change c (a + b) • _ = (c a + c b) • sphereBottK V
    rw [add_smul, ← hc, ← hc, ← hc, map_add, Int.cast_add]
    abel
  · have h1 := hc a
    rw [show c a = 0 from ha, zero_smul, sub_eq_zero] at h1
    exact h1

end KTheory

open KTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For the unit sphere `S` of a real vector space of dimension `2n`, `n ≥ 1`, there is a
homomorphism `K(ΣS) → ℤ` whose kernel consists of the multiples of the class of the trivial line
bundle. -/
theorem exists_suspensionDegree {n : ℕ} (hn : n ≠ 0) (hE : finrank ℝ E = 2 * n) :
    ∃ φ : TopVectorBundle.KGroup.{0, 0, 0} ℂ (Suspension (sphere (0 : E) 1)) →+ ℤ,
      ∀ a, φ a = 0 → ∃ m : ℤ, a = m • GrothendieckAddGroup.of (TopVectorBundle.lineClass ℂ _) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let V := EuclideanSpace ℂ (Fin n)
  have hV : finrank ℝ V = 2 * n := by
    rw [← finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  obtain ⟨e⟩ := nonempty_onePoint_homeomorph_sphere (V := V) (E := WithLp 2 (E × ℝ))
    (by rw [finrank_withLp_prod_real, hV, hE])
  let e' : OnePoint V ≃ₜ Suspension (sphere (0 : E) 1) :=
    e.trans (Suspension.sphereHomeomorph E).symm
  obtain ⟨φ, hφ⟩ := exists_sphereDegree V
  let ψ : K (Suspension (sphere (0 : E) 1)) →+ ℤ :=
    φ.comp (pull ⟨e', e'.continuous⟩).toAddMonoidHom
  refine ⟨ψ.comp (kBundleEquiv (Suspension (sphere (0 : E) 1))).symm.toAddMonoidHom,
    fun a ha => ?_⟩
  obtain ⟨m, hm⟩ := hφ _ ha
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (kBundleEquiv (Suspension (sphere (0 : E) 1))).symm a = m := by
    refine ⟨m, ?_⟩
    have h1 := congrArg (pull ⟨e'.symm, e'.symm.continuous⟩) hm
    rw [map_intCast] at h1
    refine Eq.trans ?_ h1
    change _ = (pull _).comp (pull _) _
    rw [← pull_comp, show ContinuousMap.comp ⟨e', e'.continuous⟩ ⟨e'.symm, e'.symm.continuous⟩ =
      .id _ from ContinuousMap.ext e'.apply_symm_apply, pull_id, RingHom.id_apply]
    rfl
  exact ⟨m, by rw [← kBundleEquiv_intCast, ← hm, AddEquiv.apply_symm_apply]⟩

/-- The class of the bundle with the clutching function `g : S → U(N)`. -/
def clutchClass {N : ℕ}
    (g : C(sphere (0 : E) 1, unitaryGroup (Fin N) ℂ)) :
    TopVectorBundle.KGroup.{0, 0, 0} ℂ (Suspension (sphere (0 : E) 1)) :=
  GrothendieckAddGroup.of (exists_isClutching (isContinuousFamily_unitary g)).choose.cls -
    GrothendieckAddGroup.of (TopVectorBundle.product ℂ _ (Fin N → ℂ)).cls

section Clutch

variable [Nonempty (sphere (0 : E) 1)] {N : ℕ}

theorem clutchClass_mul (f g : C(sphere (0 : E) 1, unitaryGroup (Fin N) ℂ)) :
    clutchClass (f * g) = clutchClass f + clutchClass g := by
  have h := congrArg GrothendieckAddGroup.of (IsClutching.cls_add (isContinuousFamily_unitary f)
    (isContinuousFamily_unitary g) (D := (exists_isClutching
      (isContinuousFamily_unitary (f * g))).choose) (by
        convert (exists_isClutching (isContinuousFamily_unitary (f * g))).choose_spec using 2 with x
        exact LinearEquiv.ext fun v => Matrix.mulVec_mulVec v (f x).1 (g x).1)
    (exists_isClutching (isContinuousFamily_unitary f)).choose_spec
    (exists_isClutching (isContinuousFamily_unitary g)).choose_spec)
  rw [map_add, map_add] at h
  rw [clutchClass, clutchClass, clutchClass, eq_sub_of_add_eq h]
  abel

theorem clutchClass_eq_zero {f : C(sphere (0 : E) 1, unitaryGroup (Fin N) ℂ)}
    (h : f.Nullhomotopic) : clutchClass f = 0 := by
  obtain ⟨c, ⟨H⟩⟩ := h
  have h1 := isContinuousFamily_unitary (Y := sphere (0 : E) 1 × I)
    ⟨fun p => H (unitInterval.symm p.2, p.1), by fun_prop⟩
  rw [clutchClass, sub_eq_zero]
  refine congrArg _ (TopVectorBundle.cls_eq_cls_iff.2
    ((exists_isClutching (isContinuousFamily_unitary f)).choose_spec.nonempty_iso_product h1
      (UnitaryGroup.toLinearEquiv c) (fun x => ?_) fun x => ?_))
  · change UnitaryGroup.toLinearEquiv (H (unitInterval.symm 0, x)) = _
    rw [unitInterval.symm_zero, H.apply_one]
    rfl
  · change UnitaryGroup.toLinearEquiv (H (unitInterval.symm 1, x)) = _
    rw [unitInterval.symm_one, H.apply_zero]

/-- A map `S → U(N)`, where `S` is a sphere of dimension at most `2N - 1`, is null-homotopic if its
class in the K-theory of the suspension of `S` is a multiple of the class of the trivial line
bundle. -/
theorem nullhomotopic_of_clutchClass (hE : finrank ℝ E ≤ 2 * N)
    {f : C(sphere (0 : E) 1, unitaryGroup (Fin N) ℂ)}
    (h : ∃ m : ℤ, clutchClass f = m • GrothendieckAddGroup.of (TopVectorBundle.lineClass ℂ _)) :
    f.Nullhomotopic := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨k, H⟩ := (exists_isClutching
    (isContinuousFamily_unitary f)).choose_spec.exists_homotopy_of_eq_zsmul ⟨m + N, by
      rw [clutchClass, sub_eq_iff_eq_add, TopVectorBundle.cls_product, map_nsmul,
        finrank_fin_fun] at hm
      rw [hm, add_smul, natCast_zsmul]⟩
  exact nullhomotopic_unitaryGroup_of_family hE f H

end Clutch

/-- **The homotopy groups of the unitary groups in odd degrees**: for `1 ≤ n ≤ N` there is an
injective homomorphism from `π_k(U(N), 1)`, `k + 1 = 2n`, to the integers. -/
theorem exists_injective_homotopyGroup_unitaryGroup {k n N : ℕ} [NeZero k] (hk : k + 1 = 2 * n)
    (hN : n ≤ N) : ∃ Φ : Additive (HomotopyGroup (Fin k) (unitaryGroup (Fin N) ℂ) 1) →+ ℤ,
      Injective Φ := by
  let E := EuclideanSpace ℝ (Fin (k + 1))
  have hE : finrank ℝ E = 2 * n := by rw [finrank_euclideanSpace_fin, hk]
  have : Nonempty (sphere (0 : E) 1) := nonempty_unitSphere (by omega)
  obtain ⟨φ, hφ⟩ := exists_suspensionDegree (E := E) (n := n) (by omega) hE
  let d : Ω^ (Fin k) (unitaryGroup (Fin N) ℂ) 1 → ℤ := fun p => φ (clutchClass (GenLoop.toSphere p))
  have hd : ∀ p q, d (genLoopMul p q) = d p + d q := fun p q => by
    have h : GenLoop.toSphere (genLoopMul p q) = GenLoop.toSphere p * GenLoop.toSphere q := by
      ext1 s
      obtain ⟨z, rfl⟩ := TauCeti.cubeToSphere_surjective k s
      rw [ContinuousMap.mul_apply, GenLoop.toSphere_cubeToSphere, GenLoop.toSphere_cubeToSphere,
        GenLoop.toSphere_cubeToSphere]
      rfl
    change φ (clutchClass (GenLoop.toSphere (genLoopMul p q))) = _
    rw [h, clutchClass_mul, map_add]
  have h0 : ∀ p, cubeClass p = 1 ↔ d p = 0 := fun p => by
    refine (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).trans ⟨fun h => ?_, fun h => ?_⟩
    · change φ _ = 0
      rw [clutchClass_eq_zero h, map_zero]
    · exact nullhomotopic_of_clutchClass (by rw [hE]; omega) (hφ _ h)
  have hs : ∀ a : HomotopyGroup (Fin k) (unitaryGroup (Fin N) ℂ) 1, ∃ p, cubeClass p = a :=
    Quotient.exists_rep
  have hw : ∀ p q, cubeClass p = cubeClass q → d p = d q := fun p q h => by
    obtain ⟨r, hr⟩ := hs (cubeClass q)⁻¹
    have h1 := (h0 (genLoopMul p r)).1 (by rw [← homotopyGroup_mk_mul, hr, h, mul_inv_cancel])
    have h2 := (h0 (genLoopMul q r)).1 (by rw [← homotopyGroup_mk_mul, hr, mul_inv_cancel])
    rw [hd] at h1 h2
    omega
  choose s hs using hs
  let Φ : Additive (HomotopyGroup (Fin k) (unitaryGroup (Fin N) ℂ) 1) →+ ℤ :=
    { toFun := fun a => d (s a.toMul)
      map_zero' := (h0 _).1 (hs _)
      map_add' := fun a b => by
        rw [← hd]
        exact hw _ _ (by rw [← homotopyGroup_mk_mul, hs, hs, hs]; rfl) }
  refine ⟨Φ, (injective_iff_map_eq_zero Φ).2 fun a ha => ?_⟩
  exact Additive.toMul.injective ((hs a.toMul).symm.trans ((h0 _).2 ha))

end TopComb
