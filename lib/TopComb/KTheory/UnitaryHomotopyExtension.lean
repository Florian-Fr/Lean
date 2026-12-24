module

public import TopComb.KTheory.UnitaryHomotopyClasses
public import Mathlib.Analysis.Complex.Tietze

@[expose] public section

/-!
# Extension of families of automorphisms and descent for trivializations

* `TopComb.exists_family_extension`: let `A` be a closed subspace of the compact Hausdorff space
  `C`. A family `A → GL(V)` which is homotopic to a constant family extends to a family `C → GL(V)`;
* `TopComb.exists_homotopy_add`: a homotopy of the family `f ⊕ 1_m` to a constant family gives such
  a homotopy for `f ⊕ 1_{m'}`, `m ≤ m'`;
* `TopComb.nonempty_product_iso_of_quotient`: a trivialization of the pull-back of a bundle along a
  surjective map of compact spaces which is compatible with the identifications defines a
  trivialization of the bundle;
* `TopComb.isContinuousFamily_transition`: two families of isomorphisms onto the fibres of a bundle
  differ by a family of automorphisms.
-/

noncomputable section

open Bundle Set Topology CategoryTheory Function
open scoped unitInterval

namespace TopComb

open LinearBundle

variable {𝕜 : Type} [RCLike 𝕜]

/-! ### Extension of families -/

section Extension

variable {V : Type} [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]

theorem continuous_family_matrix {n : ℕ} {Y : Type} [TopologicalSpace Y]
    {H : Y → (Fin n → 𝕜) ≃ₗ[𝕜] (Fin n → 𝕜)} (hH : IsContinuousFamily H) :
    Continuous fun y => LinearMap.toMatrix' (H y).toLinearMap := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact ((continuous_apply i).comp (hH.continuous.comp (continuous_id.prodMk
    continuous_const))).congr fun y => (LinearMap.toMatrix'_apply (H y).toLinearMap i j).symm

/-- **Extension of families**: let `A → C` be a closed embedding into a compact Hausdorff space. A
continuous family of automorphisms of `𝕜ⁿ`, parametrized by `A`, extends to a family parametrized by
`C` if it is homotopic to a constant family. -/
theorem exists_family_extension_matrix {A C : Type} [TopologicalSpace A]
    [TopologicalSpace C] [CompactSpace C] [T2Space C] {i : A → C} (hi : IsClosedEmbedding i) {n : ℕ}
    {H : A × I → (Fin n → 𝕜) ≃ₗ[𝕜] (Fin n → 𝕜)} (hH : IsContinuousFamily H)
    {L : (Fin n → 𝕜) ≃ₗ[𝕜] (Fin n → 𝕜)} (h0 : ∀ a, H (a, 0) = L) :
    ∃ F : C → (Fin n → 𝕜) ≃ₗ[𝕜] (Fin n → 𝕜), IsContinuousFamily F ∧
      ∀ a, F (i a) = H (a, 1) := by
  let M : A × I → Matrix (Fin n) (Fin n) 𝕜 := fun p => LinearMap.toMatrix'
    ((H p).trans L.symm).toLinearMap
  have hL : IsContinuousFamily fun _ : A × I => L.symm :=
    L.symm.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd
  have hM : Continuous M := continuous_family_matrix (hH.trans hL)
  have hM0 : ∀ a, M (a, 0) = 1 := fun a => by
    change LinearMap.toMatrix' ((H (a, 0)).trans L.symm).toLinearMap = 1
    rw [h0, LinearEquiv.self_trans_symm]
    exact LinearMap.toMatrix'_id
  have hdet : ∀ F : (Fin n → 𝕜) ≃ₗ[𝕜] (Fin n → 𝕜), (LinearMap.toMatrix' F.toLinearMap).det ≠ 0 :=
    fun F => by
      rw [LinearMap.det_toMatrix']
      exact F.isUnit_det'.ne_zero
  have hj : IsClosedEmbedding (Prod.map i (id : I → I)) := hi.prodMap .id
  have : TietzeExtension (Matrix (Fin n) (Fin n) 𝕜) := .of_tvs 𝕜
  obtain ⟨N, hN⟩ := ContinuousMap.exists_extension hj (⟨fun p => M p - 1, hM.sub
    continuous_const⟩ : C(A × I, Matrix (Fin n) (Fin n) 𝕜))
  have hN' : ∀ a s, N (i a, s) = M (a, s) - 1 := fun a s => DFunLike.congr_fun hN (a, s)
  -- the extension of the homotopy, which is constant for `s = 0`
  let Φ : C × I → Matrix (Fin n) (Fin n) 𝕜 := fun p => 1 + (N p - N (p.1, 0))
  have hΦ : Continuous Φ := by fun_prop
  have hΦ1 : ∀ a s, Φ (i a, s) = M (a, s) := fun a s => by
    change 1 + (N (i a, s) - N (i a, 0)) = _
    rw [hN', hN', hM0]
    abel
  have hΦ0 : ∀ c, Φ (c, 0) = 1 := fun c => by
    change 1 + (N (c, 0) - N (c, 0)) = 1
    rw [sub_self, add_zero]
  let U : Set C := {c | ∀ s ∈ (univ : Set I), (Φ (c, s)).det ≠ 0}
  have hU : IsOpen U := by
    have h1 : IsClosed (Prod.fst '' {p : C × I | (Φ p).det = 0}) :=
      isClosedMap_fst_of_compactSpace _ (isClosed_eq (by fun_prop) continuous_const)
    convert h1.isOpen_compl using 1
    ext c
    simp only [U, mem_ofPred_eq, mem_univ, true_implies, mem_compl_iff, mem_image, not_exists,
      not_and]
    exact ⟨fun h p hp hpc => h p.2 (hpc ▸ hp), fun h s hs => h (c, s) hs rfl⟩
  have hAU : Disjoint Uᶜ (range i) := by
    rw [Set.disjoint_compl_left_iff_subset]
    rintro _ ⟨a, rfl⟩ s -
    rw [hΦ1]
    exact hdet _
  obtain ⟨u, hu0, hu1, hu⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    hi.isClosed_range hAU
  let v : C(C, I) := ⟨fun c => ⟨u c, hu c⟩, by fun_prop⟩
  have hv : ∀ c, (Φ (c, v c)).det ≠ 0 := fun c => by
    by_cases hc : c ∈ U
    · exact hc _ (mem_univ _)
    · have h1 : v c = 0 := Subtype.ext (hu0 hc)
      rw [h1, hΦ0, Matrix.det_one]
      exact one_ne_zero
  refine ⟨fun c => (Matrix.toLin'OfInv (M := (Φ (c, v c))⁻¹) (M' := Φ (c, v c))
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hv c)))
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hv c)))).trans L, ?_, fun a => ?_⟩
  · have h1 : Continuous fun q : C × (Fin n → 𝕜) => Matrix.mulVec (Φ (q.1, v q.1)) q.2 :=
      Continuous.matrix_mulVec (by fun_prop) continuous_snd
    exact L.toLinearMap.continuous_of_finiteDimensional.comp h1
  · have h1 : v (i a) = 1 := Subtype.ext (hu1 ⟨a, rfl⟩)
    refine LinearEquiv.ext fun w => ?_
    change L (Matrix.mulVec (Φ (i a, v (i a))) w) = _
    rw [h1, hΦ1]
    refine (congrArg L (LinearMap.toMatrix'_mulVec _ w)).trans ?_
    exact L.apply_symm_apply _

/-- **Extension of families**: let `A → C` be a closed embedding into a compact Hausdorff space. A
continuous family of automorphisms of a finite-dimensional space `V`, parametrized by `A`, extends
to a family parametrized by `C` if it is homotopic to a constant family. -/
theorem exists_family_extension {A C : Type} [TopologicalSpace A]
    [TopologicalSpace C] [CompactSpace C] [T2Space C] {i : A → C} (hi : IsClosedEmbedding i)
    {H : A × I → V ≃ₗ[𝕜] V} (hH : IsContinuousFamily H) {L : V ≃ₗ[𝕜] V}
    (h0 : ∀ a, H (a, 0) = L) :
    ∃ F : C → V ≃ₗ[𝕜] V, IsContinuousFamily F ∧ ∀ a, F (i a) = H (a, 1) := by
  let e := EquivariantVectorBundle.coordinates 𝕜 V
  let T : (V ≃ₗ[𝕜] V) → (Fin (Module.finrank 𝕜 V) → 𝕜) ≃ₗ[𝕜] (Fin (Module.finrank 𝕜 V) → 𝕜) :=
    fun F => (e.symm.toLinearEquiv.trans F).trans e.toLinearEquiv
  have hT : IsContinuousFamily fun p => T (H p) :=
    e.continuous.comp (hH.continuous.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  obtain ⟨F, hF, hF1⟩ := exists_family_extension_matrix hi hT (L := T L) fun a => congrArg T (h0 a)
  refine ⟨fun c => (e.toLinearEquiv.trans (F c)).trans e.symm.toLinearEquiv,
    e.symm.continuous.comp (hF.continuous.comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd))), fun a => ?_⟩
  refine LinearEquiv.ext fun v => ?_
  change e.symm (F (i a) (e v)) = _
  rw [hF1]
  change e.symm (e (H (a, 1) (e.symm (e v)))) = _
  rw [e.symm_apply_apply, e.symm_apply_apply]

omit [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V] in
/-- A homotopy of the family `f ⊕ 1` on `V × 𝕜ᵐ` to a constant family gives such a homotopy on
`V × 𝕜ᵐ'` for `m ≤ m'`. -/
theorem exists_homotopy_add {A : Type} [TopologicalSpace A] {f : A → V ≃ₗ[𝕜] V} {m m' : ℕ}
    (hm : m ≤ m') (h : ∃ (H : A × I → (V × (Fin m → 𝕜)) ≃ₗ[𝕜] V × (Fin m → 𝕜))
      (L : (V × (Fin m → 𝕜)) ≃ₗ[𝕜] V × (Fin m → 𝕜)), IsContinuousFamily H ∧
        (∀ x, H (x, 0) = L) ∧ ∀ x, H (x, 1) = (f x).prodCongr (.refl 𝕜 _)) :
    ∃ (H : A × I → (V × (Fin m' → 𝕜)) ≃ₗ[𝕜] V × (Fin m' → 𝕜))
      (L : (V × (Fin m' → 𝕜)) ≃ₗ[𝕜] V × (Fin m' → 𝕜)), IsContinuousFamily H ∧
        (∀ x, H (x, 0) = L) ∧ ∀ x, H (x, 1) = (f x).prodCongr (.refl 𝕜 _) := by
  obtain ⟨H, L, hH, h0, h1⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  let s : (Fin (m + k) → 𝕜) ≃L[𝕜] (Fin m → 𝕜) × (Fin k → 𝕜) := .ofFinrankEq (by simp)
  let e : (V × (Fin (m + k) → 𝕜)) ≃L[𝕜] (V × (Fin m → 𝕜)) × (Fin k → 𝕜) :=
    ((ContinuousLinearEquiv.refl 𝕜 V).prodCongr s).trans
      (ContinuousLinearEquiv.prodAssoc 𝕜 V (Fin m → 𝕜) (Fin k → 𝕜)).symm
  let T : ((V × (Fin m → 𝕜)) ≃ₗ[𝕜] V × (Fin m → 𝕜)) →
      (V × (Fin (m + k) → 𝕜)) ≃ₗ[𝕜] V × (Fin (m + k) → 𝕜) := fun F =>
    (e.toLinearEquiv.trans (F.prodCongr (.refl 𝕜 (Fin k → 𝕜)))).trans e.symm.toLinearEquiv
  have hk : IsContinuousFamily fun _ : A × I => LinearEquiv.refl 𝕜 (Fin k → 𝕜) := continuous_snd
  refine ⟨fun p => T (H p), T L, ?_, fun x => congrArg T (h0 x), fun x => ?_⟩
  · exact e.symm.continuous.comp ((hH.prodCongr hk).continuous.comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  · refine LinearEquiv.ext fun w => ?_
    change e.symm ((H (x, 1)).prodCongr (.refl 𝕜 _) (e w)) = _
    rw [h1, ContinuousLinearEquiv.symm_apply_eq]
    rfl

end Extension

/-! ### Descent of trivializations -/

section Descent

variable {V : Type} [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]

/-- **Descent of trivializations**: let `q : K → S` be a surjective map of a compact space onto a
Hausdorff space, and let `P_k : V → D_{q(k)}` be a continuous family of isomorphisms such that
`P_k = P_{k'}` for `q(k) = q(k')`. Then the bundle `D` is trivial. -/
theorem nonempty_product_iso_of_quotient {K S : Type} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace S] [T2Space S] (D : TopVectorBundle.{0, 0, 0} 𝕜 S) {q : K → S}
    (hq : Continuous q) (hqs : Surjective q) (P : ∀ k, V ≃ₗ[𝕜] D.Fiber (q k))
    (hP : Continuous fun a : K × V => (⟨q a.1, P a.1 a.2⟩ : D.Total))
    (h : ∀ k k' v, q k = q k' → (⟨q k, P k v⟩ : D.Total) = ⟨q k', P k' v⟩) :
    Nonempty (TopVectorBundle.product 𝕜 S V ≅ D) := by
  let φ := TopVectorBundle.productHomeomorph 𝕜 S V
  choose r hr using hqs
  let m : K × V → D.Total := fun a => ⟨q a.1, P a.1 a.2⟩
  let T : S × V → D.Total := fun a => m (r a.1, a.2)
  have hT : ∀ k v, T (q k, v) = m (k, v) := fun k v => h _ _ v (hr _)
  have hTc : Continuous T := by
    have h2 : IsQuotientMap (Prod.map q (id : V → V)) :=
      ((hq.isProperMap).prodMap isProperMap_id).isClosedMap.isQuotientMap
        (hq.prodMap continuous_id) (Surjective.prodMap (fun s => ⟨r s, hr s⟩) surjective_id)
    exact h2.continuous_iff.2 (hP.congr fun a => (hT a.1 a.2).symm)
  refine ⟨TopVectorBundle.isoMk (T ∘ φ) (hTc.comp φ.continuous) fun s => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, q k = s := ⟨r s, hr s⟩
  exact ⟨P k, fun v => hT k v⟩

/-- **Transition functions**: two continuous families of isomorphisms of `V` with the fibres of a
vector bundle differ by a continuous family of automorphisms. -/
theorem isContinuousFamily_transition {A S : Type} [TopologicalSpace A] [TopologicalSpace S]
    (D : TopVectorBundle.{0, 0, 0} 𝕜 S) {z : A → S} (hz : Continuous z)
    (h k : ∀ a, V ≃ₗ[𝕜] D.Fiber (z a))
    (hh : Continuous fun q : A × V => (⟨z q.1, h q.1 q.2⟩ : D.Total))
    (hk : Continuous fun q : A × V => (⟨z q.1, k q.1 q.2⟩ : D.Total)) :
    IsContinuousFamily fun a => (h a).trans (k a).symm := by
  let φ := TopVectorBundle.productHomeomorph 𝕜 A V
  let q : C(A, S) := ⟨z, hz⟩
  let ψ : TopVectorBundle.product 𝕜 A V ≅ D.pullback q :=
    TopVectorBundle.isoOfBijective
      { app := fun p => (k p).toLinearMap
        continuous_total := TopVectorBundle.continuous_pullback_iff.2
          ⟨TopVectorBundle.continuous_proj _, hk.comp φ.continuous⟩ } fun p => (k p).bijective
  have hψ' : ∀ p u, TopVectorBundle.Hom.app ψ.inv p u = (k p).symm u := fun p u => by
    refine (k p).injective (Eq.trans ?_ ((k p).apply_symm_apply u).symm)
    exact LinearMap.congr_fun (congrArg (fun k : D.pullback q ⟶ D.pullback q =>
      TopVectorBundle.Hom.app k p) ψ.inv_hom_id) u
  have h1 : Continuous fun a : A × V => (⟨a.1, h a.1 a.2⟩ : (D.pullback q).Total) :=
    TopVectorBundle.continuous_pullback_iff.2 ⟨continuous_fst, hh⟩
  refine (continuous_snd.comp ((φ.continuous.comp ψ.inv.continuous_total).comp h1)).congr
    fun a => ?_
  exact hψ' a.1 (h a.1 a.2)

end Descent

end TopComb
