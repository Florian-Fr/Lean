module

public import TopComb.EulerCharacteristicBundles.Compactification
public import TopComb.EulerCharacteristicBundles.ProductFormula
public import TauCeti.Topology.Homotopy.HurewiczFibration.Basic
public import TauCeti.Topology.Homotopy.OpenBoxLifting
public import TopComb.EquivariantRetracts.Products

/-!
# Proper fibrations over contractible spaces and one-point compactifications

Let `p : E → U` be a Hurewicz fibration over a contractible space, and `F = p⁻¹(u₀)`. Then `E` and
`U × F` are fibre homotopy equivalent (`TopComb.exists_fibrewise_trivialization`). If `p` is proper,
all maps and homotopies extend to the one-point compactifications, since they commute with the
proper projections to `U`. Hence the pairs `(E⁺, ∞)` and `((U × F)⁺, ∞)` have the same Čech
cohomology (`TopComb.Cech.cohomologyIsoOfProperFibrewise`), that is, `E` and `U × F` have the same
cohomology with compact support.

If in addition `U` is homeomorphic to `ℝⁿ` and `F` is homotopy equivalent to a compact Euclidean
neighbourhood retract `Z`, then `(E⁺, ∞)` is of finite type and `χ(E⁺, ∞) = χ(U⁺, ∞) χ(Z)`
(`TopComb.Cech.eulerChar_onePoint_of_isHurewiczFibration`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti Filter

universe u v

namespace TopComb

section Trivialization

variable {E U : Type u} [TopologicalSpace E] [TopologicalSpace U]

/-- **A Hurewicz fibration `p : E → U` over a contractible space is fibre homotopy trivial**: with
`F = p⁻¹(u₀)` there are maps `f : E → F` and `g : U × F → E` such that `g` is a map over `U`, and
homotopies `g (p x, f x) ≃ x` over `U` and `f (g (u, z)) ≃ z` in `F`. -/
theorem exists_fibrewise_trivialization [ContractibleSpace U] {p : E → U}
    (hp : IsHurewiczFibration.{u} p) (u₀ : U) :
    ∃ (f : C(E, p ⁻¹' {u₀})) (g : C(U × (p ⁻¹' {u₀}), E)) (K : C(E × I, E))
      (L : C((U × (p ⁻¹' {u₀})) × I, p ⁻¹' {u₀})), (∀ y, p (g y) = y.1) ∧
        (∀ x, K (x, 0) = g (p x, f x)) ∧ (∀ x, K (x, 1) = x) ∧ (∀ x s, p (K (x, s)) = p x) ∧
        (∀ y, L (y, 0) = f (g y)) ∧ ∀ y, L (y, 1) = y.2 := by
  obtain ⟨c⟩ : (ContinuousMap.id U).Homotopic (ContinuousMap.const U u₀) := by
    obtain ⟨u₁, ⟨h⟩⟩ := id_nullhomotopic U
    have h₁ : Joined u₁ u₀ := PathConnectedSpace.joined u₁ u₀
    exact ⟨h.trans (Path.toHomotopyConst h₁.somePath)⟩
  have hc₀ (u : U) : c (0, u) = u := c.apply_zero u
  have hc₁ (u : U) : c (1, u) = u₀ := c.apply_one u
  have hpc := hp.continuous
  obtain ⟨H, hH, hH₀⟩ := hp.hasHomotopyLiftingProperty E (.id E)
    ⟨fun y ↦ c (y.1, p y.2), by fun_prop⟩ fun x ↦ hc₀ (p x)
  replace hH (t : I) (x : E) : p (H (t, x)) = c (t, p x) := congrFun hH (t, x)
  replace hH₀ (x : E) : H (0, x) = x := hH₀ x
  obtain ⟨G, hG, hG₀⟩ := hp.hasHomotopyLiftingProperty (U × (p ⁻¹' {u₀}))
    ⟨fun y ↦ y.2.1, by fun_prop⟩ ⟨fun y ↦ c (σ y.1, y.2.1), by fun_prop⟩ fun y ↦ by
      change c (σ 0, y.1) = p y.2.1
      rw [symm_zero, hc₁, show p y.2.1 = u₀ from y.2.2]
  replace hG (t : I) (y : U × (p ⁻¹' {u₀})) : p (G (t, y)) = c (σ t, y.1) := congrFun hG (t, y)
  replace hG₀ (y : U × (p ⁻¹' {u₀})) : G (0, y) = y.2.1 := hG₀ y
  let f : C(E, p ⁻¹' {u₀}) :=
    ⟨fun x ↦ ⟨H (1, x), (hH 1 x).trans (hc₁ _)⟩, by fun_prop⟩
  let g : C(U × (p ⁻¹' {u₀}), E) := ⟨fun y ↦ G (1, y), by fun_prop⟩
  have hg (y) : p (g y) = y.1 := (hG 1 y).trans (by rw [symm_one, hc₀])
  -- the lifts of `t ↦ c (1 - t, p x)` from `H (1, x)`
  obtain ⟨K, hK₀, hK₁, hK⟩ := hp.exists_homotopy_endpoints
    (⟨fun y ↦ c (σ y.2, p y.1), by fun_prop⟩ : C(E × I, U))
    ⟨fun y ↦ G (y.2, (p y.1, f y.1)), by fun_prop⟩ ⟨fun y ↦ H (σ y.2, y.1), by fun_prop⟩
    (fun x t ↦ hG t _) (fun x t ↦ hH _ x) fun x ↦ by
      change G (0, (p x, f x)) = H (σ 0, x)
      rw [hG₀, symm_zero]
      rfl
  -- the lifts of `t ↦ c (t, u)` from `G (1, (u, z))`
  obtain ⟨L, hL₀, hL₁, hL⟩ := hp.exists_homotopy_endpoints
    (⟨fun y ↦ c (y.2, y.1.1), by fun_prop⟩ : C((U × (p ⁻¹' {u₀})) × I, U))
    ⟨fun y ↦ H (y.2, g y.1), by fun_prop⟩ ⟨fun y ↦ G (σ y.2, y.1), by fun_prop⟩
    (fun y t ↦ (hH t _).trans (congrArg (fun u ↦ c (t, u)) (hg y)))
    (fun y t ↦ (hG _ y).trans (by rw [symm_symm]; rfl)) fun y ↦ by
      change H (0, g y) = G (σ 0, y)
      rw [hH₀, symm_zero]
      rfl
  refine ⟨f, g, K, ⟨fun y ↦ ⟨L y, (hL y.1 y.2).trans (hc₁ _)⟩, by fun_prop⟩, hg, hK₀,
    fun x ↦ (hK₁ x).trans ?_, fun x s ↦ (hK x s).trans ?_, fun y ↦ Subtype.ext (hL₀ y),
    fun y ↦ Subtype.ext ((hL₁ y).trans ?_)⟩
  · change H (σ 1, x) = x
    rw [symm_one, hH₀]
  · change c (σ 1, p x) = p x
    rw [symm_one, hc₀]
  · change G (σ 1, y) = y.2.1
    rw [symm_one, hG₀]

end Trivialization

section OnePoint

variable {T E E' U : Type*} [TopologicalSpace T] [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace U]

/-- **Families over a proper map extend to the one-point compactifications**: if `F : T × E → E'`
satisfies `q (F (t, x)) = p x` for a proper map `p : E → U` and a continuous map `q : E' → U`, then
`(t, x) ↦ F (t, x)`, `(t, ∞) ↦ ∞`, is continuous. -/
theorem continuous_onePoint_map_family [T2Space E] {p : E → U} {q : E' → U}
    (hp : IsProperMap p) (hq : Continuous q) (F : C(T × E, E')) (hF : ∀ t x, q (F (t, x)) = p x) :
    Continuous fun y : T × OnePoint E ↦ OnePoint.map (fun x ↦ F (y.1, x)) y.2 := by
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨t, x⟩
  induction x using OnePoint.rec with
  | infty =>
    intro s hs
    rw [mem_map]
    obtain ⟨V, hVs, hV, hVi⟩ := mem_nhds_iff.1 hs
    have hK := ((OnePoint.isOpen_iff_of_mem hVi).1 hV).2
    have hK' : IsCompact (p ⁻¹' (q '' ((↑) ⁻¹' V : Set E')ᶜ)) :=
      hp.isCompact_preimage (hK.image hq)
    have hO : IsOpen ((↑) '' (p ⁻¹' (q '' ((↑) ⁻¹' V : Set E')ᶜ)) : Set (OnePoint E))ᶜ :=
      OnePoint.isOpen_compl_image_coe.2 ⟨hK'.isClosed, hK'⟩
    refine mem_of_superset ((continuous_snd.isOpen_preimage _ hO).mem_nhds
      (fun ⟨_, _, h⟩ ↦ OnePoint.coe_ne_infty _ h)) ?_
    rintro ⟨t', x⟩ hx
    refine hVs ?_
    induction x using OnePoint.rec with
    | infty => exact hVi
    | coe x =>
      by_contra h
      exact hx ⟨x, ⟨F (t', x), h, hF t' x⟩, rfl⟩
  | coe x =>
    have h : IsOpenEmbedding (Prod.map id (↑) : T × E → T × OnePoint E) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    exact (h.continuousAt_iff (x := (t, x))).1
      ((OnePoint.continuous_coe.comp F.continuous).continuousAt)

end OnePoint

namespace Cech

variable {E E' U : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace U]
  [T2Space E] [T2Space E'] [LocallyCompactSpace E] [LocallyCompactSpace E'] [T2Space U]

/-- **Proper spaces over `U` that are fibre homotopy equivalent have the same cohomology with
compact support**: if `p : E → U` and `q : E' → U` are proper, `f` and `g` are maps over `U`, and
`g f ≃ id`, `f g ≃ id` by homotopies over `U`, then
`Ȟⁿ(E'⁺, ∞; M) ≅ Ȟⁿ(E⁺, ∞; M)`. -/
def cohomologyIsoOfProperFibrewise {p : E → U} {q : E' → U} (hp : IsProperMap p)
    (hq : IsProperMap q) (f : C(E, E')) (g : C(E', E)) (hf : ∀ x, q (f x) = p x)
    (hg : ∀ y, p (g y) = q y) (K : C(E × I, E)) (hK₀ : ∀ x, K (x, 0) = g (f x))
    (hK₁ : ∀ x, K (x, 1) = x) (hK : ∀ x t, p (K (x, t)) = p x) (L : C(E' × I, E'))
    (hL₀ : ∀ y, L (y, 0) = f (g y)) (hL₁ : ∀ y, L (y, 1) = y) (hL : ∀ y t, q (L (y, t)) = q y)
    {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomology PUnit.{1} (OnePoint E') {OnePoint.infty} M n ≅
      cohomology PUnit.{1} (OnePoint E) {OnePoint.infty} M n :=
  let f' : C(OnePoint E, OnePoint E') := ⟨OnePoint.map f,
    (continuous_onePoint_map_family (T := PUnit.{1}) hp hq.continuous
      (f.comp ContinuousMap.snd) fun _ ↦ hf).comp (Continuous.prodMk_right PUnit.unit)⟩
  let g' : C(OnePoint E', OnePoint E) := ⟨OnePoint.map g,
    (continuous_onePoint_map_family (T := PUnit.{1}) hq hp.continuous
      (g.comp ContinuousMap.snd) fun _ ↦ hg).comp (Continuous.prodMk_right PUnit.unit)⟩
  cohomologyIsoOfHomotopyEquivPair .rel M n f' g' (A := {OnePoint.infty})
    (B := {OnePoint.infty}) (by rintro _ rfl; rfl) (by rintro _ rfl; rfl)
    { toFun := fun y ↦ OnePoint.map (fun x ↦ K (x, y.1)) y.2
      continuous_toFun := continuous_onePoint_map_family hp hp.continuous
        (K.comp ContinuousMap.prodSwap) fun t x ↦ hK x t
      map_zero_left := fun x ↦ by
        induction x using OnePoint.rec with
        | infty => rfl
        | coe x => exact congrArg _ (hK₀ x)
      map_one_left := fun x ↦ by
        induction x using OnePoint.rec with
        | infty => rfl
        | coe x => exact congrArg _ (hK₁ x) }
    (by rintro t _ rfl; rfl)
    { toFun := fun y ↦ OnePoint.map (fun x ↦ L (x, y.1)) y.2
      continuous_toFun := continuous_onePoint_map_family hq hq.continuous
        (L.comp ContinuousMap.prodSwap) fun t x ↦ hL x t
      map_zero_left := fun x ↦ by
        induction x using OnePoint.rec with
        | infty => rfl
        | coe x => exact congrArg _ (hL₀ x)
      map_one_left := fun x ↦ by
        induction x using OnePoint.rec with
        | infty => rfl
        | coe x => exact congrArg _ (hL₁ x) }
    (by rintro t _ rfl; rfl)

/-- **A proper fibration over a contractible space**: `Ȟⁿ(E⁺, ∞; M) ≅ Ȟⁿ((U × Z)⁺, ∞; M)` for a
proper Hurewicz fibration `p : E → U` over a contractible Hausdorff space whose fibre over `u₀` is
homotopy equivalent to the compact Hausdorff space `Z`. -/
theorem nonempty_cohomologyIso_of_isHurewiczFibration [LocallyCompactSpace U] [ContractibleSpace U]
    {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {p : E → U}
    (hp : IsHurewiczFibration.{u} p) (hpp : IsProperMap p) (u₀ : U)
    (e : ContinuousMap.HomotopyEquiv (p ⁻¹' {u₀}) Z) {R : Type v} [CommRing R]
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    Nonempty (cohomology PUnit.{1} (OnePoint (U × Z)) {OnePoint.infty} M n ≅
      cohomology PUnit.{1} (OnePoint E) {OnePoint.infty} M n) := by
  obtain ⟨f, g, K, L, hg, hK₀, hK₁, hK, hL₀, hL₁⟩ := exists_fibrewise_trivialization hp u₀
  have hpc := hp.continuous
  have : CompactSpace (p ⁻¹' {u₀}) :=
    isCompact_iff_compactSpace.1 (hpp.isCompact_preimage isCompact_singleton)
  obtain ⟨a⟩ := e.left_inv
  obtain ⟨b⟩ := e.right_inv
  have ha₀ (z) : a (0, z) = e.invFun (e.toFun z) := a.apply_zero z
  have ha₁ (z) : a (1, z) = z := a.apply_one z
  have hb₀ (z) : b (0, z) = e.toFun (e.invFun z) := b.apply_zero z
  have hb₁ (z) : b (1, z) = z := b.apply_one z
  refine ⟨(cohomologyIsoOfProperFibrewise (p := Prod.fst) (q := Prod.fst)
    (isProperMap_fst_of_compactSpace) (isProperMap_fst_of_compactSpace)
    (⟨fun y ↦ (y.1, e.toFun y.2), by fun_prop⟩ : C(U × (p ⁻¹' {u₀}), U × Z))
    ⟨fun y ↦ (y.1, e.invFun y.2), by fun_prop⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
    ⟨fun y ↦ (y.1.1, a (y.2, y.1.2)), by fun_prop⟩ (fun x ↦ Prod.ext rfl (ha₀ x.2))
    (fun x ↦ Prod.ext rfl (ha₁ x.2)) (fun _ _ ↦ rfl)
    ⟨fun y ↦ (y.1.1, b (y.2, y.1.2)), by fun_prop⟩ (fun x ↦ Prod.ext rfl (hb₀ x.2))
    (fun x ↦ Prod.ext rfl (hb₁ x.2)) (fun _ _ ↦ rfl) M n).trans
    (cohomologyIsoOfProperFibrewise (q := Prod.fst) hpp (isProperMap_fst_of_compactSpace)
      ⟨fun x ↦ (p x, f x), by fun_prop⟩ g (fun _ ↦ rfl) hg K hK₀ hK₁ hK
      ⟨fun y ↦ (y.1.1, L y), by fun_prop⟩ (fun y ↦ Prod.ext (hg y).symm (hL₀ y))
      (fun y ↦ Prod.ext rfl (hL₁ y)) (fun _ _ ↦ rfl) M n)⟩

end Cech

/-! ### The case of an open cell -/

section Cell

open Metric

/-- The closed unit ball of `ℝⁿ`, in the maximum norm, is a Euclidean neighbourhood retract. -/
theorem isENR_closedBall_pi (n : ℕ) : IsENR (closedBall (0 : Fin n → ℝ) 1) := by
  refine isENR_of_retraction (F := Fin n → ℝ) (g := Subtype.val) (U := univ) (r := fun v ↦
    ⟨fun i ↦ max (-1) (min 1 (v i)), mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_)⟩) continuous_subtype_val isOpen_univ
      (fun _ ↦ mem_univ _) (Continuous.continuousOn (by fun_prop)) fun x ↦ ?_
  · rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · refine Subtype.ext (funext fun i ↦ ?_)
    have h := (norm_le_pi_norm (x : Fin n → ℝ) i).trans (mem_closedBall_zero_iff.1 x.2)
    rw [Real.norm_eq_abs, abs_le] at h
    change max (-1) (min 1 ((x : Fin n → ℝ) i)) = _
    rw [min_eq_right h.2, max_eq_right h.1]

/-- The boundary of the closed unit ball of `ℝⁿ`, in the maximum norm, is a Euclidean neighbourhood
retract. -/
theorem isENR_boundary_closedBall_pi (n : ℕ) :
    IsENR ↥(Subtype.val ⁻¹' (sphere (0 : Fin n → ℝ) 1) : Set (closedBall (0 : Fin n → ℝ) 1)) := by
  classical
  rcases isEmpty_or_nonempty ↥(Subtype.val ⁻¹' (sphere (0 : Fin n → ℝ) 1) :
    Set (closedBall (0 : Fin n → ℝ) 1)) with h | ⟨⟨x₀⟩⟩
  · exact Or.inl h
  have hS (v : Fin n → ℝ) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  let r (v : Fin n → ℝ) : ↥(Subtype.val ⁻¹' (sphere (0 : Fin n → ℝ) 1) :
      Set (closedBall (0 : Fin n → ℝ) 1)) :=
    if hv : v ≠ 0 then ⟨⟨‖v‖⁻¹ • v, mem_closedBall_zero_iff.2 (hS v hv).le⟩,
      mem_sphere_zero_iff_norm.2 (hS v hv)⟩ else x₀
  have hr (v : Fin n → ℝ) (hv : v ≠ 0) : ((r v).1 : Fin n → ℝ) = ‖v‖⁻¹ • v := by
    simp only [r, dite_eq_left hv]
  have hx (x : ↥(Subtype.val ⁻¹' (sphere (0 : Fin n → ℝ) 1) :
      Set (closedBall (0 : Fin n → ℝ) 1))) : ‖(x.1 : Fin n → ℝ)‖ = 1 :=
    mem_sphere_zero_iff_norm.1 x.2
  have hx₀ (x : ↥(Subtype.val ⁻¹' (sphere (0 : Fin n → ℝ) 1) :
      Set (closedBall (0 : Fin n → ℝ) 1))) : (x.1 : Fin n → ℝ) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [hx x]; exact one_ne_zero)
  refine isENR_of_retraction (F := Fin n → ℝ) (g := fun x ↦ x.1.1) (U := {0}ᶜ) (r := r)
    (by fun_prop) isOpen_compl_singleton hx₀ ?_ fun x ↦ ?_
  · refine IsEmbedding.subtypeVal.continuousOn_iff.2 (IsEmbedding.subtypeVal.continuousOn_iff.2 ?_)
    refine ContinuousOn.congr ?_ fun v hv ↦ hr v hv
    exact (continuous_norm.continuousOn.inv₀ fun v hv ↦ norm_ne_zero_iff.2 hv).smul continuousOn_id
  · refine Subtype.ext (Subtype.ext ((hr _ (hx₀ x)).trans ?_))
    rw [hx x, inv_one, one_smul]

/-- The complement of the boundary of the closed unit ball is homeomorphic to `ℝⁿ`. -/
def complBoundaryHomeomorph (n : ℕ) :
    ↥(Subtype.val ⁻¹' (sphere (0 : Fin n → ℝ) 1) : Set (closedBall (0 : Fin n → ℝ) 1))ᶜ ≃ₜ
      (Fin n → ℝ) :=
  Homeomorph.trans
    { toFun := fun x ↦ ⟨x.1.1, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.1.2)
        fun h ↦ x.2 (mem_sphere_zero_iff_norm.2 h))⟩
      invFun := fun x ↦ ⟨⟨x.1, ball_subset_closedBall x.2⟩, fun h ↦
        (mem_ball_zero_iff.1 x.2).ne (mem_sphere_zero_iff_norm.1 h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } Homeomorph.unitBall.symm

/-- The extension of a homeomorphism to the one-point compactifications preserves the point at
infinity. -/
theorem onePointCongr_preimage_infty {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    (b : V ≃ₜ W) : b.onePointCongr ⁻¹' {OnePoint.infty} = {OnePoint.infty} := by
  ext x
  induction x using OnePoint.rec with
  | infty => exact iff_of_true rfl rfl
  | coe x => exact iff_of_false (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _)

namespace Cech

variable {U Z : Type u} [TopologicalSpace U] [TopologicalSpace Z] [CompactSpace Z] {n : ℕ}

/-- **The product of an open cell and a compact Euclidean neighbourhood retract**: if `U ≅ ℝⁿ`, then
`((U × Z)⁺, ∞)` is of finite type and `χ((U × Z)⁺, ∞) = χ(U⁺, ∞) χ(Z)`. -/
theorem eulerChar_onePoint_prod (e : U ≃ₜ (Fin n → ℝ)) (hZ : IsENR Z) :
    CohomologyFG (OnePoint (U × Z)) {OnePoint.infty} intCoeff.{u} ∧
      eulerChar (OnePoint (U × Z)) {OnePoint.infty} =
        eulerChar (OnePoint U) {OnePoint.infty} * eulerChar Z ∅ := by
  have := hZ.metrizableSpace
  have : CompactSpace (closedBall (0 : Fin n → ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set S : Set (closedBall (0 : Fin n → ℝ) 1) := Subtype.val ⁻¹' (sphere (0 : Fin n → ℝ) 1)
  have hSc : IsClosed S := isClosed_sphere.preimage continuous_subtype_val
  obtain ⟨h₁, h₂⟩ := (isENR_closedBall_pi n).eulerChar_prod_pair hZ hSc
    (isENR_boundary_closedBall_pi n)
  let a : ↥(S ×ˢ (univ : Set Z))ᶜ ≃ₜ U × Z :=
    Homeomorph.trans
      { toFun := fun x ↦ (⟨x.1.1, fun h ↦ x.2 ⟨h, mem_univ _⟩⟩, x.1.2)
        invFun := fun x ↦ ⟨(x.1.1, x.2), fun h ↦ x.1.2 h.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop : _ ≃ₜ ↥Sᶜ × Z }
      (((complBoundaryHomeomorph n).trans e.symm).prodCongr (.refl Z))
  have hP : IsClosed (S ×ˢ (univ : Set Z)) := hSc.prod isClosed_univ
  refine ⟨(cohomologyFG_iff_of_homeomorph a.onePointCongr (onePointCongr_preimage_infty a)).1
    ((cohomologyFG_compactification_iff hP).2 h₁), ?_⟩
  rw [← eulerChar_eq_of_homeomorph a.onePointCongr (onePointCongr_preimage_infty a),
    ← eulerChar_compactification hP, h₂, eulerChar_compactification hSc,
    eulerChar_eq_of_homeomorph_univ _
      (onePointCongr_preimage_infty ((complBoundaryHomeomorph n).trans e.symm))]

variable {E : Type u} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]

/-- **The Euler characteristic with compact support of a proper fibration over an open cell**: let
`p : E → U` be a proper Hurewicz fibration, `U ≅ ℝⁿ`, whose fibre over `u₀` is homotopy equivalent
to a compact Euclidean neighbourhood retract `Z`. Then `(E⁺, ∞)` is of finite type and
`χ(E⁺, ∞) = χ(U⁺, ∞) χ(Z)`. -/
theorem eulerChar_onePoint_of_isHurewiczFibration (e : U ≃ₜ (Fin n → ℝ)) (hZ : IsENR Z)
    {p : E → U} (hp : IsHurewiczFibration.{u} p) (hpp : IsProperMap p) (u₀ : U)
    (a : ContinuousMap.HomotopyEquiv (p ⁻¹' {u₀}) Z) :
    CohomologyFG (OnePoint E) {OnePoint.infty} intCoeff.{u} ∧
      eulerChar (OnePoint E) {OnePoint.infty} =
        eulerChar (OnePoint U) {OnePoint.infty} * eulerChar Z ∅ := by
  have := hZ.metrizableSpace
  have : T2Space U := e.symm.t2Space
  have : LocallyCompactSpace U := e.isClosedEmbedding.locallyCompactSpace
  have : ContractibleSpace U := e.contractibleSpace
  have i (n : ℕ) := (nonempty_cohomologyIso_of_isHurewiczFibration hp hpp u₀ a intCoeff.{u} n).some
  obtain ⟨h₁, h₂⟩ := eulerChar_onePoint_prod e hZ
  exact ⟨GradedFG.of_linearEquiv h₁ fun n ↦ (i n).toLinearEquiv,
    (eulerChar_congr fun n ↦ (i n).toLinearEquiv).symm.trans h₂⟩

end Cech

end Cell

end TopComb
