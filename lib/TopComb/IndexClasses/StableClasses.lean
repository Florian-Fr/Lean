module

public import TopComb.IndexClasses.Multiplicativity

@[expose] public section

/-!
# Isomorphic bundles and stable classes

Let `K` be a compact path connected space.

* `TopComb.IndexClasses.OrBundle.L_eq_of_iso`: isomorphic normalized bundles over `K` have the same
  classes `L_d`. The projections to the summands of `ξ ⊕ ξ'` are joined by a path of projections
  with ranges isomorphic to `ξ`.
* `TopComb.IndexClasses.OrBundle.cls`: the class `L_d` of the sum of `ξ` and a trivial bundle of
  large rank. It is defined for all ranks, equal to `L_d` if the rank of `ξ` is at least `d + 2`,
  natural (`cls_pull`), equal for isomorphic bundles (`cls_eq_of_iso`), zero in positive degrees for
  trivial bundles (`cls_triv`), and multiplicative (`cls_sum`).
-/

noncomputable section

open Set Function Topology Module Bornology
open TopComb.FramedManifolds TopComb.BaseBordism
open scoped unitInterval

namespace TopComb.IndexClasses

variable {K K' : Type} [TopologicalSpace K] [TopologicalSpace K']

theorem exists_bound_of_compact [CompactSpace K] {F : Type} [SeminormedAddCommGroup F]
    (f : C(K, F)) : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_range f.continuous).isBounded.exists_norm_le
  exact ⟨C, fun x ↦ hC _ ⟨x, rfl⟩⟩

namespace FibreIso

variable {E E' F F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {P : C(K, E →L[ℝ] E)} {P' : C(K, E' →L[ℝ] E')} {Q : C(K, F →L[ℝ] F)}
  {Q' : C(K, F' →L[ℝ] F')}

/-- The isomorphism given by a constant linear equivalence. -/
def ofEquiv (e : E ≃L[ℝ] E') (h : ∀ x v, P' x (e v) = e (P x v)) : FibreIso P P' (.id K) where
  T := .const K e
  T' := .const K e.symm
  proj_apply x v := by
    change P' x v = e (P x (e.symm v))
    rw [← h, e.apply_symm_apply]
  inv_apply _ v _ := e.symm_apply_apply v
  bounded := ⟨‖(e.symm : E' →L[ℝ] E)‖, fun _ ↦ le_rfl⟩

/-- The direct sum of two families. -/
def prodMapC (f : C(K, E →L[ℝ] E')) (g : C(K, F →L[ℝ] F')) : C(K, E × F →L[ℝ] E' × F') :=
  ⟨fun x ↦ (f x).prodMap (g x), (ContinuousLinearMap.prodMapL ℝ E E' F F').continuous.comp
    (f.continuous.prodMk g.continuous)⟩

/-- The sum of two isomorphisms. -/
def sum [CompactSpace K] (M : FibreIso P P' (.id K)) (N : FibreIso Q Q' (.id K)) :
    FibreIso ((prodProj P Q).comp ((ContinuousMap.id K).prodMk (.id K)))
      ((prodProj P' Q').comp ((ContinuousMap.id K).prodMk (.id K))) (.id K) where
  T := prodMapC M.T N.T
  T' := prodMapC M.T' N.T'
  proj_apply x v := Prod.ext (M.proj_apply x v.1) (N.proj_apply x v.2)
  inv_apply x v h := Prod.ext (M.inv_apply x v.1 (congrArg Prod.fst h))
    (N.inv_apply x v.2 (congrArg Prod.snd h))
  bounded := exists_bound_of_compact _

/-- The angles of the rotation. -/
def angle : C(I, ℝ) := ⟨fun t ↦ Real.pi / 2 * t, by fun_prop⟩

/-- The map `(v, w) ↦ P(cv + sT'w)`. -/
def rotFst (M : FibreIso P P' (.id K)) : C(K × I, E × E' →L[ℝ] E) :=
  ⟨fun z ↦ (P z.1).comp (Real.cos (angle z.2) • ContinuousLinearMap.fst ℝ E E' +
    Real.sin (angle z.2) • (M.T' z.1).comp (ContinuousLinearMap.snd ℝ E E')), by fun_prop⟩

/-- The map `u ↦ (cPu, sTPu)`. -/
def rotIncl (M : FibreIso P P' (.id K)) : C(K × I, E →L[ℝ] E × E') :=
  ⟨fun z ↦ (Real.cos (angle z.2) • P z.1).prod (Real.sin (angle z.2) • (M.T z.1).comp (P z.1)),
    (ContinuousLinearMap.prodₗᵢ ℝ (𝕜 := ℝ) (E := E) (F := E) (G := E')).continuous.comp
      (Continuous.prodMk (by fun_prop) (by fun_prop))⟩

theorem rotFst_rotIncl (hP : ∀ x, IsIdempotentElem (P x)) (M : FibreIso P P' (.id K)) (z : K × I)
    (u : E) : M.rotFst z (M.rotIncl z u) = P z.1 u := by
  have hPP (v : E) : P z.1 (P z.1 v) = P z.1 v := congrArg (fun φ : E →L[ℝ] E ↦ φ v) (hP z.1)
  change P z.1 (Real.cos (angle z.2) • Real.cos (angle z.2) • P z.1 u +
    Real.sin (angle z.2) • M.T' z.1 (Real.sin (angle z.2) • M.T z.1 (P z.1 u))) = _
  rw [map_smul, M.inv_apply z.1 _ (hPP u), smul_smul, smul_smul, ← add_smul, ← sq, ← sq,
    Real.cos_sq_add_sin_sq, one_smul, hPP]

/-- **The path of projections** between the two summands of `E × E'`. -/
def rot (M : FibreIso P P' (.id K)) : C(K × I, E × E' →L[ℝ] E × E') :=
  ⟨fun z ↦ (M.rotIncl z).comp (M.rotFst z), by fun_prop⟩

theorem isIdempotentElem_rot (hP : ∀ x, IsIdempotentElem (P x)) (M : FibreIso P P' (.id K))
    (z : K × I) : IsIdempotentElem (M.rot z) := ContinuousLinearMap.ext fun v ↦ by
  change M.rotIncl z (M.rotFst z (M.rotIncl z (M.rotFst z v))) = M.rotIncl z (M.rotFst z v)
  rw [M.rotFst_rotIncl hP]
  have h : P z.1 (M.rotFst z v) = M.rotFst z v :=
    congrArg (fun φ : E →L[ℝ] E ↦ φ _) (hP z.1)
  rw [h]

theorem rot_zero (hP : ∀ x, IsIdempotentElem (P x)) (M : FibreIso P P' (.id K)) (x : K)
    (v : E × E') : M.rot (x, 0) v = (P x v.1, 0) := by
  have h : angle 0 = 0 := by simp [angle]
  change (Real.cos (angle 0) • P x (P x (Real.cos (angle 0) • v.1 +
    Real.sin (angle 0) • M.T' x v.2)), Real.sin (angle 0) • M.T x (P x (M.rotFst (x, 0) v))) = _
  rw [h, Real.cos_zero, Real.sin_zero, zero_smul, zero_smul, one_smul, one_smul, add_zero]
  exact Prod.ext (congrArg (fun φ : E →L[ℝ] E ↦ φ v.1) (hP x)) rfl

theorem rot_one (hP : ∀ x, IsIdempotentElem (P x)) (M : FibreIso P P' (.id K)) (x : K)
    (v : E × E') : M.rot (x, 1) v = (0, P' x v.2) := by
  have h : angle 1 = Real.pi / 2 := by simp [angle]
  change (Real.cos (angle 1) • P x (M.rotFst (x, 1) v),
    Real.sin (angle 1) • M.T x (P x (P x (Real.cos (angle 1) • v.1 +
    Real.sin (angle 1) • M.T' x v.2)))) = _
  rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_smul, one_smul, one_smul,
    zero_add]
  refine Prod.ext rfl ?_
  change M.T x (P x (P x (M.T' x v.2))) = P' x v.2
  rw [show P x (P x (M.T' x v.2)) = P x (M.T' x v.2) from
    congrArg (fun φ : E →L[ℝ] E ↦ φ _) (hP x)]
  exact (M.proj_apply x v.2).symm

/-- The projections of the path have ranges isomorphic to the ranges of `P`. -/
def rotIso [CompactSpace K] (hP : ∀ x, IsIdempotentElem (P x)) (M : FibreIso P P' (.id K)) :
    FibreIso M.rot P ContinuousMap.fst where
  T := M.rotFst
  T' := M.rotIncl
  proj_apply z v := by
    change P z.1 v = M.rotFst z (M.rotIncl z (M.rotFst z (M.rotIncl z v)))
    rw [M.rotFst_rotIncl hP, M.rotFst_rotIncl hP]
    exact (congrArg (fun φ : E →L[ℝ] E ↦ φ v) (hP z.1)).symm
  inv_apply _ _ h := h
  bounded := exists_bound_of_compact _

end FibreIso

namespace OrBundle

variable {d : ℕ}

/-- **Isomorphic bundles have the same class.** -/
theorem L_eq_of_iso [CompactSpace K] [PathConnectedSpace K] {ξ ξ' : OrBundle K}
    (M : FibreIso ξ.P ξ'.P (.id K)) (hr : d + 2 ≤ ξ.rk) (hr' : d + 2 ≤ ξ'.rk) :
    ξ.L d = ξ'.L d := by
  by_cases hd : Even d
  swap
  · have h : ¬4 ∣ d := fun h ↦ hd (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 4).trans h))
    rw [L_eq_zero ξ h, L_eq_zero ξ' h]
  let η : OrBundle (K × I) := ξ.back (M.rotIso ξ.idem) (M.isIdempotentElem_rot ξ.idem)
    (exists_bound_of_compact _)
  let i (t : I) : C(K, K × I) := (ContinuousMap.id K).prodMk (.const K t)
  have h₀ : absPull (i 0) d (η.L d) = ξ.L d :=
    absPull_L (ξ := ξ) (η := η) hd hr hr (i 0) (.inl ℝ ξ.E ξ'.E) (.fst ℝ ξ.E ξ'.E)
      (ContinuousLinearMap.norm_inl_le_one ℝ _ _) (ContinuousLinearMap.norm_fst_le ℝ _ _)
      (fun _ ↦ rfl) fun x v ↦ M.rot_zero ξ.idem x v
  have h₁ : absPull (i 1) d (η.L d) = ξ'.L d :=
    absPull_L (ξ := ξ') (η := η) hd hr' hr (i 1) (.inr ℝ ξ.E ξ'.E) (.snd ℝ ξ.E ξ'.E)
      (ContinuousLinearMap.norm_inr_le_one ℝ _ _) (ContinuousLinearMap.norm_snd_le ℝ _ _)
      (fun _ ↦ rfl) fun x v ↦ M.rot_one ξ.idem x v
  let H : (i 0).Homotopy (i 1) :=
    { toFun := fun z ↦ (z.2, z.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  rw [← h₀, ← h₁, absPull_eq_of_homotopy H]

/-! ### Trivial bundles -/

/-- The range of the identity. -/
def rangeOne (K E : Type) [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] (x : K) :
    ((ContinuousMap.const K (1 : E →L[ℝ] E) x : E →L[ℝ] E) : E →ₗ[ℝ] E).range ≃L[ℝ] E where
  toFun v := v.1
  invFun v := ⟨v, v, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The trivial bundle** of rank `2(k + 1)`. -/
def triv (K : Type) [TopologicalSpace K] (k : ℕ) : OrBundle K where
  E := EuclideanSpace ℝ (Fin (2 * (k + 1)))
  P := .const K 1
  idem _ := ContinuousLinearMap.ext fun _ ↦ rfl
  exists_bound := ⟨‖(1 : EuclideanSpace ℝ (Fin (2 * (k + 1))) →L[ℝ] _)‖, fun _ ↦ le_rfl⟩
  rk := 2 * (k + 1)
  Θ := pairPull ⟨Tot.vec, Tot.continuous_vec⟩ (fun _ h ↦ h) _
    (exists_isUnitClass (V := EuclideanSpace ℝ (Fin (2 * (k + 1)))) (k := k) rfl
      finrank_euclideanSpace_fin).choose
  unit x := by
    have h := ((exists_isUnitClass (V := EuclideanSpace ℝ (Fin (2 * (k + 1)))) (k := k) rfl
      finrank_euclideanSpace_fin).choose_spec).linPull (rangeOne K _ x)
    exact (congrArg IsUnitClass (pairPull_pairPull _ _ _ _ _ _)).mpr h

theorem L_triv [PathConnectedSpace K] {k : ℕ} (hd : d ≠ 0) (hr : d + 2 ≤ 2 * (k + 1)) :
    (triv K k).L d = 0 := by
  by_cases he : Even d
  · rw [← absPull_L (ξ := triv K k) (η := triv Unit k) he hr hr (.const K ()) (.id ℝ _) (.id ℝ _)
      ContinuousLinearMap.norm_id_le ContinuousLinearMap.norm_id_le (fun _ ↦ rfl) fun _ _ ↦ rfl]
    exact absPull_const_eq_zero () (Nat.pos_of_ne_zero hd) _
  · exact L_eq_zero _ fun h ↦ he (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 4).trans h))

/-- The sum with a trivial bundle has the same class. -/
theorem L_sum_triv [PathConnectedSpace K] [∀ q, FiniteDimensional ℝ (AbsH ℝ K q)] (ξ : OrBundle K)
    {k : ℕ} (hr : d + 2 ≤ ξ.rk) (hk : d + 2 ≤ 2 * (k + 1)) :
    (ξ.sum (triv K k)).L d = ξ.L d := by
  by_cases hd : Even d
  swap
  · have h : ¬4 ∣ d := fun h ↦ hd (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 4).trans h))
    rw [L_eq_zero ξ h, L_eq_zero _ h]
  have hk' : d + 2 ≤ (triv K k).rk := hk
  rw [L_sum _ _ hd hr hk', Finset.sum_eq_single ⟨(0, d), zero_add d⟩]
  · rw [L_zero (triv K k) (le_trans (Nat.le_add_left 2 d) hk')]
    exact cohomologyCup_one_right _ _
  · rintro ⟨⟨a, b⟩, h⟩ - hne
    have h' : a + b = d := h
    have ha : a ≠ 0 := by
      rintro rfl
      obtain rfl : b = d := by omega
      exact hne rfl
    rw [show (triv K k).L a = 0 from L_triv ha (by omega), map_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-! ### Stable classes -/

/-- **The stable class** of a normalized bundle. -/
def cls (ξ : OrBundle K) (d : ℕ) : AbsH ℝ K d := (ξ.sum (triv K d)).L d

section Stable

theorem le_rk_sum (ξ ξ' : OrBundle K) (hr : d + 2 ≤ ξ'.rk) : d + 2 ≤ (ξ.sum ξ').rk :=
  hr.trans (Nat.le_add_left _ _)

theorem le_rk_triv : d + 2 ≤ (triv K d).rk := by
  change d + 2 ≤ 2 * (d + 1)
  omega

variable [PathConnectedSpace K]

/-- **Isomorphic bundles have the same stable class.** -/
theorem cls_eq_of_iso [CompactSpace K] {ξ ξ' : OrBundle K} (M : FibreIso ξ.P ξ'.P (.id K)) (d : ℕ) :
    ξ.cls d = ξ'.cls d :=
  L_eq_of_iso (ξ := ξ.sum (triv K d)) (ξ' := ξ'.sum (triv K d))
    (M.sum (.ofEquiv (.refl ℝ _) fun _ _ ↦ rfl)) (le_rk_sum _ _ le_rk_triv)
    (le_rk_sum _ _ le_rk_triv)

omit [PathConnectedSpace K] in
theorem cls_zero (ξ : OrBundle K) : ξ.cls 0 = cohomologyOne := L_zero _ (le_rk_sum _ _ le_rk_triv)

omit [PathConnectedSpace K] in
theorem cls_eq_zero (ξ : OrBundle K) (h : ¬4 ∣ d) : ξ.cls d = 0 := L_eq_zero _ h

omit [PathConnectedSpace K] in
/-- **Naturality** of the stable class. -/
theorem cls_pull [PathConnectedSpace K'] (ξ : OrBundle K) (f : C(K', K)) (d : ℕ) :
    (ξ.pull f).cls d = absPull f d (ξ.cls d) := by
  by_cases hd : Even d
  · exact (absPull_L (ξ := (ξ.pull f).sum (triv K' d)) (η := ξ.sum (triv K d)) hd
      (le_rk_sum _ _ le_rk_triv) (le_rk_sum _ _ le_rk_triv) f (.id ℝ _) (.id ℝ _)
      ContinuousLinearMap.norm_id_le ContinuousLinearMap.norm_id_le (fun _ ↦ rfl)
      fun _ _ ↦ rfl).symm
  · have h : ¬4 ∣ d := fun h ↦ hd (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 4).trans h))
    rw [cls_eq_zero _ h, cls_eq_zero _ h, map_zero]

variable [∀ q, FiniteDimensional ℝ (AbsH ℝ K q)]

theorem cls_eq_L (ξ : OrBundle K) (hr : d + 2 ≤ ξ.rk) : ξ.cls d = ξ.L d :=
  L_sum_triv ξ hr (le_rk_triv (K := K))

omit [∀ q, FiniteDimensional ℝ (AbsH ℝ K q)] in
/-- **The stable class of a trivial bundle** is zero in the positive degrees. -/
theorem cls_triv (k : ℕ) (hd : d ≠ 0) : (triv K k).cls d = 0 := by
  by_cases he : Even d
  · refine (absPull_L (ξ := (triv K k).sum (triv K d)) (η := (triv Unit k).sum (triv Unit d)) he
      (le_rk_sum _ _ le_rk_triv) (le_rk_sum _ _ le_rk_triv) (.const K ()) (.id ℝ _) (.id ℝ _)
      ContinuousLinearMap.norm_id_le ContinuousLinearMap.norm_id_le (fun _ ↦ rfl)
      fun _ _ ↦ rfl).symm.trans ?_
    exact absPull_const_eq_zero () (Nat.pos_of_ne_zero hd) _
  · exact cls_eq_zero _ fun h ↦ he (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 4).trans h))

/-- **Stability**: trivial summands of any large rank give the same class. -/
theorem L_sum_triv_eq_cls [CompactSpace K] (ξ : OrBundle K) {k : ℕ} (hk : d + 2 ≤ 2 * (k + 1)) :
    (ξ.sum (triv K k)).L d = ξ.cls d := by
  have hk' : d + 2 ≤ (triv K k).rk := hk
  rw [← L_sum_triv (ξ.sum (triv K k)) (k := d) (le_rk_sum _ _ hk') (le_rk_triv (K := K)),
    cls,
    ← L_sum_triv (ξ.sum (triv K d)) (k := k) (le_rk_sum _ _ le_rk_triv) hk]
  let e := ((ContinuousLinearEquiv.prodAssoc ℝ ξ.E (triv K k).E (triv K d).E).trans
    ((ContinuousLinearEquiv.refl ℝ ξ.E).prodCongr (.prodComm ℝ (triv K k).E (triv K d).E))).trans
      (ContinuousLinearEquiv.prodAssoc ℝ ξ.E (triv K d).E (triv K k).E).symm
  exact L_eq_of_iso (.ofEquiv e fun _ _ ↦ rfl) (le_rk_sum _ _ le_rk_triv) (le_rk_sum _ _ hk')

/-- **The stable class of a sum.** -/
theorem cls_sum [CompactSpace K] (ξ ξ' : OrBundle K) (D : ℕ) :
    (ξ.sum ξ').cls D = ∑ p : {p : ℕ × ℕ // p.1 + p.2 = D},
      cohomologyCup ((add_comm _ _).trans p.2) (ξ.cls p.1.2) (ξ'.cls p.1.1) := by
  by_cases hD : Even D
  swap
  · rw [cls_eq_zero _ fun h ↦ hD (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 4).trans h))]
    refine (Finset.sum_eq_zero ?_).symm
    rintro ⟨⟨a, b⟩, h⟩ -
    have h' : a + b = D := h
    by_cases hb : 4 ∣ b
    · have ha : ¬4 ∣ a := fun ha ↦ hD (even_iff_two_dvd.2 (by omega))
      rw [show ξ'.cls a = 0 from cls_eq_zero _ ha, map_zero]
    · rw [show ξ.cls b = 0 from cls_eq_zero _ hb, map_zero, LinearMap.zero_apply]
  have hT : D + 2 ≤ (triv K D).rk := le_rk_triv
  have h₁ : (ξ.sum ξ').cls D = ((ξ.sum (triv K D)).sum (ξ'.sum (triv K D))).L D := by
    rw [cls, ← L_sum_triv ((ξ.sum ξ').sum (triv K D)) (k := D) (le_rk_sum _ _ hT) hT]
    exact L_eq_of_iso (.ofEquiv
      ((ContinuousLinearEquiv.prodAssoc ℝ (ξ.E × ξ'.E) (triv K D).E (triv K D).E).trans
        (ContinuousLinearEquiv.prodProdProdComm ℝ ξ.E ξ'.E (triv K D).E (triv K D).E))
      fun _ _ ↦ rfl) (le_rk_sum _ _ hT) (le_rk_sum _ _ (le_rk_sum _ _ hT))
  rw [h₁, L_sum _ _ hD (le_rk_sum _ _ hT) (le_rk_sum _ _ hT)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp := p.2
  rw [L_sum_triv_eq_cls ξ (by omega), L_sum_triv_eq_cls ξ' (by omega)]

end Stable

end OrBundle

end TopComb.IndexClasses
