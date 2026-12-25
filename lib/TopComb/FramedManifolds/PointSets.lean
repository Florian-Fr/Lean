module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.AlgebraicTopology.Cohomology.Local.Linear
public import TopComb.FramedManifolds.Isotropy

@[expose] public section

/-!
# Framed point sets

Let `v j`, `j ∈ ι`, be finitely many points of a Euclidean space `F`, let `B(v j, ρ j)` be disjoint
balls and let `A j` be linear automorphisms of `F`. The points with the framings `A j` have the
collapse map `F → F ∪ {∞}` that maps `v j + ρ j β(A j z)` to `z`, where `β` is the radial
diffeomorphism of `F` onto the unit ball, and the complement of the balls to `∞`. If this map is
null-homotopic with compact support, then `∑ⱼ sign (det (A j)) = 0`
(`TopComb.FramedManifolds.sum_sign_det_eq_zero`). In particular no positive multiple of one framed
point is null-bordant (`TopComb.FramedManifolds.isEmpty_of_forall_det_pos`).

This is the case of dimension zero of the theorem on classes that extend over a bordism
(`TopComb.FramedManifolds.sum_transfer_eq_zero`), applied to the unit class: the transfer of the
unit class of a framed point is the sign of its framing. See J. W. Milnor, *Topology from the
Differentiable Viewpoint* (1965), §7.
-/

noncomputable section

open Set Topology Filter Module TauCeti CategoryTheory
open scoped ContDiff

namespace TopComb.FramedManifolds

/-- A map with a differentiable local right inverse has a surjective derivative. -/
theorem surjective_fderiv_of_rightInverse {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : X → F} {s : F → X} {z : F}
    (hg : DifferentiableAt ℝ g (s z)) (hs : DifferentiableAt ℝ s z)
    (h : ∀ᶠ z' in 𝓝 z, g (s z') = z') : Function.Surjective (fderiv ℝ g (s z)) := by
  have h₁ : HasFDerivAt (g ∘ s) ((fderiv ℝ g (s z)).comp (fderiv ℝ s z)) z :=
    hg.hasFDerivAt.comp z hs.hasFDerivAt
  have h₂ : HasFDerivAt (g ∘ s) (ContinuousLinearMap.id ℝ F) z :=
    (hasFDerivAt_id z).congr_of_eventuallyEq h
  intro w
  exact ⟨fderiv ℝ s z w, congrArg (fun L : F →L[ℝ] F => L w) (h₁.unique h₂)⟩

section Reframe

variable {k : Type} [CommRing k] {X M F : Type} [TopologicalSpace X] [TopologicalSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {r p n : ℕ}

/-- A linear automorphism of `F` acts on `Hʳ(F, F ∖ 0; k)` by the sign of its determinant. -/
theorem pairPull_linear (L : F ≃L[ℝ] F) (hL : MapsTo (L : C(F, F)) {0}ᶜ {0}ᶜ)
    (u : PairH k F {0}ᶜ r) :
    pairPull (L : C(F, F)) hL r u =
      ((SignType.sign (L : F →L[ℝ] F).det : SignType) : ℤ) • u := by
  have h := singularCohomologyMap_continuousLinearMap_compl_zero (ModuleCat.of k k)
    (ModuleCat.of k k) (L : F →L[ℝ] F) hL r
  exact (ConcreteCategory.congr_hom h u).trans rfl

omit [FiniteDimensional ℝ F] in
theorem sign_mul_sign_eq_one (L : F ≃L[ℝ] F) :
    ((SignType.sign (L : F →L[ℝ] F).det : SignType) : ℤ) *
      ((SignType.sign (L : F →L[ℝ] F).det : SignType) : ℤ) = 1 := by
  have h : (L : F →L[ℝ] F).det ≠ 0 := (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  rcases lt_or_gt_of_ne h with h | h
  · rw [sign_neg h]; rfl
  · rw [sign_pos h]; rfl

/-- **Change of the framing**: if `e'(m, z) = e(m, L z)` for a linear automorphism `L` of `F`, the
transfer of `e'` is the transfer of `e` multiplied by the sign of the determinant of `L`. -/
theorem FramedEmbedding.transfer_reframe (e e' : FramedEmbedding M F X) (L : F ≃L[ℝ] F)
    (hL : ∀ z, e'.toMap z = e.toMap (z.1, L z.2)) (u : PairH k F {0}ᶜ r) (h : p + r = n)
    {Q : Set X} (hQ : e.core ⊆ Q) (hQ' : e'.core ⊆ Q) (x : AbsH k M p) :
    e'.transfer u h hQ' x =
      ((SignType.sign (L : F →L[ℝ] F).det : SignType) : ℤ) • e.transfer u h hQ x := by
  have hcore : e'.core = e.core := by
    refine congrArg range (funext fun m => (hL (m, 0)).trans ?_)
    rw [map_zero]
  have hL₀ : MapsTo (L : C(F, F)) {0}ᶜ {0}ᶜ := fun z hz => (map_ne_zero_iff L L.injective).2 hz
  let g : C(M × F, M × F) := (ContinuousMap.id M).prodMap (L : C(F, F))
  have hg : MapsTo g {z | z.2 ≠ 0} {z | z.2 ≠ 0} := fun z hz => hL₀ hz
  have hsnd : MapsTo (ContinuousMap.snd : C(M × F, F)) {z | z.2 ≠ 0} {0}ᶜ := fun _ hz => hz
  have h₁ : pairPull (k := k) g hg n (crossClass M u h x) =
      ((SignType.sign (L : F →L[ℝ] F).det : SignType) : ℤ) • crossClass M u h x := by
    refine (pairPull_cupPull g hg _ h _ x).trans ?_
    have h₂ : pairPull g hg r (pairPull (ContinuousMap.snd : C(M × F, F)) hsnd r u) =
        ((SignType.sign (L : F →L[ℝ] F).det : SignType) : ℤ) •
          pairPull (ContinuousMap.snd : C(M × F, F)) hsnd r u := by
      rw [← map_zsmul, ← pairPull_linear L hL₀ u, pairPull_pairPull, pairPull_pairPull]
      rfl
    refine (congrArg (fun v => cupPull {z : M × F | z.2 ≠ 0} (ContinuousMap.fst : C(M × F, M)) h v
      x) h₂).trans ?_
    rw [map_zsmul, LinearMap.smul_apply]
    rfl
  have hid : MapsTo (ContinuousMap.id X) e'.coreᶜ e.coreᶜ := mapsTo_id_compl hcore.ge
  have h₃ : pairPull e'.toMap e'.mapsTo_compl_core n (pairPull (ContinuousMap.id X) hid n
      (((SignType.sign (L : F →L[ℝ] F).det : SignType) : ℤ) • e.pushClass u h x)) =
      crossClass M u h x := by
    have h₄ : pairPull e'.toMap (e'.mapsTo_compl_core.mono_right hid) n (e.pushClass u h x) =
        ((SignType.sign (L : F →L[ℝ] F).det : SignType) : ℤ) • crossClass M u h x := by
      rw [← h₁, ← e.pairPull_pushClass u h x, pairPull_pairPull]
      exact DFunLike.congr_fun (pairPull_congr (ContinuousMap.ext hL) _ _ n) _
    refine (pairPull_pairPull _ e'.mapsTo_compl_core _ hid n _).trans ?_
    refine (map_zsmul _ _ _).trans ?_
    refine (congrArg _ h₄).trans ?_
    rw [smul_smul, sign_mul_sign_eq_one L, one_smul]
  rw [e'.transfer_eq_of_pairPull_eq u h hQ' h₃, pairPull_pairPull, map_zsmul]
  rfl

end Reframe

section Points

open OpenPartialHomeomorph Metric

variable {k : Type} [CommRing k] {F : Type} [NormedAddCommGroup F]

/-- The product of the unit class with `u`. -/
theorem crossClass_one {M : Type} [TopologicalSpace M] {r : ℕ} (u : PairH k F {0}ᶜ r) :
    crossClass M u (zero_add r) cohomologyOne =
      pairPull (ContinuousMap.snd : C(M × F, F)) (fun _ hz => hz) r u := by
  rw [cohomologyOne, TopCat.singularCohomologyZeroOne_def]
  exact TopPair.pullbackCup_one (K := k) (TopPair.ofSubset (X := TopCat.of (M × F)) {z | z.2 ≠ 0})
    (TopCat.ofHom (ContinuousMap.fst : C(M × F, M))) (zero_add r)
    (pairPull (ContinuousMap.snd : C(M × F, F)) (fun _ hz => hz) r u)

variable [InnerProductSpace ℝ F]

theorem univBall_apply_eq (c : F) {ρ : ℝ} (hρ : 0 < ρ) (x : F) :
    univBall c ρ x = (ρ * (√(1 + ‖x‖ ^ 2))⁻¹) • x + c := by
  rw [univBall, dite_eq_left hρ]
  change ρ • ((√(1 + ‖x‖ ^ 2))⁻¹ • x) + c = _
  rw [smul_smul]

/-- **Framed points**: the framed embedding `z ↦ v + ρ β(A z)` of the space with one point, where
`β` is the radial diffeomorphism of `F` onto the unit ball. -/
def framedPoint (v : F) (ρ : ℝ) (A : F ≃L[ℝ] F) : FramedEmbedding PUnit.{1} F F where
  toMap := ⟨fun z => univBall v ρ (A z.2),
    (continuous_univBall v ρ).comp (A.continuous.comp continuous_snd)⟩
  isOpenEmbedding := ((univBall v ρ).isOpenEmbedding (univBall_source v ρ)).comp
    (A.toHomeomorph.isOpenEmbedding.comp (Homeomorph.punitProd F).isOpenEmbedding)
  isClosed_core := (isCompact_range (by fun_prop)).isClosed

theorem framedPoint_apply (v : F) (ρ : ℝ) (A : F ≃L[ℝ] F) (z : PUnit.{1} × F) :
    (framedPoint v ρ A).toMap z = univBall v ρ (A z.2) := rfl

/-- The transfer of the unit class of a point with the standard framing is the restriction of `u`
to `(F, F ∖ Q)`, for every subset `Q` that is star-convex with respect to `0`. -/
theorem transfer_framedPoint_refl {r : ℕ} (u : PairH k F {0}ᶜ r) (v w : F) {ρ : ℝ} (hρ : 0 < ρ)
    {Q : Set F} (hQ : ((framedPoint v ρ (.refl ℝ F)).shift w).core ⊆ Q) (h₀ : (0 : F) ∈ Q)
    (hQs : StarConvex ℝ 0 Q) :
    ((framedPoint v ρ (.refl ℝ F)).shift w).transfer u (zero_add r) hQ cohomologyOne =
      pairPull (ContinuousMap.id F) (mapsTo_id_compl (singleton_subset_iff.2 h₀)) r u := by
  set e := (framedPoint v ρ (.refl ℝ F)).shift w with he
  have hez (z : PUnit.{1} × F) : e.toMap z = univBall v ρ (w + z.2) := rfl
  have hinj : Function.Injective (univBall v ρ : F → F) := fun x y hxy =>
    (univBall v ρ).injOn (by simp) (by simp) hxy
  let b : F := univBall v ρ w
  have hb : b ∈ e.core := ⟨PUnit.unit, by
    change e.toMap (PUnit.unit, 0) = b
    rw [hez, add_zero]⟩
  -- the class `u` at the point `b`
  let τ : C(F, F) := ⟨fun x => x - b, by fun_prop⟩
  have hτ : MapsTo τ e.coreᶜ {0}ᶜ := fun x hx h => hx ((sub_eq_zero.1 h : x = b) ▸ hb)
  -- the homotopies between `z ↦ e(z) - b` and the identity
  let β₀ : C(F, F) := ⟨fun z => univBall v ρ z - v, by
    exact (continuous_univBall v ρ).sub continuous_const⟩
  let H₁ : (β₀.comp (ContinuousMap.snd : C(PUnit.{1} × F, F))).Homotopy (τ.comp e.toMap) :=
    { toFun := fun q => univBall v ρ ((q.1 : ℝ) • w + q.2.2) - univBall v ρ ((q.1 : ℝ) • w)
      continuous_toFun := ((continuous_univBall v ρ).comp (by fun_prop)).sub
        ((continuous_univBall v ρ).comp (by fun_prop))
      map_zero_left := fun z => by simp [β₀]
      map_one_left := fun z => by simp [τ, b, hez] }
  have hβ (x : F) : β₀ x = (ρ * (√(1 + ‖x‖ ^ 2))⁻¹) • x := by
    change univBall v ρ x - v = _
    rw [univBall_apply_eq v hρ, add_sub_cancel_right]
  let H₂ : (ContinuousMap.id F).Homotopy β₀ :=
    { toFun := fun q => (1 - (q.1 : ℝ)) • q.2 + (q.1 : ℝ) • β₀ q.2
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by simp
      map_one_left := fun z => by simp }
  have hH₂ (t : unitInterval) (x : F) (hx : x ≠ 0) : H₂ (t, x) ≠ 0 := by
    change (1 - (t : ℝ)) • x + (t : ℝ) • β₀ x ≠ 0
    rw [hβ, smul_smul, ← add_smul]
    refine smul_ne_zero (ne_of_gt ?_) hx
    have h₁ : 0 < ρ * (√(1 + ‖x‖ ^ 2))⁻¹ := by positivity
    rcases eq_or_lt_of_le t.2.2 with h | h
    · rw [h]
      linarith
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg t.2.1 h₁.le)
  have hsnd : MapsTo (ContinuousMap.snd : C(PUnit.{1} × F, F)) {z | z.2 ≠ 0} {0}ᶜ := fun _ hz => hz
  have hβ₀ : MapsTo β₀ ({0}ᶜ : Set F) {0}ᶜ := fun x hx => by
    have := hH₂ 1 x hx
    rwa [H₂.apply_one] at this
  have h₁ : pairPull e.toMap e.mapsTo_compl_core r (pairPull τ hτ r u) =
      crossClass PUnit.{1} u (zero_add r) cohomologyOne := by
    rw [crossClass_one, pairPull_pairPull]
    have h₂ := DFunLike.congr_fun (pairPull_eq_of_homotopy (k := k)
      (A := {z : PUnit.{1} × F | z.2 ≠ 0}) (B := ({0}ᶜ : Set F))
      (fun z hz => hβ₀ (hsnd hz)) (fun z hz => hτ (e.mapsTo_compl_core hz)) H₁
        (fun t z hz h => hz (by
        have := hinj (sub_eq_zero.1 h)
        simpa using this)) r) u
    have h₃ := DFunLike.congr_fun (pairPull_eq_of_homotopy (k := k) (A := ({0}ᶜ : Set F))
      (fun _ hx => hx) hβ₀ H₂ hH₂ r) u
    refine h₂.symm.trans ((pairPull_pairPull _ hsnd _ hβ₀ r u).symm.trans (congrArg _ ?_))
    exact h₃.symm.trans (pairPull_id _ r u)
  rw [e.transfer_eq_of_pairPull_eq u _ hQ h₁, pairPull_pairPull]
  let H₃ : (ContinuousMap.id F).Homotopy (τ.comp (ContinuousMap.id F)) :=
    { toFun := fun q => q.2 - (q.1 : ℝ) • b
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by simp
      map_one_left := fun z => by simp [τ] }
  refine (DFunLike.congr_fun (pairPull_eq_of_homotopy (k := k) (A := Qᶜ)
    (B := ({0}ᶜ : Set F)) (mapsTo_id_compl (singleton_subset_iff.2 h₀))
    (hτ.comp (mapsTo_id_compl hQ)) H₃ (fun t x hx h => hx ?_) r)
    u).symm
  have h₄ : x = (t : ℝ) • b := sub_eq_zero.1 h
  rw [h₄]
  exact hQs.smul_mem (hQ hb) t.2.1 t.2.2

variable [FiniteDimensional ℝ F]

/-- **The signed number of the points of a null-bordant framed point set is zero.** Let `v j` be
finitely many points with disjoint balls `B(v j, ρ j)` and let `A j` be linear automorphisms of `F`.
Let `h : F × ℝ → F ∪ {∞}` be a homotopy with compact support from the collapse map of the points
`v j` with the framings `A j` to the constant map `∞`. Then the sum of the signs of the determinants
of the `A j` is zero. -/
theorem sum_sign_det_eq_zero {ι : Type} [Fintype ι] (v : ι → F) {ρ : ι → ℝ} (hρ : ∀ j, 0 < ρ j)
    (A : ι → F ≃L[ℝ] F) (hd : ∀ i j, i ≠ j → Disjoint (ball (v i) (ρ i)) (ball (v j) (ρ j)))
    (h : C(F × ℝ, OnePoint F))
    (h₁ : ∀ j z t, t ≤ 0 → h (univBall (v j) (ρ j) (A j z), t) = (z : OnePoint F))
    (h₂ : ∀ x t, t ≤ 0 → (∀ j, x ∉ ball (v j) (ρ j)) → h (x, t) = OnePoint.infty)
    (h₃ : ∀ x t, 1 ≤ t → h (x, t) = OnePoint.infty) {R : ℝ}
    (h₄ : ∀ x t, R ≤ ‖x‖ → h (x, t) = OnePoint.infty) :
    ∑ j, ((SignType.sign (A j : F →L[ℝ] F).det : SignType) : ℤ) = 0 := by
  -- points of the balls
  have hball (j) (x) (hx : x ∈ ball (v j) (ρ j)) :
      univBall (v j) (ρ j) (A j ((A j).symm ((univBall (v j) (ρ j)).symm x))) = x := by
    rw [(A j).apply_symm_apply]
    exact (univBall (v j) (ρ j)).right_inv ((univBall_target (v j) (hρ j)).symm ▸ hx)
  have hc : IsSubmersiveCollapse (fun x => h (x, 0)) := by
    intro x hx
    obtain ⟨j, hj⟩ : ∃ j, x ∈ ball (v j) (ρ j) := by
      by_contra hcon
      exact hx (h₂ x 0 le_rfl (not_exists.1 hcon))
    let g : F → F := fun x' => (A j).symm ((univBall (v j) (ρ j)).symm x')
    have hg : ContDiffAt ℝ ∞ g x := (A j).symm.contDiff.contDiffAt.comp x
      (contDiffOn_univBall_symm.contDiffAt (isOpen_ball.mem_nhds hj))
    refine ⟨g, hg, ?_, ?_⟩
    · filter_upwards [isOpen_ball.mem_nhds hj] with x' hx'
      exact (congrArg (fun y => h (y, 0)) (hball j x' hx')).symm.trans (h₁ j _ 0 le_rfl)
    · have hs : univBall (v j) (ρ j) (A j (g x)) = x := hball j x hj
      have h₅ : DifferentiableAt ℝ (fun z => univBall (v j) (ρ j) (A j z)) (g x) :=
        ((contDiff_univBall (n := 1)).differentiable one_ne_zero _).comp _
          (A j).differentiableAt
      have := surjective_fderiv_of_rightInverse (g := g)
        (s := fun z => univBall (v j) (ρ j) (A j z)) (z := g x)
        (by simpa only [hs] using hg.differentiableAt (by simp)) h₅ (.of_forall fun z => by
          change (A j).symm ((univBall (v j) (ρ j)).symm (univBall (v j) (ρ j) (A j z))) = z
          rw [(univBall (v j) (ρ j)).left_inv (by simp), (A j).symm_apply_apply])
      simpa only [hs] using this
  obtain ⟨B⟩ := exists_bordism h hc fun x t ht => by
    by_cases hx : ∃ j, x ∈ ball (v j) (ρ j)
    · obtain ⟨j, hj⟩ := hx
      rw [← hball j x hj, h₁ j _ t ht]
      exact (h₁ j _ 0 le_rfl).symm
    · rw [h₂ x t ht (not_exists.1 hx)]
      exact (h₂ x 0 le_rfl (not_exists.1 hx)).symm
  let e (j : ι) : FramedEmbedding PUnit.{1} F F := framedPoint (v j) (ρ j) (A j)
  have hrange (j) (z) : (e j).toMap z ∈ ball (v j) (ρ j) := by
    rw [← univBall_target (v j) (hρ j)]
    exact (univBall (v j) (ρ j)).map_source (by simp)
  have H : IsCollapseEnd h e :=
    { apply_eq := fun j z t ht => h₁ j z.2 t (by linarith)
      exists_eq := fun x t ht hx => by
        by_contra hcon
        refine hx (h₂ x t (by linarith) fun j hj => hcon ⟨j, (PUnit.unit, _), hball j x hj⟩) }
  -- the ball `Q`
  let Q : Set F := closedBall 0 (max R 0)
  have hQ (q : F × ℝ) (hq : q ∈ B.fibre) : q.1 ∈ Q := by
    refine mem_closedBall_zero_iff.2 (le_max_of_le_left ?_)
    by_contra hcon
    exact hq.1 (h₄ q.1 q.2 (not_le.1 hcon).le)
  have hQj (j) : ((e j).shift B.value).core ⊆ Q := fun x hx =>
    hQ (x, -1) ((H.mem_fibre_iff B le_rfl).2 (mem_iUnion.2 ⟨j, hx⟩))
  have h0Q : (0 : F) ∈ Q := mem_closedBall_self (le_max_right _ _)
  have hQs : StarConvex ℝ 0 Q := (convex_closedBall _ _).starConvex h0Q
  -- the generator
  let Φ := singularCohomologyComplSingletonFinrankEquivSelf (k := ℤ) (ModuleCat.of ℤ ℤ)
    (OpenPartialHomeomorph.refl F) (mem_univ 0)
  let u : PairH ℤ F {0}ᶜ (finrank ℝ F) := Φ.symm 1
  have key := sum_transfer_eq_zero B H (fun i j z w hzw => by
      by_contra hij
      exact (disjoint_left.1 (hd i j hij) (hrange i z)) (hzw ▸ hrange j w)) (fun x => h₃ x 1 le_rfl)
    B.isOpen_support (fun q hq => hq.1) (fun q hq => hq) u (zero_add _) cohomologyOne hQ hQj
  have h₆ (j) : ((e j).shift B.value).transfer u (zero_add _) (hQj j)
      (absPull (endMap (E := {p | h p ≠ OnePoint.infty}) B H (fun q hq => hq.1) j) 0
        cohomologyOne) =
      ((SignType.sign (A j : F →L[ℝ] F).det : SignType) : ℤ) • pairPull (ContinuousMap.id F)
        (mapsTo_id_compl (singleton_subset_iff.2 h0Q)) (finrank ℝ F) u := by
    let e' := (framedPoint (v j) (ρ j) (.refl ℝ F)).shift (A j B.value)
    have h₇ (z) : ((e j).shift B.value).toMap z = e'.toMap (z.1, A j z.2) := by
      change univBall (v j) (ρ j) (A j (B.value + z.2)) =
        univBall (v j) (ρ j) (A j B.value + A j z.2)
      rw [map_add]
    have h₈ : e'.core ⊆ Q := by
      refine (Eq.subset ?_).trans (hQj j)
      refine congrArg range (funext fun m => ((h₇ (m, 0)).trans ?_).symm)
      rw [map_zero]
    rw [show absPull (endMap (E := {p | h p ≠ OnePoint.infty}) B H (fun q hq => hq.1) j) 0
        cohomologyOne = cohomologyOne from
      cohomologyMap_one _]
    rw [e'.transfer_reframe _ (A j) h₇ u (zero_add _) h₈ (hQj j),
      transfer_framedPoint_refl u (v j) (A j B.value) (hρ j) h₈ h0Q hQs]
  rw [Finset.sum_congr rfl fun j _ => h₆ j] at key
  replace key := (map_zsmul (pairPull (ContinuousMap.id F)
    (mapsTo_id_compl (singleton_subset_iff.2 h0Q)) (finrank ℝ F)) _ u).trans
    ((map_sum (zmultiplesHom _ (pairPull (ContinuousMap.id F)
      (mapsTo_id_compl (singleton_subset_iff.2 h0Q)) (finrank ℝ F) u)) (fun j =>
        ((SignType.sign (A j : F →L[ℝ] F).det : SignType) : ℤ)) Finset.univ).trans key)
  have h₉ := (bijective_pairPull_starConvex (k := ℤ) hQs h0Q isBounded_closedBall
    (mapsTo_id_compl (singleton_subset_iff.2 h0Q)) (finrank ℝ F)).1 (key.trans (map_zero _).symm)
  have h₁₀ := congrArg Φ h₉
  rw [map_zsmul, map_zero, Φ.apply_symm_apply] at h₁₀
  simpa using h₁₀

/-- **No positive multiple of a framed point is null-bordant**: if all framings `A j` in
`TopComb.FramedManifolds.sum_sign_det_eq_zero` have positive determinant, there are no points. -/
theorem isEmpty_of_forall_det_pos {ι : Type} [Fintype ι] (v : ι → F) {ρ : ι → ℝ}
    (hρ : ∀ j, 0 < ρ j) (A : ι → F ≃L[ℝ] F) (hA : ∀ j, 0 < (A j : F →L[ℝ] F).det)
    (hd : ∀ i j, i ≠ j → Disjoint (ball (v i) (ρ i)) (ball (v j) (ρ j)))
    (h : C(F × ℝ, OnePoint F))
    (h₁ : ∀ j z t, t ≤ 0 → h (univBall (v j) (ρ j) (A j z), t) = (z : OnePoint F))
    (h₂ : ∀ x t, t ≤ 0 → (∀ j, x ∉ ball (v j) (ρ j)) → h (x, t) = OnePoint.infty)
    (h₃ : ∀ x t, 1 ≤ t → h (x, t) = OnePoint.infty) {R : ℝ}
    (h₄ : ∀ x t, R ≤ ‖x‖ → h (x, t) = OnePoint.infty) : IsEmpty ι := by
  have h₅ := sum_sign_det_eq_zero v hρ A hd h h₁ h₂ h₃ h₄
  simp only [fun j => sign_pos (hA j), SignType.coe_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h₅
  exact Fintype.card_eq_zero_iff.1 h₅

end Points

end TopComb.FramedManifolds
