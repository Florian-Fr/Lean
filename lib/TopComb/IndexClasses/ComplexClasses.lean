module

public import TopComb.IndexClasses.Tubes

@[expose] public section

/-!
# Classes of families of complex projections

Let `K` be a compact path connected space. A continuous family `P` of projections of a complex
vector space over `K` has constant rank, and the sum of its bundle with the trivial complex line is
a normalized bundle. Its stable class is denoted `ccls P d`
(`TopComb.IndexClasses.ccls`). It is equal for isomorphic families
(`TopComb.IndexClasses.ccls_eq_of_iso`), natural (`TopComb.IndexClasses.ccls_comp`), and
multiplicative for sums of orthogonal projections (`TopComb.IndexClasses.ccls_add`).
-/

noncomputable section

open Set Function Topology Module Filter
open TopComb.FramedManifolds TopComb.BaseBordism

namespace TopComb.IndexClasses

variable {K K' E E' : Type} [TopologicalSpace K] [TopologicalSpace K'] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [FiniteDimensional ℂ E']

/-- The continuity of a family of operators into a product. -/
theorem continuous_prodC {X V V' W : Type} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : X → V →L[ℝ] V'} {g : X → V →L[ℝ] W} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x ↦ (f x).prod (g x) :=
  (ContinuousLinearMap.prodₗᵢ ℝ (𝕜 := ℝ) (E := V) (F := V') (G := W)).continuous.comp
    (hf.prodMk hg)

/-- The rank of a family of projections over a connected space is constant. -/
theorem finrank_range_eq [PreconnectedSpace K] {P : C(K, E →L[ℂ] E)}
    (hP : ∀ x, IsIdempotentElem (P x)) (x y : K) :
    finrank ℂ (P x : E →ₗ[ℂ] E).range = finrank ℂ (P y : E →ₗ[ℂ] E).range := by
  let tr : (E →L[ℂ] E) →ₗ[ℂ] ℂ := LinearMap.trace ℂ E ∘ₗ ContinuousLinearMap.coeLM ℂ
  have htr (x) : tr (P x) = finrank ℂ (P x : E →ₗ[ℂ] E).range :=
    LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range _
      (congrArg (ContinuousLinearMap.coeLM ℂ (R := ℂ) (M := E) (N₃ := E)) (hP x)))
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    (f := fun x ↦ finrank ℂ (P x : E →ₗ[ℂ] E).range) ?_ x y
  refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun x ↦ ?_
  have hc : Continuous fun x ↦ tr (P x) :=
    (LinearMap.continuous_of_finiteDimensional tr).comp P.continuous
  filter_upwards [hc.continuousAt.eventually (Metric.ball_mem_nhds _ one_pos)] with y hy
  rw [htr, htr, dist_eq_norm, ← Int.cast_natCast (R := ℂ),
    ← Int.cast_natCast (R := ℂ), ← Int.cast_sub, Complex.norm_intCast, ← Int.cast_abs,
    ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero] at hy
  exact Int.natCast_inj.1 hy

/-- The sum with the trivial line. -/
def addLine (P : C(K, E →L[ℂ] E)) : C(K, E × ℂ →L[ℂ] E × ℂ) :=
  ⟨fun x ↦ (P x).prodMap (.id ℂ ℂ), (ContinuousLinearMap.prodMapL ℂ E E ℂ ℂ).continuous.comp
    (P.continuous.prodMk continuous_const)⟩

omit [FiniteDimensional ℂ E] in
theorem addLine_apply (P : C(K, E →L[ℂ] E)) (x : K) (v : E × ℂ) : addLine P x v = (P x v.1, v.2) :=
  rfl

omit [FiniteDimensional ℂ E] in
theorem isIdempotentElem_addLine {P : C(K, E →L[ℂ] E)} (hP : ∀ x, IsIdempotentElem (P x)) (x : K) :
    IsIdempotentElem (addLine P x) := ContinuousLinearMap.ext fun v ↦
  Prod.ext (congrArg (fun T : E →L[ℂ] E ↦ T v.1) (hP x)) rfl

theorem finrank_range_addLine (P : C(K, E →L[ℂ] E)) (x : K) :
    finrank ℂ (addLine P x : E × ℂ →ₗ[ℂ] E × ℂ).range = finrank ℂ (P x : E →ₗ[ℂ] E).range + 1 := by
  have h : (addLine P x : E × ℂ →ₗ[ℂ] E × ℂ).range = (P x : E →ₗ[ℂ] E).range.prod ⊤ := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨⟨w.1, rfl⟩, trivial⟩
    · rintro ⟨⟨w, hw⟩, -⟩
      exact ⟨(w, z.2), Prod.ext hw rfl⟩
  rw [h, (Submodule.prodEquiv _ (⊤ : Submodule ℂ ℂ)).finrank_eq, finrank_prod, finrank_top,
    finrank_self]

variable [CompactSpace K] [PathConnectedSpace K]

/-- The normalized bundle of a family of complex projections and a trivial line. -/
def lineSum (P : C(K, E →L[ℂ] E)) (hP : ∀ x, IsIdempotentElem (P x)) : OrBundle K :=
  .ofComplex (addLine P) (isIdempotentElem_addLine hP) (exists_bound_of_compact _)
    (k := finrank ℂ (P (Classical.arbitrary K) : E →ₗ[ℂ] E).range) fun x ↦ by
      rw [finrank_range_addLine, finrank_range_eq hP]

/-- **The stable class of a family of complex projections.** -/
def ccls (P : C(K, E →L[ℂ] E)) (hP : ∀ x, IsIdempotentElem (P x)) (d : ℕ) : AbsH ℝ K d :=
  (lineSum P hP).cls d

theorem ccls_zero {P : C(K, E →L[ℂ] E)} (hP : ∀ x, IsIdempotentElem (P x)) :
    ccls P hP 0 = cohomologyOne := OrBundle.cls_zero _

theorem ccls_eq_zero {P : C(K, E →L[ℂ] E)} (hP : ∀ x, IsIdempotentElem (P x)) {d : ℕ}
    (hd : ¬4 ∣ d) : ccls P hP d = 0 := OrBundle.cls_eq_zero _ hd

/-- **Naturality** of the stable class of a family of complex projections. -/
theorem ccls_comp [CompactSpace K'] [PathConnectedSpace K'] {P : C(K, E →L[ℂ] E)}
    (hP : ∀ x, IsIdempotentElem (P x)) (f : C(K', K)) (d : ℕ) :
    ccls (P.comp f) (fun x ↦ hP (f x)) d = absPull f d (ccls P hP d) := by
  rw [ccls, ccls, ← OrBundle.cls_pull]
  exact OrBundle.cls_eq_of_iso (ξ := lineSum (P.comp f) fun x ↦ hP (f x))
    (ξ' := (lineSum P hP).pull f) (.ofEquiv (.refl ℝ (E × ℂ)) fun _ _ ↦ rfl) d

/-- **Isomorphic families have the same class.** -/
theorem ccls_eq_of_iso {P : C(K, E →L[ℂ] E)} {Q : C(K, E' →L[ℂ] E')}
    (hP : ∀ x, IsIdempotentElem (P x)) (hQ : ∀ x, IsIdempotentElem (Q x))
    (M : FibreIso (realFam P) (realFam Q) (.id K)) (d : ℕ) : ccls P hP d = ccls Q hQ d :=
  OrBundle.cls_eq_of_iso (ξ := lineSum P hP) (ξ' := lineSum Q hQ)
    { T := FibreIso.prodMapC M.T (.const K (.id ℝ ℂ))
      T' := FibreIso.prodMapC M.T' (.const K (.id ℝ ℂ))
      proj_apply := fun x v ↦ Prod.ext (M.proj_apply x v.1) rfl
      inv_apply := fun x v h ↦ Prod.ext (M.inv_apply x v.1 (congrArg Prod.fst h)) rfl
      bounded := exists_bound_of_compact _ } d

namespace OrBundle

/-- Bundles with the identity as projection have no classes in positive degrees. -/
theorem cls_eq_zero_of_one {ξ : OrBundle K} (h : ∀ x v, ξ.P x v = v) {k : ℕ}
    (hE : finrank ℝ ξ.E = 2 * (k + 1)) {d : ℕ} (hd : d ≠ 0) : ξ.cls d = 0 := by
  rw [← cls_triv (K := K) k hd]
  exact cls_eq_of_iso (ξ' := triv K k) (.ofEquiv (ContinuousLinearEquiv.ofFinrankEq
    (hE.trans finrank_euclideanSpace_fin.symm)) fun x v ↦
    (congrArg (ContinuousLinearEquiv.ofFinrankEq _) (h x v)).symm) d

variable [∀ q, FiniteDimensional ℝ (AbsH ℝ K q)]

/-- Trivial summands do not change the class. -/
theorem cls_sum_one (ξ ξ' : OrBundle K) (h : ∀ x v, ξ'.P x v = v) {k : ℕ}
    (hE : finrank ℝ ξ'.E = 2 * (k + 1)) (d : ℕ) : (ξ.sum ξ').cls d = ξ.cls d := by
  rw [cls_sum, Finset.sum_eq_single ⟨(0, d), zero_add d⟩]
  · rw [cls_zero]
    exact cohomologyCup_one_right _ _
  · rintro ⟨⟨a, b⟩, hab⟩ - hne
    have h' : a + b = d := hab
    have ha : a ≠ 0 := by
      rintro rfl
      obtain rfl : b = d := by omega
      exact hne rfl
    rw [show ξ'.cls a = 0 from cls_eq_zero_of_one h hE ha, map_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

variable (K) in
/-- The trivial complex line. -/
def line : OrBundle K :=
  .ofComplex (.const K (1 : ℂ →L[ℂ] ℂ)) (fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl)
    (exists_bound_of_compact _) (k := 0) fun x ↦ by
      rw [ContinuousMap.const_apply, LinearMap.range_eq_top.2 fun v ↦ ⟨v, rfl⟩, finrank_top,
        finrank_self]

theorem cls_sum_line (ξ : OrBundle K) (d : ℕ) : (ξ.sum (line K)).cls d = ξ.cls d :=
  cls_sum_one ξ (line K) (fun _ _ ↦ rfl) (k := 0) Complex.finrank_real_complex d

end OrBundle

theorem ccls_one {P : C(K, E →L[ℂ] E)} (hP : ∀ x, IsIdempotentElem (P x)) (h : ∀ x v, P x v = v)
    {d : ℕ} (hd : d ≠ 0) : ccls P hP d = 0 := by
  refine OrBundle.cls_eq_zero_of_one (ξ := lineSum P hP) (fun x v ↦ Prod.ext (h x v.1) rfl)
    (k := finrank ℂ E) ?_ hd
  exact (finrank_real_of_complex (E × ℂ)).trans (by rw [finrank_prod, finrank_self])

variable [∀ q, FiniteDimensional ℝ (AbsH ℝ K q)]

/-- **The class of the family of a normalized bundle** is the stable class of the bundle. -/
theorem cls_eq_ccls {ξ : OrBundle K} {P : C(K, E →L[ℂ] E)} (hP : ∀ x, IsIdempotentElem (P x))
    (M : FibreIso ξ.P (realFam P) (.id K)) (d : ℕ) : ξ.cls d = ccls P hP d := by
  rw [← OrBundle.cls_sum_line ξ]
  exact OrBundle.cls_eq_of_iso (ξ := ξ.sum (.line K)) (ξ' := lineSum P hP)
    { T := FibreIso.prodMapC M.T (.const K (.id ℝ ℂ))
      T' := FibreIso.prodMapC M.T' (.const K (.id ℝ ℂ))
      proj_apply := fun x v ↦ Prod.ext (M.proj_apply x v.1) rfl
      inv_apply := fun x v h ↦ Prod.ext (M.inv_apply x v.1 (congrArg Prod.fst h)) rfl
      bounded := exists_bound_of_compact _ } d

/-- **The class of a sum of orthogonal projections.** -/
theorem ccls_add {P Q R : C(K, E →L[ℂ] E)} (hP : ∀ x, IsIdempotentElem (P x))
    (hQ : ∀ x, IsIdempotentElem (Q x)) (hR : ∀ x, IsIdempotentElem (R x))
    (h : ∀ x v, R x v = P x v + Q x v) (hPQ : ∀ x v, P x (Q x v) = 0)
    (hQP : ∀ x v, Q x (P x v) = 0) (D : ℕ) :
    ccls R hR D = ∑ p : {p : ℕ × ℕ // p.1 + p.2 = D},
      cohomologyCup ((add_comm _ _).trans p.2) (ccls P hP p.1.2) (ccls Q hQ p.1.1) := by
  have hP' (x v) : P x (P x v) = P x v := congrArg (fun φ : E →L[ℂ] E ↦ φ v) (hP x)
  have hQ' (x v) : Q x (Q x v) = Q x v := congrArg (fun φ : E →L[ℂ] E ↦ φ v) (hQ x)
  refine Eq.trans ?_ (OrBundle.cls_sum (lineSum P hP) (lineSum Q hQ) D)
  rw [ccls, ← OrBundle.cls_sum_line]
  let T : C(K, (E × ℂ) × ℂ →L[ℝ] (E × ℂ) × (E × ℂ)) :=
    ⟨fun x ↦ ((((realFam P x).comp (.fst ℝ E ℂ)).prod (.snd ℝ E ℂ)).comp (.fst ℝ (E × ℂ) ℂ)).prod
      ((((realFam Q x).comp (.fst ℝ E ℂ)).comp (.fst ℝ (E × ℂ) ℂ)).prod (.snd ℝ (E × ℂ) ℂ)),
      continuous_prodC (continuous_prodC (by fun_prop) (by fun_prop) |>.clm_comp
        continuous_const) (continuous_prodC (by fun_prop) (by fun_prop))⟩
  let T' : C(K, (E × ℂ) × (E × ℂ) →L[ℝ] (E × ℂ) × ℂ) :=
    ⟨fun x ↦ ((((realFam P x).comp ((ContinuousLinearMap.fst ℝ E ℂ).comp (.fst ℝ _ _))) +
      ((realFam Q x).comp ((ContinuousLinearMap.fst ℝ E ℂ).comp (.snd ℝ _ _)))).prod
        ((ContinuousLinearMap.snd ℝ E ℂ).comp (.fst ℝ _ _))).prod
        ((ContinuousLinearMap.snd ℝ E ℂ).comp (.snd ℝ _ _)),
      continuous_prodC (continuous_prodC (by fun_prop) (by fun_prop)) (by fun_prop)⟩
  exact OrBundle.cls_eq_of_iso (ξ := (lineSum R hR).sum (.line K))
    (ξ' := (lineSum P hP).sum (lineSum Q hQ))
    { T := T
      T' := T'
      proj_apply := fun x v ↦ by
        change ((P x v.1.1, v.1.2), (Q x v.2.1, v.2.2)) =
          ((P x (R x (P x v.1.1 + Q x v.2.1)), v.1.2), (Q x (R x (P x v.1.1 + Q x v.2.1)), v.2.2))
        simp only [h, map_add, hP', hQ', hPQ, hQP, add_zero, zero_add]
      inv_apply := fun x v hv ↦ by
        have hv' : R x v.1.1 = v.1.1 := congrArg (fun z ↦ z.1.1) hv
        change ((P x (P x v.1.1) + Q x (Q x v.1.1), v.1.2), v.2) = v
        rw [hP', hQ', ← h, hv']
        rfl
      bounded := exists_bound_of_compact _ } D

end TopComb.IndexClasses
