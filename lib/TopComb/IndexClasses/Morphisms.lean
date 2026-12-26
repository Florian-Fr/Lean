module

public import TopComb.IndexClasses.LClasses

@[expose] public section

/-!
# Fibrewise isomorphisms of bundles and index classes

Let `P` and `P'` be families of projections over `K` and `K'`. A *fibrewise isomorphism* over a map
`f : K → K'` (`TopComb.IndexClasses.FibreIso`) is a map `x ↦ Tₓ` to the operators such that `Tₓ`
maps the range of `Pₓ` isomorphically onto the range of `P'_{f(x)}`, with a bounded family of
inverses. It induces maps of the total spaces and of the Thom spaces, and a normalized Thom class
of `P'` pulls back to one of `P` (`TopComb.IndexClasses.OrBundle.back`).

* `TopComb.IndexClasses.OrBundle.IsIndexClass.back`: if `T` is constant, index classes pull back to
  index classes;
* `TopComb.IndexClasses.OrBundle.IsIndexClass.withClass`: over a path connected base the index
  classes do not depend on the choice of the Thom class.
-/

noncomputable section

open Set Function Topology Module Bornology
open TopComb.FramedManifolds TopComb.BaseBordism

namespace TopComb.IndexClasses

/-! ### The index as a function of a set and a class -/

section Sets

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {d r n : ℕ}

/-- `μ` is the functional `x ↦ ∫ x_!` on `Hᵈ(A; ℝ)` for the Gysin homomorphism of `U`. -/
def IsEvalSet (h : d + r = n) (u : PairH ℝ X {0}ᶜ n) (A : Set X) (U : PairH ℝ X Aᶜ r)
    (μ : AbsH ℝ A d →ₗ[ℝ] ℝ) : Prop := ∀ x y, IsGysin h U x y → μ x = integ u A y

open Classical in
/-- The index of the form `(x, y) ↦ ∫ (x y)_!`, for `d ∈ 4ℤ`, and `0` in the other cases. -/
def idxSet (h : d + r = n) (u : PairH ℝ X {0}ᶜ n) (A : Set X) (U : PairH ℝ X Aᶜ r) : ℤ :=
  if h : ∃ m, m + m = d ∧ Even m ∧ ∃ μ, IsEvalSet h u A U μ then
    cupIndex h.choose_spec.1 h.choose_spec.2.2.choose else 0

theorem OrBundle.idx_eq_idxSet {K : Type} [TopologicalSpace K] (ξ : OrBundle K)
    (h : d + ξ.rk = n) (u : PairH ℝ X {0}ᶜ n) (c : C(X, ThomSpace ξ.P)) :
    ξ.idx h u c = idxSet h u (zeroSet c) (thomPull c ξ.Θ) := rfl

theorem idxSet_congr (h : d + r = n) (u : PairH ℝ X {0}ᶜ n) {A A' : Set X} (hA : A = A')
    {U : PairH ℝ X Aᶜ r} {U' : PairH ℝ X A'ᶜ r} (hU : widen hA.subset r U = U') :
    idxSet h u A U = idxSet h u A' U' := by
  subst hA
  rw [← hU]
  exact congrArg _ (pairPull_id _ r U).symm

end Sets

/-! ### Fibrewise isomorphisms -/

section FibreIso

variable {K K' E E' : Type} [TopologicalSpace K] [TopologicalSpace K'] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- **Fibrewise isomorphisms** over a map `f`: operators `Tₓ` and `T'ₓ` that restrict to inverse
isomorphisms of the ranges of `Pₓ` and `P'_{f(x)}`, with bounded `T'`. -/
structure FibreIso (P : C(K, E →L[ℝ] E)) (P' : C(K', E' →L[ℝ] E')) (f : C(K, K')) where
  /-- The isomorphisms. -/
  T : C(K, E →L[ℝ] E')
  /-- The inverse isomorphisms. -/
  T' : C(K, E' →L[ℝ] E)
  proj_apply : ∀ x v, P' (f x) v = T x (P x (T' x v))
  inv_apply : ∀ x v, P x v = v → T' x (T x v) = v
  bounded : ∃ C : ℝ, ∀ x, ‖T' x‖ ≤ C

namespace FibreIso

variable {P : C(K, E →L[ℝ] E)} {P' : C(K', E' →L[ℝ] E')} {f : C(K, K')} (M : FibreIso P P' f)

theorem proj_T (x : K) {v : E} (hv : P x v = v) : P' (f x) (M.T x v) = M.T x v := by
  rw [M.proj_apply, M.inv_apply x v hv, hv]

/-- The map of the total spaces. -/
def tot : C(Tot P, Tot P') :=
  ⟨fun z ↦ .of (f z.pt) (M.T z.pt z.vec) (M.proj_T z.pt z.apply_vec), Tot.continuous_iff.2
    ⟨f.continuous.comp Tot.continuous_pt,
      (M.T.continuous.comp Tot.continuous_pt).clm_apply Tot.continuous_vec⟩⟩

theorem inv_vec_tot (z : Tot P) : M.T' z.pt (M.tot z).vec = z.vec :=
  M.inv_apply z.pt z.vec z.apply_vec

theorem vec_tot_eq_zero_iff (z : Tot P) : (M.tot z).vec = 0 ↔ z.vec = 0 := by
  constructor
  · intro h
    rw [← M.inv_vec_tot z, h, map_zero]
  · intro h
    change M.T z.pt z.vec = 0
    rw [h, map_zero]

theorem mapsTo_tot : MapsTo M.tot {z | z.vec ≠ 0} {z | z.vec ≠ 0} :=
  fun z hz h ↦ hz ((M.vec_tot_eq_zero_iff z).1 h)

theorem exists_thom : ∃ F : C(ThomSpace P, ThomSpace P'), (∀ z, F (.coe z) = .coe (M.tot z)) ∧
    F .infty = .infty := by
  let D : Set (ThomSpace P) := {z | z ≠ .infty}
  let u : C(D, Tot P') := M.tot.comp ⟨fun z ↦ z.1.toTot z.2, ThomSpace.continuous_toTot⟩
  obtain ⟨C, hC⟩ := M.bounded
  obtain ⟨F, hF, hF'⟩ := ThomSpace.exists_extension (P := P') ThomSpace.isOpen_ne_infty u
    fun R ↦ by
      refine ⟨ThomSpace.isOpen_iff.2 ⟨?_, fun _ ↦ ⟨C * R, fun z hz ↦ ?_⟩⟩⟩
      · have h : (ThomSpace.coe ⁻¹' {y | ∃ h : y ∈ D, ‖(u ⟨y, h⟩).vec‖ ≤ R}ᶜ : Set (Tot P)) =
            {z | ‖(M.tot z).vec‖ ≤ R}ᶜ := by
          ext z
          have hzD : ThomSpace.coe z ∈ D := ThomSpace.coe_ne_infty z
          have hu : u ⟨_, hzD⟩ = M.tot z := congrArg M.tot (ThomSpace.toTot_coe z hzD)
          refine not_congr ⟨fun ⟨h, h'⟩ ↦ ?_, fun h ↦ ⟨hzD, ?_⟩⟩
          · rwa [hu] at h'
          · rwa [hu]
        rw [h]
        exact (isClosed_le (Tot.continuous_vec.comp M.tot.continuous).norm
          continuous_const).isOpen_compl
      · rintro ⟨h, h'⟩
        rw [show u ⟨_, h⟩ = M.tot z from congrArg M.tot (ThomSpace.toTot_coe z h)] at h'
        refine hz.not_ge ?_
        rw [← M.inv_vec_tot z]
        exact ((M.T' z.pt).le_opNorm _).trans (mul_le_mul (hC _) h' (norm_nonneg _)
          ((norm_nonneg _).trans (hC z.pt)))
  refine ⟨F, fun z ↦ ?_, hF' _ fun h ↦ h rfl⟩
  have hzD : ThomSpace.coe z ∈ D := ThomSpace.coe_ne_infty z
  exact (hF ⟨_, hzD⟩).trans
    (congrArg (fun w ↦ ThomSpace.coe (M.tot w)) (ThomSpace.toTot_coe z hzD))

/-- The map of the Thom spaces. -/
def thom : C(ThomSpace P, ThomSpace P') := M.exists_thom.choose

theorem thom_coe (z : Tot P) : M.thom (.coe z) = .coe (M.tot z) := M.exists_thom.choose_spec.1 z

theorem thom_infty : M.thom .infty = .infty := M.exists_thom.choose_spec.2

theorem thom_eq_infty_iff (z : ThomSpace P) : M.thom z = .infty ↔ z = .infty := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ M.thom_infty⟩
  by_contra hz
  obtain ⟨w, rfl⟩ := ThomSpace.exists_coe hz
  exact ThomSpace.coe_ne_infty _ ((M.thom_coe w).symm.trans h)

theorem thom_mem_thomZero_iff (z : ThomSpace P) : M.thom z ∈ thomZero P' ↔ z ∈ thomZero P := by
  by_cases hz : z = .infty
  · subst hz
    rw [M.thom_infty]
    exact iff_of_false infty_notMem_thomZero infty_notMem_thomZero
  · obtain ⟨w, rfl⟩ := ThomSpace.exists_coe hz
    rw [M.thom_coe, coe_mem_thomZero, coe_mem_thomZero, M.vec_tot_eq_zero_iff]

theorem mapsTo_thom : MapsTo M.thom (thomZero P)ᶜ (thomZero P')ᶜ :=
  fun z hz h ↦ hz ((M.thom_mem_thomZero_iff z).1 h)

variable {X : Type} [TopologicalSpace X]

theorem zeroSet_comp (c : C(X, ThomSpace P)) : zeroSet c = zeroSet (M.thom.comp c) := by
  ext x
  rw [mem_zeroSet_iff, mem_zeroSet_iff]
  exact (M.thom_mem_thomZero_iff _).symm

theorem finiteSet_comp (c : C(X, ThomSpace P)) : finiteSet (M.thom.comp c) = finiteSet c := by
  ext x
  exact not_congr (M.thom_eq_infty_iff _)

/-- The pull back of a class is compatible with the map of the Thom spaces. -/
theorem widen_thomPull (c : C(X, ThomSpace P)) {n : ℕ} (Φ : PairH ℝ (Tot P') {z | z.vec ≠ 0} n)
    (h : MapsTo (ContinuousMap.id X) (zeroSet (M.thom.comp c))ᶜ (zeroSet c)ᶜ) :
    pairPull (ContinuousMap.id X) h n (thomPull c (pairPull M.tot M.mapsTo_tot n Φ)) =
      thomPull (M.thom.comp c) Φ := by
  obtain ⟨z, rfl⟩ := (bijective_thomIncl (P := P') n).2 Φ
  have h₁ : pairPull M.tot M.mapsTo_tot n (pairPull (thomIncl P') mapsTo_thomIncl n z) =
      pairPull (thomIncl P) mapsTo_thomIncl n (pairPull M.thom M.mapsTo_thom n z) :=
    pairPull_square _ _ _ _ (fun w ↦ (M.thom_coe w).symm) n z
  rw [h₁, ← pairPull_eq_thomPull, ← pairPull_eq_thomPull]
  have h₂ := pairPull_pairPull c (mapsTo_zeroSet_compl c) M.thom M.mapsTo_thom n z
  rw [h₂]
  exact pairPull_triangle h _ (mapsTo_zeroSet_compl (M.thom.comp c)) (fun _ ↦ rfl) n z

/-- The isomorphism of the fibres at `x`. -/
def fibre [FiniteDimensional ℝ E] (hP : ∀ x, IsIdempotentElem (P x))
    (hP' : ∀ x, IsIdempotentElem (P' x)) (x : K) :
    (P x : E →ₗ[ℝ] E).range ≃L[ℝ] (P' (f x) : E' →ₗ[ℝ] E').range :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ ⟨M.T x (v : E), M.T x (v : E), M.proj_T x (apply_range hP x v)⟩
      invFun := fun w ↦ ⟨P x (M.T' x (w : E')), _, rfl⟩
      map_add' := fun v w ↦ Subtype.ext (map_add (M.T x) (v : E) w)
      map_smul' := fun a v ↦ Subtype.ext (map_smul (M.T x) a (v : E))
      left_inv := fun v ↦ Subtype.ext (by
        change P x (M.T' x (M.T x (v : E))) = v
        rw [M.inv_apply x v (apply_range hP x v), apply_range hP x v])
      right_inv := fun w ↦ Subtype.ext (by
        change M.T x (P x (M.T' x (w : E'))) = w
        rw [← M.proj_apply, apply_range hP' (f x) w]) }

theorem fibreClass_tot [FiniteDimensional ℝ E]
    (hP : ∀ x, IsIdempotentElem (P x)) (hP' : ∀ x, IsIdempotentElem (P' x)) {n : ℕ}
    (Θ : PairH ℝ (Tot P') {z | z.vec ≠ 0} n) (x : K) :
    fibreClass hP (pairPull M.tot M.mapsTo_tot n Θ) x =
      linPull (M.fibre hP hP' x) n (fibreClass hP' Θ (f x)) :=
  pairPull_square (f := fibreIncl hP x) (mapsTo_fibreIncl hP x) (g := M.tot) M.mapsTo_tot
    (f' := (M.fibre hP hP' x : C((P x : E →ₗ[ℝ] E).range, (P' (f x) : E' →ₗ[ℝ] E').range)))
    (mapsTo_linear (M.fibre hP hP' x)) (g' := fibreIncl hP' (f x)) (mapsTo_fibreIncl hP' (f x))
    (fun _ ↦ rfl) n Θ

end FibreIso

end FibreIso

namespace OrBundle

variable {K K' : Type} [TopologicalSpace K] [TopologicalSpace K']

/-- **The pull back along a fibrewise isomorphism** of a normalized bundle. -/
def back {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (η : OrBundle K')
    {P : C(K, E →L[ℝ] E)} {f : C(K, K')} (M : FibreIso P η.P f) (hP : ∀ x, IsIdempotentElem (P x))
    (hb : ∃ C : ℝ, ∀ x, ‖P x‖ ≤ C) : OrBundle K where
  E := E
  P := P
  idem := hP
  exists_bound := hb
  rk := η.rk
  Θ := pairPull M.tot M.mapsTo_tot η.rk η.Θ
  unit x := M.fibreClass_tot hP η.idem η.Θ x ▸ (η.unit (f x)).linPull _

theorem pairPull_thomMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (η : OrBundle K') {P : C(K, E →L[ℝ] E)} {f : C(K, K')}
    (M : FibreIso P η.P f) (hP : ∀ x, IsIdempotentElem (P x)) (hb : ∃ C : ℝ, ∀ x, ‖P x‖ ≤ C)
    {d n : ℕ} (h : d + η.rk = n) (a : AbsH ℝ K' d) :
    pairPull M.tot M.mapsTo_tot n (η.thomMap h a) =
      (η.back M hP hb).thomMap h (absPull f d a) := by
  refine (pairPull_cupPull _ _ _ h _ a).trans ?_
  exact cupPull_comp (η.back M hP hb).proj f h _ a

/-- Fibrewise isomorphisms with constant operators map cycles to cycles. -/
theorem _root_.TopComb.IndexClasses.FibreIso.isCycle {E E' X : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {P : C(K, E →L[ℝ] E)} {P' : C(K', E' →L[ℝ] E')} {f : C(K, K')}
    (M : FibreIso P P' f) {j : E →L[ℝ] E'} {π : E' →L[ℝ] E} (hj : ∀ x, M.T x = j)
    (hπ : ∀ x, M.T' x = π) (hπj : ∀ v, π (j v) = v) {c : C(X, ThomSpace P)} (hc : IsCycle c) :
    IsCycle (M.thom.comp c) := by
  have hc₁ (x) (hx : x ∈ finiteSet c) :
      ((M.thom.comp c) x).proj = (j.comp (c x).proj).comp π ∧
        ((M.thom.comp c) x).vec = j (c x).vec := by
    obtain ⟨z, hz⟩ := ThomSpace.exists_coe hx
    change (M.thom (c x)).proj = _ ∧ (M.thom (c x)).vec = _
    rw [← hz, M.thom_coe]
    refine ⟨ContinuousLinearMap.ext fun v ↦ ?_, ?_⟩
    · change P' (f z.pt) v = j (P z.pt (π v))
      rw [M.proj_apply, hj, hπ]
    · change M.T z.pt z.vec = j z.vec
      rw [hj]
  have hev (x) (hx : x ∈ finiteSet c) : ∀ᶠ y in 𝓝 x, y ∈ finiteSet c :=
    (isOpen_finiteSet c).mem_nhds hx
  refine ⟨⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx z ↦ ?_⟩, ?_⟩
  · rw [M.finiteSet_comp] at hx
    refine ContDiffAt.congr_of_eventuallyEq ?_ ((hev x hx).mono fun y hy ↦ (hc₁ y hy).1)
    exact (contDiffAt_const.clm_comp (hc.isTransverse.contDiffAt_proj x hx)).clm_comp
      contDiffAt_const
  · rw [M.finiteSet_comp] at hx
    refine ContDiffAt.congr_of_eventuallyEq ?_ ((hev x hx).mono fun y hy ↦ (hc₁ y hy).2)
    exact j.contDiff.contDiffAt.comp x (hc.isTransverse.contDiffAt_vec x hx)
  · rw [← M.zeroSet_comp] at hx
    obtain ⟨v, hv⟩ := hc.isTransverse.transverse x hx (π z)
    refine ⟨v, ?_⟩
    have h₁ : fderiv ℝ (fun y ↦ ((M.thom.comp c) y).vec) x =
        j.comp (fderiv ℝ (fun y ↦ (c y).vec) x) := by
      refine (Filter.EventuallyEq.fderiv_eq ((hev x hx.1).mono fun y hy ↦ (hc₁ y hy).2)).trans ?_
      exact (j.hasFDerivAt.comp x ((hc.isTransverse.contDiffAt_vec x hx.1).differentiableAt
        (by simp)).hasFDerivAt).fderiv
    rw [(hc₁ x hx.1).1, h₁]
    change j ((c x).proj (π (j _))) = j ((c x).proj (π z))
    rw [hπj]
    exact congrArg j hv
  · rw [M.finiteSet_comp]
    exact hc.isBounded

/-- **Index classes pull back** along fibrewise isomorphisms with constant operators. -/
theorem IsIndexClass.back {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {η : OrBundle K'} {d : ℕ} {ℓ : AbsH ℝ K' d} (hℓ : η.IsIndexClass ℓ)
    {P : C(K, E →L[ℝ] E)} {f : C(K, K')} (M : FibreIso P η.P f) (hP : ∀ x, IsIdempotentElem (P x))
    (hb : ∃ C : ℝ, ∀ x, ‖P x‖ ≤ C) {j : E →L[ℝ] η.E} {π : η.E →L[ℝ] E} (hj : ∀ x, M.T x = j)
    (hπ : ∀ x, M.T' x = π) (hπj : ∀ v, π (j v) = v) :
    (η.back M hP hb).IsIndexClass (absPull f d ℓ) := by
  intro X _ _ n (h : d + η.rk = n) u (c : C(X, ThomSpace P)) hu hc
  let c' : C(X, ThomSpace η.P) := M.thom.comp c
  have hc' : IsCycle c' := M.isCycle hj hπ hπj hc
  have hz : zeroSet c = zeroSet c' := M.zeroSet_comp c
  have h₁ : (η.back M hP hb).idx h u c = η.idx h u c' :=
    idxSet_congr h u hz (M.widen_thomPull c η.Θ _)
  have h₂ : (η.back M hP hb).lam h u c (absPull f d ℓ) = η.lam h u c' ℓ := by
    refine Eq.trans ?_ ((congrArg (integ u (zeroSet c'))
      (M.widen_thomPull c (η.thomMap h ℓ) (mapsTo_id_compl hz.subset))))
    refine Eq.trans ?_
      (integ_widen hu.gen hz.subset (hc'.isBounded.subset (zeroSet_subset c')) _).symm
    exact congrArg (fun y ↦ integ u (zeroSet c) (thomPull c y))
      (pairPull_thomMap η M hP hb h ℓ).symm
  refine (congrArg _ h₁).trans (Eq.trans ?_ h₂.symm)
  exact hℓ X n h u c' hu hc'

/-! ### The choice of the Thom class -/

/-- The bundle with another Thom class. -/
def withClass (ξ : OrBundle K) {r : ℕ} (Θ' : PairH ℝ ξ.T ξ.T₀ r)
    (hΘ' : ∀ x, IsUnitClass (fibreClass ξ.idem Θ' x)) : OrBundle K where
  E := ξ.E
  P := ξ.P
  idem := ξ.idem
  exists_bound := ξ.exists_bound
  rk := r
  Θ := Θ'
  unit := hΘ'

/-- **Uniqueness of the Thom class** up to the sign over a path connected base. -/
theorem eq_or_eq_neg_of_unit [PathConnectedSpace K] (ξ : OrBundle K) {Θ' : PairH ℝ ξ.T ξ.T₀ ξ.rk}
    (hΘ' : ∀ x, IsUnitClass (fibreClass ξ.idem Θ' x)) : Θ' = ξ.Θ ∨ Θ' = -ξ.Θ := by
  obtain ⟨a, ha⟩ := (ξ.bijective_thomMap (zero_add _)).2 Θ'
  obtain ⟨t, rfl, -⟩ := existsUnique_smul_one a
  rw [map_smul, thomMap_one] at ha
  obtain ⟨x⟩ : Nonempty K := inferInstance
  have h₁ : fibreClass ξ.idem Θ' x = t • fibreClass ξ.idem ξ.Θ x := by
    rw [← ha]
    exact map_smul _ _ _
  have h₀ := (ξ.unit x).ne_zero
  rcases (hΘ' x).eq_or_eq_neg (ξ.unit x) with h | h
  · left
    have h₂ : (1 - t) • fibreClass ξ.idem ξ.Θ x = 0 := by
      rw [sub_smul, one_smul, ← h₁, h, sub_self]
    rw [← ha, ← sub_eq_zero.1 ((smul_eq_zero.1 h₂).resolve_right h₀), one_smul]
  · right
    have h₂ : (1 + t) • fibreClass ξ.idem ξ.Θ x = 0 := by
      rw [add_smul, one_smul, ← h₁, h, neg_add_cancel]
    rw [← ha, eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 h₂).resolve_right h₀), neg_smul,
      one_smul]

theorem isGysin_neg {X : Type} [TopologicalSpace X] {A : Set X} {p q n : ℕ} {h : p + q = n}
    {U : PairH ℝ X Aᶜ q} {x : AbsH ℝ A p} {y : PairH ℝ X Aᶜ n} (hy : IsGysin h U x y) :
    IsGysin h (-U) x (-y) := by
  obtain ⟨E, hE, hAE, c, hc, hy⟩ := hy
  exact ⟨E, hE, hAE, c, hc, by rw [map_neg, map_neg, hy, map_neg, LinearMap.neg_apply]⟩

theorem idxSet_neg {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {d r n : ℕ}
    (h : d + r = n) (u : PairH ℝ X {0}ᶜ n) (A : Set X) (U : PairH ℝ X Aᶜ r)
    (hex : ∀ x : AbsH ℝ A d, ∃ y, IsGysin h U x y) :
    idxSet h u A (-U) = -idxSet h u A U := by
  have h₁ {U : PairH ℝ X Aᶜ r} {μ} (hμ : IsEvalSet h u A U μ) : IsEvalSet h u A (-U) (-μ) :=
    fun x y hy ↦ by
      have h₄ : IsGysin h U x (-y) := neg_neg U ▸ isGysin_neg hy
      rw [LinearMap.neg_apply, hμ x _ h₄, map_neg, neg_neg]
  by_cases H : ∃ m, m + m = d ∧ Even m ∧ ∃ μ, IsEvalSet h u A U μ
  · obtain ⟨m, hm, hm', μ, hμ⟩ := H
    have H₁ : ∃ m, m + m = d ∧ Even m ∧ ∃ μ, IsEvalSet h u A U μ := ⟨m, hm, hm', μ, hμ⟩
    have H₂ : ∃ m, m + m = d ∧ Even m ∧ ∃ μ, IsEvalSet h u A (-U) μ := ⟨m, hm, hm', _, h₁ hμ⟩
    have h₂ (m₁) (h₃ : m₁ + m₁ = d) (m₂) (h₄ : m₂ + m₂ = d) (μ₁ μ₂) (h₅ : IsEvalSet h u A U μ₁)
        (h₆ : IsEvalSet h u A (-U) μ₂) : cupIndex h₄ μ₂ = -cupIndex h₃ μ₁ := by
      obtain rfl : m₁ = m₂ := by omega
      obtain rfl : μ₂ = -μ₁ := LinearMap.ext fun x ↦ by
        obtain ⟨y, hy⟩ := hex x
        rw [LinearMap.neg_apply, h₅ x y hy, h₆ x _ (isGysin_neg hy), map_neg]
      exact cupIndex_neg _ _
    rw [idxSet, idxSet, dite_eq_left H₁, dite_eq_left H₂]
    exact h₂ _ _ _ _ _ _ H₁.choose_spec.2.2.choose_spec H₂.choose_spec.2.2.choose_spec
  · have H₂ : ¬∃ m, m + m = d ∧ Even m ∧ ∃ μ, IsEvalSet h u A (-U) μ := by
      rintro ⟨m, hm, hm', μ, hμ⟩
      exact H ⟨m, hm, hm', -μ, neg_neg U ▸ h₁ hμ⟩
    rw [idxSet, idxSet, dite_eq_right H, dite_eq_right H₂, neg_zero]

theorem isIndexClass_neg {ξ : OrBundle K} {d : ℕ} {ℓ : AbsH ℝ K d} (hℓ : ξ.IsIndexClass ℓ)
    (h' : ∀ x, IsUnitClass (fibreClass ξ.idem (-ξ.Θ) x)) :
    (ξ.withClass (-ξ.Θ) h').IsIndexClass ℓ := by
  intro X _ _ n (h : d + ξ.rk = n) u (c : C(X, ThomSpace ξ.P)) hu hc
  have h₀ : thomPull c (-ξ.Θ) = -thomPull c ξ.Θ := map_neg (thomPullₗ c ξ.rk) ξ.Θ
  have h₁ : (ξ.withClass (-ξ.Θ) h').lam h u c ℓ = -ξ.lam h u c ℓ := by
    have h₂ : (ξ.withClass (-ξ.Θ) h').thomMap h ℓ = -ξ.thomMap h ℓ :=
      (congrArg (fun φ : AbsH ℝ K d →ₗ[ℝ] _ ↦ φ ℓ) (map_neg (cupPull ξ.T₀ ξ.proj h) ξ.Θ))
    refine (congrArg (fun y ↦ integ u (zeroSet c) (thomPull c y)) h₂).trans ?_
    exact (congrArg (integ u (zeroSet c)) (map_neg (thomPullₗ c n) (ξ.thomMap h ℓ))).trans
      (map_neg _ _)
  have h₃ : (ξ.withClass (-ξ.Θ) h').idx h u c = -ξ.idx h u c :=
    (congrArg (idxSet h u (zeroSet c)) h₀).trans
      (idxSet_neg h u (zeroSet c) (thomPull c ξ.Θ) (exists_isGysin' (ξ := ξ) hu.gen hc h))
  refine (congrArg _ h₃).trans (Eq.trans ?_ h₁.symm)
  rw [Int.cast_neg, hℓ X n h u c hu hc]

/-- **Index classes do not depend on the Thom class** if the base is path connected. -/
theorem IsIndexClass.withClass [PathConnectedSpace K] {ξ : OrBundle K} {d : ℕ} {ℓ : AbsH ℝ K d}
    (hℓ : ξ.IsIndexClass ℓ) {r : ℕ} (Θ' : PairH ℝ ξ.T ξ.T₀ r)
    (hΘ' : ∀ x, IsUnitClass (fibreClass ξ.idem Θ' x)) : (ξ.withClass Θ' hΘ').IsIndexClass ℓ := by
  obtain ⟨x⟩ : Nonempty K := inferInstance
  obtain rfl : ξ.rk = r := (ξ.unit x).finrank_eq.symm.trans (hΘ' x).finrank_eq
  rcases ξ.eq_or_eq_neg_of_unit hΘ' with rfl | rfl
  · exact hℓ
  · exact isIndexClass_neg hℓ hΘ'

/-- **Index classes pull back**, for bundles over a path connected base. -/
theorem IsIndexClass.pullBack [PathConnectedSpace K] {ξ : OrBundle K} {η : OrBundle K'} {d : ℕ}
    {ℓ : AbsH ℝ K' d} (hℓ : η.IsIndexClass ℓ) (f : C(K, K')) (j : ξ.E →L[ℝ] η.E)
    (π : η.E →L[ℝ] ξ.E) (hπj : ∀ v, π (j v) = v)
    (h : ∀ x v, η.P (f x) v = j (ξ.P x (π v))) : ξ.IsIndexClass (absPull f d ℓ) := by
  let M : FibreIso ξ.P η.P f :=
    { T := .const _ j
      T' := .const _ π
      proj_apply := h
      inv_apply := fun _ v _ ↦ hπj v
      bounded := ⟨‖π‖, fun _ ↦ le_rfl⟩ }
  exact (hℓ.back M ξ.idem ξ.exists_bound (fun _ ↦ rfl) (fun _ ↦ rfl) hπj).withClass ξ.Θ ξ.unit

end OrBundle

end TopComb.IndexClasses
