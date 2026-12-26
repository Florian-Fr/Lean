module

public import TopComb.IndexClasses.UnitClasses
public import TopComb.BaseBordism.ThomHomology
public import TopComb.BaseBordism.TransverseZeroSets

@[expose] public section

/-!
# Bundles with a normalized Thom class

A *normalized bundle* over a space `K` (`TopComb.IndexClasses.OrBundle`) is the bundle of the ranges
of a bounded map `P` from `K` to the projections of a finite-dimensional real vector space `E`, with
a class `Θ` in the cohomology of the pair of the total space and the nonzero vectors whose
restriction to each fibre is a unit class. The rank is even and positive.

* `TopComb.IndexClasses.OrBundle.pull`: the pull back along a map of the bases;
* `TopComb.IndexClasses.OrBundle.prod`: the product, a bundle over `K × K'`;
* `TopComb.IndexClasses.OrBundle.thomMap`: the Thom isomorphism `x ↦ x ⌣ Θ`.
-/

noncomputable section

open Set Function Topology Module
open TopComb.FramedManifolds TopComb.BaseBordism
open TopComb.InvolutionSignature (imageBundle imageBundleCompl imageBundleProj
  bijective_cupPull_imageBundle IsNonzeroOnFibres)

namespace TopComb.IndexClasses

section Fibres

variable {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : C(K, E →L[ℝ] E)}

theorem apply_range (hP : ∀ x, IsIdempotentElem (P x)) (x : K)
    (v : (P x : E →ₗ[ℝ] E).range) : P x v = v := by
  obtain ⟨w, hw⟩ := v.2
  rw [← hw]
  exact congrArg (fun φ : E →L[ℝ] E ↦ φ w) (hP x)

/-- The inclusion of the fibre at `x` into the total space. -/
def fibreIncl (hP : ∀ x, IsIdempotentElem (P x)) (x : K) :
    C((P x : E →ₗ[ℝ] E).range, Tot P) :=
  ⟨fun v ↦ .of x v (apply_range hP x v),
    Tot.continuous_iff.2 ⟨continuous_const, continuous_subtype_val⟩⟩

theorem mapsTo_fibreIncl (hP : ∀ x, IsIdempotentElem (P x)) (x : K) :
    MapsTo (fibreIncl hP x) {0}ᶜ {z : Tot P | z.vec ≠ 0} := fun _ hv h ↦ hv (Subtype.ext h)

/-- The restriction of a class to the fibre at `x`. -/
def fibreClass (hP : ∀ x, IsIdempotentElem (P x)) {r : ℕ} (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r)
    (x : K) : PairH ℝ (P x : E →ₗ[ℝ] E).range {0}ᶜ r :=
  pairPull (fibreIncl hP x) (mapsTo_fibreIncl hP x) r Θ

/-- The classes with unit classes as restrictions are not zero on any fibre. -/
theorem isFibrewiseNonzero_of_unit [FiniteDimensional ℝ E] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hP : ∀ x, IsIdempotentElem (P x)) {r : ℕ}
    {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r} (hF : finrank ℝ F = r)
    (h : ∀ x, IsUnitClass (fibreClass hP Θ x)) : IsFibrewiseNonzero F Θ := by
  intro x ι hι hi h₀
  let ι₁ : F →ₗ[ℝ] (P x : E →ₗ[ℝ] E).range :=
    (ι : F →ₗ[ℝ] E).codRestrict _ fun y ↦ ⟨ι y, hι y⟩
  have hi₁ : Injective ι₁ := fun a b hab ↦ hi (congrArg Subtype.val hab)
  let φ : F ≃L[ℝ] (P x : E →ₗ[ℝ] E).range :=
    (LinearEquiv.ofInjectiveOfFinrankEq ι₁ hi₁
      (hF.trans (h x).finrank_eq.symm)).toContinuousLinearEquiv
  refine linPull_ne_zero φ (h x).ne_zero (Eq.trans ?_ h₀)
  exact (pairPull_pairPull _ _ _ _ _ _).trans
    (LinearMap.congr_fun (pairPull_congr (ContinuousMap.ext fun y ↦ rfl) _ _ r) Θ)

end Fibres

/-- **Normalized bundles** over `K`: the bundle of the ranges of a bounded map `P` from `K` to the
projections of `E`, with a class `Θ` that restricts to a unit class on each fibre. -/
structure OrBundle (K : Type) [TopologicalSpace K] where
  /-- The vector space that contains the fibres. -/
  E : Type
  /-- The norm of the vector space. -/
  [normed : NormedAddCommGroup E]
  /-- The structure of a real vector space. -/
  [space : NormedSpace ℝ E]
  [finiteDimensional : FiniteDimensional ℝ E]
  /-- The projections. -/
  P : C(K, E →L[ℝ] E)
  idem : ∀ x, IsIdempotentElem (P x)
  exists_bound : ∃ C : ℝ, ∀ x, ‖P x‖ ≤ C
  /-- The rank. -/
  rk : ℕ
  /-- The Thom class. -/
  Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} rk
  unit : ∀ x, IsUnitClass (fibreClass idem Θ x)

attribute [instance] OrBundle.normed OrBundle.space OrBundle.finiteDimensional

namespace OrBundle

variable {K K' L : Type} [TopologicalSpace K] [TopologicalSpace K'] [TopologicalSpace L]
  (ξ : OrBundle K)

/-- The total space. -/
abbrev T : Type := Tot ξ.P

/-- The nonzero vectors. -/
abbrev T₀ : Set ξ.T := {z | z.vec ≠ 0}

/-- The projection of the total space. -/
def proj : C(ξ.T, K) := ⟨Tot.pt, Tot.continuous_pt⟩

theorem finrank_range (x : K) : finrank ℝ (ξ.P x : ξ.E →ₗ[ℝ] ξ.E).range = ξ.rk :=
  (ξ.unit x).finrank_eq

theorem isFibrewiseNonzero : IsFibrewiseNonzero (EuclideanSpace ℝ (Fin ξ.rk)) ξ.Θ :=
  isFibrewiseNonzero_of_unit ξ.idem finrank_euclideanSpace_fin ξ.unit

/-- The product `x ⌣ Θ`, a class of the total space relative to the nonzero vectors. -/
def thomMap {d n : ℕ} (h : d + ξ.rk = n) : AbsH ℝ K d →ₗ[ℝ] PairH ℝ ξ.T ξ.T₀ n :=
  cupPull ξ.T₀ ξ.proj h ξ.Θ

theorem bijective_thom_aux {K E F : Type} [TopologicalSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : C(K, E →L[ℝ] E)} (hP : ∀ x, IsIdempotentElem (P x)) {r : ℕ}
    (hF : finrank ℝ F = r) (hr : 2 ≤ r)
    (hr' : ∀ x, finrank ℝ (P x : E →ₗ[ℝ] E).range = r) {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r}
    (hΘ : IsFibrewiseNonzero F Θ) {d n : ℕ} (h : d + r = n) :
    Bijective (cupPull {z : Tot P | z.vec ≠ 0} ⟨Tot.pt, Tot.continuous_pt⟩ h Θ) := by
  subst hF
  exact bijective_cupPull_imageBundle (Q := P) hP hr hr' hΘ h

/-- **The Thom isomorphism** (over a base with a point). -/
theorem bijective_thomMap {d n : ℕ} (h : d + ξ.rk = n) : Bijective (ξ.thomMap h) := by
  rcases isEmpty_or_nonempty K with hK | ⟨⟨x⟩⟩
  · have : IsEmpty ξ.T := ⟨fun z ↦ hK.elim z.pt⟩
    have h₁ : Subsingleton (PairH ℝ ξ.T ξ.T₀ n) := by
      rw [show ξ.T₀ = univ from Subsingleton.elim _ _]
      exact subsingleton_pairH_univ n
    have h₂ : Subsingleton (AbsH ℝ K d) := by
      have : Subsingleton (PairH ℝ K ∅ d) := by
        rw [show (∅ : Set K) = univ from Subsingleton.elim _ _]
        exact subsingleton_pairH_univ d
      exact (bijective_toAbs_empty (k := ℝ) (X := K) d).2.subsingleton
    exact ⟨injective_of_subsingleton _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · exact bijective_thom_aux ξ.idem finrank_euclideanSpace_fin (ξ.unit x).two_le ξ.finrank_range
      ξ.isFibrewiseNonzero h

/-! ### Pull backs -/

/-- The map of the total spaces of a pull back. -/
def pullTot (f : C(K', K)) (P : C(K, ξ.E →L[ℝ] ξ.E)) : C(Tot (P.comp f), Tot P) :=
  ⟨fun z ↦ .of (f z.pt) z.vec z.apply_vec, Tot.continuous_iff.2
    ⟨f.continuous.comp Tot.continuous_pt, Tot.continuous_vec⟩⟩

theorem mapsTo_pullTot (f : C(K', K)) (P : C(K, ξ.E →L[ℝ] ξ.E)) :
    MapsTo (ξ.pullTot f P) {z | z.vec ≠ 0} {z | z.vec ≠ 0} := fun _ h ↦ h

theorem fibreClass_pull (f : C(K', K)) (x : K') :
    fibreClass ξ.idem ξ.Θ (f x) = fibreClass (P := ξ.P.comp f) (fun x ↦ ξ.idem (f x))
      (pairPull (ξ.pullTot f ξ.P) (ξ.mapsTo_pullTot f ξ.P) ξ.rk ξ.Θ) x :=
  (pairPull_pairPull (fibreIncl (P := ξ.P.comp f) (fun x ↦ ξ.idem (f x)) x)
    (mapsTo_fibreIncl (P := ξ.P.comp f) (fun x ↦ ξ.idem (f x)) x) (ξ.pullTot f ξ.P)
    (ξ.mapsTo_pullTot f ξ.P) ξ.rk ξ.Θ).symm

/-- **The pull back** of a normalized bundle. -/
def pull (f : C(K', K)) : OrBundle K' where
  E := ξ.E
  P := ξ.P.comp f
  idem x := ξ.idem (f x)
  exists_bound := ξ.exists_bound.imp fun _ h x ↦ h (f x)
  rk := ξ.rk
  Θ := pairPull (ξ.pullTot f ξ.P) (ξ.mapsTo_pullTot f ξ.P) ξ.rk ξ.Θ
  unit x := ξ.fibreClass_pull f x ▸ ξ.unit (f x)

/-! ### Products -/

end OrBundle

section Products

variable {K K' E E' : Type} [TopologicalSpace K] [TopologicalSpace K'] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The product of two families of projections. -/
def prodProj (P : C(K, E →L[ℝ] E)) (P' : C(K', E' →L[ℝ] E')) :
    C(K × K', E × E' →L[ℝ] E × E') :=
  ⟨fun x ↦ (P x.1).prodMap (P' x.2), by
    have h : Continuous fun x : (E →L[ℝ] E) × (E' →L[ℝ] E') ↦ x.1.prodMap x.2 :=
      (ContinuousLinearMap.prodMapL ℝ E E E' E').continuous
    exact h.comp ((P.continuous.comp continuous_fst).prodMk (P'.continuous.comp continuous_snd))⟩

variable {P : C(K, E →L[ℝ] E)} {P' : C(K', E' →L[ℝ] E')}

theorem prodProj_apply (x : K × K') (v : E × E') :
    prodProj P P' x v = (P x.1 v.1, P' x.2 v.2) := rfl

/-- The first component of the total space of a product. -/
def splitFst (P : C(K, E →L[ℝ] E)) (P' : C(K', E' →L[ℝ] E')) : C(Tot (prodProj P P'), Tot P) where
  toFun z := .of z.pt.1 z.vec.1 (congrArg Prod.fst z.apply_vec)
  continuous_toFun := Tot.continuous_iff.2 ⟨(Tot.continuous_pt (P := prodProj P P')).fst,
    (Tot.continuous_vec (P := prodProj P P')).fst⟩

/-- The second component of the total space of a product. -/
def splitSnd (P : C(K, E →L[ℝ] E)) (P' : C(K', E' →L[ℝ] E')) : C(Tot (prodProj P P'), Tot P') where
  toFun z := .of z.pt.2 z.vec.2 (congrArg Prod.snd z.apply_vec)
  continuous_toFun := Tot.continuous_iff.2 ⟨(Tot.continuous_pt (P := prodProj P P')).snd,
    (Tot.continuous_vec (P := prodProj P P')).snd⟩

/-- The components of the total space of a product. -/
def splitTot (P : C(K, E →L[ℝ] E)) (P' : C(K', E' →L[ℝ] E')) :
    C(Tot (prodProj P P'), Tot P × Tot P') := (splitFst P P').prodMk (splitSnd P P')

/-- The nonzero vectors of a product. -/
def splitCompl (P : C(K, E →L[ℝ] E)) (P' : C(K', E' →L[ℝ] E')) : Set (Tot P × Tot P') :=
  {z | z.1.vec ≠ 0 ∨ z.2.vec ≠ 0}

theorem mapsTo_splitTot : MapsTo (splitTot P P') {z | z.vec ≠ 0} (splitCompl P P') := by
  intro z hz
  by_cases h₁ : z.vec.1 = 0
  · exact .inr fun h₂ ↦ hz (Prod.ext h₁ h₂)
  · exact .inl h₁

/-- The product of two classes of total spaces relative to the nonzero vectors. -/
def crossTot {r s n : ℕ} (h : r + s = n) :
    PairH ℝ (Tot P) {z | z.vec ≠ 0} r →ₗ[ℝ] PairH ℝ (Tot P') {z | z.vec ≠ 0} s →ₗ[ℝ]
      PairH ℝ (Tot (prodProj P P')) {z | z.vec ≠ 0} n :=
  (cross (Z := splitCompl P P') isOpen_vec_ne_zero isOpen_vec_ne_zero (fun _ hz ↦ hz) h).compr₂
    (pairPull (splitTot P P') mapsTo_splitTot n)

theorem isIdempotentElem_prodProj (hP : ∀ x, IsIdempotentElem (P x))
    (hP' : ∀ x, IsIdempotentElem (P' x)) (x : K × K') : IsIdempotentElem (prodProj P P' x) := by
  refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_
  · exact congrArg (fun φ : E →L[ℝ] E ↦ φ v.1) (hP x.1)
  · exact congrArg (fun φ : E' →L[ℝ] E' ↦ φ v.2) (hP' x.2)

/-- The fibre of a product is the product of the fibres. -/
def rangeProd (P : C(K, E →L[ℝ] E)) (P' : C(K', E' →L[ℝ] E')) (x : K × K') :
    (prodProj P P' x : E × E' →ₗ[ℝ] E × E').range ≃L[ℝ]
      (P x.1 : E →ₗ[ℝ] E).range × (P' x.2 : E' →ₗ[ℝ] E').range where
  toFun v := (⟨v.1.1, by obtain ⟨w, hw⟩ := v.2; exact ⟨w.1, congrArg Prod.fst hw⟩⟩,
    ⟨v.1.2, by obtain ⟨w, hw⟩ := v.2; exact ⟨w.2, congrArg Prod.snd hw⟩⟩)
  invFun v := ⟨(v.1, v.2), by
    obtain ⟨w, hw⟩ := v.1.2
    obtain ⟨w', hw'⟩ := v.2.2
    exact ⟨(w, w'), Prod.ext hw hw'⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem fibreClass_crossTot (hP : ∀ x, IsIdempotentElem (P x))
    (hP' : ∀ x, IsIdempotentElem (P' x)) {r s n : ℕ} (h : r + s = n)
    (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r) (Θ' : PairH ℝ (Tot P') {z | z.vec ≠ 0} s)
    (x : K × K') : fibreClass (isIdempotentElem_prodProj hP hP') (crossTot h Θ Θ') x =
      linPull (rangeProd P P' x) n (crossAt h (fibreClass hP Θ x.1) (fibreClass hP' Θ' x.2)) := by
  let j : C((P x.1 : E →ₗ[ℝ] E).range × (P' x.2 : E' →ₗ[ℝ] E').range, Tot P × Tot P') :=
    (fibreIncl hP x.1).prodMap (fibreIncl hP' x.2)
  have hj : MapsTo j {0}ᶜ (splitCompl P P') := fun v hv ↦
    (forall_mem_or v hv).imp (fun h ↦ mapsTo_fibreIncl hP x.1 h) fun h ↦ mapsTo_fibreIncl hP' x.2 h
  have h₁ := pairPull_cross (Z := splitCompl P P') (Z' := {0}ᶜ) isOpen_vec_ne_zero
    isOpen_vec_ne_zero
    (fun _ hz ↦ hz) isOpen_compl_singleton isOpen_compl_singleton forall_mem_or h j hj
    (fibreIncl hP x.1) (fibreIncl hP' x.2) (fun _ ↦ rfl) (mapsTo_fibreIncl hP x.1)
    (mapsTo_fibreIncl hP' x.2) Θ Θ'
  refine Eq.trans ?_ (congrArg (linPull (rangeProd P P' x) n) h₁)
  exact pairPull_square (f := fibreIncl (isIdempotentElem_prodProj hP hP') x)
    (mapsTo_fibreIncl (isIdempotentElem_prodProj hP hP') x) mapsTo_splitTot
    (f' := (rangeProd P P' x : C((prodProj P P' x : E × E' →ₗ[ℝ] E × E').range,
      (P x.1 : E →ₗ[ℝ] E).range × (P' x.2 : E' →ₗ[ℝ] E').range)))
    (mapsTo_linear (rangeProd P P' x)) hj (fun _ ↦ rfl) n
    (cross (Z := splitCompl P P') isOpen_vec_ne_zero isOpen_vec_ne_zero (fun _ hz ↦ hz) h Θ Θ')

end Products

namespace OrBundle

variable {K K' L : Type} [TopologicalSpace K] [TopologicalSpace K'] [TopologicalSpace L]

/-- **The product** of two normalized bundles, a bundle over the product of the bases. -/
def prod (ξ : OrBundle K) (ξ' : OrBundle K') : OrBundle (K × K') where
  E := ξ.E × ξ'.E
  P := prodProj ξ.P ξ'.P
  idem := isIdempotentElem_prodProj ξ.idem ξ'.idem
  exists_bound := by
    obtain ⟨C, hC⟩ := ξ.exists_bound
    obtain ⟨C', hC'⟩ := ξ'.exists_bound
    refine ⟨max |C| |C'|, fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
    rw [prodProj_apply, Prod.norm_mk, Prod.norm_def]
    refine max_le ?_ ?_
    · refine ((ξ.P x.1).le_opNorm v.1).trans (mul_le_mul ?_ (le_max_left _ _) (norm_nonneg _)
        (by positivity))
      exact (hC x.1).trans ((le_abs_self C).trans (le_max_left _ _))
    · refine ((ξ'.P x.2).le_opNorm v.2).trans (mul_le_mul ?_ (le_max_right _ _) (norm_nonneg _)
        (by positivity))
      exact (hC' x.2).trans ((le_abs_self C').trans (le_max_right _ _))
  rk := ξ.rk + ξ'.rk
  Θ := crossTot rfl ξ.Θ ξ'.Θ
  unit x := by
    rw [fibreClass_crossTot]
    exact ((ξ.unit x.1).crossAt (ξ'.unit x.2) rfl).linPull _

end OrBundle

end TopComb.IndexClasses
