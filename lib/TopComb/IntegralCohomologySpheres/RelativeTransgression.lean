module

public import TopComb.IntegralCohomologySpheres.TransgressionUnique

/-!
# The Euler class of a free action as the Euler class of a spherical fibration

Let `G` act on an oriented integral homology `n`-sphere `X`, and let `F = π⁻¹(b)` be a fibre of
the bundle `π : EG ×_G X → BG`. The transgression of the bundle relates a class `o ∈ Hⁿ(F)` to a
class `u ∈ Hⁿ⁺¹(BG)` if there is `ε ∈ Hⁿ⁺¹(BG, b)` with image `u` whose pull-back to
`Hⁿ⁺¹(EG ×_G X, F)` is the coboundary of `o`. The Euler class of an oriented spherical fibration is
the class which corresponds to the orientation of the fibre, up to the sign convention for the
coboundary.

* `TopComb.SphereTransgression.transgresses_iff`: the transgression in terms of cochains and in
  terms of the cohomology of the pairs `(BG, b)` and `(EG ×_G X, F)`;
* `TopComb.SphereTransgression.eq_baseEuler_iff_relative`: the Euler class of a free action is the
  transgression of the negative of the orientation.

Compare T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.44), p. 208.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex TauCeti TopComb.SpherePeriod
  TopComb.PeriodicExtensions TopComb.CochainClasses AlgebraicTopology

namespace TopComb.SphereTransgression

local notation "A" => ModuleCat.of ℤ ℤ

attribute [local instance 2000] ModuleCat.instLinear

section Classes

variable {R : Type} [Ring R] {ι : Type*} {c : ComplexShape ι}

theorem exists_d_eq_of_zero {K : HomologicalComplex (ModuleCat.{0} R) c} {i j : ι}
    (hij : c.Rel i j) {z : K.X j} (h : IsCycleOfClass K j z 0) : ∃ b : K.X i, K.d i j b = z := by
  obtain ⟨y, rfl, hy⟩ := h
  have hex : (ShortComplex.mk (K.toCycles i j) (K.homologyπ j) (by simp)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel i j (c.prev_eq' hij))
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex y hy
  exact ⟨b, (ConcreteCategory.congr_hom (K.toCycles_i i j) b).symm.trans
    (congrArg (K.iCycles j) hb)⟩

theorem isCycleOfClass_d {K : HomologicalComplex (ModuleCat.{0} R) c} (i j : ι) (b : K.X i) :
    IsCycleOfClass K j (K.d i j b) 0 :=
  ⟨K.toCycles i j b, ConcreteCategory.congr_hom (K.toCycles_i i j) b,
    ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i j) b⟩

/-- Homologous cycles represent the same class. -/
theorem isCycleOfClass_sub_d {K : HomologicalComplex (ModuleCat.{0} R) c} {j : ι} {z : K.X j}
    {x : K.homology j} (h : IsCycleOfClass K j z x) (i : ι) (b : K.X i) :
    IsCycleOfClass K j (z - K.d i j b) x := by
  obtain ⟨y, rfl, rfl⟩ := h
  obtain ⟨y', hy', hy₀⟩ := isCycleOfClass_d i j b
  exact ⟨y - y', (map_sub _ _ _).trans (congrArg _ hy'),
    (map_sub _ _ _).trans ((congrArg _ hy₀).trans (sub_zero _))⟩

/-- The connecting homomorphism on classes of cycles. -/
theorem isCycleOfClass_δ {S : ShortComplex (HomologicalComplex (ModuleCat.{0} R) c)}
    (hS : S.ShortExact) {i j : ι} (hij : c.Rel i j) {x₂ : S.X₂.X i} {x₁ : S.X₁.X j}
    (h : S.f.f j x₁ = S.X₂.d i j x₂) {ξ : S.X₃.homology i}
    (hξ : IsCycleOfClass S.X₃ i (S.g.f i x₂) ξ) :
    IsCycleOfClass S.X₁ j x₁ (hS.δ i j hij ξ) := by
  obtain ⟨y, hy, rfl⟩ := hξ
  let ev {N : ModuleCat.{0} R} (n : N) : ModuleCat.of R R ⟶ N :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ n)
  have hev {N : ModuleCat.{0} R} (n : N) : ev n (1 : R) = n := one_smul R n
  have hcomp {N N' : ModuleCat.{0} R} (n : N) (f : N ⟶ N') : ev n ≫ f = ev (f n) :=
    ModuleCat.hom_ext (LinearMap.ext_ring ((congrArg f (hev n)).trans (hev (f n)).symm))
  have h₃ : ev (S.g.f i x₂) ≫ S.X₃.d i j = 0 := by
    rw [hcomp, ← hy]
    refine (congrArg ev (ConcreteCategory.congr_hom (S.X₃.iCycles_d i j) y)).trans ?_
    exact ModuleCat.hom_ext (LinearMap.ext_ring (smul_zero _))
  have hδ := hS.δ_eq i j hij (ev (S.g.f i x₂)) h₃ (ev x₂) (hcomp _ _) (ev x₁)
    (by rw [hcomp, hcomp, h]) _ rfl
  have := hS.mono_f
  have h₁ : S.X₁.d j (c.next j) x₁ = 0 := by
    refine (ModuleCat.mono_iff_injective (S.f.f (c.next j))).1 inferInstance ?_
    refine (ConcreteCategory.congr_hom (S.f.comm j (c.next j)) x₁).symm.trans ?_
    refine (congrArg (S.X₂.d j (c.next j)) h).trans ?_
    exact (ConcreteCategory.congr_hom (S.X₂.d_comp_d i j (c.next j)) x₂).trans (map_zero _).symm
  refine ⟨S.X₁.liftCycles (ev x₁) (c.next j) rfl ?_ (1 : R), ?_, ?_⟩
  · rw [hcomp, h₁]
    exact ModuleCat.hom_ext (LinearMap.ext_ring (smul_zero _))
  · exact (ConcreteCategory.congr_hom (S.X₁.liftCycles_i (ev x₁) _ rfl _) (1 : R)).trans (hev x₁)
  · refine (ConcreteCategory.congr_hom hδ (1 : R)).symm.trans ?_
    refine congrArg (fun t ↦ hS.δ i j hij (S.X₃.homologyπ i t)) ?_
    refine (ModuleCat.mono_iff_injective (S.X₃.iCycles i)).1 inferInstance ?_
    refine (ConcreteCategory.congr_hom (S.X₃.liftCycles_i (ev (S.g.f i x₂)) _ _ h₃)
      (1 : R)).trans ((hev _).trans hy.symm)

variable {C : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n : ℕ}

theorem isCycleOfClass_cls (f : C.X n ⟶ A) (hf : C.d (n + 1) n ≫ f = 0) :
    IsCycleOfClass (C.linearYonedaObj ℤ A) n f (cls f hf) :=
  ⟨_, CochainClasses.iCycles_cyclesMk f hf, rfl⟩

/-- The evaluation of a cohomology class on a homology class. -/
theorem kronecker_eq {X : TopCat.{0}} {f : ((singularChains ℤ).obj X).X n ⟶ A} {ξ : Coh X n}
    (hf : IsCycleOfClass (X.singularCochainComplex A ℤ A) n f ξ)
    {z : ((singularChains ℤ).obj X).X n} {x : ((singularChains ℤ).obj X).homology n}
    (h : IsCycleOfClass ((singularChains ℤ).obj X) n z x) :
    X.singularKronecker (R := A) (M := A) ℤ n ξ x = f z := by
  have hd : ((singularChains ℤ).obj X).d (n + 1) n ≫ f = 0 := hf.d_eq_zero (n + 1)
  rw [hf.unique (isCycleOfClass_cls f hd)]
  exact kronecker_cls f hd h

end Classes

section Slices

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {n : ℕ} {o : ((singularChains ℤ).obj (TopCat.of X)).homology n → ℤ}
  {Φ : ((singularChains ℤ).obj (TopCat.of (borelSpace G X))).X n ⟶ A}
  {c : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).X (n + 1) ⟶ A}

theorem exists_boundary_contractible {Y : TopCat.{0}} [ContractibleSpace Y] (hn : n ≠ 0)
    {z : ((singularChains ℤ).obj Y).X n} (hz : ∀ j, ((singularChains ℤ).obj Y).d n j z = 0) :
    ∃ v, ((singularChains ℤ).obj Y).d (n + 1) n v = z := by
  obtain ⟨x, hx⟩ := exists_isCycleOfClass hz
  have h : IsZero (((singularChains ℤ).obj Y).homology n) :=
    isZero_singularHomologyFunctor_of_contractibleSpace A Y hn
  have := ModuleCat.subsingleton_of_isZero h
  exact exists_d_eq_of_class_zero (Subsingleton.elim x 0 ▸ hx)

/-- It suffices to test a transgression on one slice of `EG × X`. -/
theorem transgresses_of_slice
    (hd : ((singularChains ℤ).obj (TopCat.of (borelSpace G X))).d (n + 1) n ≫ Φ =
      ((singularChains ℤ).map (base G X)).f (n + 1) ≫ c)
    (hc : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).d (n + 2) (n + 1) ≫ c = 0)
    (e : universalGSpace G)
    (he : ∀ (z : ((singularChains ℤ).obj (TopCat.of X)).X n)
      (x : ((singularChains ℤ).obj (TopCat.of X)).homology n),
      IsCycleOfClass ((singularChains ℤ).obj (TopCat.of X)) n z x →
      ∃ v : ((singularChains ℤ).obj (TopCat.of (universalGSpace G))).X (n + 1),
        ((singularChains ℤ).obj (TopCat.of (universalGSpace G))).d (n + 1) n v =
          ((singularChains ℤ).map (const X e)).f n z ∧
        Φ (((singularChains ℤ).map (fibre X e)).f n z) =
          o x + c (((singularChains ℤ).map (proj G)).f (n + 1) v)) :
    Transgresses o Φ c := by
  refine ⟨hd, fun e' z x v hz hv ↦ ?_⟩
  obtain ⟨v₀, hv₀, hΦ⟩ := he z x hz
  let E := (singularChains ℤ).obj (TopCat.of (universalGSpace G × X))
  let s (e : universalGSpace G) := ((singularChains ℤ).map (slice X e)).f n z
  have hs (e j) : E.d n j (s e) = 0 :=
    (ConcreteCategory.congr_hom (((singularChains ℤ).map (slice X e)).comm n j) z).trans
      ((congrArg (((singularChains ℤ).map (slice X e)).f j) (hz.d_eq_zero j)).trans (map_zero _))
  have hs' (e) : ((singularChains ℤ).map (first X)).f n (s e) =
      ((singularChains ℤ).map (const X e)).f n z := (map_comp_apply (slice X e) (first X) n z).symm
  obtain ⟨b, hb⟩ := exists_boundary (a := s e' - s e)
    (fun j ↦ (map_sub _ _ _).trans ((congrArg₂ _ (hs e' j) (hs e j)).trans (sub_zero _)))
    ((map_sub _ _ _).trans (sub_eq_zero.2
      ((secondProjection_apply n _).symm.trans ((second_slice e' n z).trans
        ((second_slice e n z).symm.trans (secondProjection_apply n _))))))
  let U := (singularChains ℤ).obj (TopCat.of (universalGSpace G))
  let w : U.X (n + 1) := v - ((singularChains ℤ).map (first X)).f (n + 1) b - v₀
  have hw : U.d (n + 1) n w = 0 := by
    refine (map_sub _ _ _).trans ?_
    rw [map_sub, hv, hv₀, map_d_apply, hb, map_sub, hs', hs', sub_sub_cancel, sub_self]
  obtain ⟨u, hu⟩ := exists_boundary_contractible (Y := TopCat.of (universalGSpace G))
    (n := n + 1) (Nat.succ_ne_zero n) (z := w) fun j ↦ by
      rcases eq_or_ne (j + 1) (n + 1) with h | h
      · obtain rfl := Nat.succ_injective h
        exact hw
      · rw [((singularChains ℤ).obj _).shape _ _ h]
        rfl
  have h₁ : c (((singularChains ℤ).map (proj G)).f (n + 1) w) = 0 := by
    rw [← hu, ← map_d_apply]
    exact ConcreteCategory.congr_hom hc _
  have h₂ : Φ (((singularChains ℤ).map (total G X)).f n (s e' - s e)) =
      c (((singularChains ℤ).map (proj G)).f (n + 1)
        (((singularChains ℤ).map (first X)).f (n + 1) b)) := by
    rw [← hb, ← map_d_apply, ← map_comp_apply, ← total_base, map_comp_apply]
    exact ConcreteCategory.congr_hom hd _
  have h₃ (e) : ((singularChains ℤ).map (fibre X e)).f n z =
      ((singularChains ℤ).map (total G X)).f n (s e) := map_comp_apply _ _ _ _
  rw [h₃] at hΦ ⊢
  simp only [w, map_sub] at h₁ h₂
  linear_combination hΦ - h₁ + h₂

end Slices

section Pairs

variable {G : Type} (X : Type) [Group G] [TopologicalSpace X] [MulAction G X]
  (e : universalGSpace G)

/-- The pair `(BG, b)`, where `b` is the image of `e`. -/
abbrev basePair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (classifyingSpace G)) {proj G e}

/-- The pair `(EG ×_G X, F)`, where `F` is the fibre over the image of `e`. -/
abbrev fibrePair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (borelSpace G X)) (base G X ⁻¹' {proj G e})

/-- The projection of pairs `(EG ×_G X, F) → (BG, b)`. -/
abbrev pairProjection : fibrePair X e ⟶ basePair e :=
  TopPair.ofSubsetMap (base G X) (Set.mapsTo_preimage _ _)

/-- The identification `x ↦ [e, x]` of `X` with the fibre. -/
abbrev toFibre : TopCat.of X ⟶ (fibrePair X e).snd :=
  TopCat.ofHom ⟨fun x ↦ ⟨borelMk G e x, borelBaseProj_mk e x⟩,
    ((fibre X e).hom.continuous).subtype_mk _⟩

theorem toFibre_map : toFibre X e ≫ (fibrePair X e).map = fibre X e := rfl

variable [ContinuousConstSMul G X]

omit [MulAction G X] [ContinuousConstSMul G X] in
/-- A constant chain of positive degree with zero boundary is the boundary of a constant chain. -/
theorem exists_constant_boundary {n : ℕ} (hn : 0 < n)
    {z : ((singularChains ℤ).obj (TopCat.of X)).X n}
    (hz : ∀ j, ((singularChains ℤ).obj (TopCat.of X)).d n j z = 0) :
    ∃ (v : ((singularChains ℤ).obj (TopCat.of (universalGSpace G))).X (n + 1))
      (w : ((singularChains ℤ).obj (basePair e).snd).X (n + 1)),
      ((singularChains ℤ).obj (TopCat.of (universalGSpace G))).d (n + 1) n v =
          ((singularChains ℤ).map (const X e)).f n z ∧
        ((singularChains ℤ).map (proj G)).f (n + 1) v =
          ((singularChains ℤ).map (basePair e).map).f (n + 1) w := by
  let t : TopCat.of X ⟶ TopCat.of PUnit.{1} := TopCat.ofHom ⟨fun _ ↦ ⟨⟩, continuous_const⟩
  let i : TopCat.of PUnit.{1} ⟶ TopCat.of (universalGSpace G) :=
    TopCat.ofHom ⟨fun _ ↦ e, continuous_const⟩
  let k : TopCat.of PUnit.{1} ⟶ (basePair e).snd :=
    TopCat.ofHom ⟨fun _ ↦ ⟨proj G e, rfl⟩, continuous_const⟩
  obtain ⟨v, hv⟩ := exists_boundary_contractible (Y := TopCat.of PUnit.{1}) hn.ne'
    (z := ((singularChains ℤ).map t).f n z) fun j ↦
      (ConcreteCategory.congr_hom (((singularChains ℤ).map t).comm n j) z).trans
        ((congrArg (((singularChains ℤ).map t).f j) (hz j)).trans (map_zero _))
  refine ⟨((singularChains ℤ).map i).f (n + 1) v, ((singularChains ℤ).map k).f (n + 1) v, ?_, ?_⟩
  · rw [map_d_apply, hv]
    exact (map_comp_apply t i n z).symm
  · refine (map_comp_apply i (proj G) _ v).symm.trans ?_
    exact map_comp_apply k (basePair e).map _ v

variable {X}
variable {n : ℕ} {o : ((singularChains ℤ).obj (TopCat.of X)).homology n → ℤ}

/-- **The transgression in the cohomology of pairs.** A class `u ∈ Hⁿ⁺¹(BG)` is represented by a
cochain which is the transgression of `o : Hₙ(X) → ℤ` if and only if there are classes
`ε ∈ Hⁿ⁺¹(BG, b)` and `o' ∈ Hⁿ(F)` such that `u` is the image of `ε`, the pull-back of `ε` to
`Hⁿ⁺¹(EG ×_G X, F)` is the coboundary of `o'`, and `o'` evaluates on the homology of `F ≅ X`
as `o`. -/
theorem transgresses_iff (hn : 0 < n) (u : Coh (TopCat.of (classifyingSpace G)) (n + 1)) :
    (∃ (Φ : ((singularChains ℤ).obj (TopCat.of (borelSpace G X))).X n ⟶ A)
      (c : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).X (n + 1) ⟶ A)
      (hc : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).d (n + 2) (n + 1) ≫ c = 0),
      cls c hc = u ∧ Transgresses o Φ c) ↔
    ∃ (ε : (basePair e).singularCohomology A ℤ A (n + 1))
      (o' : (fibrePair X e).snd.singularCohomology A ℤ A n),
      (basePair e).singularCohomologyπ A ℤ A (n + 1) ε = u ∧
      TopPair.singularCohomologyMap (pairProjection X e) (n + 1) ε =
        (fibrePair X e).singularCohomologyδ A ℤ A n (n + 1) rfl o' ∧
      ∀ x, (TopCat.of X).singularKronecker (R := A) (M := A) ℤ n
        (TopCat.singularCohomologyMap (toFibre X e) n o') x = o x := by
  let S := (basePair e).singularCochainComplexShortComplex A ℤ A
  let T := (fibrePair X e).singularCochainComplexShortComplex A ℤ A
  let q : S.X₁ ⟶ T.X₁ := TopPair.singularCochainComplexMap (pairProjection X e)
  have hq (t : S.X₁.X (n + 1)) : T.f.f (n + 1) (q.f (n + 1) t) =
      (TopCat.singularCochainComplexMap (base G X)).f (n + 1) (S.f.f (n + 1) t) := by
    have h := (TopPair.singularCochainComplexShortComplexMap (R := A) (k := ℤ) (M := A)
      (pairProjection X e)).comm₁₂
    rw [TopPair.singularCochainComplexShortComplexMap_τ₁,
      TopPair.singularCochainComplexShortComplexMap_τ₂, TopPair.ofSubsetMap_fst] at h
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h (n + 1)) t
  have hS : S.ShortExact := (basePair e).shortExact_singularCochainComplexShortComplex A ℤ A
  have hT : T.ShortExact := (fibrePair X e).shortExact_singularCochainComplexShortComplex A ℤ A
  -- the values on the fibre through `e`
  have value (Φ : T.X₂.X n) (o' : T.X₃.homology n) (h : IsCycleOfClass T.X₃ n (T.g.f n Φ) o')
      (z : ((singularChains ℤ).obj (TopCat.of X)).X n)
      (x : ((singularChains ℤ).obj (TopCat.of X)).homology n)
      (hz : IsCycleOfClass ((singularChains ℤ).obj (TopCat.of X)) n z x) :
      (TopCat.of X).singularKronecker (R := A) (M := A) ℤ n
        (TopCat.singularCohomologyMap (toFibre X e) n o') x =
      (show ((singularChains ℤ).obj (TopCat.of (borelSpace G X))).X n ⟶ A from Φ)
        (((singularChains ℤ).map (fibre X e)).f n z) := by
    have h₁ := kronecker_eq (h.map (TopCat.singularCochainComplexMap (toFibre X e))) hz
    exact h₁.trans (congrArg (show ((singularChains ℤ).obj (TopCat.of (borelSpace G X))).X n ⟶ A
      from Φ) (map_comp_apply (toFibre X e) (fibrePair X e).map n z).symm)
  constructor
  · rintro ⟨Φ, c, hc, rfl, h⟩
    have hSn := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS
    -- the cocycle is a coboundary on the point `b`, and can be changed to vanish there
    have hgc (j : ℕ) : S.X₃.d (n + 1) j (S.g.f (n + 1) c) = 0 := by
      refine (ConcreteCategory.congr_hom (S.g.comm (n + 1) j) c).trans ?_
      refine (congrArg (S.g.f j) ((isCycleOfClass_cls c hc).d_eq_zero j)).trans (map_zero _)
    obtain ⟨ξ, hξ⟩ := exists_isCycleOfClass hgc
    have hz : IsZero (S.X₃.homology (n + 1)) := by
      have : ContractibleSpace (basePair e).snd :=
        inferInstanceAs (ContractibleSpace ({proj G e} : Set (classifyingSpace G)))
      exact isZero_singularCohomology_of_contractibleSpace A ℤ A (basePair e).snd
        (Nat.succ_ne_zero n)
    have := ModuleCat.subsingleton_of_isZero hz
    obtain ⟨β, hβ⟩ := exists_d_eq_of_zero (K := S.X₃) (i := n) (j := n + 1) rfl
      (Subsingleton.elim ξ 0 ▸ hξ)
    obtain ⟨g, rfl⟩ := (ModuleCat.epi_iff_surjective (S.g.f n)).1 (hSn n).epi_g β
    let c' : S.X₂.X (n + 1) := (show S.X₂.X (n + 1) from c) - S.X₂.d n (n + 1) g
    have hc' : S.g.f (n + 1) c' = 0 := by
      refine (map_sub _ _ _).trans (sub_eq_zero.2 (hβ.symm.trans ?_))
      exact ConcreteCategory.congr_hom (S.g.comm n (n + 1)) g
    obtain ⟨t, ht⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hSn (n + 1)).exact c' hc'
    have hc'₀ : IsCycleOfClass S.X₂ (n + 1) c' (cls c hc) :=
      isCycleOfClass_sub_d (K := S.X₂) (isCycleOfClass_cls c hc) n g
    have ht₀ (j : ℕ) : S.X₁.d (n + 1) j t = 0 := by
      have := (hS.mono_f)
      refine (ModuleCat.mono_iff_injective (S.f.f j)).1 inferInstance ?_
      refine (ConcreteCategory.congr_hom (S.f.comm (n + 1) j) t).symm.trans ?_
      exact (congrArg (S.X₂.d (n + 1) j) ht).trans ((hc'₀.d_eq_zero j).trans (map_zero _).symm)
    obtain ⟨ε, hε⟩ := exists_isCycleOfClass ht₀
    -- the corresponding change of the cochain on the total space
    let B : S.X₂ ⟶ T.X₂ := TopCat.singularCochainComplexMap (base G X)
    let Φ₀ : T.X₂.X n := Φ
    let Φ' : T.X₂.X n := Φ₀ - B.f n g
    have hΦ' : T.f.f (n + 1) (q.f (n + 1) t) = T.X₂.d n (n + 1) Φ' := by
      refine (hq t).trans ((congrArg (B.f (n + 1)) ht).trans ?_)
      refine (map_sub _ _ _).trans (Eq.trans ?_ (map_sub _ _ _).symm)
      exact congrArg₂ (fun a b : T.X₂.X (n + 1) ↦ a - b) h.d.symm
        (ConcreteCategory.congr_hom (B.comm n (n + 1)) g).symm
    have hgΦ (j : ℕ) : T.X₃.d n j (T.g.f n Φ') = 0 := by
      rcases eq_or_ne (n + 1) j with rfl | hj
      · refine (ConcreteCategory.congr_hom (T.g.comm n (n + 1)) Φ').trans ?_
        refine (congrArg (T.g.f (n + 1)) hΦ'.symm).trans ?_
        exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom T.zero (n + 1)) _
      · rw [T.X₃.shape _ _ hj]
        rfl
    obtain ⟨o', ho'⟩ := exists_isCycleOfClass hgΦ
    refine ⟨ε, o', (ht ▸ hε.map S.f).unique hc'₀,
      (hε.map q).unique (isCycleOfClass_δ hT rfl hΦ' ho'), fun x ↦ ?_⟩
    obtain ⟨z, hz⟩ := exists_cycleOfClass x
    refine (value Φ' o' ho' z x hz).trans ?_
    obtain ⟨v, w, hv, hw⟩ := exists_constant_boundary X e hn hz.d_eq_zero
    let g' : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).X n ⟶ A := g
    have h₁ : c (((singularChains ℤ).map (proj G)).f (n + 1) v) =
        g' (((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).d (n + 1) n
          (((singularChains ℤ).map (proj G)).f (n + 1) v)) := by
      rw [hw]
      exact sub_eq_zero.1 (congrArg (fun f : ((singularChains ℤ).obj (basePair e).snd).X (n + 1) ⟶
        A ↦ f w) hc')
    have h₂ : ((singularChains ℤ).map (base G X)).f n
        (((singularChains ℤ).map (fibre X e)).f n z) =
          ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).d (n + 1) n
            (((singularChains ℤ).map (proj G)).f (n + 1) v) := by
      rw [map_d_apply, hv, ← map_comp_apply, ← map_comp_apply]
      exact congrArg (fun f ↦ ((singularChains ℤ).map f).f n z)
        (congrArg (slice X e ≫ ·) (total_base X))
    have h₃ := h.fibre e z x v hz hv
    have h₄ : (show ((singularChains ℤ).obj (TopCat.of (borelSpace G X))).X n ⟶ A from Φ')
        (((singularChains ℤ).map (fibre X e)).f n z) =
          Φ (((singularChains ℤ).map (fibre X e)).f n z) -
            g' (((singularChains ℤ).map (base G X)).f n
              (((singularChains ℤ).map (fibre X e)).f n z)) := rfl
    rw [h₄, h₂, h₃, h₁, add_sub_cancel_right]
  · rintro ⟨ε, o', rfl, hε, ho⟩
    obtain ⟨t, ht⟩ := exists_cycleOfClass ε
    have ht' : IsCycleOfClass T.X₁ (n + 1) (q.f (n + 1) t) (hT.δ n (n + 1) rfl o') :=
      hε ▸ ht.map q
    obtain ⟨Φ, hΦ, hΦo⟩ := exists_isCycleOfClass_of_δ hT n (n + 1) rfl o' ht'
    let c : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).X (n + 1) ⟶ A :=
      S.f.f (n + 1) t
    have hc := ht.map S.f
    have hc₀ : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).d (n + 2) (n + 1) ≫ c =
      0 := hc.d_eq_zero (n + 2)
    refine ⟨Φ, c, hc₀, (isCycleOfClass_cls c hc₀).unique hc, transgresses_of_slice ?_ hc₀ e ?_⟩
    · exact hΦ.trans (hq t)
    · intro z x hz
      obtain ⟨v, w, hv, hw⟩ := exists_constant_boundary X e hn hz.d_eq_zero
      refine ⟨v, hv, ?_⟩
      have h₀ : S.g.f (n + 1) (S.f.f (n + 1) t) = 0 :=
        ConcreteCategory.congr_hom (HomologicalComplex.congr_hom S.zero (n + 1)) t
      have h₁ : c (((singularChains ℤ).map (basePair e).map).f (n + 1) w) = 0 :=
        congrArg (fun f : ((singularChains ℤ).obj (basePair e).snd).X (n + 1) ⟶ A ↦ f w) h₀
      rw [hw, h₁, add_zero, ← ho x]
      exact (value Φ o' hΦo z x hz).symm

end Pairs

section Euler

variable {G X : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  (K : GCWComplex G (Set.univ : Set X)) (hfree : ∀ x : X, MulAction.stabilizer G x = ⊥)
  (hbounded : ∃ m : ℕ, ∀ i > m, IsEmpty (K.cell i)) {n : ℕ} (h : Sphere G X n)

/-- **The Euler class of a free action is the Euler class of the spherical fibration.** Let `G`
act freely on an oriented integral homology `n`-sphere `X`, let `e ∈ EG` lie over `b ∈ BG` and let
`F ≅ X` be the fibre of `π : EG ×_G X → BG` over `b`. The Euler class of the action is the only
class `u ∈ Hⁿ⁺¹(BG; ℤ)` which is the image of a class `ε ∈ Hⁿ⁺¹(BG, b; ℤ)` such that `π^* ε` is
the coboundary of the class in `Hⁿ(F; ℤ)` which evaluates as the negative of the orientation. -/
theorem eq_baseEuler_iff_relative (e : universalGSpace G)
    (u : Coh (TopCat.of (classifyingSpace G)) (n + 1)) :
    u = baseEuler K hfree hbounded h ↔
      ∃ (ε : (basePair e).singularCohomology A ℤ A (n + 1))
        (o : (fibrePair X e).snd.singularCohomology A ℤ A n),
        (basePair e).singularCohomologyπ A ℤ A (n + 1) ε = u ∧
        TopPair.singularCohomologyMap (pairProjection X e) (n + 1) ε =
          (fibrePair X e).singularCohomologyδ A ℤ A n (n + 1) rfl o ∧
        ∀ x, (TopCat.of X).singularKronecker (R := A) (M := A) ℤ n
          (TopCat.singularCohomologyMap (toFibre X e) n o) x = -h.generator x :=
  (eq_baseEuler_iff K hfree hbounded h u).trans
    (transgresses_iff e (o := fun x ↦ -h.generator x) h.positive u)

end Euler

end TopComb.SphereTransgression
