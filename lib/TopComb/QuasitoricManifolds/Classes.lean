module

public import TopComb.ClassifyingSpaces.Circle.PolynomialCohomology
public import TopComb.Cohomology.DoubleCover.Product
public import TopComb.Cohomology.DoubleCover.TransferRing
public import TopComb.KunnethProducts.ClassifyingProducts
public import TopComb.QuasitoricManifolds.Tower
public import TopComb.TransformationGroups.LashofSeparation

/-!
# The classes of circle bundles and of double covers

* `circleClass R`: the first Chern class in `H²(BS¹; R)` is a `LineClass`, for every commutative
  ring `R` of coefficients.
* `signClass`: the first Stiefel–Whitney class in `H¹(B{1, -1}; 𝔽₂)` is a `LineClass`.
* `homotopic_of_equivariant`: maps `X/T → BG` that are covered by maps `X → EG` which are
  equivariant for the same homomorphism `T → G` are homotopic.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory CategoryTheory.Limits TauCeti TopComb.PolyhedralProducts
  Module TopComb.Height TopComb.Height.DoubleCover

namespace TopComb.QuasitoricManifolds

/-! ### Homotopies -/

/-- Two maps `X/T → BG` that are covered by maps `X → EG` which are equivariant for the homomorphism
`φ : T → G` are homotopic. -/
theorem homotopic_of_equivariant {T G X : Type} [Group T] [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction T X] [ContinuousConstSMul T X]
    (φ : T →* G) (u v : C(X, MilnorJoin G)) (hu : ∀ (t : T) x, u (t • x) = φ t • u x)
    (hv : ∀ (t : T) x, v (t • x) = φ t • v x) (a b : C(orbitRel.Quotient T X, MilnorJoin.Base G))
    (ha : ∀ x, a (Quotient.mk _ x) = Quotient.mk _ (u x))
    (hb : ∀ x, b (Quotient.mk _ x) = Quotient.mk _ (v x)) : a.Homotopic b := by
  let : MulAction T G := MulAction.compHom G φ
  have h : u.HomotopicWith v fun p => ∀ (t : T) x, p (t • x) = φ t • p x :=
    MilnorJoin.equivariant_homotopy (K := T) (L := G) hu hv
  let H := h.some
  have hq : IsOpenQuotientMap (Prod.map id (Quotient.mk (orbitRel T X)) :
      unitInterval × X → unitInterval × orbitRel.Quotient T X) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_quotientMk
  let F : unitInterval × orbitRel.Quotient T X → MilnorJoin.Base G := fun z =>
    Quotient.lift (fun x => (Quotient.mk _ (H (z.1, x)) : MilnorJoin.Base G)) (by
      rintro _ x ⟨t, rfl⟩
      exact Quotient.sound ⟨φ t, (H.prop' z.1 t x).symm⟩) z.2
  have hF : Continuous F := hq.isQuotientMap.continuous_iff.mpr
    (continuous_quotient_mk'.comp H.continuous)
  refine ⟨⟨⟨F, hF⟩, fun x => ?_, fun x => ?_⟩⟩
  · induction x using Quotient.inductionOn with | _ x
    exact (congrArg (Quotient.mk _) (H.map_zero_left x)).trans (ha x).symm
  · induction x using Quotient.inductionOn with | _ x
    exact (congrArg (Quotient.mk _) (H.map_one_left x)).trans (hb x).symm

/-! ### The circle -/

section Circle

universe w

/-- If the relative cohomology of a vector bundle and its nonzero vectors vanishes in degree
`n + 1`, the projection of the nonzero vectors is surjective in cohomology in degree `n`. -/
theorem surjective_of_isZero_thomPair {K : Type w} [CommRing K] {F : Type w}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Type w} [TopologicalSpace B] {E : B → Type w}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    (M : ModuleCat.{w} K) {n : ℕ} {S : Type w} [TopologicalSpace S]
    (hz : IsZero ((thomPair F E).singularCohomology (ModuleCat.of K K) K M (n + 1)))
    (a : ContinuousMap.HomotopyEquiv S (zeroSectionCompl F E))
    (q : TopCat.of S ⟶ TopCat.of B) (hq : TopCat.ofHom a.toFun ≫ puncturedProj F E = q) :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
      q n) := by
  subst hq
  have := ModuleCat.subsingleton_of_isZero hz
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((thomPair F E).singularCohomology_exact_subspace (ModuleCat.of K K) K M n (n + 1))
  intro x
  obtain ⟨y, rfl⟩ := (homotopyPullback a M n).surjective x
  obtain ⟨z, hz⟩ := (hex y).1 (Subsingleton.elim _ _)
  refine ⟨TopCat.singularCohomologyMap (zeroSectionHom F E) n z, ?_⟩
  refine (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (TopCat.ofHom a.toFun)
    (puncturedProj F E) n) _).trans ?_
  refine congrArg (homotopyPullback a M n) ?_
  refine (puncturedProj_apply F E M n _).trans ?_
  rw [thomPairProj_zeroSection]
  exact hz

variable {R : Type} [CommRing R] {P : Type} [TopologicalSpace P] [MulAction Circle P]
  [ContinuousSMul Circle P]

/-- The projection of a principal circle bundle is surjective in cohomology in degree zero. -/
theorem surjective_circle_zero (N : CircleNumeration P) :
    Function.Surjective (cohomologyMap (K := R) (TopCat.ofHom (orbitProj Circle P)) 0) := by
  let a := N.sphereHomeomorph.toHomotopyEquiv.trans (N.sphereEquivPunctured 1)
  have hq : TopCat.ofHom a.toFun ≫ puncturedProj ℂ (N.powerLine 1).Fiber =
      TopCat.ofHom (orbitProj Circle P) := by
    refine TopCat.ext fun x => ?_
    refine (thomPairProj_apply ℂ (N.powerLine 1).Fiber _).trans ?_
    exact congrArg Bundle.TotalSpace.proj (coe_gaugeSphereBundleHomotopyEquiv
      (isFiberGauge_norm ContinuousFiberNorm.continuous_norm) (N.toSphere 1 x))
  refine surjective_of_isZero_thomPair (F := ℂ) (E := (N.powerLine 1).Fiber) (ModuleCat.of R R)
    ?_ a _ hq
  exact isZero_singularCohomology_thomPair (F := ℂ) (E := (N.powerLine 1).Fiber) (ModuleCat.of R R)
    (ModuleCat.of R R) (by rw [Complex.finrank_real_complex]; norm_num)

theorem gysin_circle (l : C(P, MilnorJoin Circle)) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)
    (hinj : ∀ y : CohomologyRing R (TopCat.of (orbitRel.Quotient Circle P)),
      y * ringPull R (MilnorJoin.onOrbits l hl) (cohomologyOf 2 (circleChern R)) = 0 → y = 0) :
    Function.Surjective (ringPull R (orbitProj Circle P)) ∧
      ∀ y, ringPull R (orbitProj Circle P) y = 0 →
        ∃ z, z * ringPull R (MilnorJoin.onOrbits l hl) (cohomologyOf 2 (circleChern R)) = y := by
  let N : CircleNumeration P := (CircleNumeration.nonempty ⟨l, hl⟩).some
  let e : CohomologyGroup R (TopCat.of (orbitRel.Quotient Circle P)) 2 :=
    cohomologyMap (TopCat.ofHom (MilnorJoin.onOrbits l hl)) 2 (circleChern R)
  have he : N.IsLineEulerClass 1 e := (isLineEulerClass_circleChern R).pullback N l hl
  have he' : ringPull R (MilnorJoin.onOrbits l hl) (cohomologyOf 2 (circleChern R)) =
      cohomologyOf 2 e := cohomologyRingMap_of _ _ _
  rw [he'] at hinj ⊢
  obtain ⟨⟨ψ, h₁, h₂, h₃⟩, h₄⟩ := he.exists_gysin (M := ModuleCat.of R R)
  have hinj' (p : ℕ) (a : CohomologyGroup R (TopCat.of (orbitRel.Quotient Circle P)) p)
      (ha : cupRight (ModuleCat.of R R) e p (p + 2) rfl a = 0) : a = 0 := by
    rw [cupRight_eq_cohomologyCup] at ha
    have h := hinj (cohomologyOf p a) (by rw [cohomologyOf_mul rfl, ha, map_zero])
    exact DirectSum.of_injective (β := fun n => CohomologyGroup R _ n) p (h.trans (map_zero _).symm)
  constructor
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩
    | of n y =>
      suffices h : ∃ x, cohomologyMap (K := R) (TopCat.ofHom (orbitProj Circle P)) n x = y by
        obtain ⟨x, rfl⟩ := h
        exact ⟨cohomologyOf n x, cohomologyRingMap_of _ _ _⟩
      cases n with
      | zero => exact surjective_circle_zero N y
      | succ p =>
        refine (h₂ (p + 1) p rfl y).mp (hinj' p _ ?_)
        exact (h₃ (p + 1) p rfl).apply_apply_eq_zero y
  · intro y hy
    let J : AddSubgroup (CohomologyRing R (TopCat.of (orbitRel.Quotient Circle P))) :=
      (AddMonoidHom.mulRight (cohomologyOf 2 e)).range
    suffices h : y ∈ J from h
    classical
    rw [← DirectSum.sum_support_of y]
    refine sum_mem fun n _ => ?_
    have hn : cohomologyMap (K := R) (TopCat.ofHom (orbitProj Circle P)) n (y n) = 0 := by
      rw [← cohomologyRingMap_apply]
      exact congrArg (fun z : CohomologyRing R (TopCat.of P) => z n) hy
    rcases lt_or_ge n 2 with h | h
    · rw [h₄ n h (hn.trans (map_zero _).symm), map_zero]
      exact zero_mem J
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' h
      obtain ⟨z, hz⟩ := (h₁ p (p + 2) rfl (y (p + 2))).mp hn
      refine ⟨cohomologyOf p z, ?_⟩
      rw [cupRight_eq_cohomologyCup] at hz
      change cohomologyOf p z * cohomologyOf 2 e = _
      rw [cohomologyOf_mul rfl, hz]
      rfl

end Circle

variable (R : Type) [CommRing R]

theorem ringPull_circleChern {T : Type} [Group T] [TopologicalSpace T] (φ : T →ₜ* Circle) :
    ringPull R (classifyingMap φ) (cohomologyOf 2 (circleChern R)) =
      cohomologyOf 2 (characterChern R φ) := cohomologyRingMap_of _ _ _

/-- The class of the homomorphism `z ↦ zˢ` of the circle. -/
theorem characterChern_powHom (s : ℤ) :
    characterChern R (powHom Circle s) = s • circleChern R := by
  let g : ℤ →+ CohomologyGroup R (TopCat.of (MilnorJoin.Base Circle)) 2 :=
    { toFun := fun s => characterChern R (powHom Circle s)
      map_zero' := (congrArg _ (ContinuousMonoidHom.ext fun z => powHom_zero z)).trans
        (characterChern_one R)
      map_add' := fun a b => (congrArg _ (ContinuousMonoidHom.ext fun z => powHom_add a b z)).trans
        (characterChern_mul R _ _) }
  have h₁ : g 1 = circleChern R :=
    (congrArg _ (ContinuousMonoidHom.ext fun z => powHom_one z)).trans (characterChern_id R)
  have h₂ := map_zsmul g s 1
  rwa [h₁, smul_eq_mul, mul_one] at h₂

/-- **The first Chern class** `c ∈ H²(BS¹; R)` has the properties of a `LineClass`. -/
def circleClass : LineClass ℤ Circle R where
  degree := 2
  degree_ne_zero := two_ne_zero
  cls := circleChern R
  gysin_proj l hl hinj := gysin_circle l hl hinj
  pull_mul φ ψ := by
    rw [ringPull_circleChern, ringPull_circleChern, ringPull_circleChern, characterChern_mul,
      map_add]
  pull_pow s := by
    rw [ringPull_circleChern, characterChern_powHom, map_zsmul, algebraMap_int_eq, eq_intCast,
      Int.cast_smul_eq_zsmul]

/-! ### Double covers -/

section Sign

/-- The action of a group on Milnor's join is free. -/
theorem eq_one_of_smul_milnorJoin {G : Type*} [Group G] {g : G}
    {x : MilnorJoin G} (h : g • x = x) : g = 1 := by
  obtain ⟨n, hn⟩ := x.exists_pos
  have h₁ : ∀ (y : MilnorJoin G) (hy : 0 < y.weight n), y = x → y.label n hy = x.label n hn := by
    rintro _ _ rfl
    rfl
  have h₂ := (MilnorJoin.label_smul g x n hn).symm.trans (h₁ (g • x) hn h)
  exact mul_eq_right.mp h₂

/-- A space with the group `{1, -1}` that has an equivariant map to Milnor's join is a double cover
of its orbit space. -/
theorem isQuotientCoveringMap_of_equivariant {P : Type} [TopologicalSpace P] [MulAction ℤˣ P]
    [ContinuousSMul ℤˣ P] (l : C(P, MilnorJoin ℤˣ)) (hl : ∀ (g : ℤˣ) x, l (g • x) = g • l x) :
    IsQuotientCoveringMap (orbitProj ℤˣ P) ℤˣ where
  toIsQuotientMap := (isOpenQuotientMap_quotientMk (T := P) (Γ := ℤˣ)).isQuotientMap
  continuous_const_smul g := continuous_const_smul g
  apply_eq_iff_mem_orbit := Quotient.eq.trans orbitRel_apply
  disjoint x := by
    have := Lashof.t2_join ℤˣ
    have h : l x ≠ (-1 : ℤˣ) • l x := fun h => by
      have := eq_one_of_smul_milnorJoin h.symm
      exact absurd this (by decide)
    obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation h
    refine ⟨l ⁻¹' (U ∩ ((-1 : ℤˣ) • ·) ⁻¹' V), ((hU.inter (hV.preimage
      (continuous_const_smul _))).preimage l.continuous).mem_nhds ⟨hxU, hxV⟩, fun g => ?_⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, hy'⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · rfl
    · refine absurd rfl (hUV.ne_of_mem (a := l ((-1 : ℤˣ) • y)) hy'.1 ?_)
      rw [hl]
      exact hy.2

/-- The projection of the universal double cover. -/
theorem isQuotientCoveringMap_universal : IsQuotientCoveringMap (orbitProj ℤˣ (MilnorJoin ℤˣ)) ℤˣ :=
  isQuotientCoveringMap_of_equivariant (.id _) fun _ _ => rfl

/-- The class of the universal double cover in `H¹(B{1, -1}; 𝔽₂)`. -/
def universalSign : CohomologyGroup (ZMod 2) (TopCat.of (MilnorJoin.Base ℤˣ)) 1 :=
  w₁ isQuotientCoveringMap_universal

theorem ringPull_onOrbits_universalSign {P : Type} [TopologicalSpace P] [MulAction ℤˣ P]
    [ContinuousSMul ℤˣ P] (l : C(P, MilnorJoin ℤˣ)) (hl : ∀ (g : ℤˣ) x, l (g • x) = g • l x) :
    ringPull (ZMod 2) (MilnorJoin.onOrbits l hl) (cohomologyOf 1 universalSign) =
      cohomologyOf 1 (w₁ (isQuotientCoveringMap_of_equivariant l hl)) :=
  (cohomologyRingMap_of _ _ _).trans (congrArg _ (w₁_natural _ _ l _ (fun _ => rfl) (hl (-1))))

theorem gysin_sign {P : Type} [TopologicalSpace P] [MulAction ℤˣ P]
    [ContinuousSMul ℤˣ P] (l : C(P, MilnorJoin ℤˣ)) (hl : ∀ (g : ℤˣ) x, l (g • x) = g • l x)
    (hinj : ∀ y : CohomologyRing (ZMod 2) (TopCat.of (orbitRel.Quotient ℤˣ P)),
      y * ringPull (ZMod 2) (MilnorJoin.onOrbits l hl) (cohomologyOf 1 universalSign) = 0 → y = 0) :
    Function.Surjective (ringPull (ZMod 2) (orbitProj ℤˣ P)) ∧
      ∀ y, ringPull (ZMod 2) (orbitProj ℤˣ P) y = 0 →
        ∃ z, z * ringPull (ZMod 2) (MilnorJoin.onOrbits l hl) (cohomologyOf 1 universalSign) =
          y := by
  rw [ringPull_onOrbits_universalSign] at hinj ⊢
  let hp := isQuotientCoveringMap_of_equivariant l hl
  constructor
  · intro y
    refine (transferRing_eq_zero_iff hp y).mp (hinj _ ?_)
    exact (cohomologyRing_mul_comm _ _).trans ((cls_w₁_mul_eq_zero_iff hp _).mpr ⟨y, rfl⟩)
  · intro y hy
    obtain ⟨z, hz⟩ := (pullRing_eq_zero_iff hp y).mp hy
    exact ⟨z, (cohomologyRing_mul_comm _ _).trans hz⟩

/-- The multiplication `G × G → G` of the group `{1, -1}`. -/
def signMul : (Fin 2 → ℤˣ) →ₜ* ℤˣ where
  toFun t := t 0 * t 1
  map_one' := rfl
  map_mul' _ _ := mul_mul_mul_comm _ _ _ _
  continuous_toFun := (continuous_apply 0).mul (continuous_apply 1)

/-- A map `EG × EG → EG` over the multiplication of `G = {1, -1}`. -/
def signProduct : C(MilnorJoin ℤˣ × MilnorJoin ℤˣ, MilnorJoin ℤˣ) :=
  ((MilnorJoin.mapHom signMul).comp (piBackward fun _ : Fin 2 => ℤˣ)).comp
    ⟨fun z => ![z.1, z.2], continuous_pi fun i => by
      fin_cases i
      exacts [continuous_fst, continuous_snd]⟩

theorem signProduct_smul (g h : ℤˣ) (x y : MilnorJoin ℤˣ) :
    signProduct (g • x, h • y) = (g * h) • signProduct (x, y) := by
  have h₁ : (![g • x, h • y] : Fin 2 → MilnorJoin ℤˣ) = (![g, h] : Fin 2 → ℤˣ) • ![x, y] := by
    funext i
    fin_cases i <;> rfl
  change MilnorJoin.mapHom signMul (piBackward _ ![g • x, h • y]) = _
  rw [h₁, piBackward_smul, MilnorJoin.mapHom_smul]
  rfl

/-- The map `BG × BG → BG` over the multiplication of `G = {1, -1}`. -/
def signBaseProduct : C(MilnorJoin.Base ℤˣ × MilnorJoin.Base ℤˣ, MilnorJoin.Base ℤˣ) where
  toFun z := Quotient.map₂ (fun x y => signProduct (x, y)) (by
    rintro _ x ⟨g, rfl⟩ _ y ⟨h, rfl⟩
    exact ⟨g * h, (signProduct_smul g h x y).symm⟩) z.1 z.2
  continuous_toFun := by
    have hq : IsOpenQuotientMap (Prod.map (orbitProj ℤˣ (MilnorJoin ℤˣ))
        (orbitProj ℤˣ (MilnorJoin ℤˣ))) :=
      isOpenQuotientMap_quotientMk.prodMap isOpenQuotientMap_quotientMk
    exact hq.isQuotientMap.continuous_iff.mpr
      (continuous_quotient_mk'.comp signProduct.continuous)

/-- The class of the product of two characters with values in `{1, -1}`. -/
theorem universalSign_mul {T : Type} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    (φ ψ : T →ₜ* ℤˣ) :
    ringPull (ZMod 2) (classifyingMap (φ * ψ)) (cohomologyOf 1 universalSign) =
      ringPull (ZMod 2) (classifyingMap φ) (cohomologyOf 1 universalSign) +
        ringPull (ZMod 2) (classifyingMap ψ) (cohomologyOf 1 universalSign) := by
  let k : C(MilnorJoin.Base T, MilnorJoin.Base ℤˣ × MilnorJoin.Base ℤˣ) :=
    (classifyingMap φ).prodMk (classifyingMap ψ)
  have h₁ : (classifyingMap (φ * ψ)).Homotopic (signBaseProduct.comp k) := by
    refine homotopic_of_equivariant (φ * ψ).toMonoidHom (MilnorJoin.mapHom (φ * ψ))
      (signProduct.comp ((MilnorJoin.mapHom φ).prodMk (MilnorJoin.mapHom ψ)))
      (fun t x => MilnorJoin.mapHom_smul _ _ _) (fun t x => ?_) _ _ (fun _ => rfl) fun _ => rfl
    change signProduct (MilnorJoin.mapHom φ (t • x), MilnorJoin.mapHom ψ (t • x)) = _
    rw [MilnorJoin.mapHom_smul, MilnorJoin.mapHom_smul, signProduct_smul]
    rfl
  have h₂ := w₁_product_pullback isQuotientCoveringMap_universal isQuotientCoveringMap_universal
    isQuotientCoveringMap_universal signProduct signBaseProduct (fun _ => rfl)
    (fun x y => by simpa using signProduct_smul (-1) 1 x y)
    (fun x y => by simpa using signProduct_smul 1 (-1) x y)
  have h₃ : ringPull (ZMod 2) signBaseProduct (cohomologyOf 1 universalSign) =
      ringPull (ZMod 2) .fst (cohomologyOf 1 universalSign) +
        ringPull (ZMod 2) .snd (cohomologyOf 1 universalSign) := by
    refine (cohomologyRingMap_of _ _ _).trans ((congrArg (cohomologyOf 1) h₂).trans ?_)
    rw [map_add]
    exact congrArg₂ (· + ·) (cohomologyRingMap_of _ _ _).symm (cohomologyRingMap_of _ _ _).symm
  rw [ringPull_homotopic _ h₁, ringPull_comp, h₃, map_add, ← ringPull_comp, ← ringPull_comp]
  rfl

/-- **The first Stiefel–Whitney class** in `H¹(B{1, -1}; 𝔽₂)` has the properties of a
`LineClass`. -/
def signClass : LineClass (ZMod 2) ℤˣ (ZMod 2) where
  degree := 1
  degree_ne_zero := one_ne_zero
  cls := universalSign
  gysin_proj l hl hinj := gysin_sign l hl hinj
  pull_mul φ ψ := universalSign_mul φ ψ
  pull_pow s := by
    have h₀ : ringPull (ZMod 2) (classifyingMap (1 : ℤˣ →ₜ* ℤˣ)) (cohomologyOf 1 universalSign) =
        0 := by
      have h := universalSign_mul (1 : ℤˣ →ₜ* ℤˣ) 1
      rwa [mul_one, left_eq_add] at h
    obtain rfl | rfl := (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) s
    · have h : powHom ℤˣ (0 : ZMod 2) = 1 := ContinuousMonoidHom.ext fun g => powHom_zero g
      rw [h, h₀, map_zero, zero_smul]
    · have h : powHom ℤˣ (1 : ZMod 2) = .id _ := ContinuousMonoidHom.ext fun g => powHom_one g
      rw [h, classifyingMap_id, ringPull_id, map_one, one_smul]

end Sign

end TopComb.QuasitoricManifolds
