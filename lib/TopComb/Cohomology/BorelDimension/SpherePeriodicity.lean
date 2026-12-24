module

public import TopComb.Cohomology.BorelDimension.RelativeEuler
public import TopComb.Volovikov.FieldAcyclic

/-!
# Change of groups for Thom classes, and periodicity

Let `t ∈ H^d_G(CX, X; k)` be a Thom class.

* Along a homomorphism `φ : C → G` the class `t` restricts to a Thom class for the action of `C`,
  and its Euler class is the image of the Euler class of `t` under `Bφ`.
* If `H^m_G(X; k) = 0` for `m ≥ d` and the Euler class `e` of `t` is not zero, then `a ↦ a ⌣ e` is
  an isomorphism `H^i(BG; k) → H^{i+d}(BG; k)` for all `i ≥ 0`. This applies to groups that act
  freely on a sphere of dimension `d - 1`.

* `TopComb.BorelDimension.isThomClass_of_fibre`, `TopComb.BorelDimension.isThomClass_change`,
  `TopComb.BorelDimension.euler_change`;
* `TopComb.BorelDimension.bijective_mul_euler`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set TopCat Topology TauCeti AlgebraicTopology

namespace TopComb.BorelDimension

variable {G : Type} [Group G] {k : Type} [Field k]

local notation "kk" => ModuleCat.of k k

/-- A class whose restriction to a fibre is a generator is a Thom class. -/
theorem isThomClass_of_fibre {F : Type} [TopologicalSpace F] [MulAction G F]
    [ContinuousConstSMul G F] (A : SubMulAction G F) {r : ℕ}
    {u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology kk k kk r}
    (hu : IsGenerator (k := k) u) {t : (borelPair A).singularCohomology kk k kk r}
    (e : universalGSpace G)
    (ht : TopPair.singularCohomologyMap (borelPairFiberInclAt A e) r t = u) : IsThomClass A t := by
  have hb (m : ℕ) := bijective_pairLerayHirsch_borelBaseProj A (oneClass t)
    (universalGSpaceBasepoint G) (fun p ↦ by
      rw [show (fun i ↦ TopPair.singularCohomologyMap (borelPairFiberInclAt A
        (universalGSpaceBasepoint G)) p (oneClass t p i)) = oneClass u p from funext fun i ↦ by
          rw [singularCohomologyMap_oneClass,
            singularCohomologyMap_borelPairFiberInclAt_eq A _ e, ht]]
      exact hu p) m
  refine ⟨fun q m h ↦ bijective_pullbackCup_of_oneClass _ t q m h (hb m), fun m hm ↦ ?_⟩
  have : IsEmpty (LHIndex (fun p ↦ PLift (p = r)) m) :=
    ⟨fun ⟨⟨⟨p, q⟩, h⟩, ⟨h'⟩⟩ ↦ by simp only at h h'; omega⟩
  exact (hb m).2.subsingleton

/-! ### Change of groups -/

section Change

variable {C : Type} [Group C] {X : Type} [TopologicalSpace X] [MulAction G X] [MulAction C X]
  [ContinuousConstSMul G X] [ContinuousConstSMul C X] (φ : C →* G)
  (hφ : ∀ (c : C) (x : X), c • x = φ c • x) {d : ℕ}

include hφ in
omit [TopologicalSpace X] [ContinuousConstSMul G X] [ContinuousConstSMul C X] in
theorem cone_smul (c : C) (z : Cone X) : c • z = φ c • z :=
  MilnorJoinPair.ext' rfl (fun h _ ↦ hφ c (z.fst h)) fun _ _ ↦ rfl

include hφ in
omit [TopologicalSpace X] [ContinuousConstSMul G X] [ContinuousConstSMul C X] in
theorem coneBase_smul (c : C) (z : coneBase C X) :
    (⟨(c • z).1, (c • z).2⟩ : coneBase G X) = φ c • (⟨z.1, z.2⟩ : coneBase G X) :=
  Subtype.ext (cone_smul φ hφ c z.1)

/-- The map of pairs `((CX)_C, X_C) → ((CX)_G, X_G)`. -/
def changePairMap : conePairBorel C X ⟶ conePairBorel G X :=
  TopPair.ofHom (X := conePairBorel C X) (Y := conePairBorel G X)
    (ofHom (borelChangeMap φ (cone_smul φ hφ)))
    (ofHom (borelChangeOfGroup φ (⟨fun z ↦ ⟨z.1, z.2⟩, by fun_prop⟩ :
      C(coneBase C X, coneBase G X)) (coneBase_smul φ hφ))) (TopCat.ext fun z ↦ by
        obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
        have h₁ : borelChangeMap φ (cone_smul φ hφ)
            (borelMap (Volovikov.subMulActionIncl (coneBase C X)) (borelMk C e w)) =
            borelMk G (φ.universalGSpaceMap e) w.1 := by
          rw [borelMap_mk, borelChangeMap_mk]; rfl
        exact Eq.trans (borelMap_mk _ _ _) h₁.symm)

theorem changePairMap_proj : TopPair.Hom.fst (changePairMap φ hφ) ≫ borelProjHom G (Cone X) =
    borelProjHom C (Cone X) ≫ ofHom φ.classifyingSpaceMap := by
  have h := borelBaseProj_comp_borelChangeMap φ (cone_smul φ hφ)
  exact TopCat.ext fun z ↦ congrArg (fun f ↦ f z) h

/-- **The Euler class under a change of groups.** -/
theorem euler_change (t : Rel G X k d) :
    euler (TopPair.singularCohomologyMap (changePairMap φ hφ) d t) =
      TopCat.singularCohomologyMap (ofHom φ.classifyingSpaceMap) d (euler t) := by
  have h1 : (conePairBorel C X).singularCohomologyπ kk k kk d
      (TopPair.singularCohomologyMap (changePairMap φ hφ) d t) =
      TopCat.singularCohomologyMap (borelProjHom C (Cone X)) d
        (TopCat.singularCohomologyMap (ofHom φ.classifyingSpaceMap) d (euler t)) := by
    refine (ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality (R := kk) (k := k)
      (M := kk) (changePairMap φ hφ) d) t).symm.trans ?_
    refine (congrArg (TopCat.singularCohomologyMap (TopPair.Hom.fst (changePairMap φ hφ)) d)
      (map_proj_apexSection kk d ((conePairBorel G X).singularCohomologyπ kk k kk d t))).symm.trans
        ?_
    refine (map_comp_apply _ _ _ _).symm.trans ?_
    exact (congrArg (fun f ↦ TopCat.singularCohomologyMap f d (euler t))
      (changePairMap_proj φ hφ)).trans (map_comp_apply _ _ _ _)
  exact (congrArg (TopCat.singularCohomologyMap (apexSection C X) d) h1).trans
    (map_apexSection_proj kk d _)

/-- **Thom classes restrict to Thom classes** under a change of groups. -/
theorem isThomClass_change {t : Rel G X k d}
    {u : (conePairTop G X).singularCohomology kk k kk d} (hu : IsGenerator (k := k) u)
    (ht : ∀ e : universalGSpace G,
      TopPair.singularCohomologyMap (borelPairFiberInclAt (coneBase G X) e) d t = u) :
    IsThomClass (coneBase C X) (TopPair.singularCohomologyMap (changePairMap φ hφ) d t) := by
  let e := universalGSpaceBasepoint C
  have h : borelPairFiberInclAt (coneBase C X) e ≫ changePairMap φ hφ =
      borelPairFiberInclAt (coneBase G X) (φ.universalGSpaceMap e) :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ rfl)
  refine isThomClass_of_fibre (coneBase C X) (u := u) hu e ?_
  refine (TopPair.singularCohomologyMap_comp_apply _ _ _ _).symm.trans ?_
  exact (congrArg (fun f ↦ TopPair.singularCohomologyMap f d t) h).trans (ht _)

end Change

/-! ### Periodicity -/

section Periodicity

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] {d : ℕ}
  {t : Rel G X k d} (ht : IsThomClass (coneBase G X) t)

include ht in
/-- If `H^{i+d}_G(X) = 0`, every class of `H^{i+d}(BG)` is a multiple of the Euler class. -/
theorem surjective_mul_euler {i m : ℕ} (h : i + d = m)
    (hv : Subsingleton (borelCohomology G X kk k kk m)) :
    Function.Surjective fun a : Base G k i ↦ mul h a (euler t) := by
  intro b
  obtain ⟨w, rfl⟩ := (pullback_eq_zero_iff (X := X) b).1 (Subsingleton.elim _ _)
  obtain ⟨a, rfl⟩ := (ht.bijective i m h).2 w
  exact ⟨a, (euler_act h a t).symm⟩

include ht in
theorem injective_mul_euler {i m : ℕ} (h : i + d = m + 1)
    (hv : Subsingleton (borelCohomology G X kk k kk m)) {a : Base G k i}
    (ha : mul h a (euler t) = 0) : a = 0 := by
  obtain ⟨x, hx⟩ := exists_connecting_of_euler ((euler_act h a t).trans ha)
  refine act_injective ht h (Eq.trans ?_ (act_zero h t).symm)
  rw [← hx, Subsingleton.elim x 0, map_zero]

theorem exists_smul_unit (a : Base G k 0) :
    ∃ c : k, a = c • (of (classifyingSpace G)).singularCohomologyZeroOne (k := k) := by
  have h1 := (TopComb.Volovikov.pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one k
    (of (classifyingSpace G))).1 inferInstance
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _
    (Volovikov.singularCohomologyZeroOne_ne_zero (F := k) (X := of (classifyingSpace G))
      (classifyingSpaceBasepoint G))).1 h1 a
  exact ⟨c, hc.symm⟩

include ht in
/-- **Periodicity of the cohomology of `BG`** for a group that acts on `X` with `H^m_G(X) = 0` for
`m ≥ d`, for example freely on a sphere of dimension `d - 1`. -/
theorem bijective_mul_euler (hd : 0 < d)
    (hv : ∀ m, d ≤ m → Subsingleton (borelCohomology G X kk k kk m)) (he : euler t ≠ 0) {i m : ℕ}
    (h : i + d = m) : Function.Bijective fun a : Base G k i ↦ mul h a (euler t) := by
  refine ⟨fun a b hab ↦ ?_, surjective_mul_euler ht h (hv m (by omega))⟩
  have hab' : mul h (a - b) (euler t) = 0 := by
    have h1 : mul h (a - b) (euler t) = mul h a (euler t) - mul h b (euler t) :=
      LinearMap.congr_fun (map_sub ((of (classifyingSpace G)).singularCup k (λ_ kk).inv (λ_ kk).hom
        i d m h) a b) (euler t)
    exact h1.trans (sub_eq_zero.2 hab)
  rw [← sub_eq_zero]
  generalize a - b = c at hab'
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · obtain rfl : m = d := by omega
    obtain ⟨s, rfl⟩ := exists_smul_unit c
    have h1 : mul h (s • (of (classifyingSpace G)).singularCohomologyZeroOne (k := k)) (euler t) =
        s • euler t := (LinearMap.congr_fun (map_smul ((of (classifyingSpace G)).singularCup k
          (λ_ kk).inv (λ_ kk).hom 0 m m h) s _) (euler t)).trans
            (congrArg (s • ·) ((of (classifyingSpace G)).singularCup_singularCohomologyZeroOne_left
              h (euler t)))
    rw [(smul_eq_zero.1 (h1.symm.trans hab')).resolve_right he, zero_smul]
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact injective_mul_euler ht h (hv m (by omega)) hab'

end Periodicity

end TopComb.BorelDimension
