module

public import TopComb.IntegralCohomologySpheres.SphereTransgression

/-!
# Uniqueness of the transgression

Let `G` act on a path-connected space `X` whose integral homology vanishes in the degrees strictly
between `0` and `n`, `n > 0`. A homomorphism `Hₙ(X) → ℤ` determines the class in `Hⁿ⁺¹(BG; ℤ)` of a
cocycle `c` which is its transgression in the bundle `EG ×_G X → BG`. In particular the Euler class
of a free action on an oriented integral homology sphere depends only on the action and on the
orientation, and not on the cell structure used for its definition.

* `TopComb.SphereTransgression.cls_eq_zero`: a transgression of zero has the class zero;
* `TopComb.SphereTransgression.cls_unique`: the class of a transgression is determined;
* `TopComb.SphereTransgression.eq_baseEuler_iff`: the Euler class is the only class which is the
  transgression of the negative of the orientation;
* `TopComb.SphereTransgression.baseEuler_eq`: independence of the cell structure.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex TauCeti TopComb.SpherePeriod
  TopComb.PeriodicExtensions TopComb.CochainClasses AlgebraicTopology

namespace TopComb.SphereTransgression

local notation "A" => ModuleCat.of ℤ ℤ

theorem exists_d_eq_of_class_zero {C : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n : ℕ} {z : C.X n}
    (h : IsCycleOfClass C n z 0) : ∃ b : C.X (n + 1), C.d (n + 1) n b = z := by
  obtain ⟨y, rfl, hy⟩ := h
  have hex : (ShortComplex.mk (C.toCycles (n + 1) n) (C.homologyπ n) (by simp)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (C.homologyIsCokernel (n + 1) n (by simp))
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex y hy
  exact ⟨b, (ConcreteCategory.congr_hom (C.toCycles_i (n + 1) n) b).symm.trans
    (congrArg (C.iCycles n) hb)⟩

section

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

omit [MulAction G X] [ContinuousConstSMul G X] in
/-- A cycle of `EG × X` with zero projection to `X` is a boundary. -/
theorem exists_boundary {n : ℕ}
    {a : ((singularChains ℤ).obj (TopCat.of (universalGSpace G × X))).X n}
    (ha : ∀ j, ((singularChains ℤ).obj (TopCat.of (universalGSpace G × X))).d n j a = 0)
    (hs : ((singularChains ℤ).map (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ :
      TopCat.of (universalGSpace G × X) ⟶ TopCat.of X)).f n a = 0) :
    ∃ b, ((singularChains ℤ).obj (TopCat.of (universalGSpace G × X))).d (n + 1) n b = a := by
  obtain ⟨y, hy⟩ := exists_isCycleOfClass ha
  let q : TopCat.of (universalGSpace G × X) ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  let e := (Homeomorph.prodComm (universalGSpace G) X).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible X (universalGSpace G))
  have hq : (e.singularHomologyIso A n).hom = homologyMap ((singularChains ℤ).map q) n := by
    have he : e.toFun = ⟨Prod.snd, continuous_snd⟩ := ContinuousMap.ext fun x ↦
      congrFun (ContinuousMap.HomotopyEquiv.coe_prodContractible (X := X)
        (Y := universalGSpace G)) (x.2, x.1)
    rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom, he]
    rfl
  have : IsIso (homologyMap ((singularChains ℤ).map q) n) :=
    hq ▸ (e.singularHomologyIso A n).isIso_hom
  have hy₀ : homologyMap ((singularChains ℤ).map q) n y = 0 := by
    refine (hy.map ((singularChains ℤ).map q)).unique ?_
    rw [show ((singularChains ℤ).map q).f n a = 0 from hs]
    exact .zero
  have : y = 0 := (ModuleCat.mono_iff_injective (homologyMap ((singularChains ℤ).map q) n)).1
    inferInstance (hy₀.trans (map_zero _).symm)
  exact exists_d_eq_of_class_zero (this ▸ hy)

variable {n : ℕ} {o : ((singularChains ℤ).obj (TopCat.of X)).homology n → ℤ}
    {Φ : ((singularChains ℤ).obj (TopCat.of (borelSpace G X))).X n ⟶ A}
    {c : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).X (n + 1) ⟶ A}

/-- The value of a transgression on the image of a cycle of `EG × X`. -/
theorem Transgresses.value (h : Transgresses o Φ c)
    {a : ((singularChains ℤ).obj (TopCat.of (universalGSpace G × X))).X n}
    (ha : ∀ j, ((singularChains ℤ).obj (TopCat.of (universalGSpace G × X))).d n j a = 0)
    {v : ((singularChains ℤ).obj (TopCat.of (universalGSpace G))).X (n + 1)}
    (hv : ((singularChains ℤ).obj (TopCat.of (universalGSpace G))).d (n + 1) n v =
      ((singularChains ℤ).map (first X)).f n a)
    {x : ((singularChains ℤ).obj (TopCat.of X)).homology n}
    (hx : IsCycleOfClass ((singularChains ℤ).obj (TopCat.of X)) n
      (((singularChains ℤ).map (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ :
        TopCat.of (universalGSpace G × X) ⟶ TopCat.of X)).f n a) x) :
    Φ (((singularChains ℤ).map (total G X)).f n a) =
      o x + c (((singularChains ℤ).map (proj G)).f (n + 1) v) := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (universalGSpace G))
  let q : TopCat.of (universalGSpace G × X) ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  let z := ((singularChains ℤ).map q).f n a
  let t := ((singularChains ℤ).map (slice X e)).f n z
  have hd (j : ℕ) : ((singularChains ℤ).obj (TopCat.of (universalGSpace G × X))).d n j (a - t) =
      0 := by
    refine (map_sub _ _ _).trans ((congrArg₂ _ (ha j) ?_).trans (sub_zero _))
    refine (ConcreteCategory.congr_hom (((singularChains ℤ).map (slice X e)).comm n j) z).trans ?_
    exact (congrArg (((singularChains ℤ).map (slice X e)).f j) (hx.d_eq_zero j)).trans (map_zero _)
  have hs : ((singularChains ℤ).map q).f n (a - t) = 0 := by
    refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
    exact ((secondProjection_apply n t).symm.trans (second_slice e n z)).symm
  obtain ⟨b, hb⟩ := exists_boundary hd hs
  have hb₁ : ((singularChains ℤ).map (first X)).f n t =
      ((singularChains ℤ).map (const X e)).f n z :=
    (map_comp_apply (slice X e) (first X) n z).symm
  have hv' : ((singularChains ℤ).obj (TopCat.of (universalGSpace G))).d (n + 1) n
      (v - ((singularChains ℤ).map (first X)).f (n + 1) b) =
        ((singularChains ℤ).map (const X e)).f n z := by
    refine (map_sub _ _ _).trans ?_
    rw [hv, map_d_apply, hb, map_sub, sub_sub_cancel]
    exact hb₁
  have h₁ := h.fibre e z x _ hx hv'
  have h₂ : Φ (((singularChains ℤ).map (total G X)).f n (a - t)) =
      c (((singularChains ℤ).map (proj G)).f (n + 1)
        (((singularChains ℤ).map (first X)).f (n + 1) b)) := by
    rw [← hb, ← map_d_apply, ← map_comp_apply, ← total_base, map_comp_apply]
    exact ConcreteCategory.congr_hom h.d _
  have h₃ : Φ (((singularChains ℤ).map (total G X)).f n t) =
      o x + c (((singularChains ℤ).map (proj G)).f (n + 1)
        (v - ((singularChains ℤ).map (first X)).f (n + 1) b)) :=
    (congrArg Φ (map_comp_apply _ _ _ _)).symm.trans h₁
  rw [map_sub, map_sub] at h₂ h₃
  linear_combination h₂ + h₃

theorem first_augmentation (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] :
    (firstProjection G X).f 0 ≫ (chainResolution G).π.f 0 =
      (singularChainsRepAugmentation ℤ (TopCat.of (universalGSpace G × X)) G).f 0 :=
  singularChainsRepResMap_f_zero_comp_augmentation ℤ
    (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) (φ := MonoidHom.id G) (fun _ _ => rfl)

theorem augmentation_exact (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [PathConnectedSpace X] :
    ∃ h : (singularChainsRep ℤ (TopCat.of (universalGSpace G × X)) G).d 1 0 ≫
        (firstProjection G X).f 0 ≫ (chainResolution G).π.f 0 = 0,
      (ShortComplex.mk _ _ h).Exact ∧
        Epi ((firstProjection G X).f 0 ≫ (chainResolution G).π.f 0) := by
  have h := Volovikov.quasiIsoAt_zero_augmentation ℤ G (TopCat.of (universalGSpace G × X))
  rw [ChainComplex.quasiIsoAt₀_iff,
    ShortComplex.quasiIso_iff_of_zeros' _ (by simp) rfl rfl] at h
  rw [first_augmentation]
  exact ⟨_, h.1, h.2⟩

theorem comp_eq_of_transgresses (h : Transgresses (fun _ ↦ 0) Φ c)
    {θ : (singularChainsRep ℤ (TopCat.of (universalGSpace G × X)) G).X n ⟶ Rep.trivial ℤ G ℤ}
    (hθ : ∀ s, θ.hom s = Φ (((singularChains ℤ).map (total G X)).f n s))
    {c' : (singularChainsRep ℤ (TopCat.of (universalGSpace G)) G).X (n + 1) ⟶ Rep.trivial ℤ G ℤ}
    (hc' : ∀ s, c'.hom s = c (((singularChains ℤ).map (proj G)).f (n + 1) s)) {T : Rep ℤ G}
    (z : T ⟶ (singularChainsRep ℤ (TopCat.of (universalGSpace G × X)) G).X n)
    (v : T ⟶ (singularChainsRep ℤ (TopCat.of (universalGSpace G)) G).X (n + 1))
    (hz : z ≫ (singularChainsRep ℤ (TopCat.of (universalGSpace G × X)) G).d n (n - 1) = 0)
    (hv : v ≫ (singularChainsRep ℤ (TopCat.of (universalGSpace G)) G).d (n + 1) n =
      z ≫ (firstProjection G X).f n) : z ≫ θ = v ≫ c' := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun s ↦ ?_))
  have ha (j : ℕ) : ((singularChains ℤ).obj (TopCat.of (universalGSpace G × X))).d n j
      (z.hom s) = 0 := by
    rcases eq_or_ne (j + 1) n with rfl | hj
    · exact (rep_d_apply (G := G) _ j _).symm.trans (congrArg (fun g ↦ g.hom s) hz)
    · rw [((singularChains ℤ).obj _).shape _ _ hj]
      rfl
  let q : TopCat.of (universalGSpace G × X) ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  obtain ⟨x, hx⟩ := exists_isCycleOfClass (K := (singularChains ℤ).obj (TopCat.of X))
    (z := ((singularChains ℤ).map q).f n (z.hom s)) fun j ↦
      (ConcreteCategory.congr_hom (((singularChains ℤ).map q).comm n j) _).trans
        ((congrArg (((singularChains ℤ).map q).f j) (ha j)).trans (map_zero _))
  have hv' : ((singularChains ℤ).obj (TopCat.of (universalGSpace G))).d (n + 1) n (v.hom s) =
      ((singularChains ℤ).map (first X)).f n (z.hom s) := by
    refine (rep_d_apply (G := G) _ n _).symm.trans ((congrArg (fun g ↦ g.hom s) hv).trans ?_)
    exact firstProjection_apply _ _
  have h₂ := h.value ha hv' hx
  exact (hθ _).trans (h₂.trans ((zero_add _).trans (hc' _).symm))

/-- **Uniqueness of the transgression.** A transgression of the zero homomorphism has the class
zero. -/
theorem cls_eq_zero [PathConnectedSpace X] (hn : 0 < n)
    (hX : ∀ i, 0 < i → i < n → IsZero (((singularChains ℤ).obj (TopCat.of X)).homology i))
    (h : Transgresses (fun _ ↦ 0) Φ c)
    (hc : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).d (n + 2) (n + 1) ≫ c = 0) :
    cls c hc = 0 := by
  have hq := isQuotientCoveringMap_borelMk G X
  have hb := isQuotientCoveringMap_classifyingSpaceProj G
  let P := chainResolution G
  let p : singularChainsRep ℤ (TopCat.of (universalGSpace G × X)) G ⟶ P.complex :=
    firstProjection G X
  obtain ⟨θ, hθ⟩ := exists_pullback (E := TopCat.of (universalGSpace G × X)) (p := total G X) hq Φ
  obtain ⟨c', hc'⟩ := exists_pullback (E := TopCat.of (universalGSpace G)) (p := proj G) hb c
  obtain ⟨h₀, h₁, hε⟩ := augmentation_exact G X
  have : Epi (p.f 0 ≫ P.π.f 0) := hε
  have hD : PartialHomotopies.ExactBelow (singularChainsRep ℤ (TopCat.of (universalGSpace G × X)) G)
      (p.f 0 ≫ P.π.f 0) n :=
    ⟨h₀, fun _ ↦ h₁, fun i hi ↦ (exactAt_iff' _ (i + 2) (i + 1) i (by simp) (by simp)).1
      (Volovikov.exactAt_product_of_isZero ℤ G (universalGSpace G) X (i + 1)
        (hX (i + 1) (Nat.succ_pos i) hi))⟩
  have hP : PartialHomotopies.ExactBelow P.complex (P.π.f 0) (n + 1) :=
    ⟨P.complex_d_comp_π_f_zero, fun _ ↦ P.exact₀, fun i _ ↦ P.exact_succ i⟩
  obtain ⟨β, hβ⟩ := ComplexTransgression.exists_coboundary p hD hP hn c' θ fun z v hz hv ↦
    comp_eq_of_transgresses h hθ hc' z v hz hv
  obtain ⟨g, hg⟩ := exists_descend (E := TopCat.of (universalGSpace G)) (p := proj G) hb β
  refine (cls_eq_zero_iff c hc).2 ⟨g, ?_⟩
  refine cochain_ext (E := TopCat.of (universalGSpace G)) (p := proj G) hb fun s ↦ ?_
  refine (congrArg g (map_d_apply (proj G) n s)).trans ((hg _).trans ?_)
  refine (congrArg β.hom (rep_d_apply (G := G) _ n s).symm).trans ?_
  exact (congrArg (fun g ↦ g.hom s) hβ).trans (hc' s)

/-- **The class of a transgression is determined.** -/
theorem cls_unique [PathConnectedSpace X] (hn : 0 < n)
    (hX : ∀ i, 0 < i → i < n → IsZero (((singularChains ℤ).obj (TopCat.of X)).homology i))
    (h : Transgresses o Φ c) {Φ' : ((singularChains ℤ).obj (TopCat.of (borelSpace G X))).X n ⟶ A}
    {c' : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).X (n + 1) ⟶ A}
    (h' : Transgresses o Φ' c')
    (hc : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).d (n + 2) (n + 1) ≫ c = 0)
    (hc' : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).d (n + 2) (n + 1) ≫ c' = 0) :
    cls c hc = cls c' hc' := by
  have hs : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).d (n + 2) (n + 1) ≫
      (c - c') = 0 := by
    rw [Preadditive.comp_sub, hc, hc', sub_zero]
  have h₀ : Transgresses (fun _ ↦ 0) (Φ - Φ') (c - c') :=
    ⟨by rw [Preadditive.comp_sub, Preadditive.comp_sub, h.d, h'.d], fun e z x v hz hv ↦ by
      have h₁ := h.fibre e z x v hz hv
      have h₂ := h'.fibre e z x v hz hv
      refine (congrArg₂ (fun s t : ℤ ↦ s - t) h₁ h₂).trans ?_
      refine (add_sub_add_left_eq_sub _ _ _).trans (zero_add _).symm⟩
  have h₁ := cls_eq_zero hn hX h₀ hs
  have h₂ := cls_add (c - c') c' hs hc' (by rwa [sub_add_cancel])
  rw [h₁, zero_add] at h₂
  exact (cls_congr hc (sub_add_cancel c c').symm).trans h₂

end

section Euler

variable {G X : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  (K : GCWComplex G (Set.univ : Set X)) (hfree : ∀ x : X, MulAction.stabilizer G x = ⊥)
  (hbounded : ∃ m : ℕ, ∀ i > m, IsEmpty (K.cell i)) {n : ℕ} (h : Sphere G X n)

/-- **Characterization of the Euler class.** The Euler class of a free action on an oriented
integral homology sphere is the only class in `Hⁿ⁺¹(BG; ℤ)` which is the transgression of the
negative of the orientation in the bundle `EG ×_G X → BG`. -/
theorem eq_baseEuler_iff (u : Coh (TopCat.of (classifyingSpace G)) (n + 1)) :
    u = baseEuler K hfree hbounded h ↔
      ∃ (Φ : ((singularChains ℤ).obj (TopCat.of (borelSpace G X))).X n ⟶ A)
        (c : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).X (n + 1) ⟶ A)
        (hc : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).d (n + 2) (n + 1) ≫ c = 0),
        cls c hc = u ∧ Transgresses (fun x ↦ -h.generator x) Φ c := by
  have := h.connected
  constructor
  · rintro rfl
    exact exists_cochains K hfree hbounded h
  · rintro ⟨Φ, c, hc, rfl, hΦ⟩
    obtain ⟨Φ', c', hc', h₁, hΦ'⟩ := exists_cochains K hfree hbounded h
    rw [← h₁]
    exact cls_unique h.positive (fun i hi hin ↦ 
      (underlying G).map_isZero (h.vanish i hi.ne' hin.ne)) hΦ hΦ' hc hc'

/-- **The Euler class does not depend on the cell structure.** -/
theorem baseEuler_eq (K' : GCWComplex G (Set.univ : Set X))
    (hbounded' : ∃ m : ℕ, ∀ i > m, IsEmpty (K'.cell i)) :
    baseEuler K hfree hbounded h = baseEuler K' hfree hbounded' h :=
  (eq_baseEuler_iff K' hfree hbounded' h _).2 ((eq_baseEuler_iff K hfree hbounded h _).1 rfl)

end Euler

end TopComb.SphereTransgression
