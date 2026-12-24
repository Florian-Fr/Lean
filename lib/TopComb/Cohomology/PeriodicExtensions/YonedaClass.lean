module

public import TopComb.Cohomology.PeriodicExtensions.CocycleClass
public import TopComb.Cohomology.PeriodicExtensions.ExtensionCocycle
public import TopComb.Cohomology.SpherePeriodComplex

/-!
# The Yoneda class of a spherical complex

A bounded complex `K` of projective integral representations with the homology of an oriented
`n`-sphere determines an iterated extension of `ℤ` by `ℤ` of length `n + 1`. Its class in
`Extⁿ⁺¹(ℤ, ℤ)` is the product of the classes of the short exact sequences of cycles and
boundaries. We compare it with the periodicity class of `K` in Tate cohomology: if `P` is a
projective resolution of `ℤ` and `f : P → K` a chain map up to degree `n` over the identity of
`ℤ`, both are represented by the cocycle `Pₙ₊₁ → Pₙ → Zₙ(K) → Hₙ(K) ≅ ℤ`, the periodicity class
exactly and the Yoneda class with the sign `(-1)^(N(N+1)/2)` for `N = n + 1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex Abelian TopComb.SpherePeriod

namespace TopComb.PeriodicExtensions

universe w

variable {G : Type} [Group G] {n : ℕ} {K : ChainComplex (Rep ℤ G) ℕ}

section Extension

variable [HasExt.{w} (Rep.{0} ℤ G)] (h : Oriented K n)

/-- The iterated extension classes of the cycles of `K` by `ℤ`. The product `x.comp y` of
`x : Extᵖ(A, B)` and `y : Ext^q(B, C)` is Mathlib's. -/
def extLift (h : Oriented K n) : (i : ℕ) → 0 < i → i ≤ n →
    Ext (Rep.trivial ℤ G ℤ) (K.cycles i) (i + 1)
  | 0, hi, _ => (Nat.not_lt_zero _ hi).elim
  | 1, _, _ =>
      ((Ext.mk₀ (X := Rep.trivial ℤ G ℤ) h.augmentation.inv).comp
        (homologySequence_exact K 0).extClass
        (zero_add 1)).comp (cycleSequence_exact K (i := 1) (j := 0) rfl).extClass rfl
  | i + 2, _, hi =>
      ((extLift h (i + 1) (by lia) (by lia)).comp
        (Ext.mk₀ (boundaryIso K (i + 1) (h.vanish _ (by lia) (by lia))).inv) (add_zero _)).comp
          (cycleSequence_exact K (i := i + 2) (j := i + 1) rfl).extClass rfl

/-- The class in `Extⁿ⁺¹(ℤ, ℤ)` of the iterated extension given by a spherical complex. -/
def extensionClass : Ext (Rep.trivial ℤ G ℤ) (Rep.trivial ℤ G ℤ) (n + 1) :=
  (extLift h n h.positive le_rfl).comp
    (Ext.mk₀ (Y := Rep.trivial ℤ G ℤ) (K.homologyπ n ≫ h.orientation.hom)) (add_zero _)

end Extension

/-- The composite of a map to `K₀` with the augmentation of a spherical complex. -/
def augment (h : Oriented K n) {A : Rep ℤ G} (g : A ⟶ K.X 0) : A ⟶ Rep.trivial ℤ G ℤ :=
  K.liftCycles g 0 (by simp) (by simp) ≫ K.homologyπ 0 ≫ h.augmentation.hom

/-- A chain map up to degree `n` from a projective resolution of `ℤ` to a spherical complex, over
the identity of `ℤ`. -/
structure PartialMap {G : Type} [Group G] {n : ℕ} {K : ChainComplex (Rep ℤ G) ℕ}
    (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (h : Oriented K n) where
  /-- The components; those above degree `n` play no role. -/
  f : ∀ i, P.complex.X i ⟶ K.X i
  comm : ∀ i < n, f (i + 1) ≫ K.d (i + 1) i = P.complex.d (i + 1) i ≫ f i
  aug : augment h (f 0) = P.π.f 0

namespace PartialMap

variable {P : ProjectiveResolution (Rep.trivial ℤ G ℤ)} {h : Oriented K n} (φ : PartialMap P h)

theorem cocycle (i j : ℕ) (hi : i ≤ n) :
    (P.complex.d (i + 1) i ≫ φ.f i) ≫ K.d i j = 0 := by
  by_cases hij : j + 1 = i
  · subst hij
    rw [Category.assoc, φ.comm j (by lia), P.complex.d_comp_d_assoc, zero_comp]
  · rw [K.shape i j (by simpa using hij), comp_zero]

/-- The cocycle `Pᵢ₊₁ → Pᵢ → Zᵢ(K)`. -/
def cycle (i : ℕ) (hi : i ≤ n) : P.complex.X (i + 1) ⟶ K.cycles i :=
  K.liftCycles (P.complex.d (i + 1) i ≫ φ.f i) _ rfl (φ.cocycle i _ hi)

@[reassoc (attr := simp)]
theorem cycle_i (i : ℕ) (hi : i ≤ n) :
    φ.cycle i hi ≫ K.iCycles i = P.complex.d (i + 1) i ≫ φ.f i :=
  K.liftCycles_i _ _ _ _

@[reassoc (attr := simp)]
theorem d_cycle (i : ℕ) (hi : i ≤ n) :
    P.complex.d (i + 1 + 1) (i + 1) ≫ φ.cycle i hi = 0 := by
  rw [← cancel_mono (K.iCycles i), Category.assoc, cycle_i, P.complex.d_comp_d_assoc, zero_comp,
    zero_comp]

@[reassoc]
theorem cycle_zero : φ.cycle 0 (Nat.zero_le n) =
    P.complex.d 1 0 ≫ K.liftCycles (φ.f 0) 0 (by simp) (by simp) := by
  rw [← cancel_mono (K.iCycles 0), cycle_i, Category.assoc, K.liftCycles_i]

theorem cycle_zero_homologyπ : φ.cycle 0 (Nat.zero_le n) ≫ K.homologyπ 0 = 0 := by
  rw [← cancel_mono h.augmentation.hom, Category.assoc, φ.cycle_zero_assoc, zero_comp]
  exact (congrArg (P.complex.d 1 0 ≫ ·) φ.aug).trans P.complex_d_comp_π_f_zero

/-- The cocycle `P₁ → B₀(K)`. -/
def boundary : P.complex.X 1 ⟶ boundaries K 0 :=
  kernel.lift _ (φ.cycle 0 (Nat.zero_le n)) φ.cycle_zero_homologyπ

theorem boundary_ι : φ.boundary ≫ kernel.ι (K.homologyπ 0) = φ.cycle 0 (Nat.zero_le n) :=
  kernel.lift_ι _ _ _

theorem d_boundary : P.complex.d (1 + 1) 1 ≫ φ.boundary = 0 := by
  rw [← cancel_mono (kernel.ι (K.homologyπ 0)), Category.assoc, boundary_ι, zero_comp]
  exact φ.d_cycle 0 (Nat.zero_le n)

theorem f_one : φ.f 1 ≫ K.toBoundaries 1 0 = φ.boundary := by
  rw [← cancel_mono (kernel.ι (K.homologyπ 0)), boundary_ι, ← cancel_mono (K.iCycles 0), cycle_i]
  simpa using φ.comm 0 h.positive

theorem f_step (i : ℕ) (hi : i + 2 ≤ n) :
    φ.f (i + 2) ≫ K.toBoundaries (i + 2) (i + 1) =
      φ.cycle (i + 1) (by lia) ≫
        (boundaryIso K (i + 1) (h.vanish _ (by lia) (by lia))).inv := by
  rw [Iso.eq_comp_inv, ← cancel_mono (K.iCycles (i + 1)), cycle_i]
  change (φ.f (i + 2) ≫ K.toBoundaries (i + 2) (i + 1) ≫ kernel.ι (K.homologyπ (i + 1))) ≫ _ = _
  simpa using φ.comm (i + 1) hi

/-- The cocycle with values in `ℤ` which represents both classes. -/
def topCocycle : P.complex.X (n + 1) ⟶ Rep.trivial ℤ G ℤ :=
  φ.cycle n le_rfl ≫ K.homologyπ n ≫ h.orientation.hom

theorem d_topCocycle : P.complex.d (n + 1 + 1) (n + 1) ≫ φ.topCocycle = 0 := by
  rw [topCocycle, φ.d_cycle_assoc, zero_comp]

/-- The cocycle `P₀ → H₀(K)`. -/
def ground (φ : PartialMap P h) : P.complex.X 0 ⟶ K.homology 0 :=
  K.liftCycles (φ.f 0) 0 (by simp) (by simp) ≫ K.homologyπ 0

theorem d_ground : P.complex.d (0 + 1) 0 ≫ φ.ground = 0 := by
  rw [ground, ← φ.cycle_zero_assoc, φ.cycle_zero_homologyπ]

theorem augmentation_ground : CategoryStruct.comp (Y := Rep.trivial ℤ G ℤ) (Z := K.homology 0)
    (P.π.f 0) h.augmentation.inv = φ.ground := by
  have hg : φ.ground ≫ h.augmentation.hom = P.π.f 0 := (Category.assoc _ _ _).trans φ.aug
  refine (congrArg (fun t : P.complex.X 0 ⟶ Rep.trivial ℤ G ℤ =>
    CategoryStruct.comp (Z := K.homology 0) t h.augmentation.inv) hg).symm.trans ?_
  exact (Category.assoc _ _ _).trans
    ((congrArg _ h.augmentation.hom_inv_id).trans (Category.comp_id _))

section Extension

variable [HasExt.{w} (Rep.{0} ℤ G)]

private theorem extMk_congr {i j : ℕ} {M : Rep ℤ G} {a b : P.complex.X i ⟶ M} (e : a = b)
    (hj : i + 1 = j) (ha : P.complex.d j i ≫ a = 0) :
    P.extMk a j hj ha = P.extMk b j hj (e ▸ ha) := by
  subst e
  rfl

omit [HasExt.{w} (Rep.{0} ℤ G)] in
theorem d_smul {i : ℕ} {M : Rep ℤ G} {c : P.complex.X i ⟶ M}
    (hc : P.complex.d (i + 1) i ≫ c = 0) (s : ℤˣ) : P.complex.d (i + 1) i ≫ (s • c) = 0 := by
  rw [Units.smul_def, Preadditive.comp_zsmul, hc, smul_zero]

theorem mk₀_augmentation : Ext.mk₀ (X := Rep.trivial ℤ G ℤ) h.augmentation.inv =
    P.extMk φ.ground 1 rfl φ.d_ground := by
  have h1 := P.extMk_comp_mk₀ (Y := Rep.trivial ℤ G ℤ) (P.π.f 0) 1 rfl
    P.complex_d_comp_π_f_zero (Y' := K.homology 0) h.augmentation.inv
  rw [extMk_augmentation, Ext.mk₀_id_comp] at h1
  exact h1.trans (extMk_congr φ.augmentation_ground _ _)

/-- One step of the comparison: a signed cocycle with values in the boundaries `Bᵢ(K)`. -/
private theorem step (i : ℕ) (hi : i + 1 ≤ n) (s : ℤˣ) (b : P.complex.X (i + 1) ⟶ boundaries K i)
    (hb : P.complex.d (i + 1 + 1) (i + 1) ≫ b = 0)
    (hf : φ.f (i + 1) ≫ K.toBoundaries (i + 1) i = b) :
    (P.extMk (s • b) (i + 2) rfl (d_smul hb s)).comp
        (cycleSequence_exact K (i := i + 1) (j := i) rfl).extClass rfl =
      P.extMk ((Int.negOnePow ((i + 2 : ℕ) : ℤ) * s) • φ.cycle (i + 1) hi) (i + 3) rfl
        (d_smul (φ.d_cycle (i + 1) hi) _) := by
  have h1 := extMk_comp_extClass P (cycleSequence_exact K (i := i + 1) (j := i) rfl)
    (n := i + 1) (m := i + 2) rfl (s • b) (s • φ.f (i + 1))
    (by rw [Units.smul_def, Units.smul_def, Preadditive.zsmul_comp]; exact congrArg _ hf)
    (s • φ.cycle (i + 1) hi)
    (by
      rw [Units.smul_def, Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
      exact congrArg _ (φ.cycle_i (i + 1) hi))
    (i + 3) rfl (d_smul hb s) (d_smul (φ.d_cycle (i + 1) hi) s)
  exact h1.trans (extMk_congr (smul_smul _ _ _) _ _)

/-- The iterated extension class of the cycles is represented by `Pᵢ₊₁ → Pᵢ → Zᵢ(K)` up to the
sign `(-1)^((i + 1)(i + 2)/2)`. -/
theorem extLift_eq (i : ℕ) (hi : 0 < i) (hn : i ≤ n) :
    extLift h i hi hn = P.extMk (Int.negOnePow ((i + 2).choose 2 : ℕ) • φ.cycle i hn) (i + 2) rfl
      (d_smul (φ.d_cycle i hn) _) := by
  match i with
  | 0 => lia
  | 1 =>
    have h1 := extMk_comp_extClass P (homologySequence_exact K 0) (n := 0) (m := 1) rfl
      φ.ground (K.liftCycles (φ.f 0) 0 (by simp) (by simp)) rfl φ.boundary
      (φ.boundary_ι.trans φ.cycle_zero) 2 rfl φ.d_ground φ.d_boundary
    rw [extLift, φ.mk₀_augmentation]
    refine (congrArg (fun t => Ext.comp t _ _) h1).trans ?_
    refine (φ.step 0 hn _ φ.boundary φ.d_boundary φ.f_one).trans (extMk_congr ?_ _ _)
    congr 1
  | i + 2 =>
    rw [extLift, extLift_eq (i + 1) (by lia) (by lia), P.extMk_comp_mk₀]
    have hb : P.complex.d (i + 1 + 1 + 1) (i + 1 + 1) ≫ φ.cycle (i + 1) (by lia) ≫
        (boundaryIso K (i + 1) (h.vanish _ (by lia) (by lia))).inv = 0 := by
      rw [φ.d_cycle_assoc, zero_comp]
    have hs : (Int.negOnePow ((i + 1 + 2).choose 2 : ℕ) • φ.cycle (i + 1) (by lia)) ≫
        (boundaryIso K (i + 1) (h.vanish _ (by lia) (by lia))).inv =
        Int.negOnePow ((i + 1 + 2).choose 2 : ℕ) • (φ.cycle (i + 1) (by lia) ≫
          (boundaryIso K (i + 1) (h.vanish _ (by lia) (by lia))).inv) := by
      rw [Units.smul_def, Units.smul_def, Preadditive.zsmul_comp]
    refine (congrArg (fun t => Ext.comp t _ _) (extMk_congr hs _ _)).trans ?_
    refine (φ.step (i + 1) hn _ _ hb (φ.f_step i hn)).trans (extMk_congr ?_ _ _)
    congr 1
    rw [← Int.negOnePow_add, Nat.choose_succ_succ' (i + 3) 1, Nat.choose_one_right]
    push_cast
    ring_nf

/-- The Yoneda class of a spherical complex is `(-1)^(N(N+1)/2)` times the class of the lifted
cocycle, for `N = n + 1`. -/
theorem extensionClass_eq : extensionClass h =
    P.extMk (Int.negOnePow ((n + 1) * (n + 2) / 2 : ℕ) • φ.topCocycle) (n + 2) rfl
      (d_smul φ.d_topCocycle _) := by
  rw [extensionClass, φ.extLift_eq n h.positive le_rfl]
  refine (P.extMk_comp_mk₀ _ _ _ _ (Y' := Rep.trivial ℤ G ℤ) _).trans (extMk_congr ?_ _ _)
  rw [Units.smul_def, Units.smul_def, Preadditive.zsmul_comp, Nat.choose_two_right, mul_comm]
  rfl

end Extension

section Tate

variable [Fintype G]

/-- The iterated connecting maps give the class of `Pᵢ₊₁ → Pᵢ → Zᵢ(K)`, without a sign. -/
theorem lift_eq (i : ℕ) (hi : 0 < i) (hn : i ≤ n) :
    h.lift i hi hn = tateClass P (φ.cycle i hn) (φ.d_cycle i hn) := by
  match i with
  | 0 => lia
  | 1 =>
    have h0 : h.initial = tateClass P (n := 0) φ.ground φ.d_ground := by
      rw [Oriented.initial, ← tateClass_augmentation P P.complex_d_comp_π_f_zero]
      refine (map_tateClass P (n := 0) (M := Rep.trivial ℤ G ℤ) h.augmentation.inv
        (P.π.f 0) P.complex_d_comp_π_f_zero).trans ?_
      congr 1
      exact φ.augmentation_ground
    rw [Oriented.lift, h0]
    have h1 := δ_tateClass P (homologySequence_exact K 0) (n := 0) φ.ground φ.d_ground
      (K.liftCycles (φ.f 0) 0 (by simp) (by simp)) rfl φ.boundary
      (φ.boundary_ι.trans φ.cycle_zero) φ.d_boundary
    have h2 := δ_tateClass P (cycleSequence_exact K (i := 1) (j := 0) rfl) φ.boundary φ.d_boundary
      (φ.f 1) φ.f_one (φ.cycle 1 hn) (φ.cycle_i 1 hn) (φ.d_cycle 1 hn)
    exact (congrArg _ h1).trans h2
  | i + 2 =>
    rw [Oriented.lift, lift_eq (i + 1) (by lia) (by lia)]
    have h1 := map_tateClass P (boundaryIso K (i + 1) (h.vanish _ (by lia) (by lia))).inv
      (φ.cycle (i + 1) (by lia)) (φ.d_cycle (i + 1) (by lia))
    have h2 := δ_tateClass P (cycleSequence_exact K (i := i + 2) (j := i + 1) rfl)
      (φ.cycle (i + 1) (by lia) ≫ (boundaryIso K (i + 1) (h.vanish _ (by lia) (by lia))).inv)
      (by rw [φ.d_cycle_assoc, zero_comp]) (φ.f (i + 2)) (φ.f_step i hn)
      (φ.cycle (i + 2) hn) (φ.cycle_i (i + 2) hn) (φ.d_cycle (i + 2) hn)
    exact (congrArg _ h1).trans h2

/-- The periodicity class of a spherical complex is the class of the lifted cocycle. -/
theorem euler_eq : h.euler = tateClass P φ.topCocycle φ.d_topCocycle := by
  rw [Oriented.euler, φ.lift_eq n h.positive le_rfl]
  have h1 := map_tateClass P (K.homologyπ n) (φ.cycle n le_rfl) (φ.d_cycle n le_rfl)
  have h2 := map_tateClass P h.orientation.hom (φ.cycle n le_rfl ≫ K.homologyπ n)
    (by rw [φ.d_cycle_assoc, zero_comp])
  refine (congrArg _ h1).trans (h2.trans ?_)
  congr 1

end Tate

end PartialMap

/-- One step of the construction of a partial chain map. -/
private theorem exists_next (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (h : Oriented K n)
    (f : ∀ i, P.complex.X i ⟶ K.X i) (m : ℕ) (hm : m < n) (h0 : augment h (f 0) = P.π.f 0)
    (hf : ∀ i < m, f (i + 1) ≫ K.d (i + 1) i = P.complex.d (i + 1) i ≫ f i) :
    ∃ g : P.complex.X (m + 1) ⟶ K.X (m + 1),
      g ≫ K.d (m + 1) m = P.complex.d (m + 1) m ≫ f m := by
  have hc : (P.complex.d (m + 1) m ≫ f m) ≫ K.d m ((ComplexShape.down ℕ).next m) = 0 := by
    by_cases hij : (ComplexShape.down ℕ).next m + 1 = m
    · generalize (ComplexShape.down ℕ).next m = j at hij ⊢
      subst hij
      rw [Category.assoc, hf j (by lia), P.complex.d_comp_d_assoc, zero_comp]
    · rw [K.shape _ _ (by simpa using hij), comp_zero]
  have hz : K.liftCycles (P.complex.d (m + 1) m ≫ f m) _ rfl hc ≫ K.homologyπ m = 0 := by
    cases m with
    | zero =>
      have h1 : K.liftCycles (P.complex.d (0 + 1) 0 ≫ f 0) _ rfl hc =
          P.complex.d (0 + 1) 0 ≫ K.liftCycles (f 0) 0 (by simp) (by simp) := by
        rw [← cancel_mono (K.iCycles 0), Category.assoc, K.liftCycles_i, K.liftCycles_i]
      rw [h1, ← cancel_mono h.augmentation.hom, Category.assoc, Category.assoc, zero_comp]
      exact (congrArg (P.complex.d (0 + 1) 0 ≫ ·) h0).trans P.complex_d_comp_π_f_zero
    | succ m => exact (h.vanish (m + 1) (by lia) (by lia)).eq_of_tgt _ _
  have := P.projective (m + 1)
  have := K.epi_toBoundaries (i := m + 1) (j := m) rfl
  refine ⟨Projective.factorThru (kernel.lift _ _ hz) (K.toBoundaries (m + 1) m), ?_⟩
  have h2 : K.d (m + 1) m =
      K.toBoundaries (m + 1) m ≫ kernel.ι (K.homologyπ m) ≫ K.iCycles m := by simp
  rw [h2, Projective.factorThru_comp_assoc, kernel.lift_ι_assoc, K.liftCycles_i]

/-- A projective resolution of `ℤ` maps to a spherical complex up to its dimension. -/
theorem PartialMap.nonempty (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (h : Oriented K n) :
    Nonempty (PartialMap P h) := by
  suffices H : ∀ m ≤ n, ∃ f : ∀ i, P.complex.X i ⟶ K.X i, augment h (f 0) = P.π.f 0 ∧
      ∀ i < m, f (i + 1) ≫ K.d (i + 1) i = P.complex.d (i + 1) i ≫ f i by
    obtain ⟨f, h0, hf⟩ := H n le_rfl
    exact ⟨⟨f, hf, h0⟩⟩
  intro m
  induction m with
  | zero =>
    intro _
    have := P.projective 0
    let t : P.complex.X 0 ⟶ K.homology 0 :=
      CategoryStruct.comp (Y := Rep.trivial ℤ G ℤ) (P.π.f 0) h.augmentation.inv
    let g := Projective.factorThru t (K.homologyπ 0) ≫ K.iCycles 0
    refine ⟨fun i => if hi : i = 0 then hi ▸ g else 0, ?_, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    have hg : K.liftCycles g 0 (by simp) (by simp) = Projective.factorThru t (K.homologyπ 0) := by
      rw [← cancel_mono (K.iCycles 0), K.liftCycles_i]
    change K.liftCycles g 0 _ _ ≫ K.homologyπ 0 ≫ h.augmentation.hom = _
    rw [hg, Projective.factorThru_comp_assoc]
    exact (Category.assoc _ _ _).trans
      ((congrArg _ h.augmentation.inv_hom_id).trans (Category.comp_id _))
  | succ m ih =>
    intro hm
    obtain ⟨f, h0, hf⟩ := ih (by lia)
    obtain ⟨g, hg⟩ := exists_next P h f m hm h0 hf
    refine ⟨Function.update f (m + 1) g, ?_, fun i hi => ?_⟩
    · rw [Function.update_of_ne (by lia)]
      exact h0
    · rw [Function.update_of_ne (a := i) (by lia)]
      by_cases him : i = m
      · subst him
        rw [Function.update_self, hg]
      · rw [Function.update_of_ne (by lia), hf i (by lia)]

end TopComb.PeriodicExtensions
