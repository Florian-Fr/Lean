module

public import TopComb.SerreCollapse.RestrictionTower

/-!
# The column `p = 0` of the spectral sequence of a tower of restrictions

Let `L → L j`, `j ∈ ℤ`, be a tower of restrictions (`TopComb.RestrictionTower`) with `L (-1) = 0`
and let `E_r^{p,q}` be its spectral sequence.

* `TopComb.RestrictionTower.exists_secondPageEquiv`: `E₂^{0,n}` is the image of
  `Hⁿ(L 1) → Hⁿ(L 0)`.
* `TopComb.RestrictionTower.columnDegenerates_zero_of_lifts`: if every class of `Hⁿ(L 1)` has the
  same restriction to `L 0` as a class of `Hⁿ(L)`, then `E₂^{0,*}` consists of permanent cocycles.

The ring of coefficients is arbitrary. The converse of the second statement is
`TopComb.RestrictionTower.exists_lift_of_degenerates`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComposableArrows

universe v

namespace TopComb

variable {R : Type*} [Ring R]

theorem RepresentsClass.smul {A B : CochainComplex (ModuleCat.{v} R) ℤ} {i : A ⟶ B} {n : ℤ}
    (r : R) {x : B.X n} {ξ : (cokernel i).homology n} (hx : RepresentsClass i n x ξ) :
    RepresentsClass i n (r • x) (r • ξ) := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨r • z, by rw [map_smul, map_smul, hz], map_smul _ _ _⟩

/-- An element of `Hⁿ(f₁ ≫ f₂)` goes to zero in the object `Eⁿ(f₁, f₂, f₃)` of a spectral object if
and only if it differs by an element of `Hⁿ(f₁)` from an element which goes to zero in
`Hⁿ(f₁ ≫ f₂ ≫ f₃)`. -/
theorem spectralObject_toCycles_πE_eq_zero_iff {ι : Type*} [Category* ι]
    (X : Abelian.SpectralObject (ModuleCat.{v} R) ι) {i₀ i₁ i₂ i₃ : ι} (f₁ : i₀ ⟶ i₁)
    (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃) (n₀ n₁ n₂ : ℤ) (h₁ : n₀ + 1 = n₁) (h₂ : n₁ + 1 = n₂)
    (η : (X.H n₁).obj (mk₁ (f₁ ≫ f₂))) :
    (X.toCycles f₁ f₂ _ rfl n₁ ≫ X.πE f₁ f₂ f₃ n₀ n₁ n₂ h₁ h₂) η = 0 ↔
      ∃ b, (X.H n₁).map (twoδ₂Toδ₁ (f₁ ≫ f₂) f₃ _ rfl)
        (η - (X.H n₁).map (twoδ₂Toδ₁ f₁ f₂ _ rfl) b) = 0 := by
  have hS := (ShortComplex.moduleCat_exact_iff _).1
    (X.cokernelSequenceE_exact f₁ f₂ f₃ _ rfl n₀ n₁ n₂ h₁ h₂)
  have hz := fun y ↦ ConcreteCategory.congr_hom
    (X.cokernelSequenceE f₁ f₂ f₃ _ rfl n₀ n₁ n₂ h₁ h₂).zero y
  have hE := (ShortComplex.moduleCat_exact_iff _).1 (X.exact₁ (f₁ ≫ f₂) f₃ _ rfl n₀ n₁ h₁)
  have hzE := fun c ↦ ConcreteCategory.congr_hom (X.zero₁ (f₁ ≫ f₂) f₃ _ rfl n₀ n₁ h₁) c
  dsimp only [Abelian.SpectralObject.cokernelSequenceE] at hS hz
  dsimp only [Abelian.SpectralObject.sc₁] at hE
  constructor
  · intro h
    obtain ⟨y, hy⟩ := hS η h
    refine ⟨(biprod.fst : (X.H n₁).obj (mk₁ f₁) ⊞ (X.H n₀).obj (mk₁ f₃) ⟶ _) y, ?_⟩
    have h₃ : biprod.desc ((X.H n₁).map (twoδ₂Toδ₁ f₁ f₂ (f₁ ≫ f₂) rfl))
        (X.δ (f₁ ≫ f₂) f₃ n₀ n₁ h₁) = biprod.fst ≫ (X.H n₁).map (twoδ₂Toδ₁ f₁ f₂ _ rfl) +
          biprod.snd ≫ X.δ (f₁ ≫ f₂) f₃ n₀ n₁ h₁ := biprod.desc_eq
    have h₄ : η = (X.H n₁).map (twoδ₂Toδ₁ f₁ f₂ _ rfl)
        ((biprod.fst : (X.H n₁).obj (mk₁ f₁) ⊞ (X.H n₀).obj (mk₁ f₃) ⟶ _) y) +
          X.δ (f₁ ≫ f₂) f₃ n₀ n₁ h₁ ((biprod.snd : (X.H n₁).obj (mk₁ f₁) ⊞ _ ⟶ _) y) :=
      hy.symm.trans (ConcreteCategory.congr_hom h₃ y)
    rw [h₄, add_sub_cancel_left]
    exact hzE _
  · rintro ⟨b, hb⟩
    obtain ⟨c, hc⟩ := hE _ hb
    rw [← sub_add_cancel η ((X.H n₁).map (twoδ₂Toδ₁ f₁ f₂ _ rfl) b), ← hc, map_add]
    have h₃ := congrArg (X.toCycles f₁ f₂ _ rfl n₁ ≫ X.πE f₁ f₂ f₃ n₀ n₁ n₂ h₁ h₂)
      (ConcreteCategory.congr_hom (biprod.inl_desc ((X.H n₁).map (twoδ₂Toδ₁ f₁ f₂ (f₁ ≫ f₂) rfl))
        (X.δ (f₁ ≫ f₂) f₃ n₀ n₁ h₁)) b)
    have h₄ := congrArg (X.toCycles f₁ f₂ _ rfl n₁ ≫ X.πE f₁ f₂ f₃ n₀ n₁ n₂ h₁ h₂)
      (ConcreteCategory.congr_hom (biprod.inr_desc ((X.H n₁).map (twoδ₂Toδ₁ f₁ f₂ (f₁ ≫ f₂) rfl))
        (X.δ (f₁ ≫ f₂) f₃ n₀ n₁ h₁)) c)
    exact (congrArg₂ (· + ·) (h₄.symm.trans (hz _)) (h₃.symm.trans (hz _))).trans (add_zero _)

/-- Coboundaries represent zero. -/
theorem RepresentsClass.d {A B : CochainComplex (ModuleCat.{v} R) ℤ} (i : A ⟶ B) (m n : ℤ)
    (w : B.X m) : RepresentsClass i n (B.d m n w) 0 := by
  refine ⟨(cokernel i).toCycles m n ((cokernel.π i).f m w), ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom ((cokernel i).toCycles_i m n) _).trans ?_
    exact cokernel_d_π i m n w
  · exact ConcreteCategory.congr_hom ((cokernel i).toCycles_comp_homologyπ m n) _

theorem Represents.d {K : CochainComplex (ModuleCat.{v} R) ℤ} {F : ℤ → Subobject K}
    {hF : Monotone F} {a b : EInt} (f : a ⟶ b) (m n : ℤ) {w : K.X m}
    (hw : w ∈ filtrationRange F hF b m) : Represents F hF f n (K.d m n w) 0 := by
  obtain ⟨w, rfl⟩ := hw
  exact ⟨_, filtrationFunctorArrow_d F hF b m n w, by
    rw [map_zero]; exact RepresentsClass.d _ m n w⟩

theorem Represents.smul {K : CochainComplex (ModuleCat.{v} R) ℤ} {F : ℤ → Subobject K}
    {hF : Monotone F} {a b : EInt} {f : a ⟶ b} {n : ℤ} (r : R) {x : K.X n} {ξ}
    (hx : Represents F hF f n x ξ) : Represents F hF f n (r • x) (r • ξ) := by
  obtain ⟨x, rfl, hx⟩ := hx
  exact ⟨r • x, map_smul _ _ _, by rw [map_smul]; exact hx.smul r⟩

namespace RestrictionTower

variable {L : CochainComplex (ModuleCat.{v} R) ℕ} (T : RestrictionTower L)

/-- The cochains of degree `n` whose coboundary vanishes on `L 1`. -/
def edgeCochains (n : ℕ) : Submodule R (L.X n) :=
  LinearMap.ker (((T.res 1).f (n + 1)).hom ∘ₗ (L.d n (n + 1)).hom)

theorem mem_edgeCochains_iff {n : ℕ} {x : L.X n} :
    x ∈ T.edgeCochains n ↔ (T.res 1).f (n + 1) (L.d n (n + 1) x) = 0 :=
  Iff.rfl

/-- The class in `Hⁿ(L 1)` of a cochain whose coboundary vanishes on `L 1`. -/
def edgeClass (n : ℕ) : T.edgeCochains n →ₗ[R] (T.obj 1).homology n :=
  ((T.obj 1).homologyπ n).hom ∘ₗ ((T.obj 1).liftCycles
    (ModuleCat.ofHom (((T.res 1).f n).hom ∘ₗ (T.edgeCochains n).subtype)) (n + 1) (by simp)
      (ModuleCat.hom_ext (LinearMap.ext fun x ↦ (T.res_d 1 n (n + 1) x.1).symm.trans x.2))).hom

theorem edgeClass_eq {n : ℕ} (x : T.edgeCochains n) (z : (T.obj 1).cycles n)
    (hz : (T.obj 1).iCycles n z = (T.res 1).f n x.1) :
    T.edgeClass n x = (T.obj 1).homologyπ n z := by
  have h : (T.obj 1).liftCycles
      (ModuleCat.ofHom (((T.res 1).f n).hom ∘ₗ (T.edgeCochains n).subtype)) (n + 1) (by simp)
        (ModuleCat.hom_ext (LinearMap.ext fun x ↦ (T.res_d 1 n (n + 1) x.1).symm.trans x.2)) x =
          z := by
    refine (ModuleCat.mono_iff_injective ((T.obj 1).iCycles n)).1 inferInstance
      (Eq.trans ?_ hz.symm)
    exact ConcreteCategory.congr_hom ((T.obj 1).liftCycles_i
      (ModuleCat.ofHom (((T.res 1).f n).hom ∘ₗ (T.edgeCochains n).subtype)) (n + 1) _ _) x
  exact congrArg ((T.obj 1).homologyπ n) h

theorem surjective_edgeClass (n : ℕ) : Function.Surjective (T.edgeClass n) := by
  intro α
  obtain ⟨z, rfl⟩ := exists_cocycle _ α
  obtain ⟨x, hx⟩ := T.surjective 1 n ((T.obj 1).iCycles n z)
  exact ⟨⟨x, by rw [mem_edgeCochains_iff, T.res_d, hx, d_iCycles_apply]⟩,
    T.edgeClass_eq _ z hx.symm⟩

/-- The restriction to `L 0` of the class of a cochain `x` is zero if and only if `x` agrees on
`L 0` with a coboundary. -/
theorem restrict_edgeClass_eq_zero_iff {n : ℕ} (x : T.edgeCochains n) :
    homologyMap (T.trans zero_le_one) n (T.edgeClass n x) = 0 ↔
      ∃ w : L.X (n - 1), (T.res 0).f n (x.1 - L.d (n - 1) n w) = 0 := by
  obtain ⟨z, hz⟩ := exists_cycles (T.obj 1) ((T.res 1).f n x.1) (by rw [← T.res_d]; exact x.2)
  rw [T.edgeClass_eq x z hz, homologyMap_homologyπ]
  have h₁ : (T.obj 0).iCycles n (cyclesMap (T.trans zero_le_one) n z) = (T.res 0).f n x.1 := by
    rw [iCycles_cyclesMap, hz, T.trans_res_apply]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := exists_d_of_homologyπ_eq (T.obj 0) (w := 0) (h.trans (map_zero _).symm)
    obtain ⟨w, rfl⟩ := T.surjective 0 (n - 1) u
    refine ⟨w, ?_⟩
    rw [map_sub, ← h₁, hu, map_zero, zero_add, T.res_d, sub_self]
  · rintro ⟨w, hw⟩
    rw [map_sub, sub_eq_zero, ← h₁, T.res_d] at hw
    have h₂ : cyclesMap (T.trans zero_le_one) n z = (T.obj 0).toCycles (n - 1) n
        ((T.res 0).f (n - 1) w) := by
      refine (ModuleCat.mono_iff_injective ((T.obj 0).iCycles n)).1 inferInstance (hw.trans ?_)
      exact (ConcreteCategory.congr_hom ((T.obj 0).toCycles_i (n - 1) n) _).symm
    rw [h₂]
    exact ConcreteCategory.congr_hom ((T.obj 0).toCycles_comp_homologyπ (n - 1) n) _

theorem res_eq_zero_of_neg (h₀ : IsZero (T.obj (-1))) {j : ℤ} (hj : j ≤ -1) {n : ℕ} (x : L.X n) :
    (T.res j).f n x = 0 :=
  T.res_eq_zero_of_le hj n (by rw [h₀.eq_of_tgt (T.res (-1)) 0]; rfl)

/-- The increasing filtration `t ↦ F^{-t}` of the reindexed complex. -/
abbrev increasingFiltration (t : ℤ) : Subobject (L.extend ComplexShape.embeddingUpNat) :=
  T.filtration (-t)

theorem monotone_increasingFiltration : Monotone T.increasingFiltration :=
  T.antitone_filtration.comp fun _ _ h ↦ neg_le_neg h

/-- **The column `p = 0` of the second page**: there is a surjective homomorphism onto `E₂^{0,n}`
from the cochains of degree `n` with coboundary zero on `L 1`, and a cochain goes to zero if and
only if it agrees on `L 0` with a coboundary. -/
theorem exists_secondPageHom (h₀ : IsZero (T.obj (-1))) (n : ℕ) :
    ∃ φ : T.edgeCochains n →ₗ[R] (T.spectralSequence.page 2).X (0, (n : ℤ)),
      Function.Surjective φ ∧
        ∀ x, φ x = 0 ↔ ∃ w : L.X (n - 1), (T.res 0).f n (x.1 - L.d (n - 1) n w) = 0 := by
  let G := T.increasingFiltration
  have hG : Monotone G := T.monotone_increasingFiltration
  have hle {a b : ℤ} (h : a ≤ b) : (a : EInt) ⟶ (b : EInt) :=
    homOfLE (WithBotTop.coe_le_coe.mpr h)
  let f₁ := hle (show (-2 : ℤ) ≤ -1 by lia)
  let f₂ := hle (show (-1 : ℤ) ≤ 0 by lia)
  let f₃ := hle (show (0 : ℤ) ≤ 1 by lia)
  let X := CochainComplex.spectralObject (CochainComplex.filtrationFunctor G hG)
  let e : (T.spectralSequence.page 2).X (0, (n : ℤ)) ≅ X.E f₁ f₂ f₃ (n - 1) n (n + 1) :=
    CochainComplex.decreasingFiltrationSpectralSequencePageXIso T.filtration T.antitone_filtration
      2 3 (by lia) rfl 0 n (n + 1) (-1) (by lia) (by lia) ≪≫
    X.spectralSequencePageXIso Abelian.SpectralObject.coreE₂Cohomological 3 (by lia)
      ((n : ℤ) + 1, -1) (-2 : ℤ) (-1 : ℤ) (0 : ℤ) (1 : ℤ)
      (by simp [Abelian.SpectralObject.coreE₂Cohomological])
      (by simp [Abelian.SpectralObject.coreE₂Cohomological])
      (by simp [Abelian.SpectralObject.coreE₂Cohomological])
      (by simp [Abelian.SpectralObject.coreE₂Cohomological])
      (n - 1) n (n + 1) (by simp [Abelian.SpectralObject.coreE₂Cohomological])
  let π : (X.H n).obj (mk₁ (f₁ ≫ f₂)) ⟶ X.E f₁ f₂ f₃ (n - 1) n (n + 1) :=
    X.toCycles f₁ f₂ _ rfl n ≫ X.πE f₁ f₂ f₃ (n - 1) n (n + 1)
  have hmem (t : ℤ) (m : ℕ) (x : L.X m) :
      toExtend m x ∈ filtrationRange G hG (t : EInt) (m : ℤ) ↔ (T.res (-t - 1)).f m x = 0 := by
    rw [filtrationRange_coe]
    exact T.toExtend_mem_filtration _ _ _
  have hdmem (t s : ℤ) (hs : -t - 1 = s) (x : L.X n) :
      (L.extend ComplexShape.embeddingUpNat).d (n : ℤ) ((n : ℤ) + 1) (toExtend n x) ∈
        filtrationRange G hG (t : EInt) ((n : ℤ) + 1) ↔
          (T.res s).f (n + 1) (L.d n (n + 1) x) = 0 := by
    subst hs
    have h := hmem t (n + 1) (L.d n (n + 1) x)
    rw [← d_toExtend] at h
    exact h
  have hrep (x : T.edgeCochains n) : ∃ ξ, Represents G hG (f₁ ≫ f₂) n (toExtend n x.1) ξ :=
    Represents.exists_class (m := n + 1) rfl
      ((hmem 0 n x.1).2 (T.res_eq_zero_of_neg h₀ (by lia) _)) ((hdmem (-2) 1 (by lia) x.1).2 x.2)
  choose ξ hξ using hrep
  let ψ : T.edgeCochains n →ₗ[R] (X.H n).obj (mk₁ (f₁ ≫ f₂)) :=
    { toFun := ξ
      map_add' := fun x y ↦ (hξ (x + y)).unique (by
        have h := (hξ x).add (hξ y)
        rwa [← map_add] at h)
      map_smul' := fun r x ↦ (hξ (r • x)).unique (by
        have h := (hξ x).smul r
        rwa [← map_smul] at h) }
  have hπs : Function.Surjective π := (ModuleCat.epi_iff_surjective π).1 (epi_comp _ _)
  have hψs : Function.Surjective ψ := fun η ↦ by
      obtain ⟨x, hx, -, hdx⟩ := Represents.exists_rep (n + 1) η
      obtain ⟨x, rfl⟩ := (toExtend n).surjective x
      exact ⟨⟨x, (hdmem (-2) 1 (by lia) x).1 hdx⟩, (hξ _).unique hx⟩
  -- the kernel of `π`
  let j₁ := (X.H n).map (twoδ₂Toδ₁ f₁ f₂ _ rfl)
  let j₂ := (X.H n).map (twoδ₂Toδ₁ (f₁ ≫ f₂) f₃ _ rfl)
  have hπ (η) : π η = 0 ↔ ∃ b, j₂ (η - j₁ b) = 0 :=
    spectralObject_toCycles_πE_eq_zero_iff X f₁ f₂ f₃ (n - 1) n (n + 1) (by lia) rfl η
  refine ⟨e.toLinearEquiv.symm.toLinearMap ∘ₗ π.hom ∘ₗ ψ,
    e.toLinearEquiv.symm.surjective.comp (hπs.comp hψs), fun x ↦ ?_⟩
  refine (LinearEquiv.map_eq_zero_iff e.toLinearEquiv.symm).trans ((hπ (ξ x)).trans ?_)
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨y, hy, hy₁, -⟩ := Represents.exists_rep (n + 1) b
    have h₁ := ((hξ x).sub (hy.map (twoδ₂Toδ₁ f₁ f₂ _ rfl))).map (twoδ₂Toδ₁ (f₁ ≫ f₂) f₃ _ rfl)
    obtain ⟨y, rfl⟩ := (toExtend n).surjective y
    rw [show ((X.H n).map (twoδ₂Toδ₁ (f₁ ≫ f₂) f₃ _ rfl)) (ξ x - _) = 0 from hb] at h₁
    obtain ⟨w, e, -, he, h₂⟩ := h₁.exists_of_zero (m := n - 1) (by lia)
    obtain ⟨e, rfl⟩ := (toExtend n).surjective e
    obtain ⟨w', hw'⟩ : ∃ w' : L.X (n - 1), (L.extend ComplexShape.embeddingUpNat).d
        ((n : ℤ) - 1) (n : ℤ) w = toExtend n (L.d (n - 1) n w') := by
      rcases n with _ | n
      · have : IsZero ((L.extend ComplexShape.embeddingUpNat).X (((0 : ℕ) : ℤ) - 1)) :=
          L.isZero_extend_X _ _ fun i hi ↦ by
            rw [ComplexShape.embeddingUpNat_f] at hi
            lia
        have := ModuleCat.subsingleton_of_isZero this
        exact ⟨0, by rw [Subsingleton.elim w 0, map_zero, map_zero, map_zero]⟩
      · have h (m : ℤ) (hm : m = n) (w : (L.extend ComplexShape.embeddingUpNat).X m) :
            ∃ w' : L.X n, (L.extend ComplexShape.embeddingUpNat).d m ((n + 1 : ℕ) : ℤ) w =
              toExtend (n + 1) (L.d n (n + 1) w') := by
          subst hm
          obtain ⟨w, rfl⟩ := (toExtend n).surjective w
          exact ⟨w, d_toExtend _ _ _⟩
        exact h _ (by push_cast; lia) w
    refine ⟨w', ?_⟩
    rw [hw', ← map_sub, ← map_add] at h₂
    have h₃ : x.1 - L.d (n - 1) n w' = y + e := by
      have h₄ := (toExtend n).injective h₂
      rw [sub_eq_iff_eq_add] at h₄ ⊢
      rw [h₄]
      abel
    have hy₀ : (T.res 0).f n y = 0 := (hmem (-1) n y).1 hy₁
    have he₀ : (T.res 1).f n e = 0 := (hmem (-2) n e).1 he
    rw [h₃, map_add, hy₀, T.res_eq_zero_of_le zero_le_one n he₀, add_zero]
  · rintro ⟨w, hw⟩
    let y : L.X n := x.1 - L.d (n - 1) n w
    have hy : (T.res 1).f (n + 1) (L.d n (n + 1) y) = 0 := by
      have h : L.d n (n + 1) (L.d (n - 1) n w) = 0 :=
        ConcreteCategory.congr_hom (L.d_comp_d (n - 1) n (n + 1)) w
      rw [map_sub, h, sub_zero]
      exact x.2
    obtain ⟨b, hb⟩ := Represents.exists_class (f := f₁) (m := (n : ℤ) + 1) rfl
      ((hmem (-1) n y).2 hw) ((hdmem (-2) 1 (by lia) y).2 hy)
    refine ⟨b, ?_⟩
    have h₁ := ((hξ x).sub (hb.map (twoδ₂Toδ₁ f₁ f₂ _ rfl))).map (twoδ₂Toδ₁ (f₁ ≫ f₂) f₃ _ rfl)
    refine h₁.unique ?_
    rw [← map_sub, sub_sub_cancel, ← d_toExtend]
    exact Represents.d _ _ _ ((hmem 1 (n - 1) w).2 (T.res_eq_zero_of_neg h₀ (by lia) _))

/-- **The column `p = 0` of the second page** is the image of `Hⁿ(L 1) → Hⁿ(L 0)`; the isomorphism
is compatible with the classes of cochains whose coboundary vanishes on `L 1`. -/
theorem exists_secondPageEquiv (h₀ : IsZero (T.obj (-1))) (n : ℕ) :
    ∃ (φ : T.edgeCochains n →ₗ[R] (T.spectralSequence.page 2).X (0, (n : ℤ)))
      (e : (T.spectralSequence.page 2).X (0, (n : ℤ)) ≃ₗ[R]
        LinearMap.range (homologyMap (T.trans zero_le_one) n).hom), Function.Surjective φ ∧
      ∀ x, (e (φ x)).1 = homologyMap (T.trans zero_le_one) n (T.edgeClass n x) := by
  obtain ⟨φ, hφ, hφ₀⟩ := T.exists_secondPageHom h₀ n
  let ψ := (homologyMap (T.trans zero_le_one) n).hom.rangeRestrict ∘ₗ T.edgeClass n
  have hψ : Function.Surjective ψ :=
    (LinearMap.surjective_rangeRestrict _).comp (T.surjective_edgeClass n)
  have hker : LinearMap.ker φ = LinearMap.ker ψ := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hφ₀, ← T.restrict_edgeClass_eq_zero_iff]
    exact (Subtype.ext_iff (a1 := ψ x) (a2 := 0)).symm
  let e := (φ.quotKerEquivOfSurjective hφ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
    ψ.quotKerEquivOfSurjective hψ
  refine ⟨φ, e, hφ, fun x ↦ ?_⟩
  have h : (φ.quotKerEquivOfSurjective hφ).symm (φ x) = Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  change (ψ.quotKerEquivOfSurjective hψ (Submodule.quotEquivOfEq _ _ hker
    ((φ.quotKerEquivOfSurjective hφ).symm (φ x)))).1 = _
  rw [h]
  rfl

/-- If every class of `Hⁿ(L 1)` has the same restriction to `L 0` as a class of `Hⁿ(L)`, then
`E₂^{0,*}` consists of permanent cocycles. -/
theorem columnDegenerates_zero_of_lifts (h : ∀ (n : ℕ) (α : (T.obj 1).homology n),
    ∃ β : L.homology n, homologyMap (T.res 0) n β = homologyMap (T.trans zero_le_one) n α) :
    T.ColumnDegenerates 0 := by
  refine (T.columnDegenerates_iff 0).2 fun r hr n x _ hdx ↦ ?_
  have hx : x ∈ T.edgeCochains n := T.res_eq_zero_of_le (by lia) _ hdx
  obtain ⟨z, hz⟩ := exists_cycles (T.obj 1) ((T.res 1).f n x) (by rw [← T.res_d]; exact hx)
  obtain ⟨β, hβ⟩ := h n ((T.obj 1).homologyπ n z)
  obtain ⟨w, rfl⟩ := exists_cocycle L β
  rw [homologyMap_homologyπ, homologyMap_homologyπ] at hβ
  obtain ⟨u, hu⟩ := exists_d_of_homologyπ_eq _ hβ
  rw [iCycles_cyclesMap, iCycles_cyclesMap, hz, T.trans_res_apply] at hu
  obtain ⟨u, rfl⟩ := T.surjective 0 (n - 1) u
  refine ⟨x - (L.iCycles n w - L.d (n - 1) n u), ?_, ?_⟩
  · rw [map_sub, map_sub, hu, T.res_d]
    abel
  · have h₀ : L.d n (n + 1) (L.d (n - 1) n u) = 0 :=
      ConcreteCategory.congr_hom (L.d_comp_d _ _ _) u
    rw [sub_sub_cancel, map_sub, d_iCycles_apply, h₀, sub_zero, map_zero]

end RestrictionTower

end TopComb
