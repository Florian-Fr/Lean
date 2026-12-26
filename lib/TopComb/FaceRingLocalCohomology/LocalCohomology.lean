module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.LocalCohomology
public import TopComb.FaceRingLocalCohomology.Cech
public import TopComb.FaceRingLocalCohomology.KoszulExt

/-!
# Local cohomology and the Čech complex

Let `A` be a noetherian ring, `x_v` finitely many elements of `A` and `J` the ideal of the `x_v`.
Mathlib defines the local cohomology `H^i_J(M)` of a module `M` as the colimit of the modules
`Ext^i(A / J^t, M)`. The ideals `(x_v^t)` are cofinal with the powers of `J`, so it is also the
colimit of the modules `Ext^i(A / (x_v^t), M)`. If the Koszul complexes of `A` for the elements
`x_v^t` are exact in positive degrees, for instance if the `x_v` are the variables of a polynomial
ring, these modules are the Koszul cohomology of `M` for the `x_v^t`; the transition maps multiply
the value of a cochain at `σ` by a power of `x^σ = ∏ v ∈ σ, x_v`, and the colimit is the cohomology
of the Čech complex, a cochain `f` for the exponent `t` being sent to `σ ↦ f(σ) / (x^σ)^t`.

* `TopComb.FaceRingLocalCohomology.powerIdealIso`: local cohomology as the colimit over the ideals
  `(x_v^t)`.
* `TopComb.FaceRingLocalCohomology.exists_koszulCocycle` and
  `TopComb.FaceRingLocalCohomology.exists_koszulDiff_eq_scaleCochain`: the Čech cohomology as the
  colimit of the Koszul cohomology for the `x_v^t`.
* `TopComb.FaceRingLocalCohomology.localCohomologyEquivCech`: **local cohomology and the Čech
  complex**: the isomorphism of `H^i_J(M)` with the cohomology of the Čech complex.
* `TopComb.FaceRingLocalCohomology.localCohomologyEquivCechX`: the case of the variables of a
  polynomial ring.

## References

* W. Bruns, J. Herzog, *Cohen–Macaulay rings*, 1993, Section 3.5.
* R. P. Stanley, *Combinatorics and commutative algebra*, second edition, 1996, Chapter I.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain TopComb.FaceRing TopComb.MonomialIdeals CategoryTheory
  CategoryTheory.Limits Opposite

universe u w

namespace TopComb.FaceRingLocalCohomology

/-! ### Koszul cochains for powers and Čech cochains -/

section Powers

variable {ι : Type*} [LinearOrder ι] {A : Type*} [CommRing A] (x : ι → A) {M : Type*}
  [AddCommGroup M] [Module A M]

omit [LinearOrder ι] in
variable (M) in
/-- The fractions with the denominator `(x^τ)^n` as a linear map. -/
def fracHom (τ : Finset ι) (n : ℕ) : M →ₗ[A] CechModule x M τ where
  toFun := frac x τ n
  map_add' := frac_add x τ n
  map_smul' := frac_smul x τ n

/-- The Čech differential of a family of fractions with the exponent `t` in all denominators. -/
theorem cechDiff_frac (t : ℕ) (f : Finset ι → M) (τ : Finset ι) :
    cechDiff x M (fun τ => frac x τ t (f τ)) τ =
      frac x τ t (koszulDiff (fun v => x v ^ t) f τ) := by
  rw [cechDiff_apply, koszulDiff_apply]
  change _ = fracHom x M τ t _
  rw [map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [cechRestrict_frac, sdiff_erase hv, Finset.sdiff_self, insert_empty_eq, prod_singleton,
    mul_smul, map_smul]
  rfl

omit [LinearOrder ι] in
theorem scaleCochain_pow (c : ℕ) (f : Finset ι → M) (τ : Finset ι) :
    scaleCochain (fun v => x v ^ c) f τ = (∏ v ∈ τ, x v) ^ c • f τ := by
  rw [scaleCochain, prod_pow]

omit [LinearOrder ι] in
theorem frac_scaleCochain (c t : ℕ) (f : Finset ι → M) (τ : Finset ι) :
    frac x τ (c + t) (scaleCochain (fun v => x v ^ c) f τ) = frac x τ t (f τ) := by
  rw [scaleCochain_pow, Nat.add_comm, frac_add_pow]

theorem koszulDiff_scaleCochain_pow (c t : ℕ) (f : Finset ι → M) (τ : Finset ι) :
    koszulDiff (fun v => x v ^ (c + t)) (scaleCochain (fun v => x v ^ c) f) τ =
      (∏ v ∈ τ, x v) ^ c • koszulDiff (fun v => x v ^ t) f τ := by
  rw [← prod_pow, ← koszulDiff_scaleCochain]
  simp only [pow_add]

/-- A cocycle for the exponent `t` gives one for the exponent `c + t`. -/
theorem scaleCochain_pow_mem {i : ℕ} (c t : ℕ) {f : Finset ι → M}
    (hf : f ∈ koszulCocycles (fun v => x v ^ t) M i) :
    scaleCochain (fun v => x v ^ c) f ∈ koszulCocycles (fun v => x v ^ (c + t)) M i :=
  ⟨fun τ hτ => by rw [scaleCochain, hf.1 τ hτ, smul_zero],
    fun τ => by rw [koszulDiff_scaleCochain_pow, hf.2, smul_zero]⟩

variable [Finite ι]

omit [LinearOrder ι] in
/-- A family of elements of the localizations has a common exponent in the denominators. -/
theorem exists_common_exponent (f : ∀ τ : Finset ι, CechModule x M τ) :
    ∃ (t : ℕ) (g : Finset ι → M), (∀ τ, f τ = frac x τ t (g τ)) ∧ ∀ τ, f τ = 0 → g τ = 0 := by
  classical
  have := Fintype.ofFinite ι
  have h : ∀ τ, ∃ (n : ℕ) (m : M), f τ = frac x τ n m ∧ (f τ = 0 → m = 0) := fun τ => by
    by_cases h0 : f τ = 0
    · exact ⟨0, 0, by rw [h0, frac_zero], fun _ => rfl⟩
    · obtain ⟨n, m, hnm⟩ := exists_eq_frac x (f τ)
      exact ⟨n, m, hnm, fun h => absurd h h0⟩
  choose n m hnm hm using h
  refine ⟨univ.sup n, fun τ => (∏ v ∈ τ, x v) ^ (univ.sup n - n τ) • m τ, fun τ => ?_,
    fun τ hτ => by dsimp only; rw [hm τ hτ, smul_zero]⟩
  have h1 := frac_add_pow x τ (n τ) (univ.sup n - n τ) (m τ)
  rw [Nat.add_sub_cancel' (le_sup (mem_univ τ))] at h1
  rw [h1, hnm]

omit [LinearOrder ι] in
/-- If the fractions of a family vanish, a common power of the products `x^τ` annihilates the
numerators. -/
theorem exists_pow_smul_eq_zero {t : ℕ} {g : Finset ι → M} (h : ∀ τ, frac x τ t (g τ) = 0) :
    ∃ c : ℕ, ∀ τ, (∏ v ∈ τ, x v) ^ c • g τ = 0 := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ τ, ∃ c : ℕ, (∏ v ∈ τ, x v) ^ c • g τ = 0 := fun τ => by
    obtain ⟨c, hc⟩ := (frac_eq_iff x).mp ((h τ).trans (frac_zero x τ 0).symm)
    exact ⟨c, by simpa using hc⟩
  choose c hc using h1
  refine ⟨univ.sup c, fun τ => ?_⟩
  rw [← Nat.sub_add_cancel (le_sup (mem_univ τ) : c τ ≤ univ.sup c), pow_add, mul_smul, hc,
    smul_zero]

/-- **Čech cocycles come from Koszul cocycles** for a power of the elements. -/
theorem exists_koszulCocycle {i : ℕ} {f : ∀ τ : Finset ι, CechModule x M τ}
    (hf : f ∈ cechCocycles x M i) :
    ∃ t, ∃ g ∈ koszulCocycles (fun v => x v ^ t) M i, ∀ τ, f τ = frac x τ t (g τ) := by
  obtain ⟨t, g, hg, hg0⟩ := exists_common_exponent x f
  obtain ⟨c, hc⟩ := exists_pow_smul_eq_zero x (t := t) (g := koszulDiff (fun v => x v ^ t) g)
    fun τ => by
      rw [← cechDiff_frac, ← funext hg, hf.2]
      rfl
  refine ⟨c + t, scaleCochain (fun v => x v ^ c) g, ⟨fun τ hτ => ?_, fun τ => ?_⟩, fun τ => ?_⟩
  · rw [scaleCochain, hg0 τ (hf.1 τ hτ), smul_zero]
  · rw [koszulDiff_scaleCochain_pow, hc]
  · rw [frac_scaleCochain, hg]

/-- **Koszul cocycles that are Čech coboundaries** are Koszul coboundaries for a higher power of the
elements. -/
theorem exists_koszulDiff_eq_scaleCochain {i t : ℕ} {f : Finset ι → M}
    (hf : (fun τ => frac x τ t (f τ)) ∈ cechCoboundaries x M i) :
    ∃ (c : ℕ) (g : Finset ι → M), (∀ τ, τ.card + 1 ≠ i → g τ = 0) ∧
      ∀ τ, koszulDiff (fun v => x v ^ (c + t)) g τ = scaleCochain (fun v => x v ^ c) f τ := by
  obtain ⟨G, hG, hGf⟩ := hf
  obtain ⟨s, g, hg, hg0⟩ := exists_common_exponent x G
  -- The common exponent `t + s`.
  let g₁ := scaleCochain (fun v => x v ^ t) g
  let f₁ := scaleCochain (fun v => x v ^ s) f
  have h1 : ∀ τ, frac x τ (t + s) (koszulDiff (fun v => x v ^ (t + s)) g₁ τ - f₁ τ) = 0 := by
    intro τ
    have h2 : frac x τ (t + s) (f₁ τ) = frac x τ t (f τ) := by
      rw [Nat.add_comm]
      exact frac_scaleCochain x s t f τ
    have h3 : (fun τ => frac x τ (t + s) (g₁ τ)) = G :=
      funext fun τ => (frac_scaleCochain x t s g τ).trans (hg τ).symm
    change fracHom x M τ (t + s) _ = 0
    rw [map_sub]
    change frac x τ (t + s) _ - frac x τ (t + s) _ = 0
    rw [← cechDiff_frac, h3, hGf, h2, sub_self]
  obtain ⟨c, hc⟩ := exists_pow_smul_eq_zero x h1
  refine ⟨c + s, scaleCochain (fun v => x v ^ c) g₁, fun τ hτ => ?_, fun τ => ?_⟩
  · have h2 : g₁ τ = 0 := by
      change (∏ v ∈ τ, x v ^ t) • g τ = 0
      rw [hg0 τ (hG τ hτ), smul_zero]
    rw [scaleCochain, h2, smul_zero]
  · have h2 := hc τ
    rw [smul_sub, sub_eq_zero, ← koszulDiff_scaleCochain_pow] at h2
    rw [show c + s + t = c + (t + s) by omega, h2, scaleCochain_pow, pow_add, mul_smul]
    exact congrArg _ (scaleCochain_pow x s f τ)

end Powers

/-! ### The ideals of the powers of the elements -/

section Ideals

variable {ι : Type*} [Finite ι] {A : Type u} [CommRing A] (x : ι → A)

omit [Finite ι] in
theorem span_pow_le {s t : ℕ} (h : s ≤ t) : Ideal.span (Set.range fun v => x v ^ t) ≤
    Ideal.span (Set.range fun v => x v ^ s) := by
  rw [Ideal.span_le]
  rintro _ ⟨v, rfl⟩
  exact Ideal.mem_of_dvd _ (pow_dvd_pow (x v) h) (Ideal.subset_span ⟨v, rfl⟩)

/-- The ideals generated by the powers `x_v^t`, as a diagram. -/
def powerIdealDiagram : ℕᵒᵖ ⥤ Ideal A where
  obj t := Ideal.span (Set.range fun v => x v ^ t.unop)
  map w := homOfLE (span_pow_le x (leOfHom w.unop))

omit [Finite ι] in
theorem le_radical_span_pow (t : ℕ) :
    Ideal.span (Set.range x) ≤ (Ideal.span (Set.range fun v => x v ^ t)).radical := by
  rw [Ideal.span_le]
  rintro _ ⟨v, rfl⟩
  exact ⟨t, Ideal.subset_span ⟨v, rfl⟩⟩

theorem exists_span_pow_le {J : Ideal A} (h : Ideal.span (Set.range x) ≤ J.radical) :
    ∃ t, Ideal.span (Set.range fun v => x v ^ t) ≤ J := by
  have := Fintype.ofFinite ι
  have h1 : ∀ v, ∃ n, x v ^ n ∈ J := fun v => h (Ideal.subset_span ⟨v, rfl⟩)
  choose n hn using h1
  refine ⟨univ.sup n, Ideal.span_le.mpr ?_⟩
  rintro _ ⟨v, rfl⟩
  exact Ideal.mem_of_dvd _ (pow_dvd_pow (x v) (le_sup (mem_univ v))) (hn v)

/-- The diagram of the ideals `(x_v^t)` in the category of the ideals whose radical contains the
`x_v`. -/
def powerIdealToSelfLERadical :
    ℕᵒᵖ ⥤ localCohomology.SelfLERadical (Ideal.span (Set.range x)) :=
  ObjectProperty.lift _ (powerIdealDiagram x) fun t => le_radical_span_pow x t.unop

/-- The ideals `(x_v^t)` are cofinal in the ideals whose radical contains the `x_v`. -/
instance initial_powerIdealToSelfLERadical : (powerIdealToSelfLERadical x).Initial where
  out J' := by
    apply +allowSynthFailures zigzag_isConnected
    · obtain ⟨t, ht⟩ := exists_span_pow_le x J'.property
      exact ⟨CostructuredArrow.mk (⟨⟨⟨ht⟩⟩⟩ : (powerIdealToSelfLERadical x).obj (op t) ⟶ J')⟩
    · intro j1 j2
      apply Relation.ReflTransGen.single
      rcases le_total (unop j1.left) (unop j2.left) with h | h
      · right; exact ⟨CostructuredArrow.homMk (homOfLE h).op rfl⟩
      · left; exact ⟨CostructuredArrow.homMk (homOfLE h).op rfl⟩

/-- **Local cohomology by powers of generators**: the local cohomology with support in the ideal of
the `x_v` is the colimit of the functors `Ext^i(A / (x_v^t), -)`. -/
def powerIdealIso [IsNoetherianRing A] (i : ℕ) :
    localCohomology.ofDiagram.{u} (powerIdealDiagram x) i ≅
      localCohomology.{u} (Ideal.span (Set.range x)) i :=
  HasColimit.isoOfNatIso.{0, 0, u + 1, u + 1} (Iso.refl.{u + 1, u + 1} _) ≪≫
    localCohomology.isoOfFinal.{u, u, 0} (powerIdealToSelfLERadical x)
      (localCohomology.selfLERadicalDiagram.{u} (Ideal.span (Set.range x))) i ≪≫
        localCohomology.isoSelfLERadical (Ideal.span (Set.range x)) i

end Ideals

/-! ### The comparison -/

/-- The forgetful functor of `A`-modules preserves colimits indexed by `ℕᵒᵖᵒᵖ`. -/
local instance preservesFilteredColimits_forget {A : Type u} [CommRing A] :
    PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u} A)) :=
  preservesFilteredColimitsOfSize_shrink.{0, u, 0, u} _


section Comparison

variable {ι : Type w} [Fintype ι] [LinearOrder ι] {A : Type max u w} [CommRing A] (x : ι → A)
  (M : Type max u w) [AddCommGroup M] [Module A M]

omit [Fintype ι] in
/-- The class in the Čech cohomology of a Koszul cocycle for the elements `x_v^t`. -/
def koszulToCech (t i : ℕ) : koszulCocycles (fun v => x v ^ t) M i →ₗ[A] cechCohomology x M i :=
  Submodule.mkQ _ ∘ₗ
    { toFun := fun f => ⟨fun τ => frac x τ t (f.1 τ),
        fun τ hτ => by dsimp only; rw [f.2.1 τ hτ, frac_zero], funext fun τ => by
          rw [cechDiff_frac, f.2.2, frac_zero]
          rfl⟩
      map_add' := fun f g => Subtype.ext (funext fun τ => frac_add x τ t _ _)
      map_smul' := fun a f => Subtype.ext (funext fun τ => frac_smul x τ t a _) }

omit [Fintype ι] in
theorem koszulToCech_eq_zero_iff {t i : ℕ} (f : koszulCocycles (fun v => x v ^ t) M i) :
    koszulToCech x M t i f = 0 ↔ (fun τ => frac x τ t (f.1 τ)) ∈ cechCoboundaries x M i :=
  Submodule.Quotient.mk_eq_zero _

omit [Fintype ι] in
theorem koszulToCech_scaleCochain {t i : ℕ} (c : ℕ) (f : koszulCocycles (fun v => x v ^ t) M i) :
    koszulToCech x M (c + t) i ⟨_, scaleCochain_pow_mem x c t f.2⟩ = koszulToCech x M t i f :=
  congrArg (Submodule.mkQ _) (Subtype.ext (funext fun τ => frac_scaleCochain x c t f.1 τ))

variable (hx : ∀ t i, koszulCycles (fun v => x v ^ t) A (i + 1) ≤
  koszulBoundaries (fun v => x v ^ t) A (i + 1))

theorem ker_koszulExtClass_le (t i : ℕ) :
    LinearMap.ker (koszulExtClass.{u} (fun v => x v ^ t) M (hx t) i) ≤
      LinearMap.ker (koszulToCech x M t i) := by
  intro f hf
  obtain ⟨g, hg, hgf⟩ := (koszulExtClass_eq_zero_iff.{u} _ M (hx t) f).mp hf
  refine (koszulToCech_eq_zero_iff x M f).mpr ⟨fun τ => frac x τ t (g τ),
    fun τ hτ => by dsimp only; rw [hg τ hτ, frac_zero], funext fun τ => ?_⟩
  rw [cechDiff_frac, hgf]

/-- The map from `Ext^i(A / (x_v^t), M)` to the Čech cohomology. -/
def cechLeg (t i : ℕ) :
    ((Ext A (ModuleCat.{max u w} A) i).obj
      (op (ModuleCat.of A (A ⧸ Ideal.span (Set.range fun v => x v ^ t))))).obj (ModuleCat.of A M)
        →ₗ[A] cechCohomology x M i :=
  (Submodule.liftQ _ (koszulToCech x M t i) (ker_koszulExtClass_le.{u} x M hx t i)) ∘ₗ
    (LinearMap.quotKerEquivOfSurjective _
      (koszulExtClass_surjective.{u} (fun v => x v ^ t) M (hx t) i)).symm.toLinearMap

theorem cechLeg_koszulExtClass (t i : ℕ) (f : koszulCocycles (fun v => x v ^ t) M i) :
    cechLeg.{u} x M hx t i (koszulExtClass.{u} (fun v => x v ^ t) M (hx t) i f) =
      koszulToCech x M t i f := by
  have h : (LinearMap.quotKerEquivOfSurjective _
      (koszulExtClass_surjective.{u} (fun v => x v ^ t) M (hx t) i)).symm
        (koszulExtClass.{u} (fun v => x v ^ t) M (hx t) i f) = Submodule.Quotient.mk f :=
    (LinearEquiv.symm_apply_eq _).mpr rfl
  exact (congrArg (Submodule.liftQ _ (koszulToCech x M t i)
    (ker_koszulExtClass_le.{u} x M hx t i)) h).trans (Submodule.liftQ_apply _ _ _)

/-- The map from `Ext^i(A / (x_v^s), M)` to `Ext^i(A / (x_v^t), M)` for `s ≤ t`. -/
def extPowerMap (i : ℕ) {s t : ℕ} (h : s ≤ t) :
    ((Ext A (ModuleCat.{max u w} A) i).obj
      (op (ModuleCat.of A (A ⧸ Ideal.span (Set.range fun v => x v ^ s))))).obj (ModuleCat.of A M)
        →ₗ[A] ((Ext A (ModuleCat.{max u w} A) i).obj
      (op (ModuleCat.of A (A ⧸ Ideal.span (Set.range fun v => x v ^ t))))).obj (ModuleCat.of A M) :=
  (((Ext A (ModuleCat.{max u w} A) i).map
    (ModuleCat.ofHom (Submodule.mapQ _ _ LinearMap.id (span_pow_le x h))).op).app
      (ModuleCat.of A M)).hom

theorem extPowerMap_koszulExtClass (i t c : ℕ) (f : koszulCocycles (fun v => x v ^ t) M i) :
    extPowerMap.{u} x M i (Nat.le_add_left t c)
        (koszulExtClass.{u} (fun v => x v ^ t) M (hx t) i f) =
      koszulExtClass.{u} (fun v => x v ^ (c + t)) M (hx (c + t)) i
        ⟨_, scaleCochain_pow_mem x c t f.2⟩ :=
  map_koszulExtClass.{u} M (hx t) (fun v => x v ^ c) (funext fun _ => pow_add _ _ _) (hx (c + t))
    (span_pow_le x (Nat.le_add_left t c)) i f

theorem cechLeg_extPowerMap (i : ℕ) {s t : ℕ} (h : s ≤ t) (a) :
    cechLeg.{u} x M hx t i (extPowerMap.{u} x M i h a) = cechLeg.{u} x M hx s i a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨f, rfl⟩ := koszulExtClass_surjective.{u} (fun v => x v ^ s) M (hx s) i a
  rw [extPowerMap_koszulExtClass, cechLeg_koszulExtClass, cechLeg_koszulExtClass,
    koszulToCech_scaleCochain]

/-- An element of `Ext^i(A / (x_v^t), M)` that vanishes in the Čech cohomology vanishes for a higher
exponent. -/
theorem exists_extPowerMap_eq_zero (i t : ℕ) (a) (ha : cechLeg.{u} x M hx t i a = 0) :
    ∃ (s : ℕ) (h : t ≤ s), extPowerMap.{u} x M i h a = 0 := by
  obtain ⟨f, rfl⟩ := koszulExtClass_surjective.{u} (fun v => x v ^ t) M (hx t) i a
  rw [cechLeg_koszulExtClass, koszulToCech_eq_zero_iff] at ha
  obtain ⟨c, g, hg, hgf⟩ := exists_koszulDiff_eq_scaleCochain x ha
  refine ⟨c + t, Nat.le_add_left t c, ?_⟩
  rw [extPowerMap_koszulExtClass]
  exact (koszulExtClass_eq_zero_iff.{u} _ M (hx (c + t)) _).mpr ⟨g, hg, hgf⟩

/-- The diagram of the modules `Ext^i(A / (x_v^t), M)`. -/
abbrev extPowerDiagram (i : ℕ) : ℕᵒᵖᵒᵖ ⥤ ModuleCat.{max u w} A :=
  localCohomology.diagram (powerIdealDiagram x) i ⋙ (evaluation _ _).obj (ModuleCat.of A M)

/-- The Čech cohomology as a cocone on the modules `Ext^i(A / (x_v^t), M)`. -/
def cechCocone (i : ℕ) : Cocone (extPowerDiagram.{u} x M i) where
  pt := ModuleCat.of A (cechCohomology x M i)
  ι :=
    { app := fun t => ModuleCat.ofHom (cechLeg.{u} x M hx t.unop.unop i)
      naturality := fun _ _ w => ModuleCat.hom_ext (LinearMap.ext fun a =>
        cechLeg_extPowerMap.{u} x M hx i (leOfHom w.unop.unop) a) }

/-- The colimit of the modules `Ext^i(A / (x_v^t), M)`. -/
def isColimitExtPower (i : ℕ) : IsColimit (((evaluation _ _).obj (ModuleCat.of A M)).mapCocone
    (colimit.cocone (localCohomology.diagram (powerIdealDiagram x) i))) :=
  isColimitOfPreserves _ (colimit.isColimit _)

/-- The map from the colimit of the modules `Ext^i(A / (x_v^t), M)` to the Čech cohomology. -/
def extPowerToCech (i : ℕ) :
    (localCohomology.ofDiagram.{max u w} (powerIdealDiagram x) i).obj (ModuleCat.of A M) ⟶
      ModuleCat.of A (cechCohomology x M i) :=
  (isColimitExtPower.{u} x M i).desc (cechCocone.{u} x M hx i)

theorem extPowerToCech_ι (i : ℕ) (t : ℕᵒᵖᵒᵖ) (a : (extPowerDiagram.{u} x M i).obj t) :
    extPowerToCech.{u} x M hx i ((((evaluation _ _).obj (ModuleCat.of A M)).mapCocone
      (colimit.cocone (localCohomology.diagram (powerIdealDiagram x) i))).ι.app t a) =
        cechLeg.{u} x M hx t.unop.unop i a :=
  ConcreteCategory.congr_hom ((isColimitExtPower.{u} x M i).fac (cechCocone.{u} x M hx i) t) a

theorem extPowerToCech_bijective (i : ℕ) : Function.Bijective (extPowerToCech.{u} x M hx i) := by
  constructor
  · refine (injective_iff_map_eq_zero (extPowerToCech.{u} x M hx i).hom).mpr fun a ha => ?_
    obtain ⟨t, a, rfl⟩ := Concrete.isColimit_exists_rep _ (isColimitExtPower.{u} x M i) a
    obtain ⟨s, h, hs⟩ := exists_extPowerMap_eq_zero.{u} x M hx i t.unop.unop a
      ((extPowerToCech_ι.{u} x M hx i t a).symm.trans ha)
    have h1 := Cocone.w_apply (((evaluation _ _).obj (ModuleCat.of A M)).mapCocone
      (colimit.cocone (localCohomology.diagram (powerIdealDiagram x) i)))
        (show t ⟶ op (op s) from (homOfLE h).op.op) a
    rw [← h1]
    refine (congrArg _ (show (extPowerDiagram.{u} x M i).map
      (show t ⟶ op (op s) from (homOfLE h).op.op) a = 0 from hs)).trans ?_
    exact map_zero (ModuleCat.Hom.hom _)
  · intro y
    obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨t, g, hg, hfg⟩ := exists_koszulCocycle x hf
    refine ⟨_, (extPowerToCech_ι.{u} x M hx i (op (op t))
      (koszulExtClass.{u} (fun v => x v ^ t) M (hx t) i ⟨g, hg⟩)).trans
        ((cechLeg_koszulExtClass.{u} x M hx t i ⟨g, hg⟩).trans ?_)⟩
    exact congrArg (Submodule.mkQ _) (Subtype.ext (funext fun τ => (hfg τ).symm))

/-- **Local cohomology and the Čech complex.** Let `A` be a noetherian ring and `x_v` finitely many
elements of `A` such that for all `t` the Koszul complex of `A` for the powers `x_v^t` is exact in
positive degrees. The local cohomology of a module `M` with support in the ideal of the `x_v` is the
cohomology of the Čech complex of `M` for the `x_v`. -/
def localCohomologyEquivCech [IsNoetherianRing A] (i : ℕ) :
    (localCohomology (Ideal.span (Set.range x)) i).obj (ModuleCat.of A M) ≃ₗ[A]
      cechCohomology x M i :=
  ((powerIdealIso x i).app (ModuleCat.of A M)).symm.toLinearEquiv.trans
    (LinearEquiv.ofBijective (extPowerToCech.{u} x M hx i).hom
      (extPowerToCech_bijective.{u} x M hx i))

end Comparison

/-! ### The variables of a polynomial ring -/

section Variables

open MvPolynomial RingTheory.Sequence

/-- The powers `x_v^t` of distinct variables of a polynomial ring form a weakly regular sequence. -/
theorem isWeaklyRegular_X_pow {ι : Type*} (R : Type*) [CommRing R] (t : ℕ) {l : List ι}
    (hl : l.Nodup) :
    IsWeaklyRegular (MvPolynomial ι R) (l.map fun v => (X v : MvPolynomial ι R) ^ t) := by
  classical
  refine ⟨fun i hi => ?_⟩
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  have hspan : (Ideal.ofList ((l.map fun v => (X v : MvPolynomial ι R) ^ t).take i) • ⊤ :
      Submodule (MvPolynomial ι R) (MvPolynomial ι R)) =
        Ideal.span ((fun s => monomial s (1 : R)) '' ((fun v => Finsupp.single v t) ''
          {v | v ∈ l.take i})) := by
    rw [smul_eq_mul, Ideal.mul_top, Ideal.ofList]
    congr 1
    ext p
    simp [← List.map_take, X_pow_eq_monomial]
  rw [hspan]
  intro p hp
  rw [mem_ideal_span_monomial_image] at hp ⊢
  intro m hm
  have hil : i < l.length := by simpa using hi
  obtain ⟨_, ⟨v, hv, rfl⟩, hvm⟩ := hp (m + Finsupp.single l[i] t) (by
    rw [mem_support_iff, List.getElem_map, smul_eq_mul, mul_comm, X_pow_eq_monomial,
      coeff_mul_monomial, mul_one]
    exact mem_support_iff.mp hm)
  refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
  have hne : l[i] ≠ v := by
    rintro rfl
    obtain ⟨j, hj, hj'⟩ := List.mem_take_iff_getElem.mp hv
    have := (hl.getElem_inj_iff).mp hj'
    omega
  dsimp only at hvm ⊢
  rw [Finsupp.single_le_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm, add_zero] at hvm
  exact Finsupp.single_le_iff.mpr hvm

variable {ι : Type w} [Fintype ι] [LinearOrder ι]

/-- The Koszul complex of a polynomial ring for the powers `x_v^t` of the variables is exact in
positive degrees. -/
theorem koszulCycles_le_koszulBoundaries_X_pow (R : Type*) [CommRing R] (t i : ℕ) :
    koszulCycles (fun v => (X v : MvPolynomial ι R) ^ t) (MvPolynomial ι R) (i + 1) ≤
      koszulBoundaries (fun v => X v ^ t) (MvPolynomial ι R) (i + 1) := by
  rcases le_or_gt (i + 1) (Fintype.card ι) with hi | hi
  · refine koszulCycles_le_koszulBoundaries _ (j := Fintype.card ι - (i + 1)) (by omega)
      (koszulExact_of_isWeaklyRegular _ (rs := (univ : Finset ι).toList.map fun v => X v ^ t) ?_
        (isWeaklyRegular_X_pow R t (nodup_toList _)) ?_)
    · intro r hr
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      exact Ideal.subset_span ⟨v, rfl⟩
    · rw [List.length_map, length_toList, card_univ]
      omega
  · rintro f ⟨hf, -⟩
    have : f = 0 := funext fun τ => hf τ (by have := card_le_univ τ; omega)
    rw [this]
    exact Submodule.zero_mem _

/-- **Local cohomology with support in the ideal of the variables.** For a module `M` over a
polynomial ring in finitely many variables over a noetherian ring, Mathlib's local cohomology with
support in the ideal of the variables is the cohomology of the Čech complex of `M` for the
variables. -/
def localCohomologyEquivCechX (R : Type u) [CommRing R] [IsNoetherianRing R] (M : Type max u w)
    [AddCommGroup M] [Module (MvPolynomial ι R) M] (i : ℕ) :
    (localCohomology (Ideal.span (Set.range (X : ι → MvPolynomial ι R))) i).obj
      (ModuleCat.of (MvPolynomial ι R) M) ≃ₗ[MvPolynomial ι R]
        cechCohomology (X : ι → MvPolynomial ι R) M i :=
  localCohomologyEquivCech.{u} X M (koszulCycles_le_koszulBoundaries_X_pow R) i

end Variables

end TopComb.FaceRingLocalCohomology
