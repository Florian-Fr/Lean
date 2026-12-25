module

public import TopComb.Cech.Bockstein
public import TopComb.TransformationGroups.BrieskornPages.ComplementaryArcs
public import TopComb.TransformationGroups.InvolutionOrder.SumsData

/-!
# Page data of a rotating phase

Let the circle act on a compact space `X` and let `g : X → ℂ` be a map with `g(c x) = c^w g(x)`.
For the phase `g/|g|` the rotations `R_s(x) = e^{is/w} x` turn the pages of `X`. This gives page
data with one copy of `V = Ȟᵐ(X_a; ℚ)`: the monodromy is `θ = R_{-2π}^*`, the inverse of
`h = R_{2π}^*`, and the form is `β(x, y) = ev(δ(x' ∪ y'))` for the extensions `x'`, `y'` of `x`, `y`
to the half circles `[a, a + π]`, `[a + π, a + 2π]` and a linear form `ev`.

* `TopComb.RotatingPhase.sector_eq`: the pages of the phase `g/|g|`;
* `TopComb.RotatingPhase.bijective_restrictSector`: the restriction from an arc to a page;
* `TopComb.RotatingPhase.pageRotation_restrict`: `θ(x|_a) = y|_a` for classes `x`, `y` on the two
  half circles that agree over `a + π`;
* `TopComb.RotatingPhase.exists_pageData`: page data with an invariant form `β ≠ 0`, if there are
  classes on the half circles with `δ(x ∪ y) ≠ 0`;
* `TopComb.RotatingPhase.exists_pairing_ne_zero`: such classes exist if the half circles are linked;
* `TopComb.RotatingPhase.pageRotation_irreducible`: the order and the invariant subspaces of `θ`;
* `TopComb.fieldEquiv`: the comparison of the two forms of the coefficients.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology Module Function

namespace TopComb

open Cech

/-! ### Change of the coefficients -/

section Coefficients

variable {R : Type} [CommRing R] {M N : ModuleCat.{0} R} {X : Type} [TopologicalSpace X]
  (A : Set X) (n : ℕ)

/-- **An isomorphism of coefficients** induces a bijection in Čech cohomology. -/
theorem bijective_coefficientMap (e : M ≅ N) :
    Bijective (coefficientMap (G := PUnit.{1}) .rel A e.hom n).hom := by
  have hcomp : ∀ {M N : ModuleCat.{0} R} (g : M ⟶ N) (h : N ⟶ M), g ≫ h = 𝟙 M →
      ∀ x, (coefficientMap (G := PUnit.{1}) .rel A h n).hom
        ((coefficientMap (G := PUnit.{1}) .rel A g n).hom x) = x := fun {M N} g h hgh x => by
    have h1 : coefficientMap (G := PUnit.{1}) .rel A g n ≫
        coefficientMap (G := PUnit.{1}) .rel A h n = 𝟙 _ := by
      refine cohomology_hom_ext fun 𝒰 => ?_
      rw [toCohomology_coefficientMap_assoc, toCohomology_coefficientMap, ← Category.assoc,
        ← HomologicalComplex.homologyMap_comp, Category.comp_id]
      have h2 : (Smith.relChainComplex 𝒰.nerve (𝒰.subnerve .rel A) R).linearYonedaObjMap R g ≫
          (Smith.relChainComplex 𝒰.nerve (𝒰.subnerve .rel A) R).linearYonedaObjMap R h = 𝟙 _ := by
        refine (((Smith.relChainComplex 𝒰.nerve (𝒰.subnerve .rel A) R).linearYonedaObjFunctor
          R).map_comp g h).symm.trans ?_
        rw [hgh]
        exact CategoryTheory.Functor.map_id _ _
      rw [h2, HomologicalComplex.homologyMap_id, Category.id_comp]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) x
  exact bijective_iff_has_inverse.2 ⟨_, hcomp e.hom e.inv e.hom_inv_id,
    hcomp e.inv e.hom e.inv_hom_id⟩

variable (k : Type) [Field k]

/-- The coefficients `k` in the two forms that are used for the Čech cohomology over a field. -/
def fieldCoeffIso : Smith.fieldCoeff.{0, 0} k ≅ ModuleCat.of k k :=
  (ULift.moduleEquiv : ULift.{0} k ≃ₗ[k] k).toModuleIso

/-- **The comparison of the two forms of `Ȟⁿ(X; k)`.** -/
def fieldEquiv (X : Type) [TopologicalSpace X] :
    cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} k) n ≃ₗ[k] FieldCohomology k n X :=
  LinearEquiv.ofBijective (coefficientMap .rel ∅ (fieldCoeffIso k).hom n).hom
    (bijective_coefficientMap ∅ n (fieldCoeffIso k))

variable {k n}

theorem fieldEquiv_apply (x : cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} k) n) :
    fieldEquiv n k X x = (coefficientMap .rel ∅ (fieldCoeffIso k).hom n).hom x := rfl

/-- The comparison commutes with the homomorphisms of maps of spaces. -/
theorem fieldEquiv_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x : cohomology PUnit.{1} Y ∅ (Smith.fieldCoeff.{0, 0} k) n) :
    fieldEquiv n k X ((cohomologyMap .rel _ n f.continuous (punit_equivariant f)
      (empty_subset _)).hom x) = pullClass k n f (fieldEquiv n k Y x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyMap_comp_coefficientMap
    (g := (fieldCoeffIso k).hom) f.continuous (punit_equivariant f) (empty_subset _))) x

/-- The comparison commutes with restrictions. -/
theorem fieldEquiv_restrict {X : Type} [TopologicalSpace X] {S T : Set X} (h : S ⊆ T)
    (x : cohomology PUnit.{1} ↥T (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, 0} k) n) :
    fieldEquiv n k ↥S ((subsetRestrict ∅ _ n h).hom x) =
      fieldRestrict k n h (fieldEquiv n k ↥T x) :=
  fieldEquiv_naturality ⟨Set.inclusion h, continuous_inclusion h⟩ x

/-- The comparison commutes with the cup product. -/
theorem fieldEquiv_cup {m : ℕ}
    (x y : cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} k) m) :
    fieldEquiv (m + m) k X (cup (G := PUnit.{1}) (Smith.smulPairing k (Smith.fieldCoeff.{0, 0} k))
        (empty_subset (∅ ∪ ∅)) (rfl : m + m = m + m) x y) =
      cup (G := PUnit.{1}) (LinearMap.mul k k) (empty_subset (∅ ∪ ∅)) (rfl : m + m = m + m)
        (fieldEquiv m k X x) (fieldEquiv m k X y) := by
  have hμ : ∀ r t : Smith.fieldCoeff.{0, 0} k,
      LinearMap.mul k k ((fieldCoeffIso k).hom.hom r) ((fieldCoeffIso k).hom.hom t) =
        (fieldCoeffIso k).hom.hom (Smith.smulPairing k (Smith.fieldCoeff.{0, 0} k) r t) :=
    fun _ _ => rfl
  rw [fieldEquiv_apply, fieldEquiv_apply, fieldEquiv_apply]
  have h := coefficientMap_cup (G := PUnit.{1}) (X := X)
    (Smith.smulPairing k (Smith.fieldCoeff.{0, 0} k)) (LinearMap.mul k k) (fieldCoeffIso k).hom
    (fieldCoeffIso k).hom (fieldCoeffIso k).hom hμ (empty_subset (∅ ∪ ∅)) (rfl : m + m = m + m) x y
  exact h

/-- The kernel of the connecting homomorphism does not depend on the form of the coefficients. -/
theorem unionConnecting_eq_zero [T2Space X] [CompactSpace X] {S S' : Set X} (hS : IsClosed S)
    (hS' : IsClosed S') (hu : S ∪ S' = univ) {j : ℕ}
    (z : cohomology PUnit.{1} ↥(S ∩ S') (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, 0} k) j)
    (h : (mvConnecting isClosed_empty hS hS' hu (ModuleCat.of k k) j).hom
      (fieldEquiv j k ↥(S ∩ S') z) = 0) :
    (unionConnecting isClosed_empty hS hS' _ j).hom z = 0 := by
  obtain ⟨⟨u, v⟩, huv⟩ := (exact_mvFromProd_mvConnecting isClosed_empty hS hS' hu
    (ModuleCat.of k k) j _).1 h
  obtain ⟨u, rfl⟩ := (fieldEquiv j k ↥S).surjective u
  obtain ⟨v, rfl⟩ := (fieldEquiv j k ↥S').surjective v
  refine (exact_prodToInter_unionConnecting isClosed_empty hS hS' _ j _).2 ⟨(u, v), ?_⟩
  refine (fieldEquiv j k ↥(S ∩ S')).injective (Eq.trans ?_ huv)
  refine ((fieldEquiv j k ↥(S ∩ S')).map_add _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact fieldEquiv_restrict inter_subset_left u
  · exact ((fieldEquiv j k ↥(S ∩ S')).map_neg _).trans
      (congrArg Neg.neg (fieldEquiv_restrict inter_subset_right v))

/-- **The product `x ⋆ y` and the pairing of sectors**: if `x ⋆ y ≠ 0` for classes on two closed
sets `S`, `S'` that cover `X`, then `δ(x' ∪ y') ≠ 0` for the classes `x'`, `y'` that correspond to
them for the other form of the coefficients. For the proof: if `δ(x' ∪ y') = 0`, then the product on
`S ∩ S'` is a difference of restrictions of classes on `S` and `S'`. -/
theorem mvConnecting_cup_ne_zero [T2Space X] [CompactSpace X] {S S' : Set X} (hS : IsClosed S)
    (hS' : IsClosed S') (hu : S ∪ S' = univ) {m : ℕ}
    {x : cohomology PUnit.{1} ↥S (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, 0} k) m}
    {y : cohomology PUnit.{1} ↥S' (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, 0} k) m}
    (h : starProduct k hS hS' m m x y ≠ 0) :
    (mvConnecting isClosed_empty hS hS' hu (ModuleCat.of k k) (m + m)).hom
      (cup (G := PUnit.{1}) (LinearMap.mul k k) (empty_subset (∅ ∪ ∅)) (rfl : m + m = m + m)
        (fieldRestrict k m inter_subset_left (fieldEquiv m k ↥S x))
        (fieldRestrict k m inter_subset_right (fieldEquiv m k ↥S' y))) ≠ 0 := fun h0 => by
  refine h ((starProduct_apply hS hS' x y).trans (unionConnecting_eq_zero hS hS' hu _ ?_))
  refine Eq.trans (congrArg _ ?_) h0
  refine (fieldEquiv_cup _ _).trans ?_
  rw [← fieldEquiv_restrict, ← fieldEquiv_restrict]

end Coefficients

/-! ### Endomorphisms without invariant subspaces -/

section Irreducible

variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- **Isomorphic endomorphisms**: finite order and the absence of invariant subspaces. -/
theorem irreducible_of_conj (e : V ≃ₗ[K] V') {h : V →ₗ[K] V} {h' : V' →ₗ[K] V'}
    (he : ∀ x, h' (e x) = e (h x)) {N : ℕ} (hN : h ^ N = 1)
    (hirr : ∀ L : Submodule K V, (∀ x ∈ L, h x ∈ L) → L = ⊥ ∨ L = ⊤) :
    h' ^ N = 1 ∧ ∀ L : Submodule K V', (∀ x ∈ L, h' x ∈ L) → L = ⊥ ∨ L = ⊤ := by
  have hp : ∀ i x, (h' ^ i) (e x) = e ((h ^ i) x) := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro x
      rw [pow_succ', pow_succ']
      exact (congrArg h' (ih x)).trans (he _)
  refine ⟨LinearMap.ext fun y => ?_, fun L hL => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [hp, hN]
    rfl
  · refine (hirr (L.comap e.toLinearMap) fun x hx => ?_).imp (fun h0 => ?_) fun h0 => ?_
    · change e (h x) ∈ L
      rw [← he]
      exact hL _ hx
    · refine (Submodule.eq_bot_iff L).2 fun y hy => ?_
      obtain ⟨x, rfl⟩ := e.surjective y
      have : x ∈ L.comap e.toLinearMap := hy
      rw [h0, Submodule.mem_bot] at this
      rw [this, map_zero]
    · refine (Submodule.eq_top_iff').2 fun y => ?_
      obtain ⟨x, rfl⟩ := e.surjective y
      have : x ∈ L.comap e.toLinearMap := h0 ▸ Submodule.mem_top
      exact this

/-- **The inverse of an endomorphism of finite order** has the same order and the same invariant
subspaces. -/
theorem irreducible_of_inverse {h θ : V →ₗ[K] V} (hθ : ∀ x, θ (h x) = x) (hθ' : ∀ x, h (θ x) = x)
    {N : ℕ} (hN₀ : 0 < N) (hN : h ^ N = 1)
    (hirr : ∀ L : Submodule K V, (∀ x ∈ L, h x ∈ L) → L = ⊥ ∨ L = ⊤) :
    θ ^ N = 1 ∧ ∀ L : Submodule K V, (∀ x ∈ L, θ x ∈ L) → L = ⊥ ∨ L = ⊤ := by
  have h1 : θ * h = 1 := LinearMap.ext hθ
  have h2 : h * θ = 1 := LinearMap.ext hθ'
  have hc : Commute θ h := h1.trans h2.symm
  have hpow : ∀ i, θ ^ i * h ^ i = 1 := fun i => by rw [← hc.mul_pow, h1, one_pow]
  have hθN : θ ^ N = 1 := by
    have := hpow N
    rwa [hN, mul_one] at this
  refine ⟨hθN, fun L hL => hirr L fun x hx => ?_⟩
  have h3 : h = θ ^ (N - 1) := by
    obtain ⟨i, rfl⟩ : ∃ i, N = i + 1 := ⟨N - 1, by omega⟩
    have h4 : θ ^ (i + 1) * h = θ ^ i := by rw [pow_succ, mul_assoc, h1, mul_one]
    rw [hθN, one_mul] at h4
    exact h4
  have h5 : ∀ i, (θ ^ i) x ∈ L := fun i => by
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [pow_succ']
      exact hL _ ih
  rw [h3]
  exact h5 _

end Irreducible

/-! ### Rotating phases -/

namespace RotatingPhase

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] {B : RotatingPhase X}
  {P : PhasedSpace X} (hP : P.IsGivenBy B.g)

include hP in
/-- **The sectors of the phase `g/|g|`** over a set of angles. -/
theorem sector_eq {J : Set ℝ} (hJ : J.Nonempty) : P.sector (Circle.exp '' J) = B.sector J := by
  ext x
  by_cases h0 : B.g x = 0
  · exact iff_of_true (Or.inl ((hP.mem_binding_iff x).2 h0)) (mem_sector_of_eq_zero hJ h0)
  · have h1 : x ∉ P.binding := fun h => h0 ((hP.mem_binding_iff x).1 h)
    rw [PhasedSpace.mem_sector, or_iff_right h1, mem_sector_iff]
    constructor
    · rintro ⟨θ, hθ, h⟩
      refine ⟨θ, hθ, ?_⟩
      rw [← Circle.coe_exp, h, mul_comm]
      exact (hP.phase_mul_norm x h0).symm
    · rintro ⟨θ, hθ, h⟩
      exact ⟨θ, hθ, (hP.phase_eq (norm_pos_iff.2 h0) (by rw [Circle.coe_exp]; exact h)).symm⟩

include hP in
theorem sector_singleton_eq (u : ℝ) : P.sector {Circle.exp u} = B.sector {u} := by
  rw [← image_singleton, sector_eq hP (singleton_nonempty u)]

include hP in
theorem sector_circleArc_eq {b b' : ℝ} (h : b ≤ b') :
    P.sector (circleArc b b') = B.sector (Icc b b') :=
  sector_eq hP (nonempty_Icc.2 h)

variable [ContinuousSMul Circle X]

include hP in
/-- The rotations by `2π` and `-2π` preserve the phase. -/
theorem isPhasedMap_rot {s : ℝ} (hs : Complex.exp (s * Complex.I) = 1) :
    IsPhasedMap P P (B.rot s) :=
  hP.isPhasedMap hP _ fun x => (g_exp_smul s x).trans (by rw [hs, one_mul])

theorem exp_two_pi : Complex.exp ((2 * Real.pi : ℝ) * Complex.I) = 1 := by
  push_cast
  exact Complex.exp_two_pi_mul_I

theorem exp_neg_two_pi : Complex.exp ((-(2 * Real.pi) : ℝ) * Complex.I) = 1 := by
  rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, exp_two_pi, inv_one]

theorem rot_rot_neg (s : ℝ) (x : X) : B.rot s (B.rot (-s) x) = x := by
  change Circle.exp (s / B.w) • Circle.exp (-s / B.w) • x = x
  rw [smul_smul, ← Circle.exp_add, neg_div, add_neg_cancel, Circle.exp_zero, one_smul]

variable (k : Type) [Field k] (m : ℕ)

/-- **The rotation by an angle `s ∈ 2πℤ`** on the cohomology of the page over `t`. -/
def pageRotation {s : ℝ} (hs : Complex.exp (s * Complex.I) = 1) (t : Circle) :
    End k (FieldCohomology k m (P.sector {t})) :=
  pullClass k m ((isPhasedMap_rot hP hs).sectorMap {t})

theorem pageRotation_neg {s : ℝ} (hs : Complex.exp (s * Complex.I) = 1)
    (hs' : Complex.exp ((-s : ℝ) * Complex.I) = 1) (t : Circle)
    (x : FieldCohomology k m (P.sector {t})) :
    pageRotation hP k m hs' t (pageRotation hP k m hs t x) = x := by
  refine (pullClass_pullClass (h := .id _) (fun y => Subtype.ext ?_) x).trans
    (pullClass_eq_self (fun _ => rfl) x)
  exact rot_rot_neg s y.1

variable [T2Space X] [CompactSpace X]

include hP in
/-- **The restriction from an arc of pages to a page is bijective**, for arcs of length less than
`2π`. -/
theorem bijective_restrictSector {b b' u : ℝ} (hu : u ∈ Icc b b') (hb : b' < b + 2 * Real.pi) :
    Bijective (P.restrictSector k m (singleton_subset_circleArc hu)) := by
  have key : ∀ (S T : Set X) (_ : S = B.sector {u}) (_ : T = B.sector (Icc b b')) (h : S ⊆ T),
      Bijective (fieldRestrict k m h) := by
    rintro _ _ rfl rfl h
    exact bijective_restrict_page (ModuleCat.of k k) m hb hu
  exact key _ _ (sector_singleton_eq hP u) (sector_circleArc_eq hP (hu.1.trans hu.2)) _

/-- **Transport of classes along an arc**, for subsets that are equal to sectors. -/
theorem pullClass_rot_restrict {α β s : ℝ} (hαβ : α ≤ β) (hs : s = β - α) {S₀ S₁ T : Set X}
    (h₀ : S₀ = B.sector {α}) (h₁ : S₁ = B.sector {β}) (hT : T = B.sector (Icc α β))
    (h₀T : S₀ ⊆ T) (h₁T : S₁ ⊆ T) (hr : MapsTo (B.rot s) S₀ S₁) (z : FieldCohomology k m T) :
    pullClass k m ⟨_, (B.rot s).continuous.restrict hr⟩ (fieldRestrict k m h₁T z) =
      fieldRestrict k m h₀T z := by
  subst h₀ h₁ hT hs
  exact rotMap_restrict (ModuleCat.of k k) m hαβ z

/-- **The monodromy of the phase `g/|g|`**: if `x` on the half circle `[a, a + π]` and `y` on
`[a + π, a + 2π]` agree over `a + π`, then `R_{2π}^*(y|_a) = x|_a`. -/
theorem pageRotation_two_pi (a : ℝ) {x : FieldCohomology k m (P.sector (circleArc a (a + Real.pi)))}
    {y : FieldCohomology k m (P.sector (circleArc (a + Real.pi) (a + 2 * Real.pi)))}
    (hxy : P.restrictSector k m (singleton_subset_circleArc
          (right_mem_Icc.2 (le_add_of_nonneg_right Real.pi_pos.le))) x =
        P.restrictSector k m (singleton_subset_circleArc
          (left_mem_Icc.2 (PhasedCollar.pi_lt_add_two_pi a).le)) y) :
    pageRotation hP k m exp_two_pi (Circle.exp a) (P.restrictSector k m
        (singleton_subset_circleArc_add (PhasedCollar.pi_lt_add_two_pi a).le) y) =
      P.restrictSector k m (singleton_subset_circleArc
        (left_mem_Icc.2 (le_add_of_nonneg_right Real.pi_pos.le))) x := by
  have hπ := Real.pi_pos
  have h0 := sector_singleton_eq hP a
  have h1 := sector_singleton_eq hP (a + Real.pi)
  have h2 : P.sector {Circle.exp a} = B.sector {a + 2 * Real.pi} := by
    rw [h0, sector_singleton_add_two_pi]
  have hr₁ : MapsTo (B.rot Real.pi) (P.sector {Circle.exp a})
      (P.sector {Circle.exp (a + Real.pi)}) := by
    rw [h0, h1]
    exact mapsTo_rot _ (by simp)
  have hr₂ : MapsTo (B.rot Real.pi) (P.sector {Circle.exp (a + Real.pi)})
      (P.sector {Circle.exp a}) := by
    rw [h1, h2]
    refine mapsTo_rot _ ?_
    rintro _ rfl
    change _ = _
    ring
  have e₁ := pullClass_rot_restrict k m (by linarith : a ≤ a + Real.pi) (by ring) h0 h1
    (sector_circleArc_eq hP (by linarith))
    (PhasedSpace.sector_mono (singleton_subset_circleArc (left_mem_Icc.2 (by linarith))))
    (PhasedSpace.sector_mono (singleton_subset_circleArc (right_mem_Icc.2 (by linarith)))) hr₁ x
  have e₂ := pullClass_rot_restrict k m (by linarith : a + Real.pi ≤ a + 2 * Real.pi) (by ring)
    h1 h2 (sector_circleArc_eq hP (by linarith))
    (PhasedSpace.sector_mono (singleton_subset_circleArc (left_mem_Icc.2 (by linarith))))
    (PhasedSpace.sector_mono (singleton_subset_circleArc_add (by linarith))) hr₂ y
  refine Eq.trans ?_ e₁
  refine Eq.trans ?_ (congrArg (pullClass k m _) (hxy.trans e₂.symm)).symm
  refine (pullClass_pullClass (fun z => Subtype.ext ?_) _).symm
  change Circle.exp (Real.pi / B.w) • Circle.exp (Real.pi / B.w) • z.1 =
    Circle.exp (2 * Real.pi / B.w) • z.1
  rw [smul_smul, ← Circle.exp_add]
  congr 2
  ring

/-- **The monodromy `θ = R_{-2π}^*`**: `θ(x|_a) = y|_a` for classes `x`, `y` on the half circles
`[a, a + π]`, `[a + π, a + 2π]` that agree over `a + π`. -/
theorem pageRotation_restrict (a : ℝ)
    {x : FieldCohomology k m (P.sector (circleArc a (a + Real.pi)))}
    {y : FieldCohomology k m (P.sector (circleArc (a + Real.pi) (a + 2 * Real.pi)))}
    (hxy : P.restrictSector k m (singleton_subset_circleArc
          (right_mem_Icc.2 (le_add_of_nonneg_right Real.pi_pos.le))) x =
        P.restrictSector k m (singleton_subset_circleArc
          (left_mem_Icc.2 (PhasedCollar.pi_lt_add_two_pi a).le)) y) :
    P.restrictSector k m (singleton_subset_circleArc_add (PhasedCollar.pi_lt_add_two_pi a).le) y =
      pageRotation hP k m exp_neg_two_pi (Circle.exp a) (P.restrictSector k m
        (singleton_subset_circleArc (left_mem_Icc.2 (le_add_of_nonneg_right Real.pi_pos.le)))
          x) := by
  rw [← pageRotation_two_pi hP k m a hxy]
  exact (pageRotation_neg hP k m exp_two_pi exp_neg_two_pi _ _).symm

/-- **Page data of a rotating phase**: let `P` be the phased structure of `g/|g|`, and let there be
classes on the pages over the half circles `[a, a + π]` and `[a + π, a + 2π]` with `δ(x ∪ y) ≠ 0`.
Then `P` has page data with one copy of `Ȟᵐ(X_a; ℚ)`, the monodromy `θ = R_{-2π}^*`, and a
`θ`-invariant bilinear form `β ≠ 0`. -/
theorem exists_pageData {m : ℕ} (a : ℝ)
    (hne : ∃ (x : FieldCohomology ℚ m (P.sector (circleArc a (a + Real.pi))))
      (y : FieldCohomology ℚ m (P.sector (circleArc (a + Real.pi) (a + 2 * Real.pi)))),
      P.pairing ℚ m (isClosed_circleArc _ _) (isClosed_circleArc _ _)
        (circleArc_union a (a + Real.pi)) x y ≠ 0) :
    ∃ β : FieldCohomology ℚ m (P.sector {Circle.exp a}) →ₗ[ℚ]
        FieldCohomology ℚ m (P.sector {Circle.exp a}) →ₗ[ℚ] ℚ,
      (∀ x y, β (pageRotation hP ℚ m exp_neg_two_pi _ x)
        (pageRotation hP ℚ m exp_neg_two_pi _ y) = β x y) ∧ β ≠ 0 ∧
      Nonempty (PageData P m a (pageRotation hP ℚ m exp_neg_two_pi (Circle.exp a)) β Unit) := by
  have hπ := Real.pi_pos
  obtain ⟨x₀, y₀, h₀⟩ := hne
  obtain ⟨ev, hev⟩ : ∃ ev : Dual ℚ (FieldCohomology ℚ (m + m + 1) X), ev (P.pairing ℚ m
      (isClosed_circleArc _ _) (isClosed_circleArc _ _) (circleArc_union a (a + Real.pi)) x₀ y₀) ≠
        0 := by
    by_contra! h
    exact h₀ ((forall_dual_apply_eq_zero_iff ℚ _).1 h)
  let r := LinearEquiv.ofBijective (P.restrictSector ℚ m (singleton_subset_circleArc
      (left_mem_Icc.2 (le_add_of_nonneg_right hπ.le : a ≤ a + Real.pi))))
    (bijective_restrictSector hP ℚ m (left_mem_Icc.2 (le_add_of_nonneg_right hπ.le))
      (by linarith))
  have hr' : Bijective (P.restrictSector ℚ m
      (singleton_subset_circleArc_add (PhasedCollar.pi_lt_add_two_pi a).le)) := by
    have key : ∀ (S T : Set X) (_ : S = B.sector {a + 2 * Real.pi})
        (_ : T = B.sector (Icc (a + Real.pi) (a + 2 * Real.pi))) (h : S ⊆ T),
        Bijective (fieldRestrict ℚ m h) := by
      rintro _ _ rfl rfl h
      exact bijective_restrict_page (ModuleCat.of ℚ ℚ) m (by linarith)
        (right_mem_Icc.2 (by linarith))
    exact key _ _ (by rw [sector_singleton_eq hP, sector_singleton_add_two_pi])
      (sector_circleArc_eq hP (by linarith)) _
  let r' := LinearEquiv.ofBijective (P.restrictSector ℚ m
    (singleton_subset_circleArc_add (PhasedCollar.pi_lt_add_two_pi a).le)) hr'
  let β := ((P.pairing ℚ m (isClosed_circleArc _ _) (isClosed_circleArc _ _)
    (circleArc_union a (a + Real.pi))).compl₁₂ r.symm.toLinearMap r'.symm.toLinearMap).compr₂ ev
  have hβ : ∀ x y, β (r x) (r' y) = ev (P.pairing ℚ m (isClosed_circleArc _ _)
      (isClosed_circleArc _ _) (circleArc_union a (a + Real.pi)) x y) := fun x y => by
    change ev (P.pairing ℚ m (isClosed_circleArc _ _) (isClosed_circleArc _ _)
      (circleArc_union a (a + Real.pi)) (r.symm (r x)) (r'.symm (r' y))) = _
    rw [r.symm_apply_apply, r'.symm_apply_apply]
  refine ⟨β, fun x y => ?_, fun h => hev ?_, ⟨?_⟩⟩
  · obtain ⟨x, rfl⟩ := r.surjective x
    obtain ⟨y, rfl⟩ := r'.surjective y
    have hf := isPhasedMap_rot hP exp_neg_two_pi
    have e₁ : pageRotation hP ℚ m exp_neg_two_pi (Circle.exp a) (r x) =
        r (pullClass ℚ m (hf.sectorMap _) x) := (hf.fieldRestrict_sectorMap
        (singleton_subset_circleArc (left_mem_Icc.2 (le_add_of_nonneg_right hπ.le))) x).symm
    have e₂ : pageRotation hP ℚ m exp_neg_two_pi (Circle.exp a) (r' y) =
        r' (pullClass ℚ m (hf.sectorMap _) y) := (hf.fieldRestrict_sectorMap
        (singleton_subset_circleArc_add (PhasedCollar.pi_lt_add_two_pi a).le) y).symm
    rw [e₁, e₂, hβ, hβ, ← hf.pairing_naturality]
    refine congrArg ev ?_
    exact (pullClass_eq_of_homotopic (g := .id X) ⟨(B.rotHomotopy _).symm⟩ _).trans
      (pullClass_eq_self (fun _ => rfl) _)
  · rw [← hβ, h]
    rfl
  · exact
      { coord := (LinearEquiv.funUnique Unit ℚ _).symm
        ev := ev
        bijective_restrictSector := fun b b' u hu hb => bijective_restrictSector hP ℚ m hu hb
        monodromy := fun x y hxy _ => pageRotation_restrict hP ℚ m a hxy
        ev_pairing := fun x y => by
          rw [Fintype.sum_unique]
          exact (hβ x y).symm }

omit [ContinuousSMul Circle X] in
include hP in
/-- **Linked half circles**: a non-zero product `x ⋆ y` on two complementary arcs of pages gives
classes `x`, `y` on the half circles `[a, a + π]`, `[a + π, a + 2π]` with `δ(x ∪ y) ≠ 0`. -/
theorem exists_pairing_ne_zero {k : Type} [Field k] {m : ℕ} (a : ℝ)
    (h : B.IsLinked k m a (a + Real.pi)) :
    ∃ (x : FieldCohomology k m (P.sector (circleArc a (a + Real.pi))))
      (y : FieldCohomology k m (P.sector (circleArc (a + Real.pi) (a + 2 * Real.pi)))),
      P.pairing k m (isClosed_circleArc _ _) (isClosed_circleArc _ _)
        (circleArc_union a (a + Real.pi)) x y ≠ 0 := by
  have hπ := Real.pi_pos
  obtain ⟨x, y, hxy⟩ := h
  have key : ∀ (S S' : Set X) (_ : S = B.sector (Icc a (a + Real.pi)))
      (_ : S' = B.sector (Icc (a + Real.pi) (a + 2 * Real.pi))) (hS : IsClosed S)
      (hS' : IsClosed S') (hu : S ∪ S' = univ),
      ∃ (x : FieldCohomology k m S) (y : FieldCohomology k m S'),
        (mvConnecting isClosed_empty hS hS' hu (ModuleCat.of k k) (m + m)).hom
          (cup (G := PUnit.{1}) (LinearMap.mul k k) (empty_subset (∅ ∪ ∅)) (rfl : m + m = m + m)
            (fieldRestrict k m inter_subset_left x)
            (fieldRestrict k m inter_subset_right y)) ≠ 0 := by
    rintro _ _ rfl rfl hS hS' hu
    exact ⟨_, _, mvConnecting_cup_ne_zero hS hS' hu hxy⟩
  exact key _ _ (sector_circleArc_eq hP (by linarith)) (sector_circleArc_eq hP (by linarith))
    (PhasedSpace.isClosed_sector (isClosed_circleArc _ _))
    (PhasedSpace.isClosed_sector (isClosed_circleArc _ _))
    (PhasedSpace.sector_union_eq_univ (circleArc_union a (a + Real.pi)))

omit [T2Space X] [CompactSpace X] in
/-- **The endomorphism `θ = R_{-2π}^*` of a page**: its order and its invariant subspaces, from
those of `h = R_{2π}^*`. -/
theorem pageRotation_irreducible {k : Type} [Field k] {m d N : ℕ} (hN : 0 < N) (a : ℝ)
    (hd : finrank k (cohomology PUnit.{1} ↥(B.sector {a}) (Subtype.val ⁻¹' ∅)
      (Smith.fieldCoeff.{0, 0} k) m) = d)
    (hh : (subsetMap (Smith.fieldCoeff.{0, 0} k) m (B.rot (2 * Real.pi)) (mapsTo_rot_two_pi {a}) :
      End k (cohomology PUnit.{1} ↥(B.sector {a}) (Subtype.val ⁻¹' ∅)
        (Smith.fieldCoeff.{0, 0} k) m)) ^ N = 1)
    (hirr : ∀ L : Submodule k (cohomology PUnit.{1} ↥(B.sector {a}) (Subtype.val ⁻¹' ∅)
      (Smith.fieldCoeff.{0, 0} k) m), (∀ x ∈ L, subsetMap (Smith.fieldCoeff.{0, 0} k) m
        (B.rot (2 * Real.pi)) (mapsTo_rot_two_pi {a}) x ∈ L) → L = ⊥ ∨ L = ⊤) :
    finrank k (FieldCohomology k m (P.sector {Circle.exp a})) = d ∧
      pageRotation hP k m exp_neg_two_pi (Circle.exp a) ^ N = 1 ∧
      ∀ L : Submodule k (FieldCohomology k m (P.sector {Circle.exp a})),
        (∀ x ∈ L, pageRotation hP k m exp_neg_two_pi (Circle.exp a) x ∈ L) → L = ⊥ ∨ L = ⊤ := by
  have key : ∀ (S : Set X) (_ : S = B.sector {a}) (f : C(S, S))
      (_ : ∀ x, (f x : X) = B.rot (2 * Real.pi) x),
      finrank k (FieldCohomology k m S) = d ∧
        (pullClass k m f : End k (FieldCohomology k m S)) ^ N = 1 ∧
        ∀ L : Submodule k (FieldCohomology k m S),
          (∀ x ∈ L, pullClass k m f x ∈ L) → L = ⊥ ∨ L = ⊤ := by
    rintro _ rfl f hf
    obtain rfl : f = ⟨_, (B.rot (2 * Real.pi)).continuous.restrict (mapsTo_rot_two_pi {a})⟩ :=
      ContinuousMap.ext fun x => Subtype.ext (hf x)
    have h₀ := (fieldEquiv m k ↥(B.sector {a})).finrank_eq
    have h₁ := irreducible_of_conj (fieldEquiv m k ↥(B.sector {a}))
      (h := subsetMap (Smith.fieldCoeff.{0, 0} k) m (B.rot (2 * Real.pi)) (mapsTo_rot_two_pi {a}))
      (fun x => (fieldEquiv_naturality ⟨_, (B.rot (2 * Real.pi)).continuous.restrict
        (mapsTo_rot_two_pi {a})⟩ x).symm) hh hirr
    exact ⟨h₀.symm.trans hd, h₁⟩
  obtain ⟨h₁, h₂, h₃⟩ := key _ (sector_singleton_eq hP a)
    ((isPhasedMap_rot hP exp_two_pi).sectorMap _) fun _ => rfl
  have h₄ := pageRotation_neg hP k m exp_two_pi exp_neg_two_pi (Circle.exp a)
  have h₅ : ∀ x, pageRotation hP k m exp_two_pi (Circle.exp a)
      (pageRotation hP k m exp_neg_two_pi (Circle.exp a) x) = x := fun x => by
    refine (pullClass_pullClass (h := .id _) (fun y => Subtype.ext ?_) x).trans
      (pullClass_eq_self (fun _ => rfl) x)
    have h := rot_rot_neg (B := B) (-(2 * Real.pi)) y.1
    rwa [neg_neg] at h
  have h₆ := irreducible_of_inverse h₄ h₅ hN h₂ h₃
  exact ⟨h₁, h₆⟩

end RotatingPhase

end TopComb
