module

public import TopComb.SpectralSequence.Prepend
public import TopComb.SpectralSequence.Tableau
public import TopComb.SerreSecondPage.Pages
public import TopComb.SerreSecondPageNatural.PageMaps
import all TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing

/-!
# The spectral sequence of a filtered cochain complex, from the page `E₀` on

Let `F` be a decreasing filtration of a cochain complex `K` of modules
(`TopComb.CochainFiltration`). The spectral sequence of TauCeti for `F` starts with
`E₁^{p,q} ≅ H^{p+q}(F^p/F^{p+1})`. Here the page `E₀`, the graded pieces of the filtration, is added
(`TopComb.CochainFiltration.spectralSequence`), and all pages `E_r`, `r ≥ 0`, are described by
elements: with `n = p + q` there are surjective homomorphisms

`Z_r^p Kⁿ → E_r^{p,q}` (`TopComb.CochainFiltration.pageClass`)

with kernel `Z_{r-1}^{p+1} + B_{r-1}^p`, hence isomorphisms of `E_r^{p,q}` with the entries of
`TopComb.SpectralSequence.Tableau` (`TopComb.CochainFiltration.pageEquiv`), and `d_r` is induced by
the differential of `K` (`TopComb.CochainFiltration.page_d_pageClass`).

* `TopComb.CochainFiltration.page_zero`: the page `E₀`.
* `TopComb.CochainFiltration.firstPageEquiv`: `E₁^{p,q} ≅ H^{p+q}(F^p/F^{p+1})`, where a cochain of
  `F^p` with coboundary in `F^{p+1}` goes to the class of its image in `F^p/F^{p+1}`.
* `TopComb.CochainFiltration.firstPageEquivOfSurjective`: the same for any complex `Q` with a
  surjective map of complexes `F^p → Q` with kernel `F^{p+1}`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 16.2.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe v

namespace TopComb

namespace CochainFiltration

variable {R : Type*} [Ring R] {K : CochainComplex (ModuleCat.{v} R) ℤ} (F : CochainFiltration K)

/-! ### The pages from `E₁` on -/

/-- The cochain `x ∈ Kⁿ` represents the element `η` of `E_r^{p,q}`, `r ≥ 1`, `n = p + q`. -/
@[no_expose] def RepresentsOne (r : ℤ) (hr : 1 ≤ r) (p q n : ℤ) (hn : p + q = n) (x : K.X n)
    (η : (F.spectralSequenceOne.page r hr).X (p, q)) : Prop :=
  RepresentsPage (fun t ↦ F.subobject (-t)) (F.antitone_subobject.comp fun _ _ h ↦ neg_le_neg h)
    (r + 1) (by lia) (2 * p + q + 1) (-p - 1) n (by lia) x η

section One

variable (r : ℤ) (hr : 1 ≤ r) (p q n : ℤ) (hn : p + q = n)

variable {F r hr p q n hn} in
theorem RepresentsOne.unique {x : K.X n} {η η'} (h : F.RepresentsOne r hr p q n hn x η)
    (h' : F.RepresentsOne r hr p q n hn x η') : η = η' :=
  RepresentsPage.unique (F := fun t ↦ F.subobject (-t))
    (hF := F.antitone_subobject.comp fun _ _ h ↦ neg_le_neg h) (r := r + 1) (hr := by lia)
    (p := 2 * p + q + 1) (q := -p - 1) (n := n) (hn := by lia) h h'

variable {F r hr p q n hn} in
theorem RepresentsOne.add {x x' : K.X n} {η η'} (h : F.RepresentsOne r hr p q n hn x η)
    (h' : F.RepresentsOne r hr p q n hn x' η') :
    F.RepresentsOne r hr p q n hn (x + x') (η + η') :=
  RepresentsPage.add (F := fun t ↦ F.subobject (-t))
    (hF := F.antitone_subobject.comp fun _ _ h ↦ neg_le_neg h) (r := r + 1) (hr := by lia)
    (p := 2 * p + q + 1) (q := -p - 1) (n := n) (hn := by lia) h h'

variable {F r hr p q n hn} in
theorem RepresentsOne.smul (a : R) {x : K.X n} {η} (h : F.RepresentsOne r hr p q n hn x η) :
    F.RepresentsOne r hr p q n hn (a • x) (a • η) :=
  RepresentsPage.smul (F := fun t ↦ F.subobject (-t))
    (hF := F.antitone_subobject.comp fun _ _ h ↦ neg_le_neg h) (r := r + 1) (hr := by lia)
    (p := 2 * p + q + 1) (q := -p - 1) (n := n) (hn := by lia) a h

theorem exists_representsOne (x : F.Z r p n) : ∃ η, F.RepresentsOne r hr p q n hn x.1 η :=
  RepresentsPage.exists_class (F := fun t ↦ F.subobject (-t))
    (by rw [subobjectSubmodule_subobject]; exact F.anti (by lia) _ x.2.1)
    (by rw [subobjectSubmodule_subobject]; exact F.anti (by lia) _ x.2.2)

/-- The element of `E_r^{p,q}`, `r ≥ 1`, represented by a cochain `x ∈ Z_r^p Kⁿ`, `n = p + q`. -/
def pageClassOne : F.Z r p n →ₗ[R] (F.spectralSequenceOne.page r hr).X (p, q) where
  toFun x := (F.exists_representsOne r hr p q n hn x).choose
  map_add' x y := (F.exists_representsOne r hr p q n hn (x + y)).choose_spec.unique
    ((F.exists_representsOne r hr p q n hn x).choose_spec.add
      (F.exists_representsOne r hr p q n hn y).choose_spec)
  map_smul' a x := (F.exists_representsOne r hr p q n hn (a • x)).choose_spec.unique
    ((F.exists_representsOne r hr p q n hn x).choose_spec.smul a)

theorem representsOne_pageClassOne (x : F.Z r p n) :
    F.RepresentsOne r hr p q n hn x.1 (F.pageClassOne r hr p q n hn x) :=
  (F.exists_representsOne r hr p q n hn x).choose_spec

variable {F r hr p q n hn} in
theorem RepresentsOne.pageClassOne_eq {x : F.Z r p n} {η}
    (h : F.RepresentsOne r hr p q n hn x.1 η) : F.pageClassOne r hr p q n hn x = η :=
  (F.representsOne_pageClassOne r hr p q n hn x).unique h

theorem surjective_pageClassOne : Function.Surjective (F.pageClassOne r hr p q n hn) := by
  intro η
  obtain ⟨x, hx, h₁, h₂⟩ := RepresentsPage.exists_rep (F := fun t ↦ F.subobject (-t))
    (hF := F.antitone_subobject.comp fun _ _ h ↦ neg_le_neg h) (r := r + 1) (hr := by lia)
    (p := 2 * p + q + 1) (q := -p - 1) (n := n) (hn := by lia) η
  rw [subobjectSubmodule_subobject] at h₁ h₂
  exact ⟨⟨x, F.anti (by lia) _ h₁, F.anti (by lia) _ h₂⟩, RepresentsOne.pageClassOne_eq hx⟩

theorem pageClassOne_eq_zero_iff (x : F.Z r p n) :
    F.pageClassOne r hr p q n hn x = 0 ↔ x.1 ∈ F.W r p n := by
  rw [mem_W_iff x.2]
  refine (RepresentsPage.eq_zero_iff (sub_add_cancel n 1)
    (F.representsOne_pageClassOne r hr p q n hn x)).trans ?_
  simp only [subobjectSubmodule_subobject]
  rw [show -(-p - 1 + (r + 1) - 1) = p - r + 1 by lia, show -(-p - 1) = p + 1 by lia]

theorem page_d_pageClassOne (x : F.Z r p n) (q' : ℤ) (hq' : p + r + q' = n + 1) :
    (F.spectralSequenceOne.page r hr).d (p, q) (p + r, q') (F.pageClassOne r hr p q n hn x) =
      F.pageClassOne r hr (p + r) q' (n + 1) hq' (F.zD r p n x) := by
  refine (RepresentsOne.pageClassOne_eq ?_).symm
  exact RepresentsPage.page_d' (F.representsOne_pageClassOne r hr p q n hn x)
    (2 * (p + r) + q' + 1) (-(p + r) - 1) (n + 1) (by lia) (by lia) rfl
    (by rw [subobjectSubmodule_subobject]; exact F.anti (by lia) _ x.2.2)

end One

/-! ### Adding the page `E₀` -/

/-- A cochain `x ∈ F^p` with `d x ∈ F^{p+1}` as a cycle of the page `E₀`. -/
def zeroPageClass (p q : ℤ) : F.Z 1 p (p + q) →ₗ[R] F.zeroPage.homology (p, q) :=
  F.zeroPage.moduleCatHomologyClass (m := (p, q + 1))
    (ComplexShape.next_eq' _ (Prod.ext (add_zero p) (by change q + (1 - 0) = q + 1; lia)))
    ((Submodule.mkQ _).comp (Submodule.inclusion (F.Z_le_sub _ p _))) fun x ↦ by
      refine (F.zeroPage_d_mk (q := q) (q' := q + 1) le_rfl ⟨x.1, x.2.1⟩).trans
        ((gr_mk_eq_zero_iff _).2 ?_)
      have key : ∀ m (_ : p + q + 1 = m), K.d (p + q) m x.1 ∈ F.sub (p + 1) m := by
        rintro _ rfl
        exact x.2.2
      exact key _ (by lia)

theorem surjective_zeroPageClass (p q : ℤ) : Function.Surjective (F.zeroPageClass p q) := by
  refine moduleCatHomologyClass_surjective _ _ _ _ fun ξ hξ ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  have h := (gr_mk_eq_zero_iff _).1 ((F.zeroPage_d_mk (q' := q + 1) le_rfl x).symm.trans hξ)
  have key : ∀ m (_ : p + (q + 1) = m), K.d (p + q) m x.1 ∈ F.sub (p + 1) m := by
    rintro _ rfl
    exact h
  exact ⟨⟨x.1, x.2, key _ (by lia)⟩, rfl⟩

theorem zeroPageClass_eq_zero_iff (p q : ℤ) (x : F.Z 1 p (p + q)) :
    F.zeroPageClass p q x = 0 ↔ x.1 ∈ F.W 1 p (p + q) := by
  rw [mem_W_iff x.2]
  refine (moduleCatHomologyClass_eq_zero_iff _ _ _ _ (p := (p, q - 1))
    (ComplexShape.prev_eq' _ (Prod.ext (add_zero p) (by change q - 1 + (1 - 0) = q; lia)))
      x).trans ?_
  have key : ∀ m (_ : p + (q - 1) = m), (∃ y, F.zeroPage.d (p, q - 1) (p, q) y =
      (Submodule.Quotient.mk ⟨x.1, x.2.1⟩ : F.Gr p (p + q))) ↔
      ∃ w ∈ F.sub (p - 1 + 1) m, x.1 - K.d m (p + q) w ∈ F.sub (p + 1) (p + q) := by
    rintro _ rfl
    rw [sub_add_cancel]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      refine ⟨w.1, w.2, ?_⟩
      have h := (F.zeroPage_d_mk (q := q - 1) (q' := q) le_rfl w).symm.trans hy
      exact (Submodule.Quotient.eq ((F.sub (p + 1) (p + q)).submoduleOf (F.sub p (p + q)))).1 h.symm
    · rintro ⟨w, hw, h⟩
      refine ⟨(Submodule.Quotient.mk ⟨w, hw⟩ : F.Gr p (p + (q - 1))), ?_⟩
      refine (F.zeroPage_d_mk (q := q - 1) (q' := q) le_rfl ⟨w, hw⟩).trans (Eq.symm ?_)
      exact (Submodule.Quotient.eq _).2 h
  exact key _ (by lia)

theorem exists_zeroPageHomologyEquiv (p q : ℤ) :
    ∃ e : F.zeroPage.homology (p, q) ≃ₗ[R] (F.spectralSequenceOne.page 1).X (p, q),
      ∀ x, e (F.zeroPageClass p q x) = F.pageClassOne 1 le_rfl p q _ rfl x :=
  exists_linearEquiv_of_ker_eq _ _ (F.surjective_zeroPageClass p q)
    (F.surjective_pageClassOne 1 le_rfl p q _ rfl) fun x ↦
      (F.zeroPageClass_eq_zero_iff p q x).trans
        (F.pageClassOne_eq_zero_iff 1 le_rfl p q _ rfl x).symm

/-- The isomorphism of the cohomology of the page `E₀` with the page `E₁`: the class of a cochain
`x ∈ F^p` with `d x ∈ F^{p+1}` goes to the element represented by `x`. -/
def zeroPageHomologyIso (i : ℤ × ℤ) :
    F.zeroPage.homology i ≅ (F.spectralSequenceOne.page 1).X i :=
  (F.exists_zeroPageHomologyEquiv i.1 i.2).choose.toModuleIso

theorem zeroPageHomologyIso_hom_apply (p q : ℤ) (x : F.Z 1 p (p + q)) :
    (F.zeroPageHomologyIso (p, q)).hom (F.zeroPageClass p q x) =
      F.pageClassOne 1 le_rfl p q _ rfl x :=
  (F.exists_zeroPageHomologyEquiv p q).choose_spec x

/-- **The spectral sequence of a decreasing filtration of a cochain complex**, from the page `E₀`
on: the page `E₀` consists of the graded pieces of the filtration, and the later pages are those of
the spectral sequence of TauCeti. The differentials are `d_r : E_r^{p,q} → E_r^{p+r,q-r+1}`. -/
def spectralSequence : CohomologicalSpectralSequence (ModuleCat.{v} R) 0 :=
  SpectralSequence.prepend (zero_add 1) F.spectralSequenceOne F.zeroPage F.zeroPageHomologyIso

/-- The page `E₀`. -/
theorem page_zero : F.spectralSequence.page 0 = F.zeroPage :=
  SpectralSequence.prepend_page_self _ _ _ _

/-- The pages `E_r`, `r ≥ 1`, are those of the spectral sequence of TauCeti. -/
theorem page_of_one_le (r : ℤ) (hr : 1 ≤ r) :
    F.spectralSequence.page r = F.spectralSequenceOne.page r hr :=
  SpectralSequence.prepend_page_of_le _ _ _ _ r hr

/-! ### Representatives on all pages -/

section Classes

variable (r p q n : ℤ)

variable {p q n} in
/-- The class in the page `E₀` of an element of `F^p Kⁿ`, `n = p + q`. -/
def zeroEntry (hn : p + q = n) : F.sub p n →ₗ[R] F.zeroPage.X (p, q) := by
  subst hn
  exact Submodule.mkQ _

/-- **The element of `E_r^{p,q}` represented by a cochain** `x ∈ Z_r^p Kⁿ`, that is `x ∈ F^p` with
`d x ∈ F^{p+r}`, for `r ≥ 0` and `n = p + q`. -/
@[no_expose] def pageClass (r : ℤ) (hr : 0 ≤ r) (p q n : ℤ) (hn : p + q = n) :
    F.Z r p n →ₗ[R] (F.spectralSequence.page r hr).X (p, q) :=
  if h : 0 = r then
    ((SpectralSequence.prependPageSelfIso (zero_add 1) F.spectralSequenceOne F.zeroPage
      F.zeroPageHomologyIso).inv.f (p, q) ≫ eqToHom (by subst h; rfl)).hom ∘ₗ
        F.zeroEntry hn ∘ₗ Submodule.inclusion (F.Z_le_sub _ p _)
  else ((SpectralSequence.prependPageIso (zero_add 1) F.spectralSequenceOne F.zeroPage
    F.zeroPageHomologyIso r (by lia)).inv.f (p, q)).hom ∘ₗ F.pageClassOne r (by lia) p q n hn

/-- The page `E₀`, as an isomorphism. -/
def pageZeroIso : F.spectralSequence.page 0 ≅ F.zeroPage :=
  SpectralSequence.prependPageSelfIso _ _ _ _

/-- The pages `E_r`, `r ≥ 1`, as isomorphisms. -/
def pageIsoOne (r : ℤ) (hr : 1 ≤ r) :
    F.spectralSequence.page r ≅ F.spectralSequenceOne.page r hr :=
  SpectralSequence.prependPageIso _ _ _ _ r hr

theorem pageZeroIso_hom_pageClass (hn : p + q = n) (x : F.Z 0 p n) :
    F.pageZeroIso.hom.f (p, q) (F.pageClass 0 le_rfl p q n hn x) = F.zeroEntry hn ⟨x.1, x.2.1⟩ := by
  have h : F.pageClass 0 le_rfl p q n hn = (F.pageZeroIso.inv.f (p, q)).hom ∘ₗ
      F.zeroEntry hn ∘ₗ Submodule.inclusion (F.Z_le_sub _ p _) :=
    (dite_eq_left rfl).trans (congrArg (fun u : F.zeroPage.X (p, q) ⟶
      (F.spectralSequence.page 0).X (p, q) ↦ u.hom ∘ₗ F.zeroEntry hn ∘ₗ
        Submodule.inclusion (F.Z_le_sub _ p _)) (Category.comp_id _))
  rw [h]
  exact ConcreteCategory.congr_hom (congrArg (fun u ↦ u.f (p, q)) F.pageZeroIso.inv_hom_id) _

theorem pageIsoOne_hom_pageClass (hr : 1 ≤ r) (hn : p + q = n) (x : F.Z r p n) :
    (F.pageIsoOne r hr).hom.f (p, q) (F.pageClass r (by lia) p q n hn x) =
      F.pageClassOne r hr p q n hn x := by
  have h : F.pageClass r (by lia) p q n hn = ((F.pageIsoOne r hr).inv.f (p, q)).hom ∘ₗ
      F.pageClassOne r hr p q n hn := dite_eq_right (by lia)
  rw [h]
  exact ConcreteCategory.congr_hom (congrArg (fun u ↦ u.f (p, q)) (F.pageIsoOne r hr).inv_hom_id) _

theorem injective_pageZeroIso (i : ℤ × ℤ) : Function.Injective (F.pageZeroIso.hom.f i) :=
  ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1

theorem injective_pageIsoOne (hr : 1 ≤ r) (i : ℤ × ℤ) :
    Function.Injective ((F.pageIsoOne r hr).hom.f i) :=
  ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1

variable (hr : 0 ≤ r) (hn : p + q = n)

/-- Every element of a page is represented by a cochain. -/
theorem surjective_pageClass : Function.Surjective (F.pageClass r hr p q n hn) := by
  intro η
  rcases hr.eq_or_lt with rfl | h
  · subst hn
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _
      (show F.Gr p (p + q) from F.pageZeroIso.hom.f (p, q) η)
    refine ⟨⟨x.1, (F.Z_of_nonpos le_rfl p _).symm ▸ x.2⟩,
      F.injective_pageZeroIso (p, q) ?_⟩
    rw [pageZeroIso_hom_pageClass]
    exact hx
  · obtain ⟨x, hx⟩ := F.surjective_pageClassOne r (by lia) p q n hn
      ((F.pageIsoOne r (by lia)).hom.f (p, q) η)
    refine ⟨x, F.injective_pageIsoOne r (by lia) (p, q) ?_⟩
    rw [pageIsoOne_hom_pageClass, hx]

/-- **When a cochain represents zero**: the kernel of `Z_r^p → E_r^{p,q}` is
`Z_{r-1}^{p+1} + B_{r-1}^p`. -/
theorem pageClass_eq_zero_iff (x : F.Z r p n) :
    F.pageClass r hr p q n hn x = 0 ↔ x.1 ∈ F.W r p n := by
  rcases hr.eq_or_lt with rfl | h
  · subst hn
    rw [← (F.injective_pageZeroIso (p, q)).eq_iff, map_zero, pageZeroIso_hom_pageClass,
      mem_W_iff x.2]
    refine (gr_mk_eq_zero_iff _).trans ⟨fun h ↦ ⟨0, zero_mem _, by rwa [map_zero, sub_zero]⟩, ?_⟩
    rintro ⟨w, hw, h⟩
    have := add_mem h (F.d_mem _ _ (p + q) (show w ∈ F.sub (p + 1) _ by rwa [sub_zero] at hw))
    rwa [sub_add_cancel] at this
  · rw [← (F.injective_pageIsoOne r (by lia) (p, q)).eq_iff, map_zero,
      F.pageIsoOne_hom_pageClass r p q n (by lia), pageClassOne_eq_zero_iff]

/-- Two cochains represent the same element of `E_r^{p,q}` if and only if their difference lies in
`Z_{r-1}^{p+1} + B_{r-1}^p`. -/
theorem pageClass_eq_iff (x y : F.Z r p n) :
    F.pageClass r hr p q n hn x = F.pageClass r hr p q n hn y ↔ x.1 - y.1 ∈ F.W r p n := by
  rw [← sub_eq_zero, ← map_sub, pageClass_eq_zero_iff]
  rfl

/-- **The differential** `d_r` is induced by the differential of `K`. -/
theorem page_d_pageClass (x : F.Z r p n) (q' : ℤ) (hq' : p + r + q' = n + 1) :
    (F.spectralSequence.page r hr).d (p, q) (p + r, q') (F.pageClass r hr p q n hn x) =
      F.pageClass r hr (p + r) q' (n + 1) hq' (F.zD r p n x) := by
  rcases hr.eq_or_lt with rfl | h
  · have hc := ConcreteCategory.congr_hom (F.pageZeroIso.hom.comm (p, q) (p + 0, q'))
      (F.pageClass 0 le_rfl p q n hn x)
    refine F.injective_pageZeroIso (p + 0, q') (hc.symm.trans ?_)
    rw [pageZeroIso_hom_pageClass]
    refine (congrArg (F.zeroPage.d (p, q) (p + 0, q'))
      (F.pageZeroIso_hom_pageClass p q n hn x)).trans ?_
    subst hn
    have key : ∀ m (hm : p + 0 + q' = m), F.zeroEntry hm ⟨K.d (p + q) m x.1,
        F.anti (by lia) _ (F.d_mem p _ m x.2.1)⟩ =
          (Submodule.Quotient.mk ⟨K.d (p + q) (p + 0 + q') x.1,
            F.anti (by lia) _ (F.d_mem p _ _ x.2.1)⟩ : F.Gr (p + 0) (p + 0 + q')) := by
      rintro _ rfl
      rfl
    exact (F.zeroPage_d_mk (by lia) ⟨x.1, x.2.1⟩).trans (key _ hq').symm
  · have hc := ConcreteCategory.congr_hom ((F.pageIsoOne r (by lia)).hom.comm (p, q) (p + r, q'))
      (F.pageClass r hr p q n hn x)
    refine F.injective_pageIsoOne r (by lia) (p + r, q') (hc.symm.trans ?_)
    rw [pageIsoOne_hom_pageClass]
    refine (congrArg ((F.spectralSequenceOne.page r (by lia)).d (p, q) (p + r, q'))
      (F.pageIsoOne_hom_pageClass r p q n (by lia) hn x)).trans ?_
    exact F.page_d_pageClassOne r (by lia) p q n hn x q' hq'

/-- **The entries of the spectral sequence by elements**: the isomorphism of
`Z_r^p / (Z_{r-1}^{p+1} + B_{r-1}^p)` with `E_r^{p,q}`, `r ≥ 0`, `n = p + q`. -/
def pageEquiv : F.Entry r p n ≃ₗ[R] (F.spectralSequence.page r hr).X (p, q) :=
  LinearEquiv.ofBijective (Submodule.liftQ _ (F.pageClass r hr p q n hn) fun x hx ↦
    (F.pageClass_eq_zero_iff r p q n hr hn x).2 hx) ⟨by
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot _ _ _ fun x hx ↦
        (F.pageClass_eq_zero_iff r p q n hr hn x).1 hx, fun η ↦ by
      obtain ⟨x, rfl⟩ := F.surjective_pageClass r p q n hr hn η
      exact ⟨Submodule.Quotient.mk x, rfl⟩⟩

theorem pageEquiv_mk (x : F.Z r p n) :
    F.pageEquiv r p q n hr hn (Submodule.Quotient.mk x) = F.pageClass r hr p q n hn x := rfl

/-- The isomorphisms `TopComb.CochainFiltration.pageEquiv` commute with the differentials. -/
theorem page_d_pageEquiv (ξ : F.Entry r p n) (q' : ℤ) (hq' : p + r + q' = n + 1) :
    (F.spectralSequence.page r hr).d (p, q) (p + r, q') (F.pageEquiv r p q n hr hn ξ) =
      F.pageEquiv r (p + r) q' (n + 1) hr hq' (F.entryD r p n ξ) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  exact F.page_d_pageClass r p q n hr hn x q' hq'

end Classes

end CochainFiltration

end TopComb
