module

public import TopComb.SpectralSequence.Convergence
public import TauCeti.Algebra.Homology.SpectralSequence.Comparison
import all TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing
import all TauCeti.Algebra.Homology.SpectralSequence.Reindex
import all TopComb.SpectralSequence.Pages

/-!
# Maps of filtered cochain complexes and their spectral sequences

Let `F` and `F'` be decreasing filtrations of the cochain complexes `K` and `K'` of modules. A
cochain map `f : K → K'` is a *map of filtered complexes* if `f (F^p) ⊆ F'^p` for all `p`
(`TopComb.CochainFiltration.IsMap`). It induces a morphism of the spectral sequences
(`TopComb.CochainFiltration.spectralSequenceMap`), from the page `E₀` on.

* `TopComb.CochainFiltration.spectralSequenceMap_pageClass`: the element of `E_r^{p,q}` represented
  by `x` is mapped to the element represented by `f x`; hence the construction is functorial
  (`TopComb.CochainFiltration.spectralSequenceMap_id`,
  `TopComb.CochainFiltration.spectralSequenceMap_comp`).
* `TopComb.CochainFiltration.bijective_hom_f_of_le`: if the maps on the page `E_n` are bijective,
  so are those on all later pages, including the limit page.
* `TopComb.CochainFiltration.IsMap.bijective_homologyMap`: for finite filtrations the map
  `H(K) → H(K')` is then bijective.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 16.3.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe v

namespace TopComb

namespace CochainFiltration

variable {R : Type*} [Ring R] {K K' K'' : CochainComplex (ModuleCat.{v} R) ℤ}
  {F : CochainFiltration K} {F' : CochainFiltration K'} {F'' : CochainFiltration K''}

/-- A cochain map `f : K → K'` is a map of filtered complexes if `f (F^p) ⊆ F'^p` for all `p`. -/
def IsMap (F : CochainFiltration K) (F' : CochainFiltration K') (f : K ⟶ K') : Prop :=
  ∀ p n (x : K.X n), x ∈ F.sub p n → f.f n x ∈ F'.sub p n

theorem IsMap.id (F : CochainFiltration K) : IsMap F F (𝟙 K) := fun _ _ _ hx ↦ hx

theorem IsMap.comp {f : K ⟶ K'} {g : K' ⟶ K''} (hf : IsMap F F' f) (hg : IsMap F' F'' g) :
    IsMap F F'' (f ≫ g) := fun p n x hx ↦ hg p n _ (hf p n x hx)

variable {f : K ⟶ K'} (hf : IsMap F F' f)

theorem f_d_apply (f : K ⟶ K') (n m : ℤ) (x : K.X n) : f.f m (K.d n m x) = K'.d n m (f.f n x) :=
  (ConcreteCategory.congr_hom (f.comm n m) x).symm

/-- The restriction `F^p → F'^p` of a map of filtered complexes. -/
@[simps]
def pieceMap (p : ℤ) : F.piece p ⟶ F'.piece p where
  f n := ModuleCat.ofHom ((f.f n).hom.restrict (hf p n))
  comm' n m _ := ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (f_d_apply f n m x.1).symm)

section

include hf

theorem IsMap.factors (p : ℤ) : (F'.subobject p).Factors ((F.subobject p).arrow ≫ f) := by
  have h : pieceMap hf p ≫ F'.incl p = F.incl p ≫ f := rfl
  have key : (Subobject.mk (F'.incl p)).Factors ((Subobject.mk (F.incl p)).arrow ≫ f) := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc, ← h, ← Category.assoc]
    exact Subobject.factors_of_factors_right _ (Subobject.mk_factors_self _)
  exact key

variable (r p n : ℤ)

theorem IsMap.map_mem_Z {x : K.X n} (hx : x ∈ F.Z r p n) : f.f n x ∈ F'.Z r p n :=
  ⟨hf _ _ _ hx.1, by
    change K'.d n (n + 1) (f.f n x) ∈ F'.sub _ _
    rw [← f_d_apply]
    exact hf _ _ _ hx.2⟩

theorem IsMap.map_mem_ZInf {x : K.X n} (hx : x ∈ F.ZInf p n) : f.f n x ∈ F'.ZInf p n :=
  ⟨hf _ _ _ hx.1, by
    change K'.d n (n + 1) (f.f n x) = 0
    rw [← f_d_apply, show K.d n (n + 1) x = 0 from hx.2, map_zero]⟩

end

variable (r p n : ℤ)

/-- A map of filtered complexes on the cochains `Z_r^p`. -/
def zMap : F.Z r p n →ₗ[R] F'.Z r p n := (f.f n).hom.restrict fun _ hx ↦ hf.map_mem_Z r p n hx

/-! ### The morphism of spectral sequences -/

/-- The morphism of the spectral sequences from the page `E₁` on. -/
@[no_expose] def spectralSequenceOneMap : F.spectralSequenceOne ⟶ F'.spectralSequenceOne :=
  SpectralSequence.reindexMap 1 _ _ _
    (Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
      (CochainComplex.spectralObjectMap (CochainComplex.filtrationFunctorMap
        (F.antitone_subobject.comp fun _ _ h ↦ neg_le_neg h)
        (F'.antitone_subobject.comp fun _ _ h ↦ neg_le_neg h) f fun t ↦ hf.factors (-t))))

theorem spectralSequenceOneMap_pageClassOne (hr : 1 ≤ r) (q : ℤ) (hn : p + q = n)
    (x : F.Z r p n) :
    ((spectralSequenceOneMap hf).hom r hr).f (p, q) (F.pageClassOne r hr p q n hn x) =
      F'.pageClassOne r hr p q n hn (zMap hf r p n x) := by
  refine (RepresentsOne.pageClassOne_eq ?_).symm
  exact RepresentsPage.map (F := fun t ↦ F.subobject (-t)) (F' := fun t ↦ F'.subobject (-t))
    (hF := F.antitone_subobject.comp fun _ _ h ↦ neg_le_neg h)
    (hF' := F'.antitone_subobject.comp fun _ _ h ↦ neg_le_neg h) f (fun t ↦ hf.factors (-t))
    (F.representsOne_pageClassOne r hr p q n hn x)

/-- The map of the graded pieces `F^p Kⁿ/F^{p+1} Kⁿ → F'^p K'ⁿ/F'^{p+1} K'ⁿ`. -/
def grMap : F.Gr p n →ₗ[R] F'.Gr p n :=
  Submodule.mapQ _ _ ((f.f n).hom.restrict (hf p n)) fun _ hx ↦ hf (p + 1) n _ hx

/-- The map of the pages `E₀`. -/
def zeroPageMap : F.zeroPage ⟶ F'.zeroPage where
  f i := ModuleCat.ofHom (grMap hf i.1 (i.1 + i.2))
  comm' i j hij := ModuleCat.hom_ext (LinearMap.ext fun ξ ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
    have h : j.1 ≤ i.1 := by
      have : i.1 + 0 = j.1 := congrArg Prod.fst hij
      lia
    refine (F'.zeroPage_d_mk (q := i.2) (q' := j.2) h ⟨f.f _ x.1, hf _ _ _ x.2⟩).trans
      (Eq.trans ?_ (congrArg (grMap hf j.1 (j.1 + j.2))
        (F.zeroPage_d_mk (q := i.2) (q' := j.2) h x)).symm)
    exact congrArg Submodule.Quotient.mk (Subtype.ext (f_d_apply f _ _ x.1).symm))

theorem homologyMap_zeroPageMap (q : ℤ) (x : F.Z 1 p (p + q)) :
    homologyMap (zeroPageMap hf) (p, q) (F.zeroPageClass p q x) =
      F'.zeroPageClass p q (zMap hf 1 p _ x) :=
  homologyMap_moduleCatHomologyClass (K := F.zeroPage) (L := F'.zeroPage) _ _ _ (zeroPageMap hf)
    _ _ (zMap hf 1 p (p + q)) (fun _ ↦ rfl) x

/-- **The morphism of spectral sequences** induced by a map of filtered complexes, from the page
`E₀` on. -/
def spectralSequenceMap : F.spectralSequence ⟶ F'.spectralSequence :=
  SpectralSequence.prependMap (zero_add 1) _ _ (zeroPageMap hf) (spectralSequenceOneMap hf)
    fun i ↦ by
      obtain ⟨p, q⟩ := i
      refine ModuleCat.hom_ext (LinearMap.ext fun η ↦ ?_)
      obtain ⟨x, rfl⟩ := F.surjective_zeroPageClass p q η
      refine (congrArg _ (homologyMap_zeroPageMap hf p q x)).trans
        ((F'.zeroPageHomologyIso_hom_apply p q _).trans (Eq.symm ?_))
      exact (congrArg _ (F.zeroPageHomologyIso_hom_apply p q x)).trans
        (spectralSequenceOneMap_pageClassOne hf 1 p _ le_rfl q rfl x)

/-- **The morphism of spectral sequences on representatives**: the element of `E_r^{p,q}`
represented by `x` is mapped to the element represented by `f x`. -/
theorem spectralSequenceMap_pageClass (hr : 0 ≤ r) (q : ℤ) (hn : p + q = n) (x : F.Z r p n) :
    ((spectralSequenceMap hf).hom r hr).f (p, q) (F.pageClass r hr p q n hn x) =
      F'.pageClass r hr p q n hn (zMap hf r p n x) := by
  rcases hr.eq_or_lt with rfl | h
  · refine F'.injective_pageZeroIso (p, q) ?_
    have h₁ : (spectralSequenceMap hf).hom 0 le_rfl ≫ F'.pageZeroIso.hom =
        F.pageZeroIso.hom ≫ zeroPageMap hf :=
      SpectralSequence.prependMap_hom_self_comp _ _ _ _ _ _
    refine (ConcreteCategory.congr_hom (congrArg (fun u ↦ u.f (p, q)) h₁) _).trans ?_
    rw [pageZeroIso_hom_pageClass]
    refine (congrArg ((zeroPageMap hf).f (p, q)) (F.pageZeroIso_hom_pageClass p q n hn x)).trans ?_
    subst hn
    rfl
  · have hr' : 1 ≤ r := by lia
    refine F'.injective_pageIsoOne r hr' (p, q) ?_
    have h₁ : (spectralSequenceMap hf).hom r hr ≫ (F'.pageIsoOne r hr').hom =
        (F.pageIsoOne r hr').hom ≫ (spectralSequenceOneMap hf).hom r hr' :=
      SpectralSequence.prependMap_hom_of_le_comp _ _ _ _ _ _ r hr'
    refine (ConcreteCategory.congr_hom (congrArg (fun u ↦ u.f (p, q)) h₁) _).trans ?_
    rw [F'.pageIsoOne_hom_pageClass r p q n hr']
    refine (congrArg (((spectralSequenceOneMap hf).hom r hr').f (p, q))
      (F.pageIsoOne_hom_pageClass r p q n hr' hn x)).trans ?_
    exact spectralSequenceOneMap_pageClassOne hf r p n hr' q hn x

/-- Two morphisms that agree on all elements of the pages of the spectral sequence of a filtration
are equal. -/
theorem hom_ext {E : CohomologicalSpectralSequence (ModuleCat.{v} R) 0}
    {φ ψ : F.spectralSequence ⟶ E}
    (h : ∀ r hr p q (x : F.Z r p (p + q)), (φ.hom r hr).f (p, q) (F.pageClass r hr p q _ rfl x) =
      (ψ.hom r hr).f (p, q) (F.pageClass r hr p q _ rfl x)) : φ = ψ := by
  refine SpectralSequence.Hom.ext (funext fun r ↦ funext fun hr ↦ HomologicalComplex.Hom.ext
    (funext fun ⟨p, q⟩ ↦ ModuleCat.hom_ext (LinearMap.ext fun η ↦ ?_)))
  obtain ⟨x, rfl⟩ := F.surjective_pageClass r p q _ hr rfl η
  exact h r hr p q x

/-- The identity induces the identity of the spectral sequence. -/
theorem spectralSequenceMap_id : spectralSequenceMap (IsMap.id F) = 𝟙 F.spectralSequence :=
  hom_ext fun r hr p q x ↦ spectralSequenceMap_pageClass _ r p _ hr q rfl x

/-- A composite of maps induces the composite of the morphisms of spectral sequences. -/
theorem spectralSequenceMap_comp {g : K' ⟶ K''} (hg : IsMap F' F'' g) :
    spectralSequenceMap (hf.comp hg) = spectralSequenceMap hf ≫ spectralSequenceMap hg :=
  hom_ext fun r hr p q x ↦ by
    refine (spectralSequenceMap_pageClass _ r p _ hr q rfl x).trans (Eq.symm ?_)
    exact (congrArg _ (spectralSequenceMap_pageClass hf r p _ hr q rfl x)).trans
      (spectralSequenceMap_pageClass hg r p _ hr q rfl _)

/-! ### Isomorphisms -/

/-- **Isomorphisms on one page**: if a morphism of spectral sequences of modules is bijective on all
entries of the page `E_n`, then it is bijective on all entries of the pages `E_r`, `r ≥ n`. -/
theorem bijective_hom_f_of_le {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    {E E' : SpectralSequence (ModuleCat.{v} R) c r₀} (φ : E ⟶ E') (n : ℤ) (hn : r₀ ≤ n)
    (h : ∀ i, Function.Bijective ((φ.hom n hn).f i)) (r : ℤ) (hr : n ≤ r) (i : κ) :
    Function.Bijective ((φ.hom r (hn.trans hr)).f i) :=
  (ConcreteCategory.isIso_iff_bijective _).1 (SpectralSequence.Hom.isIso_hom_f_of_le φ n hn
    (fun i ↦ (ConcreteCategory.isIso_iff_bijective _).2 (h i)) r hr i)

omit hf in
/-- A map of filtered complexes on the class of a cocycle. -/
theorem homologyMap_cocycleClass (hf : IsMap F F' f) (x : F.ZInf p n) :
    homologyMap f n (F.cocycleClass p n x) =
      F'.cocycleClass p n ⟨f.f n x.1, hf.map_mem_ZInf p n x.2⟩ :=
  homologyMap_moduleCatHomologyClass (K := K) (L := K') _ _ _ f _ _
    ((f.f n).hom.restrict fun _ hx ↦ hf.map_mem_ZInf p n hx) (fun _ ↦ rfl) x

/-- **Isomorphisms of the cohomology.** Let `F` and `F'` be filtrations with `F^a = K`,
`F'^a = K'` and `F^{b+1} = F'^{b+1} = 0`. If a map of filtered complexes is bijective
on all entries of some page `E_n`, then it induces bijections `Hᵈ(K) → Hᵈ(K')` for all `d`. -/
theorem IsMap.bijective_homologyMap {a b : ℤ} (h : F.IsFiniteBetween a b)
    (h' : F'.IsFiniteBetween a b)
    (n : ℤ) (hn : 0 ≤ n)
    (hb : ∀ i, Function.Bijective (((spectralSequenceMap hf).hom n hn).f i)) (d : ℤ) :
    Function.Bijective (homologyMap f d) := by
  obtain ⟨r, hr, hr'⟩ : ∃ r, n ≤ r ∧ b - a < r := ⟨max n (b - a + 1), le_max_left _ _, by lia⟩
  have hr₀ := hn.trans hr
  have hB (p : ℤ) := bijective_hom_f_of_le (spectralSequenceMap hf) n hn hb r hr (p, d - p)
  have hE (p : ℤ) (x : F.ZInf p d) := spectralSequenceMap_pageClass hf r p d hr₀ (d - p) (by lia)
    ⟨x.1, F.ZInf_le_Z r p d x.2⟩
  constructor
  · refine (injective_iff_map_eq_zero (homologyMap f d).hom).2 fun ξ hξ ↦ ?_
    have key (k : ℕ) : ξ ∈ F.homologySub (a + k) d := by
      induction k with
      | zero => exact h.homologySub_eq_top (show a + ((0 : ℕ) : ℤ) ≤ a by lia) d ▸ Submodule.mem_top
      | succ k ih =>
        rcases lt_or_ge b (a + k : ℤ) with hk | hk
        · have h₀ := (Submodule.mem_bot R).1 (h.homologySub_eq_bot hk d ▸ ih)
          rw [h₀]
          exact zero_mem _
        obtain ⟨x, rfl⟩ := F.mem_homologySub_iff.1 ih
        rw [Nat.cast_succ, ← add_assoc,
          ← h.pageClass_eq_zero_iff_cocycleClass_mem r hr₀ (a + k) (d - (a + k)) d (by lia)
            (by lia) (by lia)]
        refine (hB (a + k)).1 ((hE (a + k) x).trans (Eq.trans ?_ (map_zero _).symm))
        refine (h'.pageClass_eq_zero_iff_cocycleClass_mem r hr₀ (a + k) (d - (a + k)) d (by lia)
          (by lia) (by lia) ⟨f.f d x.1, hf.map_mem_ZInf (a + k) d x.2⟩).2 ?_
        rw [← homologyMap_cocycleClass _ _ hf]
        exact (show homologyMap f d (F.cocycleClass (a + k) d x) = 0 from hξ) ▸ zero_mem _
    exact (Submodule.mem_bot R).1
      (h.homologySub_eq_bot (show b < a + ((b + 1 - a).toNat : ℤ) by lia) d ▸ key _)
  · intro η
    have key (k : ℕ) : ∃ ξ, η - homologyMap f d ξ ∈ F'.homologySub (a + k) d := by
      induction k with
      | zero => exact ⟨0, h'.homologySub_eq_top (show a + ((0 : ℕ) : ℤ) ≤ a by lia) d ▸
          Submodule.mem_top⟩
      | succ k ih =>
        obtain ⟨ξ, hξ⟩ := ih
        rcases lt_or_ge b (a + k : ℤ) with hk | hk
        · refine ⟨ξ, ?_⟩
          have h₀ := (Submodule.mem_bot R).1 (h'.homologySub_eq_bot hk d ▸ hξ)
          rw [h₀]
          exact zero_mem _
        obtain ⟨y, hy⟩ := F'.mem_homologySub_iff.1 hξ
        obtain ⟨e, he⟩ := (hB (a + k)).2
          (F'.pageClass r hr₀ (a + k) (d - (a + k)) d (by lia) ⟨y.1, F'.ZInf_le_Z r (a + k) d y.2⟩)
        obtain ⟨z, rfl⟩ := F.surjective_pageClass r (a + k) (d - (a + k)) d hr₀ (by lia) e
        have hz : z.1 ∈ F.ZInf (a + k) d := h.Z_eq_ZInf (show b < a + k + r by lia) d ▸ z.2
        have he' := (hE (a + k) ⟨z.1, hz⟩).symm.trans he
        refine ⟨ξ + F.cocycleClass (a + k) d ⟨z.1, hz⟩, ?_⟩
        rw [map_add, ← sub_sub, ← hy, homologyMap_cocycleClass _ _ hf, ← map_sub]
        rw [Nat.cast_succ, ← add_assoc,
          ← h'.pageClass_eq_zero_iff_cocycleClass_mem r hr₀ (a + k) (d - (a + k)) d (by lia)
            (by lia) (by lia)]
        exact (map_sub (F'.pageClass r hr₀ (a + k) (d - (a + k)) d (by lia))
          ⟨y.1, F'.ZInf_le_Z r (a + k) d y.2⟩ _).trans (sub_eq_zero.2 he'.symm)
    obtain ⟨ξ, hξ⟩ := key (b + 1 - a).toNat
    exact ⟨ξ, (sub_eq_zero.1 ((Submodule.mem_bot R).1
      (h'.homologySub_eq_bot (show b < a + ((b + 1 - a).toNat : ℤ) by lia) d ▸ hξ))).symm⟩

end CochainFiltration

end TopComb
