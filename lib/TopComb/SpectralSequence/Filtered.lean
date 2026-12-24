module

public import Mathlib.RingTheory.Finiteness.Basic
public import TopComb.SerrePages.PageRepresentatives

/-!
# Decreasing filtrations of cochain complexes of modules

A decreasing filtration of a cochain complex `K` of modules over a ring `R`, given by submodules
`F^p Kⁿ ⊆ Kⁿ` for all `p, n ∈ ℤ` that are preserved by the differential
(`TopComb.CochainFiltration`). This is the form in which filtrations occur in combinatorial
applications, where `Kⁿ` has a basis of cells and `F^p Kⁿ` is spanned by some of them. The
filtration gives subcomplexes (`TopComb.CochainFiltration.piece`) and subobjects
(`TopComb.CochainFiltration.subobject`), and hence the spectral sequence
`CochainComplex.decreasingFiltrationSpectralSequence` of TauCeti.

* `TopComb.CochainFiltration.IsFiniteBetween`: the filtration is
  `K = F^a ⊇ F^{a+1} ⊇ ⋯ ⊇ F^b ⊇ F^{b+1} = 0`; then `F^p = K` for `p ≤ a` and `F^p = 0` for `p > b`.
* `TopComb.CochainFiltration.ofSubobjects`: every decreasing family of subobjects is of this form.
* `TopComb.CochainFiltration.ofEmbedding`: filtrations of complexes with other degrees, in
  particular of cochain complexes in degrees `n ∈ ℕ`
  (`TopComb.CochainFiltration.ofNat`) and of chain complexes in degrees `n ∈ ℕ`
  (`TopComb.CochainFiltration.ofChainNat`), extended by zero.
* `TopComb.CochainFiltration.comap`: the filtration induced on the source of a cochain map.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 16.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe v

namespace TopComb

variable {R : Type*} [Ring R]

/-- A decreasing filtration of a cochain complex `K` of modules: submodules `F^p Kⁿ` of `Kⁿ`,
decreasing in `p` and preserved by the differential. -/
@[ext]
structure CochainFiltration (K : CochainComplex (ModuleCat.{v} R) ℤ) where
  /-- The submodule `F^p Kⁿ` of `Kⁿ`. -/
  sub : ℤ → ∀ n : ℤ, Submodule R (K.X n)
  /-- The submodules decrease with `p`. -/
  anti : ∀ {p q : ℤ}, p ≤ q → ∀ n, sub q n ≤ sub p n
  /-- The differential preserves the submodules. -/
  d_mem : ∀ (p n m : ℤ) {x : K.X n}, x ∈ sub p n → K.d n m x ∈ sub p m

namespace CochainFiltration

variable {K : CochainComplex (ModuleCat.{v} R) ℤ} (F : CochainFiltration K)

/-- The filtration is `K = F^a ⊇ F^{a+1} ⊇ ⋯ ⊇ F^b ⊇ F^{b+1} = 0`. -/
structure IsFiniteBetween (a b : ℤ) : Prop where
  /-- `F^a` is the whole complex. -/
  top : ∀ n, F.sub a n = ⊤
  /-- `F^{b+1}` is zero. -/
  bot : ∀ n, F.sub (b + 1) n = ⊥

variable {F} in
theorem IsFiniteBetween.eq_top {a b : ℤ} (h : F.IsFiniteBetween a b) {p : ℤ} (hp : p ≤ a) (n : ℤ) :
    F.sub p n = ⊤ :=
  top_le_iff.1 (h.top n ▸ F.anti hp n)

variable {F} in
theorem IsFiniteBetween.eq_bot {a b : ℤ} (h : F.IsFiniteBetween a b) {p : ℤ} (hp : b < p) (n : ℤ) :
    F.sub p n = ⊥ :=
  le_bot_iff.1 (h.bot n ▸ F.anti (show b + 1 ≤ p by lia) n)

variable {F} in
theorem IsFiniteBetween.mono {a b a' b' : ℤ} (h : F.IsFiniteBetween a b) (ha : a' ≤ a)
    (hb : b ≤ b') : F.IsFiniteBetween a' b' :=
  ⟨fun n ↦ h.eq_top ha n, fun n ↦ h.eq_bot (by lia) n⟩

theorem d_comp_d_apply (K : CochainComplex (ModuleCat.{v} R) ℤ) (i j k : ℤ) (x : K.X i) :
    K.d j k (K.d i j x) = 0 :=
  ConcreteCategory.congr_hom (K.d_comp_d i j k) x

/-! ### The subcomplexes -/

/-- The subcomplex `F^p` of `K`. -/
@[simps]
def piece (p : ℤ) : CochainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (F.sub p n)
  d n m := ModuleCat.ofHom ((K.d n m).hom.restrict fun _ hx ↦ F.d_mem p n m hx)
  shape n m h := ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (by
    change K.d n m x.1 = 0
    rw [K.shape n m h]
    rfl))
  d_comp_d' i j k _ _ := ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext
    (d_comp_d_apply K i j k x.1))

/-- The inclusion of the subcomplex `F^p` into `K`. -/
@[simps]
def incl (p : ℤ) : F.piece p ⟶ K where
  f n := ModuleCat.ofHom (F.sub p n).subtype
  comm' _ _ _ := rfl

theorem incl_apply (p n : ℤ) (x : F.sub p n) : (F.incl p).f n x = x.1 := rfl

instance (p : ℤ) : Mono (F.incl p) :=
  mono_of_mono_f _ fun n ↦ (ModuleCat.mono_iff_injective _).2 (F.sub p n).injective_subtype

/-- The inclusion `F^q ⊆ F^p`, `p ≤ q`. -/
@[simps]
def pieceLE {p q : ℤ} (h : p ≤ q) : F.piece q ⟶ F.piece p where
  f n := ModuleCat.ofHom (Submodule.inclusion (F.anti h n))
  comm' _ _ _ := rfl

@[reassoc (attr := simp)]
theorem pieceLE_incl {p q : ℤ} (h : p ≤ q) : F.pieceLE h ≫ F.incl p = F.incl q := rfl

instance {p q : ℤ} (h : p ≤ q) : Mono (F.pieceLE h) :=
  mono_of_mono_fac (F.pieceLE_incl h)

/-- The subcomplex `F^p` as a subobject of `K`. -/
def subobject (p : ℤ) : Subobject K := Subobject.mk (F.incl p)

/-- The submodules of the subobject `F^p` are the submodules `F^p Kⁿ`. -/
@[simp]
theorem subobjectSubmodule_subobject (p n : ℤ) :
    subobjectSubmodule (F.subobject p) n = F.sub p n := by
  have h : (Subobject.underlyingIso (F.incl p)).hom ≫ F.incl p = (F.subobject p).arrow :=
    Subobject.underlyingIso_hom_comp_eq_mk _
  have h' : (Subobject.underlyingIso (F.incl p)).inv ≫ (F.subobject p).arrow = F.incl p :=
    Subobject.underlyingIso_arrow _
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have e := ConcreteCategory.congr_hom (congrArg (fun u ↦ u.f n) h) y
    exact e ▸ ((Subobject.underlyingIso (F.incl p)).hom.f n y).2
  · intro hx
    exact ⟨(Subobject.underlyingIso (F.incl p)).inv.f n ⟨x, hx⟩,
      ConcreteCategory.congr_hom (congrArg (fun u ↦ u.f n) h') _⟩

theorem antitone_subobject : Antitone F.subobject := fun _ _ h ↦
  Subobject.mk_le_mk_of_comm (F.pieceLE h) (F.pieceLE_incl h)

theorem subobject_eq_top {p : ℤ} (h : ∀ n, F.sub p n = ⊤) : F.subobject p = ⊤ := by
  have (n : ℤ) : IsIso ((F.incl p).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨(F.sub p n).injective_subtype, fun x ↦ ⟨⟨x, h n ▸ Submodule.mem_top⟩, rfl⟩⟩
  have := HomologicalComplex.Hom.isIso_of_components (F.incl p)
  exact Subobject.mk_eq_top_of_isIso _

theorem subobject_eq_bot {p : ℤ} (h : ∀ n, F.sub p n = ⊥) : F.subobject p = ⊥ := by
  refine Subobject.mk_eq_bot_iff_zero.2 (HomologicalComplex.Hom.ext (funext fun n ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)))
  exact (Submodule.mem_bot R).1 (h n ▸ x.2)

/-- **The spectral sequence of the filtration from the page `E₁` on**: the spectral sequence of
TauCeti for the subobjects `F^p`. -/
abbrev spectralSequenceOne : CohomologicalSpectralSequence (ModuleCat.{v} R) 1 :=
  CochainComplex.decreasingFiltrationSpectralSequence F.subobject F.antitone_subobject

/-! ### Constructions -/

/-- A decreasing family of subobjects of `K` as a filtration by submodules. -/
@[simps]
def ofSubobjects (G : ℤ → Subobject K) (hG : Antitone G) : CochainFiltration K where
  sub p n := subobjectSubmodule (G p) n
  anti h n := subobjectSubmodule_mono (hG h) n
  d_mem p n m _ hx := d_mem_subobjectSubmodule (G p) n m hx

/-- A subobject of a complex of modules is determined by its submodules. -/
theorem subobject_ofSubobjects (G : ℤ → Subobject K) (hG : Antitone G) :
    (ofSubobjects G hG).subobject = G := by
  funext p
  let e (n : ℤ) : (ofSubobjects G hG).sub p n →ₗ[R]
      ((G p : CochainComplex (ModuleCat.{v} R) ℤ).X n) :=
    (LinearEquiv.ofInjective ((G p).arrow.f n).hom
      (injective_subobject_arrow (G p) n)).symm.toLinearMap
  have he (n : ℤ) (x) : (G p).arrow.f n (e n x) = x.1 :=
    congrArg Subtype.val ((LinearEquiv.ofInjective ((G p).arrow.f n).hom
      (injective_subobject_arrow (G p) n)).apply_symm_apply x)
  let φ : (ofSubobjects G hG).piece p ⟶ (G p : CochainComplex (ModuleCat.{v} R) ℤ) :=
    { f := fun n ↦ ModuleCat.ofHom (e n)
      comm' := fun n m _ ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
        refine injective_subobject_arrow (G p) m ?_
        have h := ConcreteCategory.congr_hom ((G p).arrow.comm n m) (e n x)
        refine h.symm.trans ?_
        exact (congrArg (K.d n m) (he n x)).trans
          (he m ⟨K.d n m x.1, (ofSubobjects G hG).d_mem p n m x.2⟩).symm) }
  have hφ : φ ≫ (G p).arrow = (ofSubobjects G hG).incl p :=
    HomologicalComplex.Hom.ext (funext fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ he n x))
  have (n : ℤ) : IsIso (φ.f n) := (ConcreteCategory.isIso_iff_bijective _).2
    (LinearEquiv.ofInjective ((G p).arrow.f n).hom
      (injective_subobject_arrow (G p) n)).symm.bijective
  have := HomologicalComplex.Hom.isIso_of_components φ
  exact (Subobject.mk_eq_mk_of_comm _ (G p).arrow (asIso φ) hφ).trans (Subobject.mk_arrow _)

/-- The filtration induced on the source of a cochain map `f : L ⟶ K`: the elements of `L` that
`f` maps into `F^p`. -/
@[simps]
def comap {L : CochainComplex (ModuleCat.{v} R) ℤ} (f : L ⟶ K) : CochainFiltration L where
  sub p n := (F.sub p n).comap (f.f n).hom
  anti h n := Submodule.comap_mono (F.anti h n)
  d_mem p n m x hx := by
    have h : K.d n m (f.f n x) = f.f m (L.d n m x) := ConcreteCategory.congr_hom (f.comm n m) x
    change f.f m (L.d n m x) ∈ F.sub p m
    rw [← h]
    exact F.d_mem p n m hx

section Embedding

variable {ι : Type*} {c : ComplexShape ι} (e : c.Embedding (ComplexShape.up ℤ))
  (L : HomologicalComplex (ModuleCat.{v} R) c)

/-- The degree `i` part of a complex `L` and the degree `e i` part of its extension by zero. -/
def extendEquiv {i : ι} {n : ℤ} (h : e.f i = n) : L.X i ≃ₗ[R] (L.extend e).X n :=
  (L.extendXIso e h).symm.toLinearEquiv

theorem d_extendEquiv {i j : ι} {n m : ℤ} (hi : e.f i = n) (hj : e.f j = m) (x : L.X i) :
    (L.extend e).d n m (extendEquiv e L hi x) = extendEquiv e L hj (L.d i j x) := by
  rw [L.extend_d_eq e hi hj]
  exact congrArg (fun u ↦ extendEquiv e L hj (L.d i j u))
    ((extendEquiv e L hi).symm_apply_apply x)

variable {e L}

/-- **Filtrations of complexes with other degrees.** Submodules `F^p L_i` of the terms of a
complex `L`, decreasing in `p` and preserved by the differential, give a filtration of the
extension of `L` by zero to a cochain complex with degrees in `ℤ`. -/
def ofEmbedding (S : ℤ → ∀ i, Submodule R (L.X i)) (hS : ∀ {p q : ℤ}, p ≤ q → ∀ i, S q i ≤ S p i)
    (hd : ∀ p i j (x : L.X i), x ∈ S p i → L.d i j x ∈ S p j) :
    CochainFiltration (L.extend e) where
  sub p n := ⨅ (i : ι) (h : e.f i = n), (S p i).comap (extendEquiv e L h).symm.toLinearMap
  anti h n := iInf₂_mono fun i _ ↦ Submodule.comap_mono (hS h i)
  d_mem p n m x hx := by
    simp only [Submodule.mem_iInf, Submodule.mem_comap] at hx ⊢
    intro j hj
    by_cases hn : ∃ i, e.f i = n
    · obtain ⟨i, hi⟩ := hn
      obtain ⟨x, rfl⟩ := (extendEquiv e L hi).surjective x
      have h := hx i hi
      rw [d_extendEquiv e L hi hj]
      change (extendEquiv e L hi).symm _ ∈ _ at h
      change (extendEquiv e L hj).symm _ ∈ _
      rw [LinearEquiv.symm_apply_apply] at h ⊢
      exact hd p i j x h
    · have := ModuleCat.subsingleton_of_isZero (L.isZero_extend_X e n fun i hi ↦ hn ⟨i, hi⟩)
      rw [Subsingleton.elim x 0, map_zero, map_zero]
      exact zero_mem _

variable (S : ℤ → ∀ i, Submodule R (L.X i)) (hS : ∀ {p q : ℤ}, p ≤ q → ∀ i, S q i ≤ S p i)
  (hd : ∀ p i j (x : L.X i), x ∈ S p i → L.d i j x ∈ S p j)

@[simp]
theorem extendEquiv_mem_ofEmbedding {p n : ℤ} {i : ι} (h : e.f i = n) (x : L.X i) :
    extendEquiv e L h x ∈ (ofEmbedding (e := e) S hS hd).sub p n ↔ x ∈ S p i := by
  simp only [ofEmbedding, Submodule.mem_iInf, Submodule.mem_comap]
  constructor
  · intro hx
    have := hx i h
    change (extendEquiv e L h).symm _ ∈ _ at this
    rwa [LinearEquiv.symm_apply_apply] at this
  · intro hx j hj
    obtain rfl := e.injective_f (h.trans hj.symm)
    change (extendEquiv e L h).symm _ ∈ _
    rwa [LinearEquiv.symm_apply_apply]

theorem isFiniteBetween_ofEmbedding {a b : ℤ} (h₀ : ∀ i, S a i = ⊤)
    (h₁ : ∀ i, S (b + 1) i = ⊥) : (ofEmbedding (e := e) S hS hd).IsFiniteBetween a b := by
  constructor <;> intro n <;> by_cases hn : ∃ i, e.f i = n
  · obtain ⟨i, hi⟩ := hn
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨x, rfl⟩ := (extendEquiv e L hi).surjective x
    rw [extendEquiv_mem_ofEmbedding, h₀]
    trivial
  · have := ModuleCat.subsingleton_of_isZero (L.isZero_extend_X e n fun i hi ↦ hn ⟨i, hi⟩)
    exact Subsingleton.elim _ _
  · obtain ⟨i, hi⟩ := hn
    refine eq_bot_iff.2 fun x hx ↦ ?_
    obtain ⟨x, rfl⟩ := (extendEquiv e L hi).surjective x
    rw [extendEquiv_mem_ofEmbedding, h₁, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _
  · have := ModuleCat.subsingleton_of_isZero (L.isZero_extend_X e n fun i hi ↦ hn ⟨i, hi⟩)
    exact Subsingleton.elim _ _

/-- If all terms of `L` are finitely generated, then so are those of its extension by zero. -/
theorem finite_extend_X (e : c.Embedding (ComplexShape.up ℤ))
    (L : HomologicalComplex (ModuleCat.{v} R) c) [∀ i, Module.Finite R (L.X i)] (n : ℤ) :
    Module.Finite R ((L.extend e).X n) := by
  by_cases hn : ∃ i, e.f i = n
  · obtain ⟨i, hi⟩ := hn
    exact Module.Finite.of_surjective _ (extendEquiv e L hi).surjective
  · have := ModuleCat.subsingleton_of_isZero (L.isZero_extend_X e n fun i hi ↦ hn ⟨i, hi⟩)
    exact Module.Finite.of_surjective (0 : R →ₗ[R] _) (Function.surjective_to_subsingleton _)

end Embedding

/-- A decreasing filtration of a cochain complex with degrees in `ℕ`, as a filtration of its
extension by zero. -/
abbrev ofNat {L : CochainComplex (ModuleCat.{v} R) ℕ} (S : ℤ → ∀ n, Submodule R (L.X n))
    (hS : ∀ {p q : ℤ}, p ≤ q → ∀ n, S q n ≤ S p n)
    (hd : ∀ p n m (x : L.X n), x ∈ S p n → L.d n m x ∈ S p m) :
    CochainFiltration (L.extend ComplexShape.embeddingUpNat) :=
  ofEmbedding S hS hd

/-- An increasing filtration `G_p` of a chain complex with degrees in `ℕ`, as the decreasing
filtration `F^p = G_{-p}` of the cochain complex `K` with `K^{-n} = L_n`. -/
abbrev ofChainNat {L : ChainComplex (ModuleCat.{v} R) ℕ} (G : ℤ → ∀ n, Submodule R (L.X n))
    (hG : ∀ {p q : ℤ}, p ≤ q → ∀ n, G p n ≤ G q n)
    (hd : ∀ p n m (x : L.X n), x ∈ G p n → L.d n m x ∈ G p m) :
    CochainFiltration (L.extend ComplexShape.embeddingDownNat) :=
  ofEmbedding (fun p ↦ G (-p)) (fun h ↦ hG (neg_le_neg h)) fun p ↦ hd (-p)

end CochainFiltration

end TopComb
