module

public import TopComb.SerrePages.SecondPage
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Page
public import TauCeti.Algebra.Homology.ModuleCat.ShortExact
import all TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing

/-!
# The pages of the spectral sequence of a tower of restrictions on representatives

Let `L → L j`, `j ∈ ℤ`, be a tower of restrictions (`TopComb.RestrictionTower`) of a complex of
modules over any ring, and `F^p = ker (L → L (p - 1))`. The pages of its spectral sequence have the
classical description by elements: with

`Z_r^{p,n} = {x ∈ Lⁿ | x ∈ F^p, d x ∈ F^{p+r}}`

there are surjective homomorphisms `φ : Z_r^{p,n} → E_r^{p,n-p}`, `r ≥ 1`, such that `φ x = 0` if
and only if `x - d w ∈ F^{p+1}` for some `w ∈ F^{p-r+1}`, and `d_r (φ x) = φ (d x)`
(`TopComb.RestrictionTower.exists_pageHom`). For `r = 1` this says that `E₁^{p,q}` is the cohomology
`H^{p+q}` of `ker (L p → L (p - 1))` and that `d₁` is induced by the coboundary of `L`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComposableArrows

open TauCeti (eIntHomOfLE)

universe v

namespace TopComb

variable {R : Type*} [Ring R]

/-- Elements of the subcomplex represent zero. -/
theorem RepresentsClass.of_subcomplex {A B : CochainComplex (ModuleCat.{v} R) ℤ} (i : A ⟶ B)
    (n : ℤ) (a : A.X n) : RepresentsClass i n (i.f n a) 0 :=
  ⟨0, by rw [map_zero, (cokernel_π_f_eq_zero_iff i n _).2 ⟨a, rfl⟩], map_zero _⟩

/-- The connecting map of the cokernels of `f`, `f ≫ g` and `g` on representatives: if `s`
represents `ξ` and `g t = d s`, then `t` represents `δ ξ`. -/
theorem RepresentsClass.connecting {A B C : CochainComplex (ModuleCat.{v} R) ℤ} (f : A ⟶ B)
    (g : B ⟶ C) [Mono g] (n : ℤ) {s : C.X n} {ξ : (cokernel g).homology n}
    (hs : RepresentsClass g n s ξ) {t : B.X (n + 1)} (ht : g.f (n + 1) t = C.d n (n + 1) s) :
    RepresentsClass f (n + 1) t
      ((TauCeti.kernelCokernelCompSequence_snakeInput_L₃_shortExact f g).δ n (n + 1) rfl ξ) := by
  obtain ⟨z, hz, rfl⟩ := hs
  have hS := TauCeti.kernelCokernelCompSequence_snakeInput_L₃_shortExact f g
  have hinj : Function.Injective (g.f (n + 1 + 1)) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hdt : B.d (n + 1) (n + 1 + 1) t = 0 := by
    refine hinj ?_
    have h₁ := ConcreteCategory.congr_hom (g.comm (n + 1) (n + 1 + 1)) t
    have h₂ := ConcreteCategory.congr_hom (C.d_comp_d n (n + 1) (n + 1 + 1)) s
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ht] at h₁
    rw [map_zero, ← h₁]
    exact h₂
  obtain ⟨-, z₁, hz₁, -⟩ := RepresentsClass.exists_class (i := f) rfl t ⟨0, by rw [map_zero, hdt]⟩
  refine ⟨z₁, hz₁, ?_⟩
  have hLg : cokernel.π (f ≫ g) ≫ (kernelCokernelCompSequence.snakeInput f g).L₃.g =
      cokernel.π g := by
    simp [kernelCokernelCompSequence.snakeInput]
  have hLf : cokernel.π f ≫ (kernelCokernelCompSequence.snakeInput f g).L₃.f =
      g ≫ cokernel.π (f ≫ g) := by
    simp [kernelCokernelCompSequence.snakeInput]
  refine (hS.moduleCat_δ_homologyπ n (n + 1) rfl z ((cokernel.π (f ≫ g)).f n s) ?_ z₁ ?_).symm
  · exact (congrArg (fun u ↦ (u.f n).hom s) hLg).trans hz.symm
  · refine (congrArg _ hz₁).trans ((congrArg (fun u ↦ (u.f (n + 1)).hom t) hLf).trans ?_)
    change (cokernel.π (f ≫ g)).f (n + 1) (g.f (n + 1) t) = _
    rw [ht]
    exact (cokernel_d_π (f ≫ g) n (n + 1) s).symm

section Filtration

variable {K : CochainComplex (ModuleCat.{v} R) ℤ} (F : ℤ → Subobject K) (hF : Monotone F)

local notation "P" => CochainComplex.filtrationFunctor F hF
local notation "arr" => CochainComplex.filtrationFunctorArrow F hF

/-- The element `x` of `Kⁿ` represents the element `η` of the page `E_r^{p,q}` of the spectral
sequence of the increasing filtration `F` (which starts with `r = 2`), where `n = p + q`: `x` lies
in `F_{q+1}` and `d x` in `F_{q-r+2}`, and `η` is the image of the class of `x` in
`Hⁿ(F_{q+1}/F_{q-r+2})`. -/
def RepresentsPage (r : ℤ) (hr : 2 ≤ r) (p q n : ℤ) (hn : n = p + q) (x : K.X n)
    (η : ((CochainComplex.spectralSequence (P)).page r).X (p, q)) : Prop :=
  ∃ y : ((P).obj ((q + 1 : ℤ) : EInt)).X n, (arr ((q + 1 : ℤ) : EInt)).f n y = x ∧
    ∃ ξ, RepresentsClass ((P).map (eIntHomOfLE (show q - r + 2 ≤ q + 1 by lia))) n y ξ ∧
      CochainComplex.toSpectralSequencePageX (P) r hr (p, q) (q - r + 2) (q + 1) rfl rfl n hn ξ = η

namespace RepresentsPage

variable {F hF} {r : ℤ} {hr : 2 ≤ r} {p q n : ℤ} {hn : n = p + q}

theorem exists_class {x : K.X n} (hx : x ∈ subobjectSubmodule (F (q + 1)) n)
    (hdx : K.d n (n + 1) x ∈ subobjectSubmodule (F (q - r + 2)) (n + 1)) :
    ∃ η, RepresentsPage F hF r hr p q n hn x η := by
  rw [← filtrationRange_coe F hF] at hx hdx
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨z, hz⟩ := hdx
  obtain ⟨ξ, hξ⟩ := RepresentsClass.exists_class
    (i := (P).map (eIntHomOfLE (show q - r + 2 ≤ q + 1 by lia))) rfl y ⟨z, by
      refine injective_filtrationFunctorArrow F hF _ (n + 1) ?_
      rw [filtrationFunctorArrow_map, filtrationFunctorArrow_d]
      exact hz⟩
  exact ⟨_, y, rfl, ξ, hξ, rfl⟩

theorem exists_rep (η) : ∃ x, RepresentsPage F hF r hr p q n hn x η ∧
    x ∈ subobjectSubmodule (F (q + 1)) n ∧
      K.d n (n + 1) x ∈ subobjectSubmodule (F (q - r + 2)) (n + 1) := by
  obtain ⟨ξ, hξ⟩ := (ModuleCat.epi_iff_surjective (CochainComplex.toSpectralSequencePageX (P) r hr
    (p, q) (q - r + 2) (q + 1) rfl rfl n hn)).1 inferInstance η
  obtain ⟨y, hy, z, hz⟩ := RepresentsClass.exists_rep (m := n + 1) ξ
  refine ⟨_, ⟨y, rfl, ξ, hy, hξ⟩, ?_, ?_⟩ <;> rw [← filtrationRange_coe F hF]
  · exact ⟨y, rfl⟩
  · refine ⟨z, ?_⟩
    change (arr ((q - r + 2 : ℤ) : EInt)).f (n + 1) z = _
    rw [← filtrationFunctorArrow_map F hF (eIntHomOfLE (show q - r + 2 ≤ q + 1 by lia)), hz,
      filtrationFunctorArrow_d]

theorem add {x x' : K.X n} {η η'} (h : RepresentsPage F hF r hr p q n hn x η)
    (h' : RepresentsPage F hF r hr p q n hn x' η') :
    RepresentsPage F hF r hr p q n hn (x + x') (η + η') := by
  obtain ⟨y, rfl, ξ, hξ, rfl⟩ := h
  obtain ⟨y', rfl, ξ', hξ', rfl⟩ := h'
  exact ⟨y + y', map_add _ _ _, ξ + ξ', hξ.add hξ', map_add _ _ _⟩

theorem sub {x x' : K.X n} {η η'} (h : RepresentsPage F hF r hr p q n hn x η)
    (h' : RepresentsPage F hF r hr p q n hn x' η') :
    RepresentsPage F hF r hr p q n hn (x - x') (η - η') := by
  obtain ⟨y, rfl, ξ, hξ, rfl⟩ := h
  obtain ⟨y', rfl, ξ', hξ', rfl⟩ := h'
  exact ⟨y - y', map_sub _ _ _, ξ - ξ', hξ.sub hξ', map_sub _ _ _⟩

theorem smul (a : R) {x : K.X n} {η} (h : RepresentsPage F hF r hr p q n hn x η) :
    RepresentsPage F hF r hr p q n hn (a • x) (a • η) := by
  obtain ⟨y, rfl, ξ, hξ, rfl⟩ := h
  exact ⟨a • y, map_smul _ _ _, a • ξ, hξ.smul a, map_smul _ _ _⟩

/-- A representative `x` of `η ∈ E_r^{p,q}` represents zero if and only if `x - d w ∈ F_q` for some
`w ∈ F_{q+r-1}`. -/
theorem eq_zero_iff {m : ℤ} (hm : m + 1 = n) {x : K.X n} {η}
    (h : RepresentsPage F hF r hr p q n hn x η) :
    η = 0 ↔ ∃ w ∈ subobjectSubmodule (F (q + r - 1)) m,
      x - K.d m n w ∈ subobjectSubmodule (F q) n := by
  obtain ⟨y, rfl, ξ, hξ, rfl⟩ := h
  let j := CochainComplex.fromSpectralSequencePageX (P) r hr (p, q) q (q + r - 1) rfl rfl n hn
  have hj : Function.Injective j := (ModuleCat.mono_iff_injective j).1 inferInstance
  have hcomp := ConcreteCategory.congr_hom
    (CochainComplex.toSpectralSequencePageX_fromSpectralSequencePageX (P) r hr (p, q)
      (q - r + 2) q (q + 1) (q + r - 1) rfl rfl rfl rfl n hn) ξ
  rw [ConcreteCategory.comp_apply] at hcomp
  have hmap := hξ.map ((P).map (eIntHomOfLE (show q - r + 2 ≤ q by lia)))
    ((P).map (eIntHomOfLE (show q + 1 ≤ q + r - 1 by lia))) (by simp only [← (P).map_comp]; rfl)
    (i' := (P).map (eIntHomOfLE (show q ≤ q + r - 1 by lia)))
  rw [← hj.eq_iff, map_zero]
  refine (Eq.congr_left hcomp).trans ?_
  simp only [← filtrationRange_coe F hF]
  constructor
  · intro h₀
    rw [h₀] at hmap
    obtain ⟨w, a, hw⟩ := hmap.exists_of_zero hm
    refine ⟨_, ⟨w, rfl⟩, a, ?_⟩
    have := congrArg ((arr ((q + r - 1 : ℤ) : EInt)).f n) hw
    rw [filtrationFunctorArrow_map, map_add, filtrationFunctorArrow_d,
      filtrationFunctorArrow_map] at this
    change (arr (q : EInt)).f n a = _
    rw [this]
    exact (add_sub_cancel_left _ _).symm
  · rintro ⟨_, ⟨w, rfl⟩, a, ha⟩
    refine hmap.unique ?_
    have h₁ := (RepresentsClass.d ((P).map (eIntHomOfLE (show q ≤ q + r - 1 by lia))) m n w).add
      (RepresentsClass.of_subcomplex ((P).map (eIntHomOfLE (show q ≤ q + r - 1 by lia))) n a)
    rw [add_zero] at h₁
    convert h₁ using 1
    refine injective_filtrationFunctorArrow F hF _ n ?_
    rw [filtrationFunctorArrow_map, map_add, filtrationFunctorArrow_d, filtrationFunctorArrow_map]
    exact eq_add_of_sub_eq' ha.symm

theorem unique {x : K.X n} {η η'} (h : RepresentsPage F hF r hr p q n hn x η)
    (h' : RepresentsPage F hF r hr p q n hn x η') : η = η' := by
  have h₀ := h.sub h'
  rw [sub_self] at h₀
  exact sub_eq_zero.1 ((h₀.eq_zero_iff (sub_add_cancel n 1)).2
    ⟨0, zero_mem _, by rw [map_zero, sub_zero]; exact zero_mem _⟩)

/-- **The differential `d_r` on representatives** is the differential of the filtered complex. -/
theorem page_d {x : K.X n} {η} (h : RepresentsPage F hF r hr p q n hn x η)
    (hdx : K.d n (n + 1) x ∈ subobjectSubmodule (F (q - r + 2)) (n + 1)) :
    RepresentsPage F hF r hr (p + r) (q - r + 1) (n + 1) (by lia) (K.d n (n + 1) x)
      (((CochainComplex.spectralSequence (P)).page r).d (p, q) (p + r, q - r + 1) η) := by
  have e₁ : q - r + 2 = q - r + 1 + 1 := by lia
  have e₂ : q - 2 * r + 3 = q - r + 1 - r + 2 := by lia
  have e₃ : q - r + 2 ≤ q + 1 := by lia
  have e₄ : q - 2 * r + 3 ≤ q - r + 2 := by lia
  obtain ⟨y, rfl, ξ, hξ, rfl⟩ := h
  rw [← filtrationRange_coe F hF] at hdx
  obtain ⟨t, ht⟩ := hdx
  -- the page object in the target, with the index `q - r + 2 = (q - r + 1) + 1`
  have key (c b a : ℤ) (hc : c = q - r + 1 + 1) (hb : b = q + 1) (ha : a = q - r + 1 - r + 2)
      (y : ((P).obj (b : EInt)).X n) (t : ((P).obj (c : EInt)).X (n + 1))
      (hcb : c ≤ b) (hac : a ≤ c)
      (ht : (arr (c : EInt)).f (n + 1) t = K.d n (n + 1) ((arr (b : EInt)).f n y))
      (ξ) (hξ : RepresentsClass ((P).map (eIntHomOfLE hcb)) n y ξ) :
      RepresentsPage F hF r hr (p + r) (q - r + 1) (n + 1) (by lia)
        (K.d n (n + 1) ((arr (b : EInt)).f n y))
        (CochainComplex.toSpectralSequencePageX (P) r hr (p + r, q - r + 1) a c ha hc
          (n + 1) (by dsimp; lia) ((TauCeti.kernelCokernelCompSequence_snakeInput_L₃_shortExact
            ((P).map (eIntHomOfLE hac)) ((P).map (eIntHomOfLE hcb))).δ n (n + 1) rfl ξ)) := by
    subst hc hb ha
    refine ⟨t, ht, _, hξ.connecting _ _ n ?_, rfl⟩
    refine injective_filtrationFunctorArrow F hF _ (n + 1) ?_
    rw [filtrationFunctorArrow_map, filtrationFunctorArrow_d]
    exact ht
  have hd := ConcreteCategory.congr_hom (CochainComplex.toSpectralSequencePageX_d (P) r hr p q
    (q - 2 * r + 3) (q - r + 2) (q + 1) rfl rfl rfl n hn) ξ
  have h := key (q - r + 2) (q + 1) (q - 2 * r + 3) e₁ rfl e₂ y t e₃ e₄ ht ξ hξ
  refine Eq.mp (congrArg _ ?_) h
  exact hd.symm

/-- `TopComb.RepresentsPage.page_d` with other expressions for the indices. -/
theorem page_d' {x : K.X n} {η} (h : RepresentsPage F hF r hr p q n hn x η) (p' q' n' : ℤ)
    (hp : p' = p + r) (hq : q' = q - r + 1) (hn' : n + 1 = n')
    (hdx : K.d n n' x ∈ subobjectSubmodule (F (q - r + 2)) n') :
    RepresentsPage F hF r hr p' q' n' (by lia) (K.d n n' x)
      (((CochainComplex.spectralSequence (P)).page r).d (p, q) (p', q') η) := by
  subst hp hq hn'
  exact h.page_d hdx

end RepresentsPage

end Filtration

namespace RestrictionTower

variable {L : CochainComplex (ModuleCat.{v} R) ℕ} (T : RestrictionTower L)

/-- The cochains `x ∈ Lⁿ` with `x ∈ F^p` and `d x ∈ F^{p+r}`, that is, `x` vanishes on `L (p - 1)`
and `d x` vanishes on `L (p + r - 1)`. -/
def pageCochains (r p : ℤ) (n : ℕ) : Submodule R (L.X n) :=
  LinearMap.ker ((T.res (p - 1)).f n).hom ⊓
    LinearMap.ker (((T.res (p + r - 1)).f (n + 1)).hom ∘ₗ (L.d n (n + 1)).hom)

theorem mem_pageCochains_iff {r p : ℤ} {n : ℕ} {x : L.X n} : x ∈ T.pageCochains r p n ↔
    (T.res (p - 1)).f n x = 0 ∧ (T.res (p + r - 1)).f (n + 1) (L.d n (n + 1) x) = 0 :=
  Iff.rfl

theorem d_mem_pageCochains {r p : ℤ} {n : ℕ} {x : L.X n} (hx : x ∈ T.pageCochains r p n) :
    L.d n (n + 1) x ∈ T.pageCochains r (p + r) (n + 1) := by
  refine ⟨hx.2, ?_⟩
  have h : L.d (n + 1) (n + 1 + 1) (L.d n (n + 1) x) = 0 :=
    ConcreteCategory.congr_hom (L.d_comp_d _ _ _) x
  change (T.res _).f _ (L.d (n + 1) (n + 1 + 1) (L.d n (n + 1) x)) = 0
  rw [h, map_zero]

/-- **The pages of the spectral sequence of a tower of restrictions**: for `r ≥ 1` there are
surjective homomorphisms `φ` from `{x ∈ Lⁿ | x ∈ F^p, d x ∈ F^{p+r}}` onto `E_r^{p,n-p}`, where
`F^p = ker (L → L (p - 1))`, such that `φ x = 0` if and only if `x - d w ∈ F^{p+1}` for some
`w ∈ F^{p-r+1}`, and `d_r (φ x) = φ (d x)`. -/
theorem exists_pageHom (r : ℤ) (hr : 1 ≤ r) :
    ∃ φ : ∀ (p : ℤ) (n : ℕ),
        T.pageCochains r p n →ₗ[R] (T.spectralSequence.page r hr).X (p, (n : ℤ) - p),
      (∀ p n, Function.Surjective (φ p n)) ∧
      (∀ (p : ℤ) (n : ℕ) x, φ p n x = 0 ↔ ∃ w : L.X (n - 1), (T.res (p - r)).f (n - 1) w = 0 ∧
        (T.res p).f n (x.1 - L.d (n - 1) n w) = 0) ∧
      ∀ (p : ℤ) (n : ℕ) x, (T.spectralSequence.page r hr).d (p, (n : ℤ) - p)
          (p + r, ((n + 1 : ℕ) : ℤ) - (p + r)) (φ p n x) =
        φ (p + r) (n + 1) ⟨L.d n (n + 1) x.1, T.d_mem_pageCochains x.2⟩ := by
  let G := T.increasingFiltration
  have hG : Monotone G := T.monotone_increasingFiltration
  have hmem (t s : ℤ) (hs : -t - 1 = s) (m : ℕ) (x : L.X m) :
      toExtend m x ∈ subobjectSubmodule (G t) (m : ℤ) ↔ (T.res s).f m x = 0 := by
    subst hs
    exact T.toExtend_mem_filtration _ _ _
  have hdmem (t s : ℤ) (hs : -t - 1 = s) (n : ℕ) (x : L.X n) :
      (L.extend ComplexShape.embeddingUpNat).d (n : ℤ) ((n : ℤ) + 1) (toExtend n x) ∈
        subobjectSubmodule (G t) ((n : ℤ) + 1) ↔ (T.res s).f (n + 1) (L.d n (n + 1) x) = 0 := by
    have h := hmem t s hs (n + 1) (L.d n (n + 1) x)
    rw [← d_toExtend] at h
    exact h
  -- representatives of the elements of `E_r^{p,n-p}`
  let Rep (p : ℤ) (n : ℕ) (x : L.X n)
      (η : (T.spectralSequence.page r hr).X (p, (n : ℤ) - p)) : Prop :=
    RepresentsPage G hG (r + 1) (by lia) (2 * p + ((n : ℤ) - p) + 1) (-p - 1) n (by lia)
      (toExtend n x) η
  have hex (p : ℤ) (n : ℕ) (x : T.pageCochains r p n) : ∃ η, Rep p n x.1 η :=
    RepresentsPage.exists_class ((hmem _ (p - 1) (by lia) n x.1).2 x.2.1)
      ((hdmem _ (p + r - 1) (by lia) n x.1).2 x.2.2)
  choose φ hφ using hex
  have hu {p : ℤ} {n : ℕ} {x : L.X n} {η η'} (h : Rep p n x η) (h' : Rep p n x η') : η = η' :=
    RepresentsPage.unique h h'
  refine ⟨fun p n ↦
    { toFun := φ p n
      map_add' := fun x y ↦ hu (hφ p n (x + y)) (by
        have h := RepresentsPage.add (hφ p n x) (hφ p n y)
        rwa [← map_add] at h)
      map_smul' := fun a x ↦ hu (hφ p n (a • x)) (by
        have h := RepresentsPage.smul a (hφ p n x)
        rwa [← map_smul] at h) }, fun p n η ↦ ?_, fun p n x ↦ ?_, fun p n x ↦ ?_⟩
  · obtain ⟨x, hx, hx₁, hx₂⟩ := RepresentsPage.exists_rep (F := G) (hF := hG) (r := r + 1)
      (hr := by lia) (p := 2 * p + ((n : ℤ) - p) + 1) (q := -p - 1) (n := (n : ℤ))
      (hn := by lia) η
    obtain ⟨x, rfl⟩ := (toExtend n).surjective x
    exact ⟨⟨x, (hmem _ (p - 1) (by lia) n x).1 hx₁, (hdmem _ (p + r - 1) (by lia) n x).1 hx₂⟩,
      hu (hφ p n _) hx⟩
  · refine (RepresentsPage.eq_zero_iff (sub_add_cancel (n : ℤ) 1) (hφ p n x)).trans ?_
    rcases n with _ | n
    · have hz : IsZero ((L.extend ComplexShape.embeddingUpNat).X (((0 : ℕ) : ℤ) - 1)) :=
        L.isZero_extend_X _ _ fun i hi ↦ by
          rw [ComplexShape.embeddingUpNat_f] at hi
          lia
      have := ModuleCat.subsingleton_of_isZero hz
      have hd (w : L.X (0 - 1)) : L.d (0 - 1) 0 w = 0 := by
        rw [L.shape _ _ (by simp)]
        rfl
      constructor
      · rintro ⟨w, -, hw⟩
        rw [Subsingleton.elim w 0, map_zero, sub_zero] at hw
        exact ⟨0, map_zero _, by rw [map_zero, sub_zero]; exact (hmem _ p (by lia) 0 x.1).1 hw⟩
      · rintro ⟨w, -, hw⟩
        rw [hd, sub_zero] at hw
        exact ⟨0, zero_mem _, by
          rw [map_zero, sub_zero]; exact (hmem _ p (by lia) 0 x.1).2 hw⟩
    · have key (m : ℤ) (hm : m = n) :
          (∃ w ∈ subobjectSubmodule (G (-p - 1 + (r + 1) - 1)) m, toExtend (n + 1) x.1 -
            (L.extend ComplexShape.embeddingUpNat).d m ((n + 1 : ℕ) : ℤ) w ∈
              subobjectSubmodule (G (-p - 1)) ((n + 1 : ℕ) : ℤ)) ↔
          ∃ w : L.X n, (T.res (p - r)).f n w = 0 ∧
            (T.res p).f (n + 1) (x.1 - L.d n (n + 1) w) = 0 := by
        subst hm
        rw [(toExtend n).surjective.exists]
        refine exists_congr fun w ↦ and_congr (hmem _ (p - r) (by lia) n w) ?_
        rw [d_toExtend, ← map_sub]
        exact hmem _ p (by lia) (n + 1) _
      exact key _ (by push_cast; lia)
  · refine hu ?_ (hφ (p + r) (n + 1) _)
    have h := RepresentsPage.page_d' (hφ p n x)
      (2 * (p + r) + (((n + 1 : ℕ) : ℤ) - (p + r)) + 1) (-(p + r) - 1) ((n + 1 : ℕ) : ℤ)
      (by push_cast; lia) (by lia) (by push_cast; rfl)
      (by rw [d_toExtend]; exact (hmem _ (p + r - 1) (by lia) (n + 1) _).2 x.2.2)
    rw [d_toExtend] at h
    exact h

end RestrictionTower

end TopComb
