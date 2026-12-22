module

public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.PullbackCup
public import TopComb.Cohomology.ThomArbitraryBase

/-!
# The Leray–Hirsch theorem over an arbitrary base

Let `π : X ⟶ Y` be a map, `Z ⊆ X`, and let `c p i ∈ Hᵖ(X, Z; K)`, `i : ι p`, be finitely many
classes in each degree `p`. The **Leray–Hirsch map** in degree `m` (`TopComb.pairLerayHirsch`) is

`∏_{p + q = m} ∏_{i : ι p} H^q(Y; M) ⟶ Hᵐ(X, Z; M)`, `(a_{p,q,i}) ↦ ∑ π^*a_{p,q,i} ⌣ c p i`,

the sum of the maps `a ↦ π^*a ⌣ u` (`TopPair.pullbackCup`) of the classes, each in the degree that
lands in `Hᵐ`. This file proves that it is bijective over an arbitrary base when it is bijective
over the open sets lying in the members of an open cover, and the coefficients are a field. This is
the Leray–Hirsch theorem (T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.(1.14),
p. 181; E. Spanier, *Algebraic Topology*, 5.7.9), whose local case for a product is TauCeti's
`TopCat.lerayHirschProdOfClasses_bijective`.

* `TopComb.bijective_pairLerayHirsch_union`: **the Mayer–Vietoris step**. For two pairs over the
  members of an open cover `{U, V}` of the base, if the maps over `U`, `V` and `U ∩ V` are bijective
  in every degree, so is the map over `Y`. Both Mayer–Vietoris sequences (TauCeti's
  `TopCat.singularCohomologyMayerVietorisδ` for the base,
  `TopCat.singularCohomologyPairMayerVietorisδ`
  for the pairs) are compared by the five lemma: the source of the Leray–Hirsch map is a product
  of copies of the cohomology of the base, shifted in degree, so its rows are exact because the
  Mayer–Vietoris sequence of the base is, and the maps commute with the connecting morphisms
  because `δ (a ⌣ c|) = δ a ⌣ c` (`TopCat.singularCohomologyPairMayerVietorisδ_singularCup`).
  This is the step for a family of classes in different degrees that the single-class version
  `TopPair.bijective_pullbackCup_union` of TauCeti does not cover.
* `TopComb.bijective_lerayHirschRestrict_union`: the step over the union of two open subsets of
  the base, for the maps `TopComb.lerayHirschRestrict` over subsets.
* `TopComb.bijective_lerayHirschRestrict_biUnion`: by induction, over every finite union of open
  sets each lying in a member of a cover on whose open subsets the maps are bijective.
* `TopComb.bijective_pairLerayHirsch_of_field`: over an arbitrary base, for field coefficients,
  by the colimit argument of `TopComb.bijective_pullbackCup_of_iUnion_field`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set TopCat

universe w

namespace TopComb

/-! ### The Leray–Hirsch map of a family of classes -/

/-- The indices of the Leray–Hirsch map in degree `m`: a degree `p` of the classes, a degree `q`
of the base with `p + q = m`, and a class `i : ι p`. -/
abbrev LHIndex (ι : ℕ → Type w) (m : ℕ) : Type w :=
  Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m}, ι pq.1.1

instance (m : ℕ) : Fintype {pq : ℕ × ℕ // pq.1 + pq.2 = m} :=
  Fintype.subtype (Finset.antidiagonal m) fun _ ↦ Finset.mem_antidiagonal

theorem LHIndex.add_eq {ι : ℕ → Type w} {m : ℕ} (j : LHIndex ι m) :
    j.1.1.2 + j.1.1.1 = m := by
  rw [add_comm]; exact j.1.2

variable {K : Type w} [CommRing K] (M : ModuleCat.{w} K) {ι : ℕ → Type w} [∀ p, Fintype (ι p)]

/-- The source of the Leray–Hirsch map in degree `m`: a family of classes of `H^q(Y; M)`, one for
every index `(p, q, i)` with `p + q = m`. -/
abbrev LHSource (Y : TopCat.{w}) (m : ℕ) : Type w :=
  ∀ j : LHIndex ι m, Y.singularCohomology (ModuleCat.of K K) K M j.1.1.2

/-- **The Leray–Hirsch map** of a pair `P`, a map `g : P.fst ⟶ Y` and classes
`c p i ∈ Hᵖ(P; K)` in degree `m`: `(a_{p,q,i}) ↦ ∑ g^*a_{p,q,i} ⌣ c p i`. -/
def pairLerayHirsch (P : TopPair.{w}) {Y : TopCat.{w}} (g : P.fst ⟶ Y)
    (c : ∀ p, ι p → P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p) (m : ℕ) :
    LHSource M (ι := ι) Y m →ₗ[K] P.singularCohomology (ModuleCat.of K K) K M m :=
  ∑ j : LHIndex ι m, P.pullbackCup M g j.1.1.1 j.1.1.2 m j.add_eq (c j.1.1.1 j.2) ∘ₗ
    LinearMap.proj j

theorem pairLerayHirsch_apply (P : TopPair.{w}) {Y : TopCat.{w}} (g : P.fst ⟶ Y)
    (c : ∀ p, ι p → P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p) (m : ℕ)
    (a : LHSource M (ι := ι) Y m) :
    pairLerayHirsch M P g c m a =
      ∑ j : LHIndex ι m, P.pullbackCup M g j.1.1.1 j.1.1.2 m j.add_eq (c j.1.1.1 j.2) (a j) := by
  simp [pairLerayHirsch]

/-- The map of sources induced by a family of maps of the coefficient modules of the base. -/
def lhSourceMap {Y Y' : TopCat.{w}} (f : Y ⟶ Y') (m : ℕ) :
    LHSource M (ι := ι) Y' m →ₗ[K] LHSource M (ι := ι) Y m :=
  LinearMap.pi fun j ↦ (TopCat.singularCohomologyMap f j.1.1.2).hom ∘ₗ LinearMap.proj j

omit [∀ p, Fintype (ι p)] in
@[simp]
theorem lhSourceMap_apply {Y Y' : TopCat.{w}} (f : Y ⟶ Y') (m : ℕ) (a : LHSource M (ι := ι) Y' m)
    (j : LHIndex ι m) : lhSourceMap M f m a j = TopCat.singularCohomologyMap f j.1.1.2 (a j) :=
  rfl

variable {M}

/-- **Naturality of the Leray–Hirsch map.** For a map of pairs `φ : P ⟶ P'` and maps
`g : P.fst ⟶ Y`, `g' : P'.fst ⟶ Y'`, `f : Y ⟶ Y'` with `φ ≫ g' = g ≫ f` on the ambient spaces,
the map of the classes `φ^*c` at `f^*a` is `φ^*` of the map of `c` at `a`. -/
theorem pairLerayHirsch_naturality {P P' : TopPair.{w}} (φ : P ⟶ P') {Y Y' : TopCat.{w}}
    (g : P.fst ⟶ Y) (g' : P'.fst ⟶ Y') (f : Y ⟶ Y') (hg : TopPair.Hom.fst φ ≫ g' = g ≫ f)
    (c : ∀ p, ι p → P'.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p) (m : ℕ)
    (a : LHSource M (ι := ι) Y' m) :
    pairLerayHirsch M P g (fun p i ↦ TopPair.singularCohomologyMap φ p (c p i)) m
        (lhSourceMap M f m a) =
      TopPair.singularCohomologyMap φ m (pairLerayHirsch M P' g' c m a) := by
  rw [pairLerayHirsch_apply, pairLerayHirsch_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ TopPair.pullbackCup_naturality φ g g' f hg _ _ _

/-- Bijectivity of the Leray–Hirsch map is invariant under isomorphisms `φ : P ⟶ P'` of pairs and
`f : Y ⟶ Y'` of bases with `φ ≫ g' = g ≫ f`. -/
theorem bijective_pairLerayHirsch_iff_of_isIso {P P' : TopPair.{w}} (φ : P ⟶ P') {Y Y' : TopCat.{w}}
    {g : P.fst ⟶ Y} {g' : P'.fst ⟶ Y'} (f : Y ⟶ Y') [IsIso φ] [IsIso f]
    (hg : TopPair.Hom.fst φ ≫ g' = g ≫ f)
    (c : ∀ p, ι p → P'.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p) (m : ℕ) :
    Function.Bijective (pairLerayHirsch M P g
        (fun p i ↦ TopPair.singularCohomologyMap φ p (c p i)) m) ↔
      Function.Bijective (pairLerayHirsch M P' g' c m) := by
  have hf : Function.Bijective (lhSourceMap M (ι := ι) f m) := by
    have hf' (q : ℕ) : Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of K K)
        (k := K) (M := M) f q) :=
      ((TauCeti.singularCohomologyFunctor _ K _ q).mapIso (asIso f).op).toLinearEquiv.bijective
    refine ⟨fun a b hab ↦ funext fun j ↦ (hf' _).1 (congrFun hab j), fun b ↦ ?_⟩
    choose a ha using fun j : LHIndex ι m ↦ (hf' j.1.1.2).2 (b j)
    exact ⟨a, funext ha⟩
  have hφ : Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) φ m) :=
    ((TopPair.singularCohomologyFunctor _ K _ m).mapIso (asIso φ).op).toLinearEquiv.bijective
  have hc : ⇑(pairLerayHirsch M P g (fun p i ↦ TopPair.singularCohomologyMap φ p (c p i)) m) ∘
      lhSourceMap M f m = TopPair.singularCohomologyMap φ m ∘ pairLerayHirsch M P' g' c m :=
    funext fun a ↦ pairLerayHirsch_naturality φ g g' f hg c m a
  constructor
  · intro h'
    have := h'.comp hf
    rw [hc] at this
    exact (Function.Bijective.of_comp_iff' hφ _).1 this
  · intro h'
    have := hφ.comp h'
    rw [← hc] at this
    exact (Function.Bijective.of_comp_iff _ hf).1 this

/-! ### Exact rows of sources -/

section Rows

variable (ι) {A B C : ℕ → Type*} [∀ q, AddCommGroup (A q)] [∀ q, Module K (A q)]
  [∀ q, AddCommGroup (B q)] [∀ q, Module K (B q)] [∀ q, AddCommGroup (C q)]
  [∀ q, Module K (C q)]

/-- A family of linear maps `A q → B q`, applied in each component of the indices of degree `m`. -/
def lhMap (m : ℕ) (f : ∀ q, A q →ₗ[K] B q) :
    (∀ j : LHIndex ι m, A j.1.1.2) →ₗ[K] ∀ j : LHIndex ι m, B j.1.1.2 :=
  LinearMap.pi fun j ↦ f j.1.1.2 ∘ₗ LinearMap.proj j

omit [∀ p, Fintype (ι p)] in
@[simp]
theorem lhMap_apply (m : ℕ) (f : ∀ q, A q →ₗ[K] B q) (a : ∀ j : LHIndex ι m, A j.1.1.2)
    (j : LHIndex ι m) : lhMap ι m f a j = f j.1.1.2 (a j) :=
  rfl

/-- The index of degree `m + 1` with the same class and the base degree raised by one. -/
def LHIndex.shift {m : ℕ} : LHIndex ι m → LHIndex ι (m + 1)
  | ⟨⟨(p, q), h⟩, i⟩ => ⟨⟨(p, q + 1), by simp only at h ⊢; omega⟩, i⟩

omit [∀ p, Fintype (ι p)] in
theorem LHIndex.shift_injective (m : ℕ) : Function.Injective (LHIndex.shift ι (m := m)) := by
  rintro ⟨⟨⟨p, q⟩, h⟩, i⟩ ⟨⟨⟨p', q'⟩, h'⟩, i'⟩ he
  simp only [LHIndex.shift, Sigma.mk.injEq, Subtype.mk.injEq, Prod.mk.injEq,
    Nat.add_right_cancel_iff] at he
  obtain ⟨⟨rfl, rfl⟩, he⟩ := he
  simp only [heq_eq_eq] at he
  subst he
  rfl

/-- The function underlying `TopComb.lhShift`. -/
def lhShiftFun (m : ℕ) (d : ∀ q, A q →ₗ[K] B (q + 1)) (a : ∀ j : LHIndex ι m, A j.1.1.2) :
    ∀ j : LHIndex ι (m + 1), B j.1.1.2
  | ⟨⟨(_, 0), _⟩, _⟩ => 0
  | ⟨⟨(p, q + 1), h⟩, i⟩ => d q (a ⟨⟨(p, q), by simp only at h ⊢; omega⟩, i⟩)

/-- A family of linear maps `A q → B (q + 1)`, applied from the indices of degree `m` to those of
degree `m + 1` raising the base degree; the components of base degree `0` vanish. -/
def lhShift (m : ℕ) (d : ∀ q, A q →ₗ[K] B (q + 1)) :
    (∀ j : LHIndex ι m, A j.1.1.2) →ₗ[K] ∀ j : LHIndex ι (m + 1), B j.1.1.2 where
  toFun := lhShiftFun ι m d
  map_add' a b := by
    funext ⟨⟨⟨p, q⟩, h⟩, i⟩
    cases q <;> simp [lhShiftFun]
  map_smul' r a := by
    funext ⟨⟨⟨p, q⟩, h⟩, i⟩
    cases q <;> simp [lhShiftFun]

omit [∀ p, Fintype (ι p)] in
theorem lhShift_apply_shift (m : ℕ) (d : ∀ q, A q →ₗ[K] B (q + 1))
    (a : ∀ j : LHIndex ι m, A j.1.1.2) (j : LHIndex ι m) :
    lhShift ι m d a (j.shift ι) = d j.1.1.2 (a j) := by
  obtain ⟨⟨⟨p, q⟩, h⟩, i⟩ := j
  rfl

omit [∀ p, Fintype (ι p)] in
theorem lhShift_apply_of_not_mem_range (m : ℕ) (d : ∀ q, A q →ₗ[K] B (q + 1))
    (a : ∀ j : LHIndex ι m, A j.1.1.2) (j : LHIndex ι (m + 1))
    (hj : j ∉ Set.range (LHIndex.shift ι (m := m))) : lhShift ι m d a j = 0 := by
  obtain ⟨⟨⟨p, q⟩, h⟩, i⟩ := j
  cases q with
  | zero => rfl
  | succ q =>
    exact absurd ⟨⟨⟨(p, q), by simp only at h ⊢; omega⟩, i⟩, rfl⟩ hj

omit [∀ p, Fintype (ι p)] in
/-- Componentwise exact families give exact maps of sources. -/
theorem exact_lhMap (m : ℕ) (f : ∀ q, A q →ₗ[K] B q) (g : ∀ q, B q →ₗ[K] C q)
    (h : ∀ q, Function.Exact (f q) (g q)) : Function.Exact (lhMap ι m f) (lhMap ι m g) := by
  intro y
  constructor
  · intro hy
    choose x hx using fun j : LHIndex ι m ↦ (h j.1.1.2 (y j)).1 (congrFun hy j)
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    exact funext fun j ↦ (h j.1.1.2).apply_apply_eq_zero (x j)

omit [∀ p, Fintype (ι p)] in
/-- Exactness at the source of a shift. -/
theorem exact_lhMap_lhShift (m : ℕ) (f : ∀ q, A q →ₗ[K] B q) (d : ∀ q, B q →ₗ[K] C (q + 1))
    (h : ∀ q, Function.Exact (f q) (d q)) : Function.Exact (lhMap ι m f) (lhShift ι m d) := by
  intro y
  constructor
  · intro hy
    choose x hx using fun j : LHIndex ι m ↦
      (h j.1.1.2 (y j)).1 ((lhShift_apply_shift ι m d y j).symm.trans (congrFun hy _))
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    funext ⟨⟨⟨p, q⟩, hpq⟩, i⟩
    cases q with
    | zero => rfl
    | succ q => exact (h q).apply_apply_eq_zero _

omit [∀ p, Fintype (ι p)] in
/-- Exactness at the target of a shift, when the next map is injective in degree `0`. -/
theorem exact_lhShift_lhMap (m : ℕ) (d : ∀ q, A q →ₗ[K] B (q + 1)) (g : ∀ q, B q →ₗ[K] C q)
    (h : ∀ q, Function.Exact (d q) (g (q + 1))) (h₀ : Function.Injective (g 0)) :
    Function.Exact (lhShift ι m d) (lhMap ι (m + 1) g) := by
  intro z
  constructor
  · intro hz
    choose x hx using fun j : LHIndex ι m ↦
      (h j.1.1.2 (z (j.shift ι))).1 (congrFun hz (j.shift ι))
    refine ⟨x, funext fun j ↦ ?_⟩
    obtain ⟨⟨⟨p, q⟩, hpq⟩, i⟩ := j
    cases q with
    | zero => exact h₀ ((map_zero _).trans (congrFun hz ⟨⟨(p, 0), hpq⟩, i⟩).symm)
    | succ q => exact hx ⟨⟨(p, q), by simp only at hpq ⊢; omega⟩, i⟩
  · rintro ⟨x, rfl⟩
    funext ⟨⟨⟨p, q⟩, hpq⟩, i⟩
    cases q with
    | zero => exact map_zero (g 0)
    | succ q => exact (h q).apply_apply_eq_zero _

end Rows

/-! ### Products in place of biproducts -/

section Biprod

variable {A B C D : ModuleCat.{w} K}

theorem biprod_lift_comp_biprodIsoProd_hom (f : A ⟶ B) (g : A ⟶ C) :
    (biprod.lift f g ≫ (ModuleCat.biprodIsoProd B C).hom).hom = f.hom.prod g.hom := by
  have : biprod.lift f g =
      ModuleCat.ofHom (f.hom.prod g.hom) ≫ (ModuleCat.biprodIsoProd B C).inv := by
    apply biprod.hom_ext
    · rw [biprod.lift_fst, Category.assoc, ModuleCat.biprodIsoProd_inv_comp_fst]; rfl
    · rw [biprod.lift_snd, Category.assoc, ModuleCat.biprodIsoProd_inv_comp_snd]; rfl
  rw [this, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem biprodIsoProd_inv_comp_biprod_desc (f : B ⟶ A) (g : C ⟶ A) :
    ((ModuleCat.biprodIsoProd B C).inv ≫ biprod.desc f g).hom = f.hom.coprod g.hom := by
  rw [biprod.desc_eq, Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
    ModuleCat.biprodIsoProd_inv_comp_fst, ModuleCat.biprodIsoProd_inv_comp_snd]
  ext x <;> simp

/-- Exactness survives composing the second map with an isomorphism. -/
theorem exact_comp_iso_hom {f : A ⟶ B} {g : B ⟶ C} (h : Function.Exact f.hom g.hom)
    (e : C ≅ D) : Function.Exact f.hom (g ≫ e.hom).hom := fun y ↦ by
  rw [← h y, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact ⟨fun hy ↦ e.toLinearEquiv.injective (hy.trans (map_zero _).symm), fun hy ↦ by
    simp only [hy, map_zero]⟩

/-- Exactness survives composing the first map with an isomorphism. -/
theorem exact_iso_inv_comp {f : B ⟶ C} {g : C ⟶ D} (h : Function.Exact f.hom g.hom)
    (e : B ≅ A) : Function.Exact (e.inv ≫ f).hom g.hom := fun y ↦ by
  rw [h y]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e.hom x, by simp⟩
  · rintro ⟨x, rfl⟩
    exact ⟨e.inv x, rfl⟩

/-- Exactness survives replacing the middle object by an isomorphic one. -/
theorem exact_middle_iso {f : A ⟶ B} {g : B ⟶ C} (h : Function.Exact f.hom g.hom)
    (e : B ≅ D) : Function.Exact (f ≫ e.hom).hom (e.inv ≫ g).hom := fun y ↦ by
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, h (e.inv y), Set.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [hx]; simp⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, by simp⟩

theorem biprodIsoProd_inv_comp_hom (F : B ⊞ C ⟶ A) :
    ((ModuleCat.biprodIsoProd B C).inv ≫ F).hom =
      (biprod.inl ≫ F).hom.coprod (biprod.inr ≫ F).hom := by
  have hF : F = biprod.desc (biprod.inl ≫ F) (biprod.inr ≫ F) :=
    biprod.hom_ext' _ _ (by simp) (by simp)
  conv_lhs => rw [hF]
  exact biprodIsoProd_inv_comp_biprod_desc _ _

theorem comp_biprodIsoProd_hom (G : A ⟶ B ⊞ C) :
    (G ≫ (ModuleCat.biprodIsoProd B C).hom).hom =
      (G ≫ biprod.fst).hom.prod (G ≫ biprod.snd).hom := by
  have hG : G = biprod.lift (G ≫ biprod.fst) (G ≫ biprod.snd) :=
    biprod.hom_ext _ _ (by simp) (by simp)
  conv_lhs => rw [hG]
  exact biprod_lift_comp_biprodIsoProd_hom _ _

end Biprod

section Split

variable (ι)

omit [∀ p, Fintype (ι p)] in
theorem injective_lhMap_zero {A₁ B₁ : ℕ → Type*} [∀ q, AddCommGroup (A₁ q)] [∀ q, Module K (A₁ q)]
    [∀ q, AddCommGroup (B₁ q)] [∀ q, Module K (B₁ q)] (f : ∀ q, A₁ q →ₗ[K] B₁ q)
    (hf : Function.Injective (f 0)) : Function.Injective (lhMap ι 0 f) := by
  intro a b hab
  funext j
  obtain ⟨⟨⟨p, q⟩, h⟩, i⟩ := j
  obtain rfl : q = 0 := by simp only at h; omega
  exact hf (congrFun hab ⟨⟨(p, 0), h⟩, i⟩)

omit [∀ p, Fintype (ι p)] in
theorem bijective_lhSplit {A₁ B₁ : ℕ → Type*} [∀ q, AddCommGroup (A₁ q)] [∀ q, Module K (A₁ q)]
    [∀ q, AddCommGroup (B₁ q)] [∀ q, Module K (B₁ q)] {N₁ N₂ : Type*} [AddCommGroup N₁]
    [Module K N₁] [AddCommGroup N₂] [Module K N₂] (m : ℕ)
    {f : (∀ j : LHIndex ι m, A₁ j.1.1.2) →ₗ[K] N₁} {g : (∀ j : LHIndex ι m, B₁ j.1.1.2) →ₗ[K] N₂}
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective ((f ∘ₗ lhMap ι m fun q ↦ LinearMap.fst K (A₁ q) (B₁ q)).prod
      (g ∘ₗ lhMap ι m fun q ↦ LinearMap.snd K (A₁ q) (B₁ q))) := by
  refine ⟨fun z z' h ↦ ?_, fun y ↦ ?_⟩
  · have h₁ := hf.1 (congrArg Prod.fst h :)
    have h₂ := hg.1 (congrArg Prod.snd h :)
    funext j
    exact Prod.ext (congrFun h₁ j) (congrFun h₂ j)
  · obtain ⟨a, ha⟩ := hf.2 y.1
    obtain ⟨b, hb⟩ := hg.2 y.2
    exact ⟨fun j ↦ (a j, b j), Prod.ext ha hb⟩

end Split

/-! ### The Mayer–Vietoris step -/

section MayerVietoris

attribute [local instance] TopPair.mono_toSSetPair_map_ofInclusionMap_inclusion_left
  TopPair.mono_toSSetPair_map_ofInclusionMap_inclusion_right

variable {X Y : TopCat.{w}} (π : X ⟶ Y) {U' V' : Set X} {A B : Set X} (hAU : A ⊆ U')
  (hBV : B ⊆ V') {U V : Set Y} (hπU : MapsTo π U' U) (hπV : MapsTo π V' V)

/-- The restrictions `Hᵠ(Y) → Hᵠ(U) × Hᵠ(V)`. -/
abbrev baseToProd (U V : Set Y) (q : ℕ) :=
  (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
    (ofHom (ContinuousMap.subtypeVal U)) q).hom.prod
  (TopCat.singularCohomologyMap (ofHom (ContinuousMap.subtypeVal V)) q).hom

/-- The difference of restrictions `Hᵠ(U) × Hᵠ(V) → Hᵠ(U ∩ V)`. -/
abbrev baseFromProd (U V : Set Y) (q : ℕ) :=
  (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
    (ofHom (ContinuousMap.inclusion (inter_subset_left (s := U) (t := V)))) q).hom.coprod
  (-(TopCat.singularCohomologyMap (ofHom (ContinuousMap.inclusion
    (inter_subset_right (s := U) (t := V)))) q).hom)

/-- The restrictions `Hᵐ(U' ∪ V', A ∪ B) → Hᵐ(U', A) × Hᵐ(V', B)`. -/
abbrev pairToProd (m : ℕ) :=
  (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
    (leftToUnionMap hAU hBV) m).hom.prod
  (TopPair.singularCohomologyMap (rightToUnionMap hAU hBV) m).hom

/-- The difference of restrictions `Hᵐ(U', A) × Hᵐ(V', B) → Hᵐ(U' ∩ V', A ∩ B)`. -/
abbrev pairFromProd (m : ℕ) :=
  (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
    (interToLeftMap hAU hBV) m).hom.coprod
  (-(TopPair.singularCohomologyMap (interToRightMap hAU hBV) m).hom)

/-- The restriction `U' ⟶ U` of `π`. -/
abbrev mvRestrictLeft : (TopPair.ofInclusion hAU).fst ⟶ TopCat.of U :=
  TopCat.ofHom ⟨hπU.restrict, π.hom.continuous.restrict hπU⟩

/-- The restriction `V' ⟶ V` of `π`. -/
abbrev mvRestrictRight : (TopPair.ofInclusion hBV).fst ⟶ TopCat.of V :=
  TopCat.ofHom ⟨hπV.restrict, π.hom.continuous.restrict hπV⟩

/-- The restriction `U' ∩ V' ⟶ U ∩ V` of `π`. -/
abbrev mvRestrictInter :
    (TopPair.ofInclusion (inter_subset_inter hAU hBV)).fst ⟶ TopCat.of ↥(U ∩ V) :=
  TopCat.ofHom ⟨(hπU.inter_inter hπV).restrict, π.hom.continuous.restrict (hπU.inter_inter hπV)⟩

/-- The restriction `U' ∪ V' ⟶ Y` of `π`. -/
abbrev mvRestrictUnion : (TopPair.ofInclusion (union_subset_union hAU hBV)).fst ⟶ Y :=
  TopCat.ofHom (ContinuousMap.subtypeVal (U' ∪ V')) ≫ π

variable (c : ∀ p, ι p → (TopPair.ofInclusion (union_subset_union hAU hBV)).singularCohomology
  (ModuleCat.of K K) K (ModuleCat.of K K) p)

/-- The Leray–Hirsch map over `Y`, for the pair `(U' ∪ V', A ∪ B)`. -/
abbrev lhUnion (m : ℕ) :=
  pairLerayHirsch M (TopPair.ofInclusion (union_subset_union hAU hBV))
    (mvRestrictUnion π hAU hBV) c m

/-- The Leray–Hirsch map over `U`, for the pair `(U', A)`. -/
abbrev lhLeft (m : ℕ) :=
  pairLerayHirsch M (TopPair.ofInclusion hAU) (mvRestrictLeft π hAU hπU)
    (fun p i ↦ TopPair.singularCohomologyMap (leftToUnionMap hAU hBV) p (c p i)) m

/-- The Leray–Hirsch map over `V`, for the pair `(V', B)`. -/
abbrev lhRight (m : ℕ) :=
  pairLerayHirsch M (TopPair.ofInclusion hBV) (mvRestrictRight π hBV hπV)
    (fun p i ↦ TopPair.singularCohomologyMap (rightToUnionMap hAU hBV) p (c p i)) m

/-- The Leray–Hirsch map over `U ∩ V`, for the pair `(U' ∩ V', A ∩ B)`. -/
abbrev lhInter (m : ℕ) :=
  pairLerayHirsch M (TopPair.ofInclusion (inter_subset_inter hAU hBV))
    (mvRestrictInter π hAU hBV hπU hπV)
    (fun p i ↦ TopPair.singularCohomologyMap (interToUnionMap hAU hBV) p (c p i)) m

/-- The Leray–Hirsch maps over `U` and `V` on a family of pairs of classes. -/
def lhSplit (m : ℕ) :
    (∀ j : LHIndex ι m, (of U).singularCohomology (ModuleCat.of K K) K M j.1.1.2 ×
      (of V).singularCohomology (ModuleCat.of K K) K M j.1.1.2) →ₗ[K]
      (TopPair.ofInclusion hAU).singularCohomology (ModuleCat.of K K) K M m ×
        (TopPair.ofInclusion hBV).singularCohomology (ModuleCat.of K K) K M m :=
  (lhLeft π hAU hBV hπU c m ∘ₗ lhMap ι m fun q ↦ LinearMap.fst K
      ((of U).singularCohomology (ModuleCat.of K K) K M q)
      ((of V).singularCohomology (ModuleCat.of K K) K M q)).prod
    (lhRight π hAU hBV hπV c m ∘ₗ lhMap ι m fun q ↦ LinearMap.snd K
      ((of U).singularCohomology (ModuleCat.of K K) K M q)
      ((of V).singularCohomology (ModuleCat.of K K) K M q))

/-- The Leray–Hirsch maps commute with the restrictions. -/
theorem lh_toProd_comm (m : ℕ) :
    pairToProd (M := M) hAU hBV m ∘ₗ lhUnion π hAU hBV c m =
      lhSplit π hAU hBV hπU hπV c m ∘ₗ lhMap ι m (baseToProd (M := M) U V) := by
  ext a
  · exact (pairLerayHirsch_naturality (leftToUnionMap hAU hBV) _ _
      (ofHom (ContinuousMap.subtypeVal U)) (by rw [TopPair.ofInclusionMap_fst]; rfl) c m a).symm
  · exact (pairLerayHirsch_naturality (rightToUnionMap hAU hBV) _ _
      (ofHom (ContinuousMap.subtypeVal V)) (by rw [TopPair.ofInclusionMap_fst]; rfl) c m a).symm

/-- The Leray–Hirsch maps commute with the differences of restrictions. -/
theorem lh_fromProd_comm (m : ℕ) :
    pairFromProd (M := M) hAU hBV m ∘ₗ lhSplit π hAU hBV hπU hπV c m =
      lhInter π hAU hBV hπU hπV c m ∘ₗ lhMap ι m (baseFromProd (M := M) U V) := by
  refine LinearMap.ext fun z ↦ ?_
  have hL : (fun p i ↦ TopPair.singularCohomologyMap (interToUnionMap hAU hBV) p (c p i)) =
      fun p i ↦ TopPair.singularCohomologyMap (interToLeftMap hAU hBV) p
        (TopPair.singularCohomologyMap (leftToUnionMap hAU hBV) p (c p i)) := by
    funext p i
    rw [← TopPair.singularCohomologyMap_comp_apply, interToLeftMap_comp_leftToUnionMap]
  have hR : (fun p i ↦ TopPair.singularCohomologyMap (interToUnionMap hAU hBV) p (c p i)) =
      fun p i ↦ TopPair.singularCohomologyMap (interToRightMap hAU hBV) p
        (TopPair.singularCohomologyMap (rightToUnionMap hAU hBV) p (c p i)) := by
    funext p i
    rw [← TopPair.singularCohomologyMap_comp_apply, interToRightMap_comp_rightToUnionMap]
  have e₁ := pairLerayHirsch_naturality (interToLeftMap hAU hBV)
    (mvRestrictInter π hAU hBV hπU hπV) (mvRestrictLeft π hAU hπU)
    (ofHom (ContinuousMap.inclusion (inter_subset_left (s := U) (t := V))))
    (by rw [TopPair.ofInclusionMap_fst]; rfl)
    (fun p i ↦ TopPair.singularCohomologyMap (leftToUnionMap hAU hBV) p (c p i)) m
    (fun j ↦ (z j).1)
  have e₂ := pairLerayHirsch_naturality (interToRightMap hAU hBV)
    (mvRestrictInter π hAU hBV hπU hπV) (mvRestrictRight π hBV hπV)
    (ofHom (ContinuousMap.inclusion (inter_subset_right (s := U) (t := V))))
    (by rw [TopPair.ofInclusionMap_fst]; rfl)
    (fun p i ↦ TopPair.singularCohomologyMap (rightToUnionMap hAU hBV) p (c p i)) m
    (fun j ↦ (z j).2)
  rw [← hL] at e₁
  rw [← hR] at e₂
  have hz : lhMap ι m (baseFromProd (M := M) U V) z =
      lhSourceMap M (ofHom (ContinuousMap.inclusion (inter_subset_left (s := U) (t := V)))) m
          (fun j ↦ (z j).1) -
        lhSourceMap M (ofHom (ContinuousMap.inclusion (inter_subset_right (s := U) (t := V)))) m
          (fun j ↦ (z j).2) := by
    funext j
    simp [baseFromProd, sub_eq_add_neg]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hz, map_sub, e₁, e₂, sub_eq_add_neg]
  rfl

variable (hU' : IsOpen U') (hV' : IsOpen V') (hUV' : U' ∪ V' = univ)
  (hA : IsOpen ((↑) ⁻¹' A : Set ↥(A ∪ B))) (hB : IsOpen ((↑) ⁻¹' B : Set ↥(A ∪ B)))
  (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)

include hUV' in
/-- The map `a ↦ π^*a ⌣ u` over `U ∩ V` and over `Y` commute with the connecting morphisms. -/
theorem pairMayerVietorisδ_pullbackCup {n q mq m : ℕ} (hq : q + n = mq) (hm : mq + 1 = m)
    (h : q + 1 + n = m)
    (u : (TopPair.ofInclusion (union_subset_union hAU hBV)).singularCohomology (ModuleCat.of K K)
      K (ModuleCat.of K K) n)
    (a : (of ↥(U ∩ V)).singularCohomology (ModuleCat.of K K) K M q) :
    singularCohomologyPairMayerVietorisδ (ModuleCat.of K K) K M hAU hBV
        (hU'.preimage continuous_subtype_val) (hV'.preimage continuous_subtype_val) hA hB mq m hm
        ((TopPair.ofInclusion (inter_subset_inter hAU hBV)).pullbackCup M
          (mvRestrictInter π hAU hBV hπU hπV) n q mq hq
          (TopPair.singularCohomologyMap (interToUnionMap hAU hBV) n u) a) =
      (TopPair.ofInclusion (union_subset_union hAU hBV)).pullbackCup M
        (mvRestrictUnion π hAU hBV) n (q + 1) m h u
        (singularCohomologyMayerVietorisδ (ModuleCat.of K K) K M hU hV hUV q (q + 1) rfl a) := by
  simp only [TopPair.pullbackCup_apply]
  refine (singularCohomologyPairMayerVietorisδ_singularCup K hU' hV' hUV' hAU hBV hA hB
    (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom hq rfl hm h
    (TopCat.singularCohomologyMap (mvRestrictInter π hAU hBV hπU hπV) q a) u).trans ?_
  refine congrArg (fun x ↦ (TopPair.ofInclusion (union_subset_union hAU hBV)).singularCup K
    (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom (q + 1) n m h x u) ?_
  have e₁ := ConcreteCategory.congr_hom (singularCohomologyMayerVietorisδ_naturality
    (ModuleCat.of K K) K M hU' hV' hUV' hU hV hUV π hπU hπV q (q + 1) rfl) a
  have e₂ := ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
    (TopCat.ofHom (ContinuousMap.subtypeVal (U' ∪ V'))) π (q + 1))
    (singularCohomologyMayerVietorisδ (ModuleCat.of K K) K M hU hV hUV q (q + 1) rfl a)
  simp only [ConcreteCategory.comp_apply] at e₁ e₂
  exact (congrArg (TopCat.singularCohomologyMap
    (TopCat.ofHom (ContinuousMap.subtypeVal (U' ∪ V'))) (q + 1)) e₁).symm.trans e₂.symm

include hUV' in
/-- The Leray–Hirsch maps over `U ∩ V` and over `Y` commute with the connecting morphisms. -/
theorem lh_δ_comm (m : ℕ) :
    (singularCohomologyPairMayerVietorisδ (ModuleCat.of K K) K M hAU hBV
        (hU'.preimage continuous_subtype_val) (hV'.preimage continuous_subtype_val) hA hB m
        (m + 1) rfl).hom ∘ₗ lhInter π hAU hBV hπU hπV c m =
      lhUnion π hAU hBV c (m + 1) ∘ₗ lhShift ι
        (A := fun q ↦ (of ↥(U ∩ V)).singularCohomology (ModuleCat.of K K) K M q)
        (B := fun q ↦ Y.singularCohomology (ModuleCat.of K K) K M q) m fun q ↦
        (singularCohomologyMayerVietorisδ (ModuleCat.of K K) K M hU hV hUV q (q + 1) rfl).hom := by
  refine LinearMap.ext fun a ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pairLerayHirsch_apply, pairLerayHirsch_apply,
    map_sum]
  refine Fintype.sum_of_injective (LHIndex.shift ι) (LHIndex.shift_injective ι m) _ _
    (fun j hj ↦ by
      rw [lhShift_apply_of_not_mem_range ι
        (A := fun q ↦ (of ↥(U ∩ V)).singularCohomology (ModuleCat.of K K) K M q)
        (B := fun q ↦ Y.singularCohomology (ModuleCat.of K K) K M q) m _ a j hj, map_zero])
    fun j ↦ ?_
  rw [lhShift_apply_shift ι (A := fun q ↦ (of ↥(U ∩ V)).singularCohomology (ModuleCat.of K K) K M q)
    (B := fun q ↦ Y.singularCohomology (ModuleCat.of K K) K M q)]
  obtain ⟨⟨⟨p, q⟩, hpq⟩, i⟩ := j
  exact pairMayerVietorisδ_pullbackCup π hAU hBV hπU hπV hU' hV' hUV' hA hB hU hV hUV _ _ _ _ _

section Exact

include hU hV hUV

theorem exact_baseFromProd_δ (q : ℕ) :
    Function.Exact (baseFromProd (M := M) U V q)
      (singularCohomologyMayerVietorisδ (ModuleCat.of K K) K M hU hV hUV q (q + 1) rfl).hom := by
  have h := exact_iso_inv_comp ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (singularCohomologyMayerVietoris_exact₃ (ModuleCat.of K K) K M hU hV hUV q (q + 1) rfl))
    (ModuleCat.biprodIsoProd _ _)
  rw [biprodIsoProd_inv_comp_hom, inl_singularCohomologyMayerVietorisFromBiprod,
    inr_singularCohomologyMayerVietorisFromBiprod, ModuleCat.hom_neg] at h
  exact h

theorem exact_δ_baseToProd (q : ℕ) :
    Function.Exact
      (singularCohomologyMayerVietorisδ (ModuleCat.of K K) K M hU hV hUV q (q + 1) rfl).hom
      (baseToProd (M := M) U V (q + 1)) := by
  have h := exact_comp_iso_hom ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (singularCohomologyMayerVietoris_exact₁ (ModuleCat.of K K) K M hU hV hUV q (q + 1) rfl))
    (ModuleCat.biprodIsoProd _ _)
  rw [comp_biprodIsoProd_hom, singularCohomologyMayerVietorisToBiprod_fst,
    singularCohomologyMayerVietorisToBiprod_snd] at h
  exact h

theorem exact_baseToProd_baseFromProd (q : ℕ) :
    Function.Exact (baseToProd (M := M) U V q) (baseFromProd (M := M) U V q) := by
  have h := exact_middle_iso ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (singularCohomologyMayerVietoris_exact₂ (ModuleCat.of K K) K M hU hV hUV q))
    (ModuleCat.biprodIsoProd _ _)
  rw [comp_biprodIsoProd_hom, singularCohomologyMayerVietorisToBiprod_fst,
    singularCohomologyMayerVietorisToBiprod_snd, biprodIsoProd_inv_comp_hom,
    inl_singularCohomologyMayerVietorisFromBiprod, inr_singularCohomologyMayerVietorisFromBiprod,
    ModuleCat.hom_neg] at h
  exact h

theorem injective_baseToProd_zero : Function.Injective (baseToProd (M := M) U V 0) := by
  have h := (ModuleCat.mono_iff_injective _).1
    (mono_singularCohomologyMayerVietorisToBiprod_zero (ModuleCat.of K K) K M hU hV hUV)
  have h' : Function.Injective ((singularCohomologyMayerVietorisToBiprod (ModuleCat.of K K) K M U V
      0) ≫ (ModuleCat.biprodIsoProd _ _).hom).hom := by
    rw [ModuleCat.hom_comp, LinearMap.coe_comp]
    exact (ModuleCat.biprodIsoProd _ _).toLinearEquiv.injective.comp h
  rw [comp_biprodIsoProd_hom, singularCohomologyMayerVietorisToBiprod_fst,
    singularCohomologyMayerVietorisToBiprod_snd] at h'
  exact h'

omit hU hV hUV
include hU' hV' hA hB

theorem exact_pairFromProd_δ (m : ℕ) :
    Function.Exact (pairFromProd (M := M) hAU hBV m)
      (singularCohomologyPairMayerVietorisδ (ModuleCat.of K K) K M hAU hBV
        (hU'.preimage continuous_subtype_val) (hV'.preimage continuous_subtype_val) hA hB m
        (m + 1) rfl).hom := by
  have h := exact_iso_inv_comp ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (singularCohomologyPairMayerVietoris_exact₃ (ModuleCat.of K K) K M hAU hBV
      (hU'.preimage continuous_subtype_val) (hV'.preimage continuous_subtype_val) hA hB m (m + 1)
      rfl)) (ModuleCat.biprodIsoProd _ _)
  rw [biprodIsoProd_inv_comp_hom, inl_singularCohomologyPairMayerVietorisFromBiprod,
    inr_singularCohomologyPairMayerVietorisFromBiprod, ModuleCat.hom_neg] at h
  exact h

theorem exact_δ_pairToProd (m : ℕ) :
    Function.Exact
      (singularCohomologyPairMayerVietorisδ (ModuleCat.of K K) K M hAU hBV
        (hU'.preimage continuous_subtype_val) (hV'.preimage continuous_subtype_val) hA hB m
        (m + 1) rfl).hom
      (pairToProd (M := M) hAU hBV (m + 1)) := by
  have h := exact_comp_iso_hom ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (singularCohomologyPairMayerVietoris_exact₁ (ModuleCat.of K K) K M hAU hBV
      (hU'.preimage continuous_subtype_val) (hV'.preimage continuous_subtype_val) hA hB m (m + 1)
      rfl)) (ModuleCat.biprodIsoProd _ _)
  rw [comp_biprodIsoProd_hom, singularCohomologyPairMayerVietorisToBiprod_fst,
    singularCohomologyPairMayerVietorisToBiprod_snd] at h
  exact h

theorem exact_pairToProd_pairFromProd (m : ℕ) :
    Function.Exact (pairToProd (M := M) hAU hBV m) (pairFromProd (M := M) hAU hBV m) := by
  have h := exact_middle_iso ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (singularCohomologyPairMayerVietoris_exact₂ (ModuleCat.of K K) K M hAU hBV
        (hU'.preimage continuous_subtype_val) (hV'.preimage continuous_subtype_val) hA hB m))
    (ModuleCat.biprodIsoProd _ _)
  rw [comp_biprodIsoProd_hom, singularCohomologyPairMayerVietorisToBiprod_fst,
    singularCohomologyPairMayerVietorisToBiprod_snd, biprodIsoProd_inv_comp_hom,
    inl_singularCohomologyPairMayerVietorisFromBiprod,
    inr_singularCohomologyPairMayerVietorisFromBiprod, ModuleCat.hom_neg] at h
  exact h

theorem injective_pairToProd_zero : Function.Injective (pairToProd (M := M) hAU hBV 0) := by
  have h := (ModuleCat.mono_iff_injective _).1
    (mono_singularCohomologyPairMayerVietorisToBiprod_zero (ModuleCat.of K K) K M hAU hBV
      (hU'.preimage continuous_subtype_val) (hV'.preimage continuous_subtype_val) hA hB)
  have h' : Function.Injective ((singularCohomologyPairMayerVietorisToBiprod (ModuleCat.of K K) K M
      hAU hBV 0) ≫ (ModuleCat.biprodIsoProd _ _).hom).hom := by
    rw [ModuleCat.hom_comp, LinearMap.coe_comp]
    exact (ModuleCat.biprodIsoProd _ _).toLinearEquiv.injective.comp h
  rw [comp_biprodIsoProd_hom, singularCohomologyPairMayerVietorisToBiprod_fst,
    singularCohomologyPairMayerVietorisToBiprod_snd] at h'
  exact h'

end Exact

include hU' hV' hUV' hA hB hU hV hUV in
/-- **The Mayer–Vietoris step for the Leray–Hirsch map.** Let `π : X ⟶ Y` carry the members of an
open cover `{U', V'}` of `X` into those of an open cover `{U, V}` of `Y`, let `A ⊆ U'` and `B ⊆ V'`
be open in `A ∪ B`, and let `c p i ∈ Hᵖ(U' ∪ V', A ∪ B; K)`. If the Leray–Hirsch maps of the
restricted classes over `U`, `V` and `U ∩ V`, with values in the cohomology of `(U', A)`,
`(V', B)` and `(U' ∩ V', A ∩ B)`, are bijective in every degree, so is the Leray–Hirsch map over
`Y` with values in the cohomology of `(U' ∪ V', A ∪ B)`. -/
theorem bijective_pairLerayHirsch_union
    (hΦU : ∀ q, Function.Bijective (lhLeft (M := M) π hAU hBV hπU c q))
    (hΦV : ∀ q, Function.Bijective (lhRight (M := M) π hAU hBV hπV c q))
    (hΦI : ∀ q, Function.Bijective (lhInter (M := M) π hAU hBV hπU hπV c q)) (m : ℕ) :
    Function.Bijective (lhUnion (M := M) π hAU hBV c m) := by
  have hsplit (q : ℕ) : Function.Bijective (lhSplit π hAU hBV hπU hπV c q) :=
    bijective_lhSplit ι (A₁ := fun q ↦ (of U).singularCohomology (ModuleCat.of K K) K M q)
      (B₁ := fun q ↦ (of V).singularCohomology (ModuleCat.of K K) K M q) q (hΦU q) (hΦV q)
  cases m with
  | zero =>
    exact LinearMap.bijective_of_bijective_of_injective_of_left_exact _ _ _ _ _ _ _
      (lh_toProd_comm π hAU hBV hπU hπV c 0) (lh_fromProd_comm π hAU hBV hπU hπV c 0)
      (exact_lhMap ι 0 _ _ (exact_baseToProd_baseFromProd hU hV hUV))
      (exact_pairToProd_pairFromProd hAU hBV hU' hV' hA hB 0)
      (hsplit 0) (hΦI 0).1 (injective_lhMap_zero ι _ (injective_baseToProd_zero hU hV hUV))
      (injective_pairToProd_zero hAU hBV hU' hV' hA hB)
  | succ m =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      _ _ _ _ _ _ _ _ _ _ _ _ _
      (lh_fromProd_comm π hAU hBV hπU hπV c m)
      (lh_δ_comm π hAU hBV hπU hπV c hU' hV' hUV' hA hB hU hV hUV m)
      (lh_toProd_comm π hAU hBV hπU hπV c (m + 1))
      (lh_fromProd_comm π hAU hBV hπU hπV c (m + 1))
      (exact_lhMap_lhShift ι m _ _ (exact_baseFromProd_δ hU hV hUV))
      (exact_lhShift_lhMap ι m _ _ (exact_δ_baseToProd hU hV hUV)
        (injective_baseToProd_zero hU hV hUV))
      (exact_lhMap ι (m + 1) _ _ (exact_baseToProd_baseFromProd hU hV hUV))
      (exact_pairFromProd_δ hAU hBV hU' hV' hA hB m)
      (exact_δ_pairToProd hAU hBV hU' hV' hA hB m)
      (exact_pairToProd_pairFromProd hAU hBV hU' hV' hA hB (m + 1))
      (hsplit m).2 (hΦI m) (hsplit (m + 1)) (hΦI (m + 1)).1

end MayerVietoris

/-! ### Over subsets of the base -/

section Restrict

variable {X Y : TopCat.{w}} (π : X ⟶ Y) (Z : Set X)

/-- The restriction `π⁻¹ S ⟶ S` of `π`, from the ambient space of the pair over `S`. -/
abbrev restrictPreimageHom (S : Set Y) :
    (TopPair.ofInclusion (inter_subset_left : π ⁻¹' S ∩ Z ⊆ π ⁻¹' S)).fst ⟶ TopCat.of S :=
  ofHom (π.hom.restrictPreimage S)

variable (M) in
/-- **The Leray–Hirsch map over a subset `S` of the base**: the Leray–Hirsch map of the
restrictions of the classes `c p i ∈ Hᵖ(X, Z; K)` to the pair `(π⁻¹ S, π⁻¹ S ∩ Z)`, from the
cohomology of `S`. -/
abbrev lerayHirschRestrict (S : Set Y)
    (c : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) p) (m : ℕ) :=
  pairLerayHirsch M (TopPair.ofInclusion (inter_subset_left : π ⁻¹' S ∩ Z ⊆ π ⁻¹' S))
    (restrictPreimageHom π Z S)
    (fun p i ↦ TopPair.singularCohomologyMap (restrictPreimagePairMap π Z S) p (c p i)) m

omit [∀ p, Fintype (ι p)] in
theorem pairLerayHirsch_congr {P : TopPair.{w}} {Y : TopCat.{w}} {g g' : P.fst ⟶ Y}
    {c c' : ∀ p, ι p → P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p}
    [∀ p, Fintype (ι p)] (hg : g = g') (hc : c = c') (m : ℕ) :
    pairLerayHirsch M P g c m = pairLerayHirsch M P g' c' m := by
  subst hg hc; rfl

/-- A map of pairs into the union of the pairs over `U` and `V`, followed by the inclusion of that
union into `(X, Z)`, is a map into the pair over `S` followed by its inclusion, when the two agree
on points. -/
theorem comp_restrictPreimagePairUnionIso_hom_comp_restrictPreimagePairMap {U V : Set Y}
    {P : TopPair.{w}} {S : Set Y}
    (φ : P ⟶ TopPair.ofInclusion (union_subset_union
      (inter_subset_left : π ⁻¹' U ∩ Z ⊆ π ⁻¹' U)
      (inter_subset_left : π ⁻¹' V ∩ Z ⊆ π ⁻¹' V)))
    (ψ : P ⟶ TopPair.ofInclusion (inter_subset_left : π ⁻¹' S ∩ Z ⊆ π ⁻¹' S))
    (hφψ : ∀ x, (TopPair.Hom.fst φ x).1 = (TopPair.Hom.fst ψ x).1) :
    φ ≫ (restrictPreimagePairUnionIso π Z U V).hom ≫ restrictPreimagePairMap π Z (U ∪ V) =
      ψ ≫ restrictPreimagePairMap π Z S :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦
    ((restrictPreimagePairMap_fst_apply π Z (U ∪ V) _).trans
      (restrictPreimagePairUnionIso_hom_fst_apply π Z U V _)).trans
      ((hφψ x).trans (restrictPreimagePairMap_fst_apply π Z S _).symm))

/-- **The Mayer–Vietoris step for an open cover of the base by two sets.** If the Leray–Hirsch
maps over `U`, `V` and `U ∩ V` are bijective in every degree, so is the Leray–Hirsch map of
`(X, Z)`. -/
theorem bijective_pairLerayHirsch_of_union_eq_univ {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ)
    (c : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) p)
    (hU' : ∀ q, Function.Bijective (lerayHirschRestrict M π Z U c q))
    (hV' : ∀ q, Function.Bijective (lerayHirschRestrict M π Z V c q))
    (hUV' : ∀ q, Function.Bijective (lerayHirschRestrict M π Z (U ∩ V) c q)) (m : ℕ) :
    Function.Bijective (pairLerayHirsch M (TopPair.ofSubset Z) π c m) := by
  have hUV'' : π ⁻¹' U ∪ π ⁻¹' V = univ := by rw [← preimage_union, hUV, preimage_univ]
  have := isIso_restrictPreimagePairMap π Z (S := U ∪ V) fun _ ↦ hUV ▸ mem_univ _
  have hZ : π ⁻¹' U ∩ Z ∪ π ⁻¹' V ∩ Z ⊆ Z := union_subset inter_subset_right inter_subset_right
  have hZ' {W : Set Y} (hW : IsOpen W) :
      IsOpen (((↑) : ↥(π ⁻¹' U ∩ Z ∪ π ⁻¹' V ∩ Z) → X) ⁻¹' (π ⁻¹' W ∩ Z)) := by
    rw [preimage_inter, preimage_val_eq_univ_of_subset hZ, inter_univ]
    exact (hW.preimage π.hom.continuous).preimage continuous_subtype_val
  refine (bijective_pairLerayHirsch_iff_of_isIso
    ((restrictPreimagePairUnionIso π Z U V).hom ≫ restrictPreimagePairMap π Z (U ∪ V)) (𝟙 Y)
    (g := ofHom (ContinuousMap.subtypeVal _) ≫ π) (by
      rw [TopPair.Hom.fst_comp, restrictPreimagePairUnionIso_hom_fst, restrictPreimagePairMap_fst]
      exact TopCat.ext fun _ ↦ rfl) c m).1 ?_
  refine bijective_pairLerayHirsch_union π (inter_subset_left : π ⁻¹' U ∩ Z ⊆ π ⁻¹' U)
    (inter_subset_left : π ⁻¹' V ∩ Z ⊆ π ⁻¹' V) (mapsTo_preimage π U) (mapsTo_preimage π V) _
    (hU.preimage π.hom.continuous) (hV.preimage π.hom.continuous) hUV''
    (hZ' hU) (hZ' hV) hU hV hUV ?_ ?_ ?_ m
  · intro q
    convert hU' q using 2
    refine pairLerayHirsch_congr (TopCat.ext fun _ ↦ rfl) (funext fun p ↦ funext fun i ↦ ?_) q
    rw [← TopPair.singularCohomologyMap_comp_apply,
      comp_restrictPreimagePairUnionIso_hom_comp_restrictPreimagePairMap π Z _ (𝟙 _)
        fun x ↦ congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ x), Category.id_comp]
  · intro q
    convert hV' q using 2
    refine pairLerayHirsch_congr (TopCat.ext fun _ ↦ rfl) (funext fun p ↦ funext fun i ↦ ?_) q
    rw [← TopPair.singularCohomologyMap_comp_apply,
      comp_restrictPreimagePairUnionIso_hom_comp_restrictPreimagePairMap π Z _ (𝟙 _)
        fun x ↦ congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ x), Category.id_comp]
  · intro q
    have hcls : (fun p i ↦ TopPair.singularCohomologyMap (interToUnionMap
        (inter_subset_left : π ⁻¹' U ∩ Z ⊆ π ⁻¹' U) (inter_subset_left : π ⁻¹' V ∩ Z ⊆ π ⁻¹' V)) p
        (TopPair.singularCohomologyMap ((restrictPreimagePairUnionIso π Z U V).hom ≫
          restrictPreimagePairMap π Z (U ∪ V)) p (c p i))) =
        fun p i ↦ TopPair.singularCohomologyMap (restrictPreimagePairInterIso π Z U V).hom p
          (TopPair.singularCohomologyMap (restrictPreimagePairMap π Z (U ∩ V)) p (c p i)) := by
      funext p i
      rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply,
        comp_restrictPreimagePairUnionIso_hom_comp_restrictPreimagePairMap π Z _
          (restrictPreimagePairInterIso π Z U V).hom
          fun x ↦ (congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ x)).trans
            (restrictPreimagePairInterIso_hom_fst_apply π Z U V x).symm]
    convert (bijective_pairLerayHirsch_iff_of_isIso (restrictPreimagePairInterIso π Z U V).hom
      (𝟙 (of ↥(U ∩ V))) (g := mvRestrictInter π _ _ (mapsTo_preimage π U) (mapsTo_preimage π V))
      (g' := restrictPreimageHom π Z (U ∩ V))
      (by
        rw [restrictPreimagePairInterIso_hom_fst]
        exact TopCat.ext fun _ ↦ rfl) _ q).2 (hUV' q) using 2
    exact pairLerayHirsch_congr rfl hcls q

section Union

variable {W S : Set Y}

variable (W) in
/-- The restrictions of the classes `c` to the pair formed by `π⁻¹ W` and its points in `Z`. -/
abbrev restrictClasses
    (c : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) p) (p : ℕ) (i : ι p) :
    (TopPair.ofSubset (X := of ↥(π ⁻¹' W))
      (Subtype.val ⁻¹' (π ⁻¹' W ∩ Z) : Set ↥(π ⁻¹' W))).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) p :=
  TopPair.singularCohomologyMap (TopPair.ofSubsetPreimageValIso
      (inter_subset_left : π ⁻¹' W ∩ Z ⊆ π ⁻¹' W)).hom p
    (TopPair.singularCohomologyMap (restrictPreimagePairMap π Z W) p (c p i))

variable (M) in
/-- For `S ⊆ W`, the Leray–Hirsch map over `S` agrees with that over the preimage of `S` in `W` of
the restriction of `π` over `W`, up to homeomorphisms; so the two are bijective together. -/
theorem bijective_lerayHirschRestrict_restrict_iff (hSW : S ⊆ W)
    (c : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) p) (m : ℕ) :
    Function.Bijective (lerayHirschRestrict M (ofHom (π.hom.restrictPreimage W))
      (Subtype.val ⁻¹' (π ⁻¹' W ∩ Z) : Set ↥(π ⁻¹' W)) (Subtype.val ⁻¹' S : Set ↥W)
      (restrictClasses π Z W c) m) ↔
      Function.Bijective (lerayHirschRestrict M π Z S c m) := by
  have hcls : (fun p i ↦ TopPair.singularCohomologyMap (restrictPreimagePairMap
      (ofHom (π.hom.restrictPreimage W)) (Subtype.val ⁻¹' (π ⁻¹' W ∩ Z) : Set ↥(π ⁻¹' W))
      (Subtype.val ⁻¹' S : Set ↥W)) p
      (restrictClasses π Z W c p i)) = fun p i ↦
      TopPair.singularCohomologyMap (restrictPreimagePairRestrictPreimageIso π Z hSW).hom p
        (TopPair.singularCohomologyMap (restrictPreimagePairMap π Z S) p (c p i)) := by
    funext p i
    rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply,
      ← TopPair.singularCohomologyMap_comp_apply]
    exact congrArg (fun f ↦ TopPair.singularCohomologyMap f p (c p i))
      (TopPair.hom_ext_of_fst _ (by
        simp only [TopPair.Hom.fst_comp, TopPair.ofSubsetPreimageValIso_hom_fst,
          restrictPreimagePairRestrictPreimageIso_hom_fst, restrictPreimagePairMap_fst]
        exact TopCat.ext fun _ ↦ rfl))
  have hS : S ⊆ range ((↑) : W → Y) := by rwa [Subtype.range_coe]
  let g := isoOfHomeo (X := of ↥((↑) ⁻¹' S : Set ↥W)) (Y := of ↥S)
    (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange hS)
  dsimp only [lerayHirschRestrict]
  rw [pairLerayHirsch_congr rfl hcls]
  exact bijective_pairLerayHirsch_iff_of_isIso
    (restrictPreimagePairRestrictPreimageIso π Z hSW).hom g.hom
    (by
      rw [restrictPreimagePairRestrictPreimageIso_hom_fst]
      exact TopCat.ext fun _ ↦ Subtype.ext rfl) _ m

/-- **The Mayer–Vietoris step over a union.** If the Leray–Hirsch maps over open sets `U`, `V`
and `U ∩ V` of the base are bijective in every degree, so is the Leray–Hirsch map over `U ∪ V`. -/
theorem bijective_lerayHirschRestrict_union {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    (c : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) p)
    (hU' : ∀ q, Function.Bijective (lerayHirschRestrict M π Z U c q))
    (hV' : ∀ q, Function.Bijective (lerayHirschRestrict M π Z V c q))
    (hUV' : ∀ q, Function.Bijective (lerayHirschRestrict M π Z (U ∩ V) c q)) (m : ℕ) :
    Function.Bijective (lerayHirschRestrict M π Z (U ∪ V) c m) := by
  have hUVW : U ∩ V ⊆ U ∪ V := inter_subset_left.trans subset_union_left
  have key := bijective_pairLerayHirsch_of_union_eq_univ (X := of ↥(π ⁻¹' (U ∪ V)))
    (ofHom (π.hom.restrictPreimage (U ∪ V)))
    (Subtype.val ⁻¹' (π ⁻¹' (U ∪ V) ∩ Z) : Set ↥(π ⁻¹' (U ∪ V)))
    (U := ((↑) : ↥(U ∪ V) → Y) ⁻¹' U) (V := ((↑) : ↥(U ∪ V) → Y) ⁻¹' V)
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x ↦ x.2) (restrictClasses π Z (U ∪ V) c)
    (fun q ↦ (bijective_lerayHirschRestrict_restrict_iff M π Z subset_union_left c q).2 (hU' q))
    (fun q ↦ (bijective_lerayHirschRestrict_restrict_iff M π Z subset_union_right c q).2 (hV' q))
    (fun q ↦ (bijective_lerayHirschRestrict_restrict_iff M π Z hUVW c q).2 (hUV' q)) m
  exact (bijective_pairLerayHirsch_iff_of_isIso (TopPair.ofSubsetPreimageValIso
    (inter_subset_left : π ⁻¹' (U ∪ V) ∩ Z ⊆ π ⁻¹' (U ∪ V))).hom (𝟙 _)
    (g := ofHom (π.hom.restrictPreimage (U ∪ V)))
    (by rw [TopPair.ofSubsetPreimageValIso_hom_fst]; exact TopCat.ext fun _ ↦ rfl)
    _ m).1 key

end Union

/-- **Naturality of the Leray–Hirsch map over subsets.** For `S ⊆ T`, the map over `S` at the
restriction of `a` is the restriction to the pair over `S` of the map over `T` at `a`. -/
theorem lerayHirschRestrict_naturality {S T : Set Y} (hST : S ⊆ T)
    (c : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) p) (m : ℕ) (a : LHSource M (ι := ι) (of ↥T) m) :
    lerayHirschRestrict M π Z S c m (lhSourceMap M (coverBaseMap hST) m a) =
      TopPair.singularCohomologyMap (coverPairMap π Z hST) m
        (lerayHirschRestrict M π Z T c m a) := by
  have hg : TopPair.Hom.fst (coverPairMap π Z hST) ≫ restrictPreimageHom π Z T =
      restrictPreimageHom π Z S ≫ coverBaseMap hST :=
    TopCat.ext fun x ↦ Subtype.ext (congrArg (fun y : ↥(π ⁻¹' T) ↦ π y.1)
      (TopPair.ofInclusionMap_fst_apply _ _ x))
  rw [← pairLerayHirsch_naturality (coverPairMap π Z hST) _ _ _ hg
    (fun p i ↦ TopPair.singularCohomologyMap (restrictPreimagePairMap π Z T) p (c p i)) m a]
  have hcls : (fun p i ↦ TopPair.singularCohomologyMap (restrictPreimagePairMap π Z S) p (c p i)) =
      fun p i ↦ TopPair.singularCohomologyMap (coverPairMap π Z hST) p
        (TopPair.singularCohomologyMap (restrictPreimagePairMap π Z T) p (c p i)) := by
    funext p i
    rw [← TopPair.singularCohomologyMap_comp_apply]
    exact congrArg (fun f ↦ TopPair.singularCohomologyMap f p (c p i))
      (ofInclusionMap_inclusion_comp_restrictPreimagePairMap π Z hST).symm
  exact LinearMap.congr_fun (pairLerayHirsch_congr (ι := ι) rfl hcls m) _

/-- Over the empty set the Leray–Hirsch map is bijective, between zero modules. -/
theorem bijective_lerayHirschRestrict_empty
    (c : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) p) (m : ℕ) :
    Function.Bijective (lerayHirschRestrict M π Z ∅ c m) := by
  have : ∀ j : LHIndex ι m, Subsingleton ((of ↥(∅ : Set Y)).singularCohomology
      (ModuleCat.of K K) K M j.1.1.2) := fun j ↦
    ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_of_isEmpty (ModuleCat.of K K) K M _ _)
  have : IsEmpty (TopPair.ofInclusion (inter_subset_left :
      π ⁻¹' (∅ : Set Y) ∩ Z ⊆ π ⁻¹' ∅)).snd := ⟨fun x ↦ x.2.1⟩
  have : IsEmpty (TopPair.ofInclusion (inter_subset_left :
      π ⁻¹' (∅ : Set Y) ∩ Z ⊆ π ⁻¹' ∅)).fst := ⟨fun x ↦ x.2⟩
  have h₂ := ModuleCat.subsingleton_of_isZero
    ((TauCeti.isZero_singularCohomology_of_isEmpty (ModuleCat.of K K) K M
      (TopPair.ofInclusion (inter_subset_left : π ⁻¹' (∅ : Set Y) ∩ Z ⊆ π ⁻¹' ∅)).fst m).of_iso
      (asIso ((TopPair.ofInclusion (inter_subset_left :
        π ⁻¹' (∅ : Set Y) ∩ Z ⊆ π ⁻¹' ∅)).singularCohomologyπ (ModuleCat.of K K) K M m)))
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- **The Leray–Hirsch map over finite unions.** Let `V` be a family of open sets of the base such
that the Leray–Hirsch maps over the open subsets of each `V i` are bijective in every degree. Then
the Leray–Hirsch map over every finite union of the `V i` is bijective in every degree. -/
theorem bijective_lerayHirschRestrict_biUnion {κ : Type*} {V : κ → Set Y}
    (hVo : ∀ i, IsOpen (V i))
    (c : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) p)
    (hloc : ∀ S, IsOpen S → (∃ i, S ⊆ V i) → ∀ q,
      Function.Bijective (lerayHirschRestrict M π Z S c q)) (s : Finset κ) (m : ℕ) :
    Function.Bijective (lerayHirschRestrict M π Z (⋃ i ∈ s, V i) c m) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset κ), V i) = ∅ by simp]
    exact bijective_lerayHirschRestrict_empty π Z c m
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    have hs : IsOpen (⋃ i ∈ s, V i) := isOpen_biUnion fun i _ ↦ hVo i
    exact bijective_lerayHirschRestrict_union π Z (hVo a) hs c
      (hloc _ (hVo a) ⟨a, subset_rfl⟩) ih
      (hloc _ ((hVo a).inter hs) ⟨a, inter_subset_left⟩) m

end Restrict

/-! ### Over an arbitrary base, field coefficients -/

section Field

variable {k : Type w} [Field k] (N : ModuleCat.{w} k) {X Y : TopCat.{w}} (π : X ⟶ Y) (Z : Set X)
  {κ : Type w} {V : κ → Set Y}

/-- **The Leray–Hirsch map over an arbitrary base from finite unions, field coefficients.** If
the Leray–Hirsch maps over the finite unions of the members of an open cover `V` of `Y` are
bijective, so is the Leray–Hirsch map of `(X, Z)` over `Y`. -/
theorem bijective_pairLerayHirsch_of_iUnion_field (hVo : ∀ i, IsOpen (V i)) (hV : ⋃ i, V i = univ)
    (c : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) p) (m : ℕ)
    (hfin : ∀ s : Finset κ, Function.Bijective (lerayHirschRestrict N π Z (⋃ i ∈ s, V i) c m)) :
    Function.Bijective (pairLerayHirsch N (TopPair.ofSubset Z) π c m) := by
  have := isIso_restrictPreimagePairMap π Z (S := univ) fun _ ↦ mem_univ _
  refine (bijective_pairLerayHirsch_iff_of_isIso (restrictPreimagePairMap π Z univ)
    (isoOfHomeo (Homeomorph.Set.univ Y)).hom (g := restrictPreimageHom π Z univ)
    (TopCat.ext fun x ↦ congrArg π (restrictPreimagePairMap_fst_apply π Z univ x)) c m).1 ?_
  set Φ := lerayHirschRestrict N π Z univ c m
  set W : Finset κ → Set Y := fun s ↦ ⋃ i ∈ s, V i
  have hW {s t : Finset κ} (hst : s ⊆ t) : W s ⊆ W t :=
    biUnion_subset_biUnion_left (Finset.coe_subset.2 hst)
  have hnat (s : Finset κ) (a) :
      lerayHirschRestrict N π Z (W s) c m (lhSourceMap N (coverBaseMap (subset_univ (W s))) m a) =
        TopPair.singularCohomologyMap (coverPairMap π Z (subset_univ (W s))) m (Φ a) :=
    lerayHirschRestrict_naturality π Z (subset_univ _) c m a
  have hbase {s t : Finset κ} (hst : s ⊆ t) (j : LHIndex ι m)
      (a : (TopCat.of ↥(univ : Set Y)).singularCohomology (ModuleCat.of k k) k N j.1.1.2) :
      TopCat.singularCohomologyMap (coverBaseMap (hW hst)) j.1.1.2
          (TopCat.singularCohomologyMap (coverBaseMap (subset_univ (W t))) j.1.1.2 a) =
        TopCat.singularCohomologyMap (coverBaseMap (subset_univ (W s))) j.1.1.2 a := by
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, coverBaseMap_comp]
  have hpair {s t : Finset κ} (hst : s ⊆ t) (z : (TopPair.ofInclusion (inter_subset_left :
      π ⁻¹' (univ : Set Y) ∩ Z ⊆ π ⁻¹' univ)).singularCohomology (ModuleCat.of k k) k N m) :
      TopPair.singularCohomologyMap (coverPairMap π Z (hW hst)) m
          (TopPair.singularCohomologyMap (coverPairMap π Z (subset_univ (W t))) m z) =
        TopPair.singularCohomologyMap (coverPairMap π Z (subset_univ (W s))) m z := by
    rw [← TopPair.singularCohomologyMap_comp_apply, coverPairMap_comp]
  constructor
  · intro a b hab
    have hres (s : Finset κ) : lhSourceMap N (coverBaseMap (subset_univ (W s))) m a =
        lhSourceMap N (coverBaseMap (subset_univ (W s))) m b :=
      (hfin s).1 ((hnat s a).trans ((congrArg _ hab).trans (hnat s b).symm))
    funext j
    obtain ⟨_, _, huniq⟩ := existsUnique_coverBase N hVo hV j.1.1.2
      (fun s ↦ TopCat.singularCohomologyMap (coverBaseMap (subset_univ (W s))) j.1.1.2 (b j))
      (fun hst ↦ hbase hst j (b j))
    exact (huniq (a j) fun s ↦ congrFun (hres s) j).trans (huniq (b j) fun _ ↦ rfl).symm
  · intro y
    set ys := fun s : Finset κ ↦
      TopPair.singularCohomologyMap (coverPairMap π Z (subset_univ (W s))) m y
    choose a ha using fun s ↦ (hfin s).2 (ys s)
    have hcompat {s t : Finset κ} (hst : s ⊆ t) :
        lhSourceMap N (coverBaseMap (hW hst)) m (a t) = a s := by
      refine (hfin s).1 ?_
      rw [lerayHirschRestrict_naturality π Z (hW hst) c m (a t), ha, ha]
      exact hpair hst y
    choose x hx using fun j : LHIndex ι m ↦ (existsUnique_coverBase N hVo hV j.1.1.2
      (fun s ↦ a s j) fun hst ↦ congrFun (hcompat hst) j).exists
    refine ⟨x, ?_⟩
    obtain ⟨_, _, huniq⟩ := existsUnique_coverPair N π Z hVo hV m ys (fun hst ↦ hpair hst y)
    refine (huniq (Φ x) fun s ↦ ?_).trans (huniq y fun _ ↦ rfl).symm
    rw [← hnat, ← ha s]
    exact congrArg _ (funext fun j ↦ hx j s)

/-- **The Leray–Hirsch theorem over an arbitrary base, field coefficients.** Let `π : X ⟶ Y`,
`Z ⊆ X`, classes `c p i ∈ Hᵖ(X, Z; k)` (finitely many in each degree), `k` a field, and let `V` be
an open cover of `Y` such that the Leray–Hirsch maps over the open subsets of each `V i` are
bijective in every degree (for instance, `π` is a product over each `V i` and the classes restrict
to a basis of the cohomology of every fibre). Then the Leray–Hirsch map
`∏_{p + q = m} ∏_{i : ι p} H^q(Y; N) ⟶ Hᵐ(X, Z; N)`, `(a_{p,q,i}) ↦ ∑ π^*a_{p,q,i} ⌣ c p i`, is
bijective in every degree. -/
theorem bijective_pairLerayHirsch_of_isOpenCover_field (hVo : ∀ i, IsOpen (V i))
    (hV : ⋃ i, V i = univ)
    (c : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) p)
    (hloc : ∀ S, IsOpen S → (∃ i, S ⊆ V i) → ∀ q,
      Function.Bijective (lerayHirschRestrict N π Z S c q)) (m : ℕ) :
    Function.Bijective (pairLerayHirsch N (TopPair.ofSubset Z) π c m) :=
  bijective_pairLerayHirsch_of_iUnion_field N π Z hVo hV c m fun s ↦
    bijective_lerayHirschRestrict_biUnion π Z hVo c hloc s m

end Field

end TopComb
