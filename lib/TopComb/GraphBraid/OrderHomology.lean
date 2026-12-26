module

public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TopComb.CW.SubcomplexCover
public import TopComb.GraphBraid.PosetComponents
public import TopComb.Homotopy.RelativeExtension
public import TopComb.Nerve.LowerFiniteFiber

/-!
# The homology of the order complex of a poset

Let `R` be a commutative ring. For a poset `P` let `H_i(P)` be the singular homology with
coefficients in `R` of the realization of the order complex of `P`. This module has the tools to
compute it from subposets.

## Main definitions

* `TopComb.orderHomology R i P`: the module `H_i(P)`.
* `TopComb.orderHomologyMap R i f`: the linear map of a monotone map `f`.
* `TopComb.orderHomologyPiEquiv`: if `f : P → D` is constant on the pairs of comparable elements and
  `D` is finite, then `H_i(P)` is the direct sum of the modules `H_i(f⁻¹(d))`.

## Main results

* `TopComb.orderHomologyMap_eq_of_le`: monotone maps `f ≤ g` induce the same map.
* `TopComb.orderHomology_mayerVietoris`, `TopComb.exists_orderHomology_δ`,
  `TopComb.orderHomology_zero_eq_add`: **the Mayer–Vietoris sequence** of two subsets `S` and `T` of
  a poset such that every pair of comparable elements is contained in `S` or in `T`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.2.
* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28
  (1978), 101–128.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti
open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open Topology.RelCWComplex

universe w

namespace TopComb

/-! ### The Mayer–Vietoris sequence of an excisive couple in terms of elements -/

section Space

variable (R : Type w) [CommRing R]

/-- Singular homology with coefficients in `R`. -/
private abbrev homologyFun (i : ℕ) : TopCat.{w} ⥤ ModuleCat.{w} R :=
  (AlgebraicTopology.singularHomologyFunctor.{w} (ModuleCat.{w} R) i).obj (ModuleCat.of R R)

variable {R} {X : TopCat.{w}} {A B : Set X} {XA XB XC : TopCat.{w}} (eA : XA ≅ TopCat.of A)
  (eB : XB ≅ TopCat.of B) (eC : XC ≅ TopCat.of ↥(A ∩ B)) {f : XA ⟶ X} {g : XB ⟶ X}
  {p : XC ⟶ XA} {q : XC ⟶ XB}
  (hf : eA.hom ≫ TopCat.ofHom (ContinuousMap.subtypeVal A) = f)
  (hg : eB.hom ≫ TopCat.ofHom (ContinuousMap.subtypeVal B) = g)
  (hp : eC.hom ≫ TopCat.ofHom (ContinuousMap.inclusion inter_subset_left) = p ≫ eA.hom)
  (hq : eC.hom ≫ TopCat.ofHom (ContinuousMap.inclusion inter_subset_right) = q ≫ eB.hom)

private theorem map_comp_apply (i : ℕ) {X Y Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (z : (homologyFun R i).obj X) : (homologyFun R i).map (f ≫ g) z =
      (homologyFun R i).map g ((homologyFun R i).map f z) :=
  congrArg (fun φ => φ.hom z) ((homologyFun R i).map_comp f g)

private theorem map_hom_inv (i : ℕ) {X Y : TopCat.{w}} (e : X ≅ Y)
    (z : (homologyFun R i).obj Y) :
    (homologyFun R i).map e.hom ((homologyFun R i).map e.inv z) = z := by
  rw [← map_comp_apply, e.inv_hom_id]
  exact congrArg (fun φ => φ.hom z) ((homologyFun R i).map_id Y)

private theorem map_iso_injective (i : ℕ) {X Y : TopCat.{w}} (e : X ≅ Y)
    {z z' : (homologyFun R i).obj X}
    (h : (homologyFun R i).map e.hom z = (homologyFun R i).map e.hom z') : z = z' := by
  have key : ∀ z, (homologyFun R i).map e.inv ((homologyFun R i).map e.hom z) = z :=
    map_hom_inv i e.symm
  rw [← key z, h, key]

section Algebra

variable {K L M N : ModuleCat.{w} R} {t : K ⟶ M} {l : K ⟶ N} {r : M ⟶ L} {b : N ⟶ L}

private theorem biprod_eq_add (z : (M ⊞ N : ModuleCat.{w} R)) :
    z = (biprod.inl : M ⟶ M ⊞ N) ((biprod.fst : M ⊞ N ⟶ M) z) +
      (biprod.inr : N ⟶ M ⊞ N) ((biprod.snd : M ⊞ N ⟶ N) z) :=
  (congrArg (fun φ : (M ⊞ N) ⟶ (M ⊞ N) => φ z) (biprod.total (X := M) (Y := N))).symm

private theorem biprod_ext {x y : (M ⊞ N : ModuleCat.{w} R)}
    (h1 : (biprod.fst : M ⊞ N ⟶ M) x = (biprod.fst : M ⊞ N ⟶ M) y)
    (h2 : (biprod.snd : M ⊞ N ⟶ N) x = (biprod.snd : M ⊞ N ⟶ N) y) : x = y := by
  rw [biprod_eq_add x, biprod_eq_add y, h1, h2]

private theorem desc_eq {ρ : M ⊞ N ⟶ L} (h₁ : biprod.inl ≫ ρ = r) (h₂ : biprod.inr ≫ ρ = b)
    (x : (M ⊞ N : ModuleCat.{w} R)) :
    ρ x = r ((biprod.fst : M ⊞ N ⟶ M) x) + b ((biprod.snd : M ⊞ N ⟶ N) x) := by
  subst h₁ h₂
  conv_lhs => rw [biprod_eq_add x, map_add]
  rfl

private theorem exists_pair (m : M) (n : N) : ∃ x : (M ⊞ N : ModuleCat.{w} R),
    (biprod.fst : M ⊞ N ⟶ M) x = m ∧ (biprod.snd : M ⊞ N ⟶ N) x = n := by
  refine ⟨(biprod.inl : M ⟶ M ⊞ N) m + (biprod.inr : N ⟶ M ⊞ N) n, ?_, ?_⟩
  · rw [map_add]
    exact (congrArg₂ (· + ·) (congrArg (fun φ => φ.hom m) (biprod.inl_fst (X := M) (Y := N)))
      (congrArg (fun φ => φ.hom n) (biprod.inr_fst (X := M) (Y := N)))).trans (add_zero _)
  · rw [map_add]
    exact (congrArg₂ (· + ·) (congrArg (fun φ => φ.hom m) (biprod.inl_snd (X := M) (Y := N)))
      (congrArg (fun φ => φ.hom n) (biprod.inr_snd (X := M) (Y := N)))).trans (zero_add _)

private theorem algebra_exact₂ {τ : K ⟶ M ⊞ N} {ρ : M ⊞ N ⟶ L} {w' : τ ≫ ρ = 0}
    (h : (ShortComplex.mk _ _ w').Exact) (ht : τ ≫ biprod.fst = t) (hl : τ ≫ biprod.snd = -l)
    (h₁ : biprod.inl ≫ ρ = r) (h₂ : biprod.inr ≫ ρ = b) (m : M) (n : N) (hmn : r m + b n = 0) :
    ∃ c, t c = m ∧ -l c = n := by
  obtain ⟨x, rfl, rfl⟩ := exists_pair m n
  obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).1 h x ((desc_eq h₁ h₂ x).trans hmn)
  have hc : τ c = x := hc
  subst hc ht
  exact ⟨c, rfl, (congrArg (fun φ => φ.hom c) hl).symm⟩

private theorem algebra_exact₁ {τ : K ⟶ M ⊞ N} {δ : L ⟶ K} {w' : δ ≫ τ = 0}
    (h : (ShortComplex.mk _ _ w').Exact) (ht : τ ≫ biprod.fst = t) (hl : τ ≫ biprod.snd = -l)
    (c : K) : (t c = 0 ∧ l c = 0) ↔ ∃ z, δ z = c := by
  have hf : ∀ c, (biprod.fst : M ⊞ N ⟶ M) (τ c) = t c := fun c => congrArg (fun φ => φ.hom c) ht
  have hs : ∀ c, (biprod.snd : M ⊞ N ⟶ N) (τ c) = -l c := fun c => congrArg (fun φ => φ.hom c) hl
  constructor
  · rintro ⟨h1, h2⟩
    refine (ShortComplex.moduleCat_exact_iff _).1 h c (biprod_ext ?_ ?_)
    · exact (hf c).trans (h1.trans (map_zero _).symm)
    · exact (hs c).trans ((neg_eq_zero.2 h2).trans (map_zero _).symm)
  · rintro ⟨z, rfl⟩
    have h0 : τ (δ z) = 0 := congrArg (fun φ => φ.hom z) w'
    refine ⟨?_, neg_eq_zero.1 ?_⟩
    · rw [← hf, h0, map_zero]
    · rw [← hs, h0, map_zero]

private theorem algebra_exact₃ {ρ : M ⊞ N ⟶ L} {δ : L ⟶ K} {w' : ρ ≫ δ = 0}
    (h : (ShortComplex.mk _ _ w').Exact) (h₁ : biprod.inl ≫ ρ = r) (h₂ : biprod.inr ≫ ρ = b)
    (z : L) : δ z = 0 ↔ ∃ m n, r m + b n = z := by
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1 h z hz
    exact ⟨_, _, (desc_eq h₁ h₂ x).symm.trans hx⟩
  · rintro ⟨m, n, rfl⟩
    obtain ⟨x, rfl, rfl⟩ := exists_pair m n
    rw [← desc_eq h₁ h₂]
    exact congrArg (fun φ => φ.hom x) w'

private theorem algebra_zero {ρ : M ⊞ N ⟶ L} (h : Epi ρ) (h₁ : biprod.inl ≫ ρ = r)
    (h₂ : biprod.inr ≫ ρ = b) (z : L) : ∃ m n, r m + b n = z := by
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 h z
  exact ⟨_, _, (desc_eq h₁ h₂ x).symm⟩

end Algebra

variable (h : IsExcisiveCouple (ModuleCat.of R R) A B)

include eC hf hg hp hq h in
private theorem space_exact₂ (i : ℕ) (a : (homologyFun R i).obj XA) (b : (homologyFun R i).obj XB)
    (hab : (homologyFun R i).map f a + (homologyFun R i).map g b = 0) :
    ∃ c, (homologyFun R i).map p c = a ∧ -(homologyFun R i).map q c = b := by
  rw [← hf, ← hg, map_comp_apply, map_comp_apply] at hab
  obtain ⟨c', h1, h2⟩ := algebra_exact₂ (h.exact₂ i) (SSet.mayerVietorisToBiprod_fst _ _ _ i)
    (SSet.mayerVietorisToBiprod_snd _ _ _ i) (SSet.inl_mayerVietorisFromBiprod _ _ _ i)
    (SSet.inr_mayerVietorisFromBiprod _ _ _ i) _ _ hab
  obtain ⟨c, rfl⟩ : ∃ c, (homologyFun R i).map eC.hom c = c' := ⟨_, map_hom_inv i eC c'⟩
  refine ⟨c, map_iso_injective i eA ?_, map_iso_injective i eB ?_⟩
  · rw [← map_comp_apply, ← hp, map_comp_apply]
    exact h1
  · rw [map_neg, ← map_comp_apply, ← hq, map_comp_apply]
    exact h2

include eC hp hq hf hg h in
private theorem space_exact₁₃ (i : ℕ) : ∃ δ : (homologyFun R (i + 1)).obj X ⟶
    (homologyFun R i).obj XC,
      (∀ c, ((homologyFun R i).map p c = 0 ∧ (homologyFun R i).map q c = 0) ↔ ∃ z, δ z = c) ∧
      ∀ z, δ z = 0 ↔ ∃ a b, (homologyFun R (i + 1)).map f a +
        (homologyFun R (i + 1)).map g b = z := by
  let δ' : (homologyFun R (i + 1)).obj X ⟶ (homologyFun R i).obj (TopCat.of ↥(A ∩ B)) :=
    h.δ (i + 1) i
  have key : ∀ z, (homologyFun R i).map eC.hom ((homologyFun R i).map eC.inv (δ' z)) = δ' z :=
    fun z => map_hom_inv i eC _
  refine ⟨δ' ≫ (homologyFun R i).map eC.inv, fun c => ?_, fun z => ?_⟩
  · have h1 := algebra_exact₁ (h.exact₁ (i + 1) i)
        (SSet.mayerVietorisToBiprod_fst _ _ _ i) (SSet.mayerVietorisToBiprod_snd _ _ _ i)
        ((homologyFun R i).map eC.hom c)
    refine (and_congr ?_ ?_).trans (h1.trans (exists_congr fun z => ?_))
    · rw [← (map_eq_zero_iff ((homologyFun R i).map eA.hom).hom fun _ _ => map_iso_injective i eA)]
      change (homologyFun R i).map eA.hom ((homologyFun R i).map p c) = 0 ↔ _
      rw [← map_comp_apply, ← hp, map_comp_apply]
      exact Iff.rfl
    · rw [← (map_eq_zero_iff ((homologyFun R i).map eB.hom).hom fun _ _ => map_iso_injective i eB)]
      change (homologyFun R i).map eB.hom ((homologyFun R i).map q c) = 0 ↔ _
      rw [← map_comp_apply, ← hq, map_comp_apply]
      exact Iff.rfl
    · refine ⟨fun hz => map_iso_injective i eC ((key z).trans hz), fun hz => ?_⟩
      rw [← hz]
      exact (key z).symm
  · refine Iff.trans ⟨fun hz => ?_, fun hz => ?_⟩ ((algebra_exact₃ (h.exact₃ (i + 1) i)
      (SSet.inl_mayerVietorisFromBiprod _ _ _ (i + 1))
      (SSet.inr_mayerVietorisFromBiprod _ _ _ (i + 1)) z).trans
      ⟨?_, ?_⟩)
    · exact (key z).symm.trans ((congrArg _ hz).trans (map_zero _))
    · exact (congrArg ((homologyFun R i).map eC.inv).hom hz).trans (map_zero _)
    · rintro ⟨a', b', hz⟩
      let a' : (homologyFun R (i + 1)).obj (TopCat.of A) := a'
      let b' : (homologyFun R (i + 1)).obj (TopCat.of B) := b'
      refine ⟨(homologyFun R (i + 1)).map eA.inv a', (homologyFun R (i + 1)).map eB.inv b', ?_⟩
      rw [← hf, ← hg, map_comp_apply, map_comp_apply, map_hom_inv, map_hom_inv]
      exact hz
    · rintro ⟨a, b, rfl⟩
      refine ⟨(homologyFun R (i + 1)).map eA.hom a, (homologyFun R (i + 1)).map eB.hom b, ?_⟩
      rw [← hf, ← hg, map_comp_apply, map_comp_apply]
      rfl

include hf hg h in
private theorem space_zero (z : (homologyFun R 0).obj X) :
    ∃ a b, (homologyFun R 0).map f a + (homologyFun R 0).map g b = z := by
  obtain ⟨a', b', hz⟩ : ∃ (a' : (homologyFun R 0).obj (TopCat.of A))
      (b' : (homologyFun R 0).obj (TopCat.of B)),
      (homologyFun R 0).map (TopCat.ofHom (ContinuousMap.subtypeVal A)) a' +
        (homologyFun R 0).map (TopCat.ofHom (ContinuousMap.subtypeVal B)) b' = z :=
    algebra_zero h.epi_fromBiprod_zero (SSet.inl_mayerVietorisFromBiprod _ _ _ 0)
      (SSet.inr_mayerVietorisFromBiprod _ _ _ 0) z
  refine ⟨(homologyFun R 0).map eA.inv a', (homologyFun R 0).map eB.inv b', ?_⟩
  rw [← hf, ← hg, map_comp_apply, map_comp_apply, map_hom_inv, map_hom_inv]
  exact hz

end Space

/-! ### Homology of posets -/

section Defs

variable (R : Type w) [CommRing R] (i : ℕ) (P : Type w) [PartialOrder P]

/-- The homology in degree `i` of the order complex of a poset, with coefficients in `R`. -/
def orderHomology : ModuleCat.{w} R :=
  ((AlgebraicTopology.singularHomologyFunctor.{w} (ModuleCat.{w} R) i).obj (ModuleCat.of R R)).obj
    (TopCat.of (orderComplex P).Realization)

variable {P} {Q S : Type w} [PartialOrder Q] [PartialOrder S]

open scoped Classical in
/-- The continuous map between the realizations of the order complexes of a monotone map. -/
abbrev orderRealizationMap {P Q : Type w} [PartialOrder P] [PartialOrder Q] (f : P →o Q) :
    TopCat.of (orderComplex P).Realization ⟶ TopCat.of (orderComplex Q).Realization :=
  TopCat.ofHom (orderComplexMap f).realizationMap

open scoped Classical in
theorem orderRealizationMap_comp {P Q S : Type w} [PartialOrder P] [PartialOrder Q] [PartialOrder S]
    (g : Q →o S) (f : P →o Q) :
    orderRealizationMap (g.comp f) = orderRealizationMap f ≫ orderRealizationMap g := by
  rw [orderRealizationMap, orderComplexMap_comp,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]
  rfl

/-- The linear map in homology of a monotone map. -/
def orderHomologyMap (f : P →o Q) : orderHomology R i P →ₗ[R] orderHomology R i Q :=
  (((AlgebraicTopology.singularHomologyFunctor.{w} (ModuleCat.{w} R) i).obj
    (ModuleCat.of R R)).map (orderRealizationMap f)).hom

variable {R i}

@[simp]
theorem orderHomologyMap_id (z : orderHomology R i P) :
    orderHomologyMap R i (OrderHom.id : P →o P) z = z := by
  classical
  have h : TopCat.ofHom (orderComplexMap (OrderHom.id : P →o P)).realizationMap =
      𝟙 (TopCat.of (orderComplex P).Realization) := by
    rw [orderComplexMap_id, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]
    rfl
  exact (congrArg (fun φ => ((homologyFun R i).map φ).hom z) h).trans
    (congrArg (fun φ => φ.hom z) ((homologyFun R i).map_id _))

theorem orderHomologyMap_comp (g : Q →o S) (f : P →o Q) (z : orderHomology R i P) :
    orderHomologyMap R i (g.comp f) z = orderHomologyMap R i g (orderHomologyMap R i f z) :=
  (congrArg (fun φ => ((homologyFun R i).map φ).hom z) (orderRealizationMap_comp g f)).trans
    (map_comp_apply i _ _ z)

/-- **Monotone maps `f ≤ g` induce the same map in homology.** -/
theorem orderHomologyMap_eq_of_le {f g : P →o Q} (h : f ≤ g) :
    orderHomologyMap R i f = orderHomologyMap R i g := by
  classical
  obtain ⟨H⟩ := PaperLib.AbstractSimplicialComplex.orderComplexMap_homotopic_of_le h
  exact congrArg ModuleCat.Hom.hom (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom (orderComplexMap f).realizationMap)
    (g := TopCat.ofHom (orderComplexMap g).realizationMap) H (ModuleCat.of R R) i)

/-- Monotone maps that are inverse to each other up to inequalities induce inverse maps in
homology. -/
def orderHomologyEquiv (f : P →o Q) (g : Q →o P) (h : g.comp f = OrderHom.id)
    (h' : f.comp g ≤ OrderHom.id) : orderHomology R i P ≃ₗ[R] orderHomology R i Q :=
  LinearEquiv.ofLinearMap (orderHomologyMap R i f) (orderHomologyMap R i g)
    (LinearMap.ext fun z => by
      rw [LinearMap.comp_apply, ← orderHomologyMap_comp, orderHomologyMap_eq_of_le h',
        orderHomologyMap_id, LinearMap.id_apply])
    (LinearMap.ext fun z => by
      rw [LinearMap.comp_apply, ← orderHomologyMap_comp, h, orderHomologyMap_id,
        LinearMap.id_apply])

@[simp]
theorem orderHomologyEquiv_apply (f : P →o Q) (g : Q →o P) (h : g.comp f = OrderHom.id)
    (h' : f.comp g ≤ OrderHom.id) (z : orderHomology R i P) :
    orderHomologyEquiv f g h h' z = orderHomologyMap R i f z := rfl

/-- The homology of isomorphic posets. -/
def orderHomologyCongr (e : P ≃o Q) : orderHomology R i P ≃ₗ[R] orderHomology R i Q :=
  orderHomologyEquiv (e : P →o Q) (e.symm : Q →o P) (OrderHom.ext _ _ (funext e.symm_apply_apply))
    fun x => (e.apply_symm_apply x).le

end Defs

/-! ### Disjoint unions -/

section Sigma

variable {R : Type w} [CommRing R] {i : ℕ} {P : Type w} [PartialOrder P] {D : Type w}

open scoped Classical in
/-- The realization of `P` is the disjoint union of the realizations of the fibres of a map that is
constant on the pairs of comparable elements. -/
theorem isHomeomorph_sigma_fibres {f : P → D} (hf : ∀ p q, p ≤ q → f p = f q) :
    IsHomeomorph fun x : Σ d, (orderComplex {p | f p = d}).Realization =>
      (orderComplexMap (OrderHom.Subtype.val (· ∈ {p | f p = x.1}))).realizationMap x.2 := by
  have hl : ∀ d, IsLowerSet {p | f p = d} := fun d p q h hp => (hf q p h).trans hp
  have hu : ∀ d, IsUpperSet {p | f p = d} := fun d p q h hp => (hf p q h).symm.trans hp
  have hsupp := fun d => (Nerve.isClosedEmbedding_orderComplexMap_subtype {p | f p = d}).2
  have hne : ∀ x : (orderComplex P).Realization, ∃ p, p ∈ x.1.support := fun x =>
    (mem_orderComplex_iff.1 (support_mem _ x)).1
  refine ⟨continuous_sigma fun d => (orderComplexMap
    (OrderHom.Subtype.val (· ∈ {p | f p = d}))).realizationMap.continuous,
    isOpenMap_sigma.2 fun d => ?_, ?_, fun x => ?_⟩
  · rcases isEmpty_or_nonempty {p | f p = d} with h | ⟨⟨s₀⟩⟩
    · intro U _
      have : U = ∅ := by
        refine eq_empty_of_forall_notMem fun x _ => ?_
        obtain ⟨p, -⟩ := (mem_orderComplex_iff.1 (support_mem _ x)).1
        exact h.elim p
      rw [this, image_empty]
      exact isOpen_empty
    · exact (isOpen_openStarRealizationSet _ _).isOpenMap_subtype_val.comp
        (orderComplexSubsetHomeomorph (hl d) (hu d) s₀).isOpenMap
  · rintro ⟨d, x⟩ ⟨d', x'⟩ h
    dsimp only at h
    obtain ⟨p, hp⟩ := hne ((orderComplexMap
      (OrderHom.Subtype.val (· ∈ {p | f p = d}))).realizationMap x)
    have h1 : f p = d := (hsupp d _).1 ⟨x, rfl⟩ hp
    have h2 : f p = d' := (hsupp d' _).1 ⟨x', rfl⟩ (by rw [← h]; exact hp)
    obtain rfl : d = d' := h1.symm.trans h2
    rw [(Nerve.isClosedEmbedding_orderComplexMap_subtype {p | f p = d}).1.injective h]
  · obtain ⟨p, hp⟩ := hne x
    obtain ⟨y, hy⟩ := (hsupp (f p) x).2 fun q hq => by
      rcases le_or_le_of_mem_orderComplex (support_mem _ x) hp hq with h | h
      · exact (hf _ _ h).symm
      · exact hf _ _ h
    exact ⟨⟨f p, y⟩, hy⟩

variable [Fintype D] {f : P → D} (hf : ∀ p q, p ≤ q → f p = f q)

/-- The sum of the maps in homology of the inclusions of the fibres. -/
def orderHomologyPiMap (R : Type w) [CommRing R] (i : ℕ) (f : P → D) :
    (∀ d, orderHomology R i {p | f p = d}) →ₗ[R] orderHomology R i P :=
  ∑ d, (orderHomologyMap R i (OrderHom.Subtype.val (· ∈ {p | f p = d}))).comp (LinearMap.proj d)

theorem orderHomologyPiMap_apply (z : ∀ d, orderHomology R i {p | f p = d}) :
    orderHomologyPiMap R i f z =
      ∑ d, orderHomologyMap R i (OrderHom.Subtype.val (· ∈ {p | f p = d})) (z d) := by
  simp [orderHomologyPiMap]

include hf in
theorem bijective_orderHomologyPiMap : Function.Bijective (orderHomologyPiMap R i f) := by
  classical
  let X : D → TopCat.{w} := fun d => TopCat.of (orderComplex {p | f p = d}).Realization
  let e : TopCat.of (Σ d, X d) ≅ TopCat.of (orderComplex P).Realization :=
    TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
      (isHomeomorph_sigma_fibres hf).homeomorph
  let F := homologyFun R i
  have hc := isColimitCofanSingularHomology X (ModuleCat.{w} R) (ModuleCat.of R R) i
  let N : ModuleCat.{w} R := ModuleCat.of R (∀ d, F.obj (X d))
  let c' : Cofan fun d => F.obj (X d) :=
    Cofan.mk N fun d => ModuleCat.ofHom (LinearMap.single R (fun d => F.obj (X d)) d)
  let φ : N ⟶ F.obj (TopCat.of (Σ d, X d)) :=
    ModuleCat.ofHom (∑ d, (F.map (TopCat.sigmaι X d)).hom.comp (LinearMap.proj d))
  let ψ : F.obj (TopCat.of (Σ d, X d)) ⟶ N := hc.desc c'
  have hψ : ∀ d, F.map (TopCat.sigmaι X d) ≫ ψ =
      ModuleCat.ofHom (LinearMap.single R (fun d => F.obj (X d)) d) := fun d => hc.fac c' ⟨d⟩
  have hφ : ∀ d, ModuleCat.ofHom (LinearMap.single R (fun d => F.obj (X d)) d) ≫ φ =
      F.map (TopCat.sigmaι X d) := fun d => by
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    change (∑ d', (F.map (TopCat.sigmaι X d')).hom.comp (LinearMap.proj d'))
      (Pi.single d z : ∀ d, F.obj (X d)) = _
    rw [LinearMap.sum_apply, Finset.sum_eq_single d]
    · rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]
    · intro d' _ hd
      rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hd, map_zero]
    · exact fun h => absurd (Finset.mem_univ d) h
  have h1 : ψ ≫ φ = 𝟙 _ := Cofan.IsColimit.hom_ext hc _ _ fun d => by
    change F.map (TopCat.sigmaι X d) ≫ ψ ≫ φ = F.map (TopCat.sigmaι X d) ≫ 𝟙 _
    rw [← Category.assoc, hψ, hφ, Category.comp_id]
  have h2 : φ ≫ ψ = 𝟙 _ := ModuleCat.hom_ext (LinearMap.pi_ext fun d z =>
    congrArg (fun η => η.hom z) (show
      ModuleCat.ofHom (LinearMap.single R (fun d => F.obj (X d)) d) ≫ φ ≫ ψ =
      ModuleCat.ofHom (LinearMap.single R (fun d => F.obj (X d)) d) ≫ 𝟙 _ by
        rw [← Category.assoc, hφ, hψ, Category.comp_id]))
  have h3 : Function.Bijective φ.hom := ⟨Function.LeftInverse.injective
    (g := ψ.hom) fun z => congrArg (fun η => η.hom z) h2, Function.RightInverse.surjective
    (g := ψ.hom) fun z => congrArg (fun η => η.hom z) h1⟩
  have h4 : Function.Bijective (F.map e.hom).hom :=
    ⟨fun _ _ => map_iso_injective i e, fun z => ⟨_, map_hom_inv i e z⟩⟩
  have h5 : ⇑(orderHomologyPiMap R i f) = (F.map e.hom).hom ∘ φ.hom := funext fun z => by
    rw [orderHomologyPiMap_apply]
    change _ = (F.map e.hom).hom
      ((∑ d, (F.map (TopCat.sigmaι X d)).hom.comp (LinearMap.proj d)) z)
    refine Eq.trans ?_ (congrArg _ (LinearMap.sum_apply _ _ z)).symm
    refine Eq.trans ?_ (map_sum (F.map e.hom).hom _ _).symm
    exact Finset.sum_congr rfl fun d _ => map_comp_apply i (TopCat.sigmaι X d) e.hom (z d)
  rw [h5]
  exact h4.comp h3

/-- **The homology of a disjoint union.** If `f : P → D` is constant on the pairs of comparable
elements, then the homology of `P` is the direct sum of the homologies of the fibres of `f`. -/
def orderHomologyPiEquiv : (∀ d, orderHomology R i {p | f p = d}) ≃ₗ[R] orderHomology R i P :=
  LinearEquiv.ofBijective _ (bijective_orderHomologyPiMap hf)

theorem orderHomologyPiEquiv_apply (z : ∀ d, orderHomology R i {p | f p = d}) :
    orderHomologyPiEquiv hf z =
      ∑ d, orderHomologyMap R i (OrderHom.Subtype.val (· ∈ {p | f p = d})) (z d) :=
  orderHomologyPiMap_apply z

end Sigma

/-! ### The Mayer–Vietoris sequence -/

section MayerVietoris

variable {R : Type w} [CommRing R] {i : ℕ} {P : Type w} [PartialOrder P] {S T : Set P}

/-- The inclusion of subsets of a poset as a monotone map. -/
def inclusionHom {S T : Set P} (h : S ⊆ T) : S →o T := ⟨inclusion h, fun _ _ h => h⟩

/-- The homology of a subset of a poset, mapped to the homology of the poset. -/
abbrev orderHomologyIncl (R : Type w) [CommRing R] (i : ℕ) (S : Set P) :
    orderHomology R i S →ₗ[R] orderHomology R i P :=
  orderHomologyMap R i (OrderHom.Subtype.val (· ∈ S))

variable (h : ∀ p q : P, p ≤ q → p ∈ S ∧ q ∈ S ∨ p ∈ T ∧ q ∈ T)

section

private abbrev val (S : Set P) : TopCat.of (orderComplex S).Realization ⟶
    TopCat.of (orderComplex P).Realization :=
  orderRealizationMap (OrderHom.Subtype.val (· ∈ S))

private abbrev subsetIso (S : Set P) :
    TopCat.of (orderComplex S).Realization ≅ TopCat.of (range (val S)) :=
  TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) (by
    classical exact (Nerve.isClosedEmbedding_orderComplexMap_subtype S).1.isEmbedding.toHomeomorph)

private theorem mem_range_val {S : Set P} {x : (orderComplex P).Realization} :
    x ∈ range (val S) ↔ (x.1.support : Set P) ⊆ S := by
  classical
  exact (Nerve.isClosedEmbedding_orderComplexMap_subtype S).2 x

private theorem range_val_inter (S T : Set P) :
    range (val (S ∩ T)) = range (val S) ∩ range (val T) := by
  ext x
  exact mem_range_val.trans (subset_inter_iff.trans (and_congr mem_range_val mem_range_val).symm)

private def interIso (S T : Set P) : TopCat.of (orderComplex ↥(S ∩ T)).Realization ≅
    TopCat.of ↥(range (val S) ∩ range (val T)) :=
  (subsetIso (S ∩ T)).trans (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
    (Homeomorph.setCongr (range_val_inter S T)))

private theorem comp_val {S T : Set P} (hST : S ⊆ T) :
    orderRealizationMap (inclusionHom hST) ≫ val T = val S :=
  (orderRealizationMap_comp (OrderHom.Subtype.val (· ∈ T)) (inclusionHom hST)).symm

include h in
private theorem isExcisiveCouple_range (R : Type w) [CommRing R] :
    IsExcisiveCouple (ModuleCat.of R R) (X := TopCat.of (orderComplex P).Realization)
      (range (val S)) (range (val T)) := by
  classical
  let : LinearOrder P := IsWellOrder.linearOrder WellOrderingRel
  let := realizationCWComplex (orderComplex P)
  let K (S : Set P) := HomotopyExtension.supportSubcomplex (orderComplex P)
    (Nerve.fullSub (orderComplex P).toPreAbstractSimplicialComplex S)
  have hK : ∀ S, (K S : Set (orderComplex P).Realization) = range (val S) := fun S => by
    ext x
    rw [mem_range_val]
    exact ⟨fun h => h.2, fun h => ⟨support_mem _ x, h⟩⟩
  rw [← hK, ← hK]
  refine isExcisiveCouple_of_union_eq_univ _ (eq_univ_of_forall fun x => ?_)
  rw [hK, hK, mem_union, mem_range_val, mem_range_val, or_iff_not_imp_left, not_subset]
  rintro ⟨p, hp, hpS⟩ q hq
  rcases le_or_le_of_mem_orderComplex (support_mem _ x) hp hq with h1 | h1
  · exact (h _ _ h1).elim (fun h2 => absurd h2.1 hpS) fun h2 => h2.2
  · exact (h _ _ h1).elim (fun h2 => absurd h2.2 hpS) fun h2 => h2.1

end

include h in
/-- **The Mayer–Vietoris sequence for posets**, exactness at `H_i(S) ⊕ H_i(T)`. -/
theorem orderHomology_mayerVietoris (a : orderHomology R i S) (b : orderHomology R i T)
    (hab : orderHomologyIncl R i S a + orderHomologyIncl R i T b = 0) :
    ∃ c : orderHomology R i ↥(S ∩ T), orderHomologyMap R i (inclusionHom inter_subset_left) c = a ∧
      -orderHomologyMap R i (inclusionHom inter_subset_right) c = b :=
  space_exact₂ (subsetIso S) (subsetIso T) (interIso S T) rfl rfl
    (TopCat.hom_ext (ContinuousMap.ext fun x => Subtype.ext
      (congrArg (fun φ => φ.hom x) (comp_val (inter_subset_left (s := S) (t := T))).symm)))
    (TopCat.hom_ext (ContinuousMap.ext fun x => Subtype.ext
      (congrArg (fun φ => φ.hom x) (comp_val (inter_subset_right (s := S) (t := T))).symm)))
    (isExcisiveCouple_range h R) i a b hab

include h in
/-- **The Mayer–Vietoris sequence for posets**, the connecting homomorphism
`H_{i+1}(P) → H_i(S ∩ T)` and exactness at `H_i(S ∩ T)` and `H_{i+1}(P)`. -/
theorem exists_orderHomology_δ (R : Type w) [CommRing R] (i : ℕ) :
    ∃ δ : orderHomology R (i + 1) P →ₗ[R] orderHomology R i ↥(S ∩ T),
      (∀ c, (orderHomologyMap R i (inclusionHom inter_subset_left) c = 0 ∧
        orderHomologyMap R i (inclusionHom inter_subset_right) c = 0) ↔ ∃ z, δ z = c) ∧
      ∀ z, δ z = 0 ↔
        ∃ a b, orderHomologyIncl R (i + 1) S a + orderHomologyIncl R (i + 1) T b = z := by
  obtain ⟨δ, h1, h2⟩ := space_exact₁₃ (subsetIso S) (subsetIso T) (interIso S T) rfl rfl
    (TopCat.hom_ext (ContinuousMap.ext fun x => Subtype.ext
      (congrArg (fun φ => φ.hom x) (comp_val (inter_subset_left (s := S) (t := T))).symm)))
    (TopCat.hom_ext (ContinuousMap.ext fun x => Subtype.ext
      (congrArg (fun φ => φ.hom x) (comp_val (inter_subset_right (s := S) (t := T))).symm)))
    (isExcisiveCouple_range h R) i
  exact ⟨δ.hom, h1, h2⟩

include h in
/-- **The Mayer–Vietoris sequence for posets**, the end of the sequence. -/
theorem orderHomology_zero_eq_add (z : orderHomology R 0 P) :
    ∃ a b, orderHomologyIncl R 0 S a + orderHomologyIncl R 0 T b = z :=
  space_zero (subsetIso S) (subsetIso T) rfl rfl (isExcisiveCouple_range h R) z

end MayerVietoris

end TopComb
