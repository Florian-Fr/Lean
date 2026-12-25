module

public import TopComb.Index.InvolutionDegree.SmithTower
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Subspace

/-!
# Singular chains modulo two of a space with an involution

For an involution `t` of a space `X` the singular chains of `X` with coefficients in `ℤ/2` form a
`SmithComplex` (`TopComb.InvolutionDegree.smith`): `s = 1 + t` and the fixed subcomplex consists of
the chains in the fixed set. An invariant chain is a sum of fixed simplices and of pairs `σ + t σ`.

Chains in a subset `A` are described by their support (`supp A n`); they are the chains of the
subspace `A` (`mem_supp_iff_exists`).
-/

@[expose] public section

open CategoryTheory Set TauCeti Convexity
open scoped Simplicial

namespace TopComb.InvolutionDegree

noncomputable section

/-! ### Finitely supported functions on a set with an involution -/

section Finsupp

variable {S : Type*} {τ : S → S} (hτ : Function.Involutive τ)
include hτ

theorem mapDomain_involutive_apply (f : S →₀ ZMod 2) (a : S) :
    Finsupp.mapDomain τ f a = f (τ a) := by
  conv_lhs => rw [← hτ a]
  exact Finsupp.mapDomain_apply_of_injective hτ.injective f (τ a)

/-- A function `f` with `f ∘ τ = f` is of the form `g + g ∘ τ` up to a function supported on the
fixed points of `τ`. -/
theorem exists_eq_add_mapDomain {f : S →₀ ZMod 2} (h : f + Finsupp.mapDomain τ f = 0) :
    ∃ g k : S →₀ ZMod 2, (∀ a, τ a ≠ a → k a = 0) ∧ f = g + Finsupp.mapDomain τ g + k := by
  classical
  let _ : LinearOrder S := IsWellOrder.linearOrder WellOrderingRel
  have hf : ∀ a, f (τ a) = f a := fun a => by
    have h1 := DFunLike.congr_fun h a
    rw [Finsupp.add_apply, mapDomain_involutive_apply hτ] at h1
    exact (SmithComplex.eq_of_add_eq_zero h1).symm
  refine ⟨f.filter fun a => a < τ a, f.filter fun a => τ a = a, fun a ha => by simp [ha], ?_⟩
  ext a
  simp only [Finsupp.add_apply, mapDomain_involutive_apply hτ, Finsupp.filter_apply, hτ a, hf]
  rcases lt_trichotomy a (τ a) with h1 | h1 | h1
  · simp [h1, h1.ne', h1.not_gt]
  · simp [← h1]
  · simp [h1, h1.ne, h1.not_gt]

/-- A function of the form `g + g ∘ τ` supported on the fixed points of `τ` is zero. -/
theorem add_mapDomain_eq_zero {g : S →₀ ZMod 2}
    (h : ∀ a, τ a ≠ a → (g + Finsupp.mapDomain τ g) a = 0) : g + Finsupp.mapDomain τ g = 0 := by
  ext a
  by_cases ha : τ a = a
  · rw [Finsupp.add_apply, mapDomain_involutive_apply hτ, ha, SmithComplex.add_self]
    rfl
  · exact h a ha

end Finsupp

/-! ### Chains, push-forward and boundary -/

/-- Singular `n`-simplices. -/
abbrev Simp (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌

/-- Singular `n`-chains with coefficients in `ℤ/2`. -/
abbrev Chain (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  ((singularChains (ZMod 2)).obj (TopCat.of X)).X n

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The continuous map of a singular simplex. -/
abbrev Simp.map {n : ℕ} (σ : Simp X n) : C(StdSimplex ℝ (Fin (n + 1)), X) :=
  (TopCat.of X).toSSetObjEquiv _ σ

variable (X) in
/-- The boundary of singular chains. -/
abbrev bd (n : ℕ) : Chain X (n + 1) →ₗ[ZMod 2] Chain X n :=
  (((singularChains (ZMod 2)).obj (TopCat.of X)).d (n + 1) n).hom

/-- The push-forward of singular chains. -/
abbrev push (f : C(X, Y)) (n : ℕ) : Chain X n →ₗ[ZMod 2] Chain Y n :=
  (((singularChains (ZMod 2)).map (TopCat.ofHom f)).f n).hom

/-- The push-forward of a simplex. -/
abbrev Simp.push (f : C(X, Y)) {n : ℕ} (σ : Simp X n) : Simp Y n :=
  (TopCat.toSSet.map (TopCat.ofHom f)).app _ σ

variable (X) in
/-- Chains as finitely supported functions on simplices. -/
abbrev coeff (n : ℕ) : Chain X n ≃ₗ[ZMod 2] (Simp X n →₀ ZMod 2) :=
  (TopCat.toSSet.obj (TopCat.of X)).chainsLinearEquivFinsupp (ZMod 2) n

theorem push_id (n : ℕ) (c : Chain X n) : push (.id X) n c = c := by
  change (((singularChains (ZMod 2)).map (𝟙 (TopCat.of X))).f n).hom c = c
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem push_push (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (c : Chain X n) :
    push g n (push f n c) = push (g.comp f) n c := by
  change _ = (((singularChains (ZMod 2)).map (TopCat.ofHom f ≫ TopCat.ofHom g)).f n).hom c
  rw [Functor.map_comp]
  rfl

theorem bd_push (f : C(X, Y)) (n : ℕ) (c : Chain X (n + 1)) :
    bd Y n (push f (n + 1) c) = push f n (bd X n c) :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (((singularChains (ZMod 2)).map (TopCat.ofHom f)).comm (n + 1) n)) c :)

theorem bd_bd (n : ℕ) (c : Chain X (n + 2)) : bd X n (bd X (n + 1) c) = 0 :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (((singularChains (ZMod 2)).obj (TopCat.of X)).d_comp_d (n + 2) (n + 1) n)) c :)

theorem coeff_push (f : C(X, Y)) (n : ℕ) (c : Chain X n) :
    coeff Y n (push f n c) = Finsupp.mapDomain (Simp.push f) (coeff X n c) :=
  SSet.chainsLinearEquivFinsupp_chainComplexMap_f _ _ _

theorem Simp.map_push (f : C(X, Y)) {n : ℕ} (σ : Simp X n) :
    (Simp.push f σ).map = f.comp σ.map := by
  exact TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app _ _

theorem Simp.push_push (g : C(Y, Z)) (f : C(X, Y)) {n : ℕ} (σ : Simp X n) :
    Simp.push g (Simp.push f σ) = Simp.push (g.comp f) σ := by
  apply ((TopCat.of Z).toSSetObjEquiv _).injective
  change (Simp.push g (Simp.push f σ)).map = (Simp.push (g.comp f) σ).map
  rw [map_push, map_push, map_push, ContinuousMap.comp_assoc]

/-! ### Chains in a subset -/

/-- The simplices in a subset. -/
def simpIn (A : Set X) (n : ℕ) : Set (Simp X n) := {σ | range σ.map ⊆ A}

/-- The chains in a subset. -/
def supp (A : Set X) (n : ℕ) : Submodule (ZMod 2) (Chain X n) :=
  (Finsupp.supported (ZMod 2) (ZMod 2) (simpIn A n)).comap (coeff X n).toLinearMap

/-- The inclusion of a subspace. -/
abbrev incl (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

theorem mem_supp_iff {A : Set X} {n : ℕ} {c : Chain X n} :
    c ∈ supp A n ↔ ∀ σ, ¬ range σ.map ⊆ A → coeff X n c σ = 0 := by
  change coeff X n c ∈ Finsupp.supported (ZMod 2) (ZMod 2) (simpIn A n) ↔ _
  rw [Finsupp.mem_supported']
  rfl

theorem push_mem_supp {f : C(X, Y)} {A : Set X} {B : Set Y} (h : MapsTo f A B) {n : ℕ}
    {c : Chain X n} (hc : c ∈ supp A n) : push f n c ∈ supp B n := by
  classical
  refine mem_supp_iff.2 fun σ hσ => ?_
  rw [coeff_push]
  by_contra h1
  obtain ⟨σ', h2, rfl⟩ := Finset.mem_image.1
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 h1))
  refine (Finsupp.mem_support_iff.1 h2) (mem_supp_iff.1 hc σ' fun h3 => hσ ?_)
  rintro _ ⟨x, rfl⟩
  rw [Simp.map_push]
  exact h (h3 ⟨x, rfl⟩)

theorem mem_supp_univ {n : ℕ} (c : Chain X n) : c ∈ supp univ n :=
  mem_supp_iff.2 fun _ h => (h (subset_univ _)).elim

/-- The chains in a subset are the chains of the subspace. -/
theorem mem_supp_iff_exists {A : Set X} {n : ℕ} {c : Chain X n} :
    c ∈ supp A n ↔ ∃ c' : Chain A n, push (incl A) n c' = c := by
  constructor
  · intro h
    have hinj : Function.Injective (Simp.push (n := n) (incl A)) := by
      intro σ σ' h1
      apply ((TopCat.of A).toSSetObjEquiv _).injective
      have h2 := congrArg Simp.map h1
      rw [Simp.map_push, Simp.map_push] at h2
      exact ContinuousMap.ext fun x => Subtype.ext (DFunLike.congr_fun h2 x)
    have h3 : (↑(coeff X n c).support : Set (Simp X n)) ⊆ range (Simp.push (n := n) (incl A)) := by
      intro σ hσ
      have h4 : range σ.map ⊆ A := by
        by_contra h5
        exact (Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hσ)) (mem_supp_iff.1 h σ h5)
      let ρ : C(StdSimplex ℝ (Fin (n + 1)), A) :=
        ⟨codRestrict σ.map A fun x => h4 ⟨x, rfl⟩, σ.map.continuous.codRestrict _⟩
      let σ' : Simp A n := ((TopCat.of A).toSSetObjEquiv _).symm ρ
      have h6 : σ'.map = ρ := Equiv.apply_symm_apply _ _
      refine ⟨σ', ((TopCat.of X).toSSetObjEquiv _).injective ?_⟩
      change (Simp.push _ _).map = σ.map
      rw [Simp.map_push, h6]
      rfl
    refine ⟨(coeff A n).symm (Finsupp.comapDomain _ (coeff X n c) hinj.injOn), ?_⟩
    apply (coeff X n).injective
    rw [coeff_push, LinearEquiv.apply_symm_apply, Finsupp.mapDomain_comapDomain _ hinj _ h3]
  · rintro ⟨c', rfl⟩
    exact push_mem_supp (A := univ) (fun x _ => x.2) (mem_supp_univ _)

theorem bd_mem_supp {A : Set X} {n : ℕ} {c : Chain X (n + 1)} (hc : c ∈ supp A (n + 1)) :
    bd X n c ∈ supp A n := by
  obtain ⟨c', rfl⟩ := mem_supp_iff_exists.1 hc
  rw [bd_push]
  exact mem_supp_iff_exists.2 ⟨_, rfl⟩

theorem supp_mono {A B : Set X} (h : A ⊆ B) (n : ℕ) : supp A n ≤ supp B n := fun _ hc =>
  mem_supp_iff.2 fun σ hσ => mem_supp_iff.1 hc σ fun h1 => hσ (h1.trans h)

theorem mem_supp_inter {A B : Set X} {n : ℕ} {c : Chain X n} (hA : c ∈ supp A n)
    (hB : c ∈ supp B n) : c ∈ supp (A ∩ B) n :=
  mem_supp_iff.2 fun σ hσ => by
    rw [subset_inter_iff, not_and_or] at hσ
    exact hσ.elim (mem_supp_iff.1 hA σ) (mem_supp_iff.1 hB σ)

theorem eq_zero_of_mem_supp_empty {n : ℕ} {c : Chain X n} (hc : c ∈ supp ∅ n) : c = 0 := by
  apply (coeff X n).injective
  ext σ
  rw [mem_supp_iff.1 hc σ fun h => (h ⟨Classical.arbitrary _, rfl⟩).elim, map_zero]
  rfl

open scoped Classical in
/-- The part of a chain in a subset. -/
def cut (A : Set X) (n : ℕ) : Chain X n →ₗ[ZMod 2] Chain X n :=
  (coeff X n).symm.toLinearMap ∘ₗ (Finsupp.supported (ZMod 2) (ZMod 2) (simpIn A n)).subtype ∘ₗ
    Finsupp.restrictDom (ZMod 2) (ZMod 2) (simpIn A n) ∘ₗ (coeff X n).toLinearMap

open scoped Classical in
theorem coeff_cut (A : Set X) (n : ℕ) (c : Chain X n) (σ : Simp X n) :
    coeff X n (cut A n c) σ = if range σ.map ⊆ A then coeff X n c σ else 0 := by
  change coeff X n ((coeff X n).symm (Finsupp.filter (· ∈ simpIn A n) (coeff X n c))) σ = _
  rw [LinearEquiv.apply_symm_apply, Finsupp.filter_apply]
  rfl

theorem cut_mem_supp (A : Set X) {n : ℕ} (c : Chain X n) : cut A n c ∈ supp A n :=
  mem_supp_iff.2 fun σ hσ => by rw [coeff_cut, ite_eq_right hσ]

theorem cut_eq_self {A : Set X} {n : ℕ} {c : Chain X n} (hc : c ∈ supp A n) : cut A n c = c := by
  apply (coeff X n).injective
  ext σ
  rw [coeff_cut]
  split_ifs with h
  · rfl
  · exact (mem_supp_iff.1 hc σ h).symm

/-! ### The Smith complex of an involution -/

section Involution

variable (t : C(X, X)) (ht : ∀ x, t (t x) = x)

/-- The fixed set of a self-map. -/
abbrev Fix : Set X := {x | t x = x}

include ht in
theorem push_involutive (n : ℕ) : Function.Involutive (Simp.push (n := n) t) := fun σ => by
  rw [Simp.push_push]
  apply ((TopCat.of X).toSSetObjEquiv _).injective
  change (Simp.push _ _).map = σ.map
  rw [Simp.map_push]
  ext x
  exact ht _

include ht in
theorem push_push_self (n : ℕ) (c : Chain X n) : push t n (push t n c) = c := by
  rw [push_push, show t.comp t = .id X from ContinuousMap.ext ht, push_id]

theorem simp_push_eq_self_iff {n : ℕ} (σ : Simp X n) :
    Simp.push t σ = σ ↔ range σ.map ⊆ Fix t := by
  rw [← ((TopCat.of X).toSSetObjEquiv _).injective.eq_iff]
  change (Simp.push _ _).map = σ.map ↔ _
  rw [Simp.map_push]
  constructor
  · rintro h _ ⟨x, rfl⟩
    exact DFunLike.congr_fun h x
  · exact fun h => ContinuousMap.ext fun x => h ⟨x, rfl⟩

theorem push_eq_self_of_mem_supp {n : ℕ} {c : Chain X n} (hc : c ∈ supp (Fix t) n) :
    push t n c = c := by
  obtain ⟨c', rfl⟩ := mem_supp_iff_exists.1 hc
  rw [push_push, show t.comp (incl (Fix t)) = incl (Fix t) from ContinuousMap.ext fun x => x.2]

/-- The sum of the identity and the involution on chains. -/
def sig (n : ℕ) : Chain X n →ₗ[ZMod 2] Chain X n := LinearMap.id + push t n

theorem sig_apply (n : ℕ) (c : Chain X n) : sig t n c = c + push t n c := rfl

/-- **The Smith complex of a space with an involution**: singular chains modulo two, `s = 1 + t`,
and the chains of the fixed set. -/
def smith : SmithComplex (Chain X) where
  d := bd X
  s := sig t
  F := supp (Fix t)
  d_d := bd_bd
  d_s n x := by rw [sig_apply, sig_apply, map_add, bd_push]
  d_mem _ _ h := bd_mem_supp h
  s_mem n x h := by rw [sig_apply, push_eq_self_of_mem_supp t h, SmithComplex.add_self]
  s_s n x := by
    rw [sig_apply, sig_apply, map_add, push_push_self t ht, add_comm (push t n x) x,
      SmithComplex.add_self]
  exists_of_s n x h := by
    have h1 : coeff X n x + Finsupp.mapDomain (Simp.push t) (coeff X n x) = 0 := by
      rw [← coeff_push, ← map_add]
      exact (congrArg _ h).trans (map_zero _)
    obtain ⟨g, k, hk, h2⟩ := exists_eq_add_mapDomain (push_involutive t ht n) h1
    refine ⟨(coeff X n).symm g, (coeff X n).symm k, mem_supp_iff.2 fun σ hσ => ?_, ?_⟩
    · rw [LinearEquiv.apply_symm_apply]
      exact hk σ fun h3 => hσ ((simp_push_eq_self_iff t σ).1 h3)
    · apply (coeff X n).injective
      rw [h2, sig_apply, map_add, map_add, coeff_push, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
  s_eq_zero n x h := by
    apply (coeff X n).injective
    rw [sig_apply, map_add, coeff_push, map_zero]
    refine add_mapDomain_eq_zero (push_involutive t ht n) fun σ hσ => ?_
    rw [← coeff_push, ← map_add]
    exact mem_supp_iff.1 h σ fun h3 => hσ ((simp_push_eq_self_iff t σ).2 h3)

theorem sig_push {t' : C(Y, Y)} {f : C(X, Y)} (hf : ∀ x, f (t x) = t' (f x)) (n : ℕ)
    (c : Chain X n) : push f n (sig t n c) = sig t' n (push f n c) := by
  rw [sig_apply, sig_apply, map_add, push_push, push_push,
    show f.comp t = t'.comp f from ContinuousMap.ext hf]

theorem sig_mem_supp {A : Set X} (hA : MapsTo t A A) {n : ℕ} {c : Chain X n}
    (hc : c ∈ supp A n) : sig t n c ∈ supp A n :=
  add_mem hc (push_mem_supp hA hc)

include ht in
/-- Cutting to an invariant subset commutes with the involution. -/
theorem cut_sig {A : Set X} (hA : MapsTo t A A) (n : ℕ) (c : Chain X n) :
    cut A n (sig t n c) = sig t n (cut A n c) := by
  classical
  apply (coeff X n).injective
  ext σ
  have h1 : range (Simp.push t σ).map ⊆ A ↔ range σ.map ⊆ A := by
    rw [Simp.map_push]
    constructor
    · rintro h _ ⟨x, rfl⟩
      rw [← ht (σ.map x)]
      exact hA (h ⟨x, rfl⟩)
    · rintro h _ ⟨x, rfl⟩
      exact hA (h ⟨x, rfl⟩)
  rw [coeff_cut, sig_apply, sig_apply, map_add, map_add, coeff_push, coeff_push,
    Finsupp.add_apply, Finsupp.add_apply, mapDomain_involutive_apply (push_involutive t ht n),
    mapDomain_involutive_apply (push_involutive t ht n), coeff_cut, coeff_cut]
  simp only [h1]
  split_ifs
  · rfl
  · rw [add_zero]

end Involution

end

end TopComb.InvolutionDegree
