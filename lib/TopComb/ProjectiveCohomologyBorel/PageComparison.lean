module

public import TauCeti.Algebra.Homology.SpectralSequence.Comparison
public import TopComb.SerreSecondPageNatural.FilteredMaps
import all TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing
import all TauCeti.Algebra.Homology.SpectralSequence.Reindex

/-!
# Comparison of the pages by the cohomology of the fibres

Let `Φ : (E, Z) → (E', Z')` be a map over a simplicial set `B`, and let both pairs be simplicially
locally trivial over `B` with fibres `(Y, D)` and `(Y', D')`, such that `Φ` is given in the charts
by a map `φ : (Y, D) → (Y', D')`. If `φ` induces isomorphisms in cohomology with coefficients in
`k`, then `Φ` induces isomorphisms on all pages `E_r`, `r ≥ 1`, of the spectral sequences of the
filtrations by the skeleta of `B`
(`TopComb.TrivialSystem.isIso_skeletalSequenceMap`). No condition on the operation of the
fundamental group of `B` is needed.

* `TopComb.RestrictionTower.eq_zero_of_page`: a page of the spectral sequence of a tower of
  restrictions is zero in negative total degree;
* `TopComb.eq_zero_of_skeletalTower_page`: the first page is zero outside the first quadrant.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

namespace RestrictionTower

variable {R : Type} [CommRing R] {L : CochainComplex (ModuleCat.{0} R) ℕ} (T : RestrictionTower L)

/-- The pages are zero in negative total degree. -/
theorem eq_zero_of_page (r : ℤ) (hr : 1 ≤ r) (p q : ℤ) (h : p + q < 0)
    (η : (T.spectralSequence.page r hr).X (p, q)) : η = 0 := by
  obtain ⟨x, hx, -, -⟩ := RepresentsPage.exists_rep (F := T.increasingFiltration)
    (hF := T.monotone_increasingFiltration) (r := r + 1) (hr := by lia) (p := 2 * p + q + 1)
    (q := -p - 1) (n := p + q) (hn := by lia) η
  have hz : IsZero ((L.extend ComplexShape.embeddingUpNat).X (p + q)) :=
    L.isZero_extend_X _ _ fun i hi ↦ by
      rw [ComplexShape.embeddingUpNat_f] at hi
      lia
  have := ModuleCat.subsingleton_of_isZero hz
  refine (RepresentsPage.eq_zero_iff (sub_add_cancel (p + q) 1) hx).2 ⟨0, zero_mem _, ?_⟩
  rw [Subsingleton.elim (x - _) 0]
  exact zero_mem _

end RestrictionTower

variable {k : Type} [CommRing k] {P P' Q Q' : SSetPair.{0}} {B : SSet.{0}}

section Pages

variable (k) (π : P.right ⟶ B)

/-- The first page is concentrated in the first quadrant. -/
theorem eq_zero_of_skeletalTower_page (p q : ℤ) (h : p < 0 ∨ q < 0)
    (η : ((skeletalTower k π).spectralSequence.page 1).X (p, q)) : η = 0 := by
  by_cases hn : p + q < 0
  · exact (skeletalTower k π).eq_zero_of_page 1 le_rfl p q hn η
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hn)
  obtain ⟨x, rfl⟩ := (skeletalTower k π).surjective_pageClass 1 le_rfl p q n hn.symm η
  refine ((skeletalTower k π).pageClass_eq_zero_iff 1 le_rfl p q n hn.symm x).2 ⟨0, map_zero _, ?_⟩
  rw [map_zero, sub_zero, skeletalTower_res_eq_zero_iff]
  have hx := (skeletalTower_res_eq_zero_iff (p - 1) x.1).1 x.2.1
  rcases h with h | h
  · rwa [show (p + 1).toNat = (p - 1 + 1).toNat by omega]
  · rw [eq_zero_of_vanishesOn_stageSub (by omega) hx]
    exact fun _ _ ↦ rfl

end Pages

variable {π : P.right ⟶ B} {π' : P'.right ⟶ B}

/-- A cochain that represents zero on the first page has the class zero for every chart. -/
theorem SimplexChart.valueClass_eq_zero_of_filteredPageClass {p q n : ℕ} {σ : B _⦋p⦌}
    (T : SimplexChart Q π σ) (h : p + q = n) (x : filteredCochains k π 1 p n)
    (hx : filteredPageClass k π 1 le_rfl p q n h x = 0) : T.valueClass h x = 0 := by
  obtain ⟨y, hy, hxy⟩ := (filteredPageClass_eq_zero_iff k π 1 le_rfl p q n h x).1 hx
  refine (T.valueClass_eq_of_isRelCobd h x 0 hy ?_).trans (map_zero _)
  rw [Submodule.coe_zero, sub_zero]
  exact hxy

namespace TrivialSystem

variable (T : TrivialSystem Q π) (T' : TrivialSystem Q' π') (Φ : P ⟶ P')
  (hΦ : Φ.right ≫ π' = π) (φ : Q ⟶ Q')
  (hT : ∀ {p : ℕ} (σ : B _⦋p⦌),
    (T.chart σ).toHom ≫ Φ.right = Δ[p] ◁ φ.right ≫ (T'.chart σ).toHom)

include T T' hT

/-- **The first page and the cohomology of the fibres.** If `φ` induces an isomorphism
`H^q(Y', D'; k) → H^q(Y, D; k)`, then `Φ` induces an isomorphism `E₁^{p,q}(E', Z') →
E₁^{p,q}(E, Z)`. -/
theorem bijective_skeletalSequenceMap_one (p q : ℕ)
    (hφ : Function.Bijective (relPullback k φ q)) :
    Function.Bijective (((skeletalSequenceMap k Φ hΦ).hom 1 le_rfl).f ((p : ℤ), (q : ℤ))) := by
  have hv (σ : B _⦋p⦌) (x : filteredCochains k π' 1 p (p + q)) :
      (T.chart σ).valueClass rfl (filteredPull Φ hΦ 1 p (p + q) x) =
        relPullback k φ q ((T'.chart σ).valueClass rfl x) :=
    SimplexChart.valueClass_filteredPull Φ hΦ _ _ φ (hT σ) rfl x
  constructor
  · refine (injective_iff_map_eq_zero
      (((skeletalSequenceMap k Φ hΦ).hom 1 le_rfl).f ((p : ℤ), (q : ℤ))).hom).2 fun u hu ↦ ?_
    obtain ⟨x, rfl⟩ := surjective_filteredPageClass k π' 1 le_rfl p q _ rfl u
    have h₁ := (skeletalSequenceMap_filteredPageClass Φ hΦ 1 le_rfl p q _ rfl x).symm.trans hu
    obtain ⟨y, hy, hxy⟩ := T'.exists_of_valueClass_eq_zero rfl x fun σ ↦ hφ.1 (by
      rw [← hv, map_zero]
      exact SimplexChart.valueClass_eq_zero_of_filteredPageClass _ rfl _ h₁)
    exact (filteredPageClass_eq_zero_iff k π' 1 le_rfl p q _ rfl x).2 ⟨y, hy, hxy⟩
  · intro v
    obtain ⟨y, rfl⟩ := surjective_filteredPageClass k π 1 le_rfl p q _ rfl v
    choose u hu using fun σ : B.nonDegenerate p ↦ hφ.2 ((T.chart σ.1).valueClass rfl y)
    obtain ⟨x, hx⟩ := T'.exists_valueClass_eq (n := p + q) rfl u
    refine ⟨filteredPageClass k π' 1 le_rfl p q _ rfl x,
      (skeletalSequenceMap_filteredPageClass Φ hΦ 1 le_rfl p q _ rfl x).trans ?_⟩
    rw [← sub_eq_zero, ← map_sub]
    refine (filteredPageClass_eq_zero_iff k π 1 le_rfl p q _ rfl _).2
      (T.exists_of_valueClass_eq_zero rfl _ fun σ ↦ ?_)
    rw [map_sub, hv, hx, hu, sub_self]

/-- **Comparison of the pages.** If `φ` induces isomorphisms `H^q(Y', D'; k) → H^q(Y, D; k)` for all
`q`, then `Φ` induces isomorphisms `E_r^{p,q}(E', Z') → E_r^{p,q}(E, Z)` for all `r ≥ 1` and all
`p`, `q`. -/
theorem isIso_skeletalSequenceMap (hφ : ∀ q, Function.Bijective (relPullback k φ q)) (r : ℤ)
    (hr : 1 ≤ r) (pq : ℤ × ℤ) :
    IsIso (((skeletalSequenceMap k Φ hΦ).hom r hr).f pq) := by
  refine SpectralSequence.Hom.isIso_hom_f_of_le _ 1 le_rfl (fun ⟨p, q⟩ ↦ ?_) r hr pq
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  by_cases h : p < 0 ∨ q < 0
  · refine ⟨fun u v _ ↦ ?_, fun v ↦ ⟨0, ?_⟩⟩
    · rw [eq_zero_of_skeletalTower_page k π' p q h u, eq_zero_of_skeletalTower_page k π' p q h v]
    · rw [eq_zero_of_skeletalTower_page k π p q h v, map_zero]
  · push Not at h
    obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le h.1
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le h.2
    exact T.bijective_skeletalSequenceMap_one T' Φ hΦ φ hT p q (hφ q)

end TrivialSystem

end TopComb
