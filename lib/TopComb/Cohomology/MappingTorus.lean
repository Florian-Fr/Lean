module

public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Point
public import TauCeti.Topology.Homotopy.HomotopyEquiv

/-!
# Cohomology above the dimension of a mapping torus

For a presentation of a space by a cylinder unrolled over the real line, the two intervals
`(0,1)` and `(-1/2,1/2)` give an open cover. Their overlap is the disjoint union of the two
half-interval charts. Mayer–Vietoris bounds the cohomological dimension by that of the fibre
plus one. The presentation only needs the orbit relation in the time coordinate.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology

namespace TopComb.MappingTorus

variable {k : Type} [CommRing k] (R M : ModuleCat.{0} k)
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A vanishing criterion for a two-set open cover in positive degree. -/
theorem isZero_of_cover {U V : Set Y} (hu : IsOpen U) (hv : IsOpen V) (h : U ∪ V = univ)
    (i : ℕ) (hU : IsZero ((TopCat.of U).singularCohomology R k M (i + 1)))
    (hV : IsZero ((TopCat.of V).singularCohomology R k M (i + 1)))
    (hI : IsZero ((TopCat.of ↥(U ∩ V)).singularCohomology R k M i)) :
    IsZero ((TopCat.of Y).singularCohomology R k M (i + 1)) := by
  apply (TopCat.singularCohomologyMayerVietoris_exact₁ (X := TopCat.of Y) R k M
    hu hv h i (i + 1) rfl).isZero_X₂
  · exact hI.eq_of_src _ _
  · apply biprod.hom_ext
    · exact hU.eq_of_tgt _ _
    · exact hV.eq_of_tgt _ _

private def restrictHomeomorph {U W : Set Y} (h : U ⊆ W) :
    ↥((Subtype.val : W → Y) ⁻¹' U) ≃ₜ U where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Vanishing on two disjoint open subsets implies vanishing in the same positive degree on
their union. -/
theorem isZero_of_disjoint {U V W : Set Y} (hu : IsOpen U) (hv : IsOpen V)
    (h : U ∪ V = W) (hd : Disjoint U V) (i : ℕ)
    (hU : IsZero ((TopCat.of U).singularCohomology R k M (i + 1)))
    (hV : IsZero ((TopCat.of V).singularCohomology R k M (i + 1))) :
    IsZero ((TopCat.of W).singularCohomology R k M (i + 1)) := by
  subst W
  apply isZero_of_cover R M (hu.preimage continuous_subtype_val) (hv.preimage continuous_subtype_val)
  · ext x
    exact iff_of_true x.property trivial
  · exact hU.of_iso ((restrictHomeomorph (subset_union_left (s := U) (t := V))).symm.toHomotopyEquiv
      |>.singularCohomologyIso R k M _)
  · exact hV.of_iso ((restrictHomeomorph (subset_union_right (s := U) (t := V))).symm.toHomotopyEquiv
      |>.singularCohomologyIso R k M _)
  · have : IsEmpty ↥((Subtype.val : ↥(U ∪ V) → Y) ⁻¹' U ∩ Subtype.val ⁻¹' V) :=
      ⟨fun x => disjoint_left.mp hd x.2.1 x.2.2⟩
    exact TauCeti.isZero_singularCohomology_of_isEmpty R k M (TopCat.of _) _

/-- Coordinates for a mapping torus. Equality of images forces the times to agree modulo one,
all integral translates can be realized, and each slice maps injectively. -/
structure Presentation (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  proj : X × ℝ → Y
  continuous : Continuous proj
  isOpenMap : IsOpenMap proj
  surjective : Function.Surjective proj
  eq_time : ∀ {x y : X} {s t : ℝ}, proj (x, s) = proj (y, t) → ∃ j : ℤ, s = t + j
  shift : ∀ (x : X) (t : ℝ) (j : ℤ), ∃ y : X, proj (y, t + j) = proj (x, t)
  inj : ∀ {x y : X} {t : ℝ}, proj (x, t) = proj (y, t) → x = y

namespace Presentation

variable (p : Presentation X Y)

/-- The chart over an open interval of times. -/
def chart (a b : ℝ) : X × Ioo a b → Y := fun x => p.proj (x.1, x.2.val)

/-- The image of a chart. -/
def strip (a b : ℝ) : Set Y := range (p.chart a b)

theorem mem_strip {a b : ℝ} {y : Y} :
    y ∈ p.strip a b ↔ ∃ x t, t ∈ Ioo a b ∧ p.proj (x, t) = y := by
  constructor
  · rintro ⟨⟨x, t⟩, rfl⟩
    exact ⟨x, t, t.property, rfl⟩
  · rintro ⟨x, t, ht, rfl⟩
    exact ⟨(x, ⟨t, ht⟩), rfl⟩

theorem isOpenEmbedding_chart {a b : ℝ} (h : b ≤ a + 1) :
    IsOpenEmbedding (p.chart a b) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact p.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · rintro ⟨x, ⟨s, hsa, hsb⟩⟩ ⟨y, ⟨t, hta, htb⟩⟩ he
    change p.proj (x, s) = p.proj (y, t) at he
    obtain ⟨j, hj⟩ := p.eq_time he
    have h₁ : (-1 : ℤ) < j := by exact_mod_cast (show (-1 : ℝ) < j by linarith)
    have h₂ : j < 1 := by exact_mod_cast (show (j : ℝ) < 1 by linarith)
    have : j = 0 := by omega
    subst j
    simp only [Int.cast_zero, add_zero] at hj
    subst s
    obtain rfl := p.inj he
    rfl
  · exact p.isOpenMap.comp ((Homeomorph.refl X).isOpenMap.prodMap isOpen_Ioo.isOpenMap_subtype_val)

theorem isZero_strip {a b : ℝ} (hab : a < b) (h : b ≤ a + 1) (i : ℕ)
    (hX : IsZero ((TopCat.of X).singularCohomology R k M i)) :
    IsZero ((TopCat.of (p.strip a b)).singularCohomology R k M i) := by
  have : ContractibleSpace (Ioo a b) :=
    (convex_Ioo a b).contractibleSpace (nonempty_Ioo.mpr hab)
  let e := (p.isOpenEmbedding_chart h).isEmbedding.toHomeomorph
  exact hX.of_iso (((ContinuousMap.HomotopyEquiv.prodContractible X (Ioo a b)).symm.trans
    e.toHomotopyEquiv).singularCohomologyIso R k M i)

/-- Two open charts cover the mapping torus. -/
theorem cover : p.strip 0 1 ∪ p.strip (-(1/2)) (1/2) = univ := by
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨⟨x, t⟩, rfl⟩ := p.surjective y
  obtain ⟨z, hz⟩ := p.shift x t (-⌊t⌋)
  rw [Int.cast_neg, ← sub_eq_add_neg, ← Int.fract] at hz
  rcases (Int.fract_nonneg t).eq_or_lt with he | ht
  · exact Or.inr (p.mem_strip.mpr ⟨z, Int.fract t, ⟨by linarith, by linarith⟩, hz⟩)
  · exact Or.inl (p.mem_strip.mpr ⟨z, _, ⟨ht, Int.fract_lt_one t⟩, hz⟩)

/-- Inside the first chart the overlap omits exactly the middle slice. -/
theorem overlap :
    p.strip 0 (1/2) ∪ p.strip (1/2) 1 = p.strip 0 1 ∩ p.strip (-(1/2)) (1/2) := by
  ext y
  simp only [mem_union, mem_inter_iff, mem_strip, mem_Ioo]
  constructor
  · rintro (⟨x, t, ⟨hl, hr⟩, rfl⟩ | ⟨x, t, ⟨hl, hr⟩, rfl⟩)
    · exact ⟨⟨x, t, ⟨hl, by linarith⟩, rfl⟩, ⟨x, t, ⟨by linarith, hr⟩, rfl⟩⟩
    · obtain ⟨z, hz⟩ := p.shift x t (-1)
      push_cast at hz
      exact ⟨⟨x, t, ⟨by linarith, hr⟩, rfl⟩, ⟨z, t + -1, ⟨by linarith, by linarith⟩, hz⟩⟩
  · rintro ⟨⟨x, t, ⟨hl, hr⟩, rfl⟩, z, s, ⟨hs, hs'⟩, he⟩
    rcases lt_trichotomy t (1/2) with ht | ht | ht
    · exact Or.inl ⟨x, t, ⟨hl, ht⟩, rfl⟩
    · obtain ⟨j, hj⟩ := p.eq_time he
      have h₁ : (-1 : ℤ) < j := by exact_mod_cast (show (-1 : ℝ) < j by linarith)
      have h₂ : j < 0 := by exact_mod_cast (show (j : ℝ) < 0 by linarith)
      omega
    · exact Or.inr ⟨x, t, ⟨ht, hr⟩, rfl⟩

theorem disjoint : Disjoint (p.strip 0 (1/2)) (p.strip (1/2) 1) := by
  apply disjoint_left.mpr
  intro y hs ht
  obtain ⟨x, s, ⟨hl, hr⟩, rfl⟩ := p.mem_strip.mp hs
  obtain ⟨z, t, ⟨ht, ht'⟩, he⟩ := p.mem_strip.mp ht
  obtain ⟨j, hj⟩ := p.eq_time he
  have h₁ : (0 : ℤ) < j := by exact_mod_cast (show (0 : ℝ) < j by linarith)
  have h₂ : j < 1 := by exact_mod_cast (show (j : ℝ) < 1 by linarith)
  omega

include p in
/-- If the cohomology of the fibre vanishes in degrees `i` and `i + 1`, with `i > 0`, the
cohomology of the mapping torus vanishes in degree `i + 1`. -/
theorem isZero_succ {i : ℕ} (hi : 0 < i)
    (h : IsZero ((TopCat.of X).singularCohomology R k M i))
    (h' : IsZero ((TopCat.of X).singularCohomology R k M (i + 1))) :
    IsZero ((TopCat.of Y).singularCohomology R k M (i + 1)) := by
  obtain _ | i := i
  · omega
  have ho : ∀ a b, b ≤ a + 1 → IsOpen (p.strip a b) :=
    fun _ _ h => (p.isOpenEmbedding_chart h).isOpen_range
  refine isZero_of_cover R M (ho _ _ ?_) (ho _ _ ?_) p.cover _ ?_ ?_ ?_
  · norm_num
  · norm_num
  · exact p.isZero_strip R M (by norm_num) (by norm_num) _ h'
  · exact p.isZero_strip R M (by norm_num) (by norm_num) _ h'
  · refine isZero_of_disjoint R M (ho _ _ ?_) (ho _ _ ?_) p.overlap p.disjoint i ?_ ?_
    · norm_num
    · norm_num
    · exact p.isZero_strip R M (by norm_num) (by norm_num) _ h
    · exact p.isZero_strip R M (by norm_num) (by norm_num) _ h

end Presentation

end TopComb.MappingTorus
