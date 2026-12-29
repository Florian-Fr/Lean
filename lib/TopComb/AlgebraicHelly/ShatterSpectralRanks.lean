module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Ranks of maps on spectral-sequence pages

The rank of a map of finite-dimensional complexes cannot increase on
passing to homology. Consequently, a map of spectral sequences has
nonincreasing component ranks on successive pages. At a position with
zero outgoing differential the map to the next page is a canonical
surjection whose kernel is the incoming differential image.
These are the spectral-page operations used in the fractional Helly
proof from low-order intersection homology.
-/

@[expose] public section
noncomputable section

open CategoryTheory HomologicalComplex Module

universe u v

namespace TopComb.AlgebraicHelly

variable {F : Type u} [Field F]

section LinearRanks

variable {A B C : Type v} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C]

/-- Postcomposing a map of finite rank cannot increase its rank. -/
theorem shatter_rank_comp_le_right (f : A →ₗ[F] B) (g : B →ₗ[F] C)
    [Module.Finite F (LinearMap.range f)] :
    finrank F (LinearMap.range (g.comp f)) ≤ finrank F (LinearMap.range f) := by
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le g _

/-- Precomposing a map of finite rank cannot increase its rank. -/
theorem shatter_rank_comp_le_left (f : A →ₗ[F] B) (g : B →ₗ[F] C)
    [Module.Finite F (LinearMap.range g)] :
    finrank F (LinearMap.range (g.comp f)) ≤ finrank F (LinearMap.range g) := by
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

/-- Postcomposition by an injection preserves rank. -/
theorem shatter_rank_comp_injective [Module.Finite F A]
    (f : A →ₗ[F] B) (g : B →ₗ[F] C) (hg : Function.Injective g) :
    finrank F (LinearMap.range (g.comp f)) = finrank F (LinearMap.range f) := by
  have he : LinearMap.ker (g.comp f) = LinearMap.ker f := by
    ext x
    simp only [LinearMap.mem_ker,LinearMap.comp_apply]
    exact ⟨fun h => hg (h.trans g.map_zero.symm),fun h => h ▸ g.map_zero⟩
  have h₁ := LinearMap.finrank_range_add_finrank_ker (g.comp f)
  have h₂ := LinearMap.finrank_range_add_finrank_ker f
  rw [he] at h₁
  omega

/-- Precomposition by a surjection preserves the entire image. -/
theorem shatter_range_comp_surjective (f : A →ₗ[F] B) (g : B →ₗ[F] C)
    (hf : Function.Surjective f) : LinearMap.range (g.comp f) = LinearMap.range g :=
  LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hf)

end LinearRanks

section Homology

variable {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex (ModuleCat.{v} F) c}

/-- Homology cannot increase the rank of the component of a chain map. -/
theorem shatter_rank_homologyMap_le (f : K ⟶ L) (i : ι)
    [Module.Finite F (K.X i)] :
    finrank F (LinearMap.range (homologyMap f i).hom) ≤
      finrank F (LinearMap.range (f.f i).hom) := by
  have hinj (X : HomologicalComplex (ModuleCat.{v} F) c) :
      Function.Injective (X.iCycles i).hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  let : Module.Finite F (K.cycles i) := Module.Finite.of_injective _ (hinj K)
  have hsurj : Function.Surjective (K.homologyπ i).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  let b := (cyclesMap f i).hom
  have he₁ : (homologyMap f i).hom.comp (K.homologyπ i).hom =
      (L.homologyπ i).hom.comp b := by
    ext x
    exact ConcreteCategory.congr_hom (homologyπ_naturality f i) x
  have he₂ : (L.iCycles i).hom.comp b = (f.f i).hom.comp (K.iCycles i).hom := by
    ext x
    exact ConcreteCategory.congr_hom (cyclesMap_i f i) x
  calc
    _ = finrank F (LinearMap.range ((L.homologyπ i).hom.comp b)) := by
      rw [← he₁,shatter_range_comp_surjective _ _ hsurj]
    _ ≤ finrank F (LinearMap.range b) := shatter_rank_comp_le_right _ _
    _ = finrank F (LinearMap.range ((L.iCycles i).hom.comp b)) :=
      (shatter_rank_comp_injective _ _ (hinj L)).symm
    _ ≤ _ := by rw [he₂]; exact shatter_rank_comp_le_left _ _

end Homology

section SpectralPages

variable {ι : Type*} {c : ℤ → ComplexShape ι} {r₀ : ℤ}
    {E E' : SpectralSequence (ModuleCat.{v} F) c r₀}

/-- The rank at a fixed position of a map on the next spectral-sequence
page is bounded by its rank on the present page. -/
theorem shatter_rank_spectral_succ_le (φ : E ⟶ E') (r : ℤ) (hr : r₀ ≤ r) (i : ι)
    [Module.Finite F ((E.page r hr).X i)] :
    finrank F (LinearMap.range ((φ.hom (r+1) (by omega)).f i).hom) ≤
      finrank F (LinearMap.range ((φ.hom r hr).f i).hom) := by
  let h := homologyMap (φ.hom r hr) i
  let a := (E.iso r (r+1) i rfl hr).hom
  let b := (E'.iso r (r+1) i rfl hr).hom
  have ha : Function.Surjective a.hom := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hfinite : Module.Finite F ((E.page r hr).homology i) := by
    have hinj : Function.Injective ((E.page r hr).iCycles i).hom :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    let : Module.Finite F ((E.page r hr).cycles i) := Module.Finite.of_injective _ hinj
    exact Module.Finite.of_surjective ((E.page r hr).homologyπ i).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  let := hfinite
  have hcomm : ((φ.hom (r+1) (by omega)).f i).hom.comp a.hom =
      b.hom.comp h.hom := by
    ext x
    exact (ConcreteCategory.congr_hom (φ.comm r (r+1) i rfl hr) x).symm
  calc
    _ = finrank F (LinearMap.range (b.hom.comp h.hom)) := by
      rw [← hcomm,shatter_range_comp_surjective _ _ ha]
    _ ≤ finrank F (LinearMap.range h.hom) := shatter_rank_comp_le_right _ _
    _ ≤ _ := shatter_rank_homologyMap_le _ _

/-- A later page cannot increase the rank compared with the starting page. -/
theorem shatter_rank_spectral_le (φ : E ⟶ E') (r : ℤ) (hr : r₀ ≤ r) (i : ι)
    (hfinite : ∀ s (hs : r₀ ≤ s), Module.Finite F ((E.page s hs).X i))
    (k : ℕ) :
    finrank F (LinearMap.range ((φ.hom (r+k) (by omega)).f i).hom) ≤
      finrank F (LinearMap.range ((φ.hom r hr).f i).hom) := by
  let rankAt (s : ℤ) := if hs : r₀ ≤ s then
    finrank F (LinearMap.range ((φ.hom s hs).f i).hom) else 0
  have hstep (s : ℤ) (hs : r₀ ≤ s) : rankAt (s+1) ≤ rankAt s := by
    let := hfinite s hs
    have hs' : r₀ ≤ s+1 := by omega
    simpa [rankAt,hs,hs'] using (shatter_rank_spectral_succ_le φ s hs i)
  have hh : rankAt (r+k) ≤ rankAt r := by
    induction k with
    | zero => simp only [Int.natCast_zero,add_zero,le_refl]
    | succ k ih =>
      rw [Int.natCast_succ,← add_assoc]
      exact (hstep (r+k) (by omega)).trans ih
  have hrk : r₀ ≤ r+k := by omega
  simpa [rankAt,hr,hrk] using hh

/-- The quotient from one page to the next at a position with zero
outgoing differential. -/
def shatterPageQuotient (E : SpectralSequence (ModuleCat.{v} F) c r₀)
    (r : ℤ) (hr : r₀ ≤ r) (i : ι)
    (hz : (E.page r hr).d i ((c r).next i) = 0) :
    (E.page r hr).X i →ₗ[F] (E.page (r+1) (by omega)).X i :=
  ((E.iso r (r+1) i rfl hr).hom.hom).comp
    (((E.page r hr).homologyπ i).hom.comp
      (((E.page r hr).iCyclesIso i ((c r).next i) rfl hz).inv.hom))

/-- That quotient is surjective. -/
theorem shatterPageQuotient_surjective
    (E : SpectralSequence (ModuleCat.{v} F) c r₀) (r : ℤ) (hr : r₀ ≤ r) (i : ι)
    (hz : (E.page r hr).d i ((c r).next i) = 0) :
    Function.Surjective (shatterPageQuotient E r hr i hz) := by
  let K := E.page r hr
  let a := (K.iCyclesIso i ((c r).next i) rfl hz).inv
  let b := K.homologyπ i
  let g := (E.iso r (r+1) i rfl hr).hom
  have ha : Function.Surjective a.hom := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hb : Function.Surjective b.hom := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hg : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective _).mp inferInstance
  exact hg.comp (hb.comp ha)

/-- The quotient kills exactly the image of the incoming differential. -/
theorem shatter_ker_pageQuotient
    (E : SpectralSequence (ModuleCat.{v} F) c r₀) (r : ℤ) (hr : r₀ ≤ r) (i : ι)
    (hz : (E.page r hr).d i ((c r).next i) = 0) :
    LinearMap.ker (shatterPageQuotient E r hr i hz) =
      LinearMap.range ((E.page r hr).d ((c r).prev i) i).hom := by
  let K := E.page r hr
  let a := K.iCyclesIso i ((c r).next i) rfl hz
  let b := E.iso r (r+1) i rfl hr
  let S := ShortComplex.mk (K.toCycles ((c r).prev i) i) (K.homologyπ i)
    (K.toCycles_comp_homologyπ _ _)
  have hS : S.Exact := S.exact_of_g_is_cokernel (K.homologyIsCokernel _ _ rfl)
  have hker := S.moduleCat_exact_iff_range_eq_ker.mp hS
  change LinearMap.range (K.toCycles ((c r).prev i) i).hom = LinearMap.ker (K.homologyπ i).hom at hker
  have hb : Function.Injective b.hom.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hai (x : K.X i) : a.hom.hom (a.inv.hom x) = x :=
    ConcreteCategory.congr_hom a.inv_hom_id x
  have hia (x : K.cycles i) : a.inv.hom (a.hom.hom x) = x :=
    ConcreteCategory.congr_hom a.hom_inv_id x
  have hda (x : K.X ((c r).prev i)) :
      a.hom.hom ((K.toCycles ((c r).prev i) i).hom x) = (K.d ((c r).prev i) i).hom x :=
    ConcreteCategory.congr_hom (K.toCycles_i _ _) x
  ext x
  change b.hom.hom ((K.homologyπ i).hom (a.inv.hom x)) = 0 ↔ _
  have he : b.hom.hom ((K.homologyπ i).hom (a.inv.hom x)) = 0 ↔
      (K.homologyπ i).hom (a.inv.hom x) = 0 :=
    ⟨fun h => hb (h.trans b.hom.hom.map_zero.symm),fun h => h ▸ b.hom.hom.map_zero⟩
  rw [he,← LinearMap.mem_ker,← hker]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,(hda y).symm.trans (congrArg a.hom.hom hy |>.trans (hai x))⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,(hia _).symm.trans (congrArg a.inv.hom ((hda y).trans hy))⟩

/-- The zero-outgoing page quotients are natural for spectral-sequence maps. -/
theorem shatterPageQuotient_natural (φ : E ⟶ E') (r : ℤ) (hr : r₀ ≤ r) (i : ι)
    (hz : (E.page r hr).d i ((c r).next i) = 0)
    (hz' : (E'.page r hr).d i ((c r).next i) = 0) :
    (shatterPageQuotient E' r hr i hz').comp ((φ.hom r hr).f i).hom =
      ((φ.hom (r+1) (by omega)).f i).hom.comp (shatterPageQuotient E r hr i hz) := by
  let K := E.page r hr
  let L := E'.page r hr
  let f := φ.hom r hr
  let a := K.iCyclesIso i ((c r).next i) rfl hz
  let a' := L.iCyclesIso i ((c r).next i) rfl hz'
  have ha (x : K.X i) : a.hom.hom (a.inv.hom x) = x :=
    ConcreteCategory.congr_hom a.inv_hom_id x
  have ha' (x : L.X i) : a'.hom.hom (a'.inv.hom x) = x :=
    ConcreteCategory.congr_hom a'.inv_hom_id x
  have ha'inj : Function.Injective a'.hom.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hcycles (x : K.X i) :
      a'.inv.hom ((f.f i).hom x) = (cyclesMap f i).hom (a.inv.hom x) := by
    apply ha'inj
    rw [ha']
    have hh := ConcreteCategory.congr_hom (cyclesMap_i f i) (a.inv.hom x)
    change a'.hom.hom ((cyclesMap f i).hom (a.inv.hom x)) =
      (f.f i).hom (a.hom.hom (a.inv.hom x)) at hh
    rw [hh,ha]
  ext x
  change (E'.iso r (r+1) i rfl hr).hom.hom ((L.homologyπ i).hom (a'.inv.hom ((f.f i).hom x))) =
    ((φ.hom (r+1) (by omega)).f i).hom ((E.iso r (r+1) i rfl hr).hom.hom
      ((K.homologyπ i).hom (a.inv.hom x)))
  rw [hcycles]
  have hh := ConcreteCategory.congr_hom (homologyπ_naturality f i) (a.inv.hom x)
  change (homologyMap f i).hom ((K.homologyπ i).hom (a.inv.hom x)) =
    (L.homologyπ i).hom ((cyclesMap f i).hom (a.inv.hom x)) at hh
  rw [← hh]
  exact ConcreteCategory.congr_hom (φ.comm r (r+1) i rfl hr) _

/-- Rank of leakage into the next bottom-column quotient is controlled by
the incoming page map. Here the image of the source incoming
differential is mapped by the morphism at the distinguished position. -/
theorem shatter_rank_incoming_image_le (φ : E ⟶ E') (r : ℤ) (hr : r₀ ≤ r) (i : ι)
    [Module.Finite F ((E.page r hr).X ((c r).prev i))] :
    finrank F (LinearMap.range (((φ.hom r hr).f i).hom.comp
      ((E.page r hr).d ((c r).prev i) i).hom)) ≤
      finrank F (LinearMap.range ((φ.hom r hr).f ((c r).prev i)).hom) := by
  have hh : ((φ.hom r hr).f i).hom.comp ((E.page r hr).d ((c r).prev i) i).hom =
      ((E'.page r hr).d ((c r).prev i) i).hom.comp ((φ.hom r hr).f ((c r).prev i)).hom := by
    ext x
    exact (ConcreteCategory.congr_hom ((φ.hom r hr).comm ((c r).prev i) i) x).symm
  rw [hh]
  exact shatter_rank_comp_le_right _ _

end SpectralPages

end TopComb.AlgebraicHelly
