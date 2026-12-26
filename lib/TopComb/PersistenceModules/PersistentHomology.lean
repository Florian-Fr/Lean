module

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import TopComb.Persistence.GeometricComplexes
public import TopComb.PersistenceModules.CriticalValues
public import TopComb.PersistenceModules.Isometry

import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic

/-!
# Barcodes of filtered finite simplicial complexes and their stability

Let `k` be a field and let `K : P → PreAbstractSimplicialComplex X` be a filtered simplicial complex
with finitely many faces at every scale. Its persistent homology with coefficients in `k`
(`homologyModule`, a case of `TopComb.Persistence.persistentHomology`) is a pointwise
finite-dimensional persistence module (`isPointwiseFinite_homologyModule`), so it has a barcode,
`homologyBarcode`.

* **Filtrations by weights.** Let `K` be a finite simplicial complex and `w` a function of its faces
  that does not decrease from a face to a larger one. The barcode of the sublevel filtration
  `a ↦ {σ ∈ K | w σ ≤ a}` is finite, and its bars are half-open intervals whose end points are
  values of `w` (`hasCriticalValues_weightSublevel`, `homologyBarcode_weightSublevel`). If two
  functions differ by at most `δ`, then the bottleneck distance of the barcodes is at most `δ`
  (`bottleneckDist_weightSublevel_le`).
* **Vietoris–Rips and Čech filtrations.** The bottleneck distance of the barcodes of the Rips
  filtrations of two finite metric spaces is at most twice their Gromov–Hausdorff distance
  (`bottleneckDist_rips_le`), and the same holds for the intrinsic Čech filtrations
  (`bottleneckDist_cech_le`). For finite subsets of a metric space, the barcodes of the ambient Čech
  filtrations differ by at most the Hausdorff distance (`bottleneckDist_ambientCech_le`).
* **Sublevel sets of functions on a space.** For two functions on a topological space that differ by
  at most `δ` and have sublevel sets with finite-dimensional homology, the bottleneck distance of
  the barcodes is at most `δ` (`bottleneckDist_sublevel_le`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Set PaperLib.CategoryTheory TopComb.Persistence AlgebraicTopology
open Metric (IsCorrespondence)
open scoped Classical NNReal ENNReal

universe u

namespace TopComb.PersistenceModules

variable (k : Type u) [Field k] {X Y : Type u}

section Barcode

variable {P : Type*} [LinearOrder P] (K : P → PreAbstractSimplicialComplex X) (hK : Monotone K)
  (i : ℕ)

/-- The persistent homology of a filtered simplicial complex with coefficients in a field `k`, as a
persistence module over `k`. -/
abbrev homologyModule : P ⥤ ModuleCat.{u} k :=
  persistentHomology K hK (ModuleCat.{u} k) (ModuleCat.of k k) i

variable {K} in
/-- The persistent homology of a filtered simplicial complex with finitely many faces at every scale
is pointwise finite-dimensional. -/
theorem isPointwiseFinite_homologyModule (hfin : ∀ p, (K p).faces.Finite) :
    IsPointwiseFinite (homologyModule k K hK i) := by
  intro p
  have : Finite (TauCeti.SetLike.Face (onVertices (K p))) := by
    have := (hfin p).to_subtype
    refine Finite.of_injective (β := (K p).faces)
      (fun σ ↦ ⟨σ.1.image Subtype.val, mem_onVertices.1 σ.2⟩) fun σ τ h ↦ Subtype.ext ?_
    exact Finset.image_injective Subtype.val_injective (congrArg Subtype.val h)
  exact TauCeti.finite_singularHomology_of_finiteCWType
    (AbstractSimplicialComplex.Realization (onVertices (K p))) (ModuleCat.of k k) i

/-- The barcode of a filtered simplicial complex in degree `i`. -/
abbrev homologyBarcode : BarIndex (homologyModule k K hK i) → Set P :=
  barcode (homologyModule k K hK i)

end Barcode

section Weights

variable {K : PreAbstractSimplicialComplex X}

/-- The inclusion of a complex into an equal complex induces an isomorphism of realizations. -/
theorem isIso_realizationHom_id {K L : PreAbstractSimplicialComplex X} (h : K = L)
    (hKL : ∀ σ ∈ K, σ.image id ∈ L) : IsIso (realizationHom id hKL) := by
  subst h
  rw [realizationHom_id]
  infer_instance

/-- The homology of the realization of a complex without faces vanishes. -/
theorem subsingleton_homology_of_forall_notMem {K : PreAbstractSimplicialComplex X}
    (hK : ∀ σ, σ ∉ K) (i : ℕ) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj
      (TopCat.of (AbstractSimplicialComplex.Realization (onVertices K)))) := by
  have : IsEmpty (TopCat.of (AbstractSimplicialComplex.Realization (onVertices K))) :=
    ⟨fun x ↦ hK _ (mem_onVertices.1 (AbstractSimplicialComplex.support_mem _ x))⟩
  exact ModuleCat.subsingleton_of_isZero
    ((HomologicalComplex.homologyFunctor _ _ i).map_isZero
      ((TopCat.toSSet.obj _).isZero_chainComplex (ModuleCat.of k k)))

/-- The filtration of a finite simplicial complex by the sublevels of a weight function has the
values of the function as critical values. -/
theorem hasCriticalValues_weightSublevel {P : Type*} [LinearOrder P] (hK : K.faces.Finite)
    {w : Finset X → P} (hw : K.IsFaceMonotone w) (i : ℕ) :
    HasCriticalValues (homologyModule k (K.weightSublevel hw)
      (fun _ _ ↦ K.weightSublevel_mono hw) i) (hK.toFinset.image w) where
  eq_zero {t} ht x := by
    have := subsingleton_homology_of_forall_notMem k (K := K.weightSublevel hw t)
      (fun σ hσ ↦ (ht (w σ) (Finset.mem_image_of_mem w (hK.mem_toFinset.2 hσ.1))).not_ge hσ.2) i
    exact this.elim x 0
  bijective {s t} h hC := by
    have heq : K.weightSublevel hw s = K.weightSublevel hw t := by
      refine le_antisymm (K.weightSublevel_mono hw h) fun σ hσ ↦ ⟨hσ.1, ?_⟩
      by_contra hs
      exact hC (w σ) (Finset.mem_image_of_mem w (hK.mem_toFinset.2 hσ.1)) ⟨not_le.1 hs, hσ.2⟩
    have h1 : IsIso ((filteredRealization (K.weightSublevel hw)
        (fun _ _ ↦ K.weightSublevel_mono hw)).map (homOfLE h)) :=
      isIso_realizationHom_id heq _
    have h2 : IsIso ((homologyModule k (K.weightSublevel hw)
        (fun _ _ ↦ K.weightSublevel_mono hw) i).map (homOfLE h)) :=
      Functor.map_isIso ((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)) _
    exact ConcreteCategory.bijective_of_isIso (C := ModuleCat k)
      ((homologyModule k (K.weightSublevel hw)
        (fun _ _ ↦ K.weightSublevel_mono hw) i).map (homOfLE h))

/-- **The barcode of a filtered finite simplicial complex.** The barcode is finite, and every bar is
a half-open interval `[b, d)` or `[b, ∞)` whose end points are weights of simplices. -/
theorem homologyBarcode_weightSublevel {P : Type*} [LinearOrder P] (hK : K.faces.Finite)
    {w : Finset X → P} (hw : K.IsFaceMonotone w) (i : ℕ) :
    Finite (BarIndex (homologyModule k (K.weightSublevel hw)
      (fun _ _ ↦ K.weightSublevel_mono hw) i)) ∧
    ∀ a, ∃ σ ∈ K, homologyBarcode k _ (fun _ _ ↦ K.weightSublevel_mono hw) i a = Ici (w σ) ∨
      ∃ τ ∈ K, w σ < w τ ∧
        homologyBarcode k _ (fun _ _ ↦ K.weightSublevel_mono hw) i a = Ico (w σ) (w τ) := by
  have := isPointwiseFinite_homologyModule k (fun _ _ ↦ K.weightSublevel_mono hw) i
    (K.finite_faces_weightSublevel hK hw)
  have hV := hasCriticalValues_weightSublevel k hK hw i
  refine ⟨hV.finite_barIndex, fun a ↦ ?_⟩
  obtain ⟨b, hb, h⟩ := hV.eq_Ico_or_eq_Ici (intervalDecomposition _) a (barcode_nonempty _ a)
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hb
  refine ⟨σ, hK.mem_toFinset.1 hσ, h.imp id ?_⟩
  rintro ⟨d, hd, h⟩
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hd
  exact ⟨τ, hK.mem_toFinset.1 hτ, h⟩

/-- If two weight functions on a simplicial complex differ by at most `δ`, then the persistent
homology modules of their sublevel filtrations are `δ`-interleaved. -/
def weightSublevelInterleaving {w w' : Finset X → ℝ} (hw : K.IsFaceMonotone w)
    (hw' : K.IsFaceMonotone w') {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ σ ∈ K, |w σ - w' σ| ≤ δ) (i : ℕ) :
    Interleaving (homologyModule k _ (fun _ _ ↦ K.weightSublevel_mono hw) i)
      (homologyModule k _ (fun _ _ ↦ K.weightSublevel_mono hw') i) hδ :=
  have aux {w w' : Finset X → ℝ} (hw : K.IsFaceMonotone w) (hw' : K.IsFaceMonotone w')
      (h : ∀ σ ∈ K, w' σ ≤ w σ + δ) {S : Set (X × X)} (hS : ∀ q ∈ S, q.1 = q.2) :
      IsShiftSimplicial S (K.weightSublevel hw) (K.weightSublevel hw') δ := by
    intro a σ hσ τ hτ hy
    have hsub : τ ⊆ σ := fun y hyτ ↦ by
      obtain ⟨x, hx, hxy⟩ := hy y hyτ
      obtain rfl : x = y := hS _ hxy
      exact hx
    exact ⟨((K.isRelLowerSet_faces hσ.1).2 hsub hτ),
      (hw' hσ.1 hτ hsub).trans ((h σ hσ.1).trans (add_le_add_left hσ.2 δ))⟩
  interleavingOfCorrespondence _ _ (ModuleCat.{u} k) (ModuleCat.of k k) i
    (S := {q : X × X | q.1 = q.2}) ⟨fun x ↦ ⟨x, rfl⟩, fun x ↦ ⟨x, rfl⟩⟩ hδ
    (aux hw hw' (fun σ hσ ↦ by linarith [(abs_le.1 (h σ hσ)).1]) fun _ hq ↦ hq)
    (aux hw' hw (fun σ hσ ↦ by linarith [(abs_le.1 (h σ hσ)).2]) fun _ hq ↦ Eq.symm hq)

/-- **Stability of the barcodes of a filtered finite simplicial complex.** If two weight functions
on a finite simplicial complex differ by at most `δ`, then the bottleneck distance of the barcodes
of their sublevel filtrations is at most `δ`. After D. Cohen-Steiner, H. Edelsbrunner and J. Harer,
*Stability of persistence diagrams* (2007). -/
theorem bottleneckDist_weightSublevel_le (hK : K.faces.Finite) {w w' : Finset X → ℝ}
    (hw : K.IsFaceMonotone w) (hw' : K.IsFaceMonotone w') {δ : ℝ≥0}
    (h : ∀ σ ∈ K, |w σ - w' σ| ≤ δ) (i : ℕ) :
    bottleneckDist (homologyBarcode k _ (fun _ _ ↦ K.weightSublevel_mono hw) i)
      (homologyBarcode k _ (fun _ _ ↦ K.weightSublevel_mono hw') i) ≤ δ := by
  have := isPointwiseFinite_homologyModule k (fun _ _ ↦ K.weightSublevel_mono hw) i
    (K.finite_faces_weightSublevel hK hw)
  have := isPointwiseFinite_homologyModule k (fun _ _ ↦ K.weightSublevel_mono hw') i
    (K.finite_faces_weightSublevel hK hw')
  exact bottleneckDist_le_of_interleaving (weightSublevelInterleaving k hw hw' δ.2 h i)
    (intervalDecomposition _) (intervalDecomposition _)

end Weights

section Metric

variable [PseudoMetricSpace X] [PseudoMetricSpace Y] [Finite X] [Finite Y] (i : ℕ)

omit [PseudoMetricSpace X] in
private theorem finite_faces (K : PreAbstractSimplicialComplex X) : K.faces.Finite := Set.toFinite _

omit [Finite X] [Finite Y] in
/-- A bound by the distortions of all correspondences is a bound by twice the Gromov–Hausdorff
distance. -/
theorem le_two_mul_correspondenceEGHDist {r : ℝ≥0∞}
    (h : ∀ (S : Set (X × Y)) (δ : ℝ≥0), IsCorrespondence S →
      (∀ p ∈ S, ∀ q ∈ S, |dist p.1 q.1 - dist p.2 q.2| ≤ δ) → r ≤ δ) :
    r ≤ 2 * Metric.correspondenceEGHDist X Y := by
  rw [Metric.correspondenceEGHDist_def, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  refine le_iInf₂ fun S hS ↦ ?_
  by_cases htop : Metric.edistortion S = ⊤
  · exact htop ▸ le_top
  rw [← Metric.ofReal_distortion htop]
  exact h S ⟨_, Metric.distortion_nonneg S⟩ hS (fun p hp q hq ↦
    Metric.abs_dist_sub_le_distortion htop hp hq) |>.trans_eq (ENNReal.ofReal_eq_coe_nnreal _).symm

/-- **Gromov–Hausdorff stability of Vietoris–Rips barcodes.** The bottleneck distance of the
barcodes of the Vietoris–Rips filtrations of two finite metric spaces is at most twice their
Gromov–Hausdorff distance. F. Chazal, D. Cohen-Steiner, L. J. Guibas, F. Mémoli and S. Y. Oudot,
*Gromov–Hausdorff stable signatures for shapes using persistence* (2009); F. Chazal, V. de Silva and
S. Oudot, arXiv:1207.3885. -/
theorem bottleneckDist_rips_le :
    bottleneckDist (homologyBarcode k _ (monotone_ripsComplex (dist : X → X → ℝ)) i)
      (homologyBarcode k _ (monotone_ripsComplex (dist : Y → Y → ℝ)) i) ≤
        2 * Metric.correspondenceEGHDist X Y := by
  have := isPointwiseFinite_homologyModule k (monotone_ripsComplex (dist : X → X → ℝ)) i
    fun _ ↦ finite_faces _
  have := isPointwiseFinite_homologyModule k (monotone_ripsComplex (dist : Y → Y → ℝ)) i
    fun _ ↦ finite_faces _
  exact le_two_mul_correspondenceEGHDist fun S δ hS h ↦ bottleneckDist_le_of_interleaving
    (ripsInterleaving (ModuleCat.{u} k) (ModuleCat.of k k) i hS δ.2 h)
    (intervalDecomposition _) (intervalDecomposition _)

/-- **Gromov–Hausdorff stability of Čech barcodes.** The bottleneck distance of the barcodes of the
intrinsic Čech filtrations of two finite metric spaces is at most twice their Gromov–Hausdorff
distance. After F. Chazal, V. de Silva and S. Oudot, arXiv:1207.3885. -/
theorem bottleneckDist_cech_le :
    bottleneckDist (homologyBarcode k _ (monotone_dowkerComplex (dist : X → X → ℝ)) i)
      (homologyBarcode k _ (monotone_dowkerComplex (dist : Y → Y → ℝ)) i) ≤
        2 * Metric.correspondenceEGHDist X Y := by
  have := isPointwiseFinite_homologyModule k (monotone_dowkerComplex (dist : X → X → ℝ)) i
    fun _ ↦ finite_faces _
  have := isPointwiseFinite_homologyModule k (monotone_dowkerComplex (dist : Y → Y → ℝ)) i
    fun _ ↦ finite_faces _
  exact le_two_mul_correspondenceEGHDist fun S δ hS h ↦ bottleneckDist_le_of_interleaving
    (dowkerInterleaving (ModuleCat.{u} k) (ModuleCat.of k k) i hS hS δ.2 h)
    (intervalDecomposition _) (intervalDecomposition _)

omit [PseudoMetricSpace Y] [Finite X] [Finite Y] in
/-- **Hausdorff stability of ambient Čech barcodes.** For two finite subsets `L`, `L'` of a metric
space and a set `W` of centers, the bottleneck distance of the barcodes of the ambient Čech
filtrations is at most the Hausdorff distance of `L` and `L'`. -/
theorem bottleneckDist_ambientCech_le {L L' : Set X} (W : Set X) (hL : L.Finite)
    (hL' : L'.Finite) :
    bottleneckDist
      (homologyBarcode k (ambientCechComplex L W) (monotone_dowkerComplex _) i)
      (homologyBarcode k (ambientCechComplex L' W) (monotone_dowkerComplex _) i) ≤
        Metric.hausdorffEDist L L' := by
  have := hL.to_subtype
  have := hL'.to_subtype
  have := isPointwiseFinite_homologyModule k
    (monotone_dowkerComplex fun (l : L) (w : W) ↦ dist (l : X) w) i fun _ ↦ finite_faces _
  have := isPointwiseFinite_homologyModule k
    (monotone_dowkerComplex fun (l : L') (w : W) ↦ dist (l : X) w) i fun _ ↦ finite_faces _
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨δ, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  obtain ⟨F⟩ := nonempty_interleaving_ambientCech (ModuleCat.{u} k) (ModuleCat.of k k) i W δ.2
    (by rwa [← ENNReal.ofReal_coe_nnreal] at h1)
  exact (bottleneckDist_le_of_interleaving F (intervalDecomposition _)
    (intervalDecomposition _)).trans_lt h2

end Metric

section Sublevel

variable {Z : Type u} [TopologicalSpace Z]

/-- The filtration of a topological space by the sublevel sets of a real-valued function. -/
def sublevelFiltration (f : Z → ℝ) : ℝ ⥤ TopCat.{u} where
  obj a := TopCat.of {z | f z ≤ a}
  map h := TopCat.ofHom ⟨fun z ↦ ⟨z.1, z.2.trans (leOfHom h)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The sublevel set filtrations of two functions that differ by at most `δ` are
`δ`-interleaved. -/
def sublevelInterleaving {f g : Z → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ z, |f z - g z| ≤ δ) :
    Interleaving (sublevelFiltration f) (sublevelFiltration g) hδ where
  φ a := TopCat.ofHom ⟨fun z ↦ ⟨z.1, show g z.1 ≤ a + δ by
    linarith [(abs_le.1 (h z.1)).1, show f z.1 ≤ a from z.2]⟩,
    continuous_subtype_val.subtype_mk _⟩
  ψ a := TopCat.ofHom ⟨fun z ↦ ⟨z.1, show f z.1 ≤ a + δ by
    linarith [(abs_le.1 (h z.1)).2, show g z.1 ≤ a from z.2]⟩,
    continuous_subtype_val.subtype_mk _⟩
  naturality_φ _ := rfl
  naturality_ψ _ := rfl
  φ_ψ _ := rfl
  ψ_φ _ := rfl

/-- The persistent homology of the sublevel sets of a function, with coefficients in a field. -/
abbrev sublevelHomology (f : Z → ℝ) (i : ℕ) : ℝ ⥤ ModuleCat.{u} k :=
  sublevelFiltration f ⋙ (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)

/-- **Stability of persistence diagrams.** Let `f` and `g` be real-valued functions on a topological
space whose sublevel sets have finite-dimensional homology in degree `i`. If `|f - g| ≤ δ`, then the
bottleneck distance of the barcodes of their sublevel set filtrations is at most `δ`. After
D. Cohen-Steiner, H. Edelsbrunner and J. Harer, *Stability of persistence diagrams* (2007). -/
theorem bottleneckDist_sublevel_le {f g : Z → ℝ} (i : ℕ)
    [IsPointwiseFinite (sublevelHomology k f i)] [IsPointwiseFinite (sublevelHomology k g i)]
    {δ : ℝ≥0} (h : ∀ z, |f z - g z| ≤ δ) :
    bottleneckDist (barcode (sublevelHomology k f i)) (barcode (sublevelHomology k g i)) ≤ δ :=
  bottleneckDist_le_of_interleaving ((sublevelInterleaving δ.2 h).whiskerRight _)
    (intervalDecomposition _) (intervalDecomposition _)

end Sublevel

end TopComb.PersistenceModules
