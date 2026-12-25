module

public import MetricReconstruction.Stability
public import MetricReconstruction.PersistenceTameDiagram
public import TopComb.MetricThickening.Complex
public import Mathlib.LinearAlgebra.Dimension.Constructions

import PaperLib.Topology.MetricSpace.Correspondence
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.AlgebraicTopology.Singular.CompactSupport

@[expose] public section

/-!
# The homology of open Vietoris–Rips complexes of totally bounded spaces

* `isQTame_vietorisRipsLe_realization`: the persistent homology of the closed Vietoris–Rips
  filtration of a totally bounded metric space is q-tame.
* `rank_homology_vietorisRipsLt_le_aleph0`: for a totally bounded metric space `X` and `a > 0`, the
  homology groups of the Vietoris–Rips complex of the finite subsets of diameter less than `a` have
  countable dimension.

These are results of Sections 5.1 and 5.2 of F. Chazal, V. de Silva, S. Oudot, *Persistence
stability for geometric complexes*, Geom. Dedicata 173 (2014), 193–214, arXiv:1207.3885. -/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory TopComb AlgebraicTopology Metric Set
open AbstractSimplicialComplex
open scoped NNReal ENNReal

namespace MetricReconstruction

universe u

section Tame

variable {X : Type u} [MetricSpace X] (k : Type u) [Field k] (i : ℕ)

private theorem finite_ripsPersistence (Z : Type u) [MetricSpace Z] [Finite Z] (r : ℝ≥0) :
    Module.Finite k ((realizationFunctor _ (monotone_vietorisRipsLeFiltration Z) ⋙
      (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj r) := by
  let K := vietorisRipsLeFiltration Z r
  have : Finite (TauCeti.SetLike.Face K) := Finite.of_injective Subtype.val Subtype.val_injective
  exact TauCeti.finite_singularHomology_of_finiteCWType
    (AbstractSimplicialComplex.Realization K) (ModuleCat.of k k) i

/-- A structure map of a module that is `δ`-interleaved with a module of finite-dimensional vector
spaces has finite rank, if it raises the scale by at least `2δ`. -/
theorem finite_range_of_interleaving {k : Type u} [Field k] {V W : ℝ≥0 ⥤ ModuleCat.{u} k} {δ : ℝ≥0}
    (I : Interleaving V W (zero_le : 0 ≤ δ)) (hW : ∀ r, Module.Finite k (W.obj r)) {r s : ℝ≥0}
    (hrs : r ≤ s) (hcut : r + δ + δ ≤ s) : Module.Finite k (V.map (homOfLE hrs)).hom.range := by
  let g : W.obj (r + δ) ⟶ V.obj s := I.ψ (r + δ) ≫ V.map (homOfLE hcut)
  have he : V.map (homOfLE hrs) = I.φ r ≫ g := by
    dsimp only [g]
    rw [← Category.assoc, I.φ_ψ, ← V.map_comp]
    rfl
  have := hW (r + δ)
  have : Module.Finite k g.hom.range := Module.Finite.range _
  rw [he, ModuleCat.hom_comp]
  have hle := LinearMap.range_comp_le_range (I.φ r).hom g.hom
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- **Tameness of Vietoris–Rips filtrations** (Proposition 5.1 of arXiv:1207.3885): the persistent
homology of the realizations of the Vietoris–Rips complexes of a totally bounded metric space is
q-tame. -/
theorem isQTame_vietorisRipsLe_realization (hX : TotallyBounded (univ : Set X)) :
    IsQTamePersistenceModule (realizationFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
      (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)) := by
  intro r s hrs
  let ε : ℝ≥0 := (s - r) / 8
  let δ : ℝ≥0 := ε + ε + ε
  have hε : 0 < ε := div_pos (tsub_pos_of_lt hrs) (by norm_num)
  have hcut : r + δ + δ ≤ s := by
    apply NNReal.coe_le_coe.mp
    change (r : ℝ) + (δ : ℝ) + (δ : ℝ) ≤ (s : ℝ)
    dsimp [δ, ε]
    push_cast [NNReal.coe_sub hrs.le]
    linarith [show (r : ℝ) ≤ s from NNReal.coe_le_coe.mpr hrs.le]
  obtain ⟨A, hA, hcover⟩ := Metric.totallyBounded_iff.mp hX ε (NNReal.coe_pos.mpr hε)
  let Z := ↥A
  have : Finite Z := hA.to_subtype
  have hcover' : IsCover ε (univ : Set X) A := by
    apply IsCover.of_subset_iUnion_closedBall
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨haA, hxa⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨haA, (mem_ball.mp hxa).le⟩⟩
  have hnet : correspondenceEGHDist X Z ≤ ε := by
    rw [correspondenceEGHDist_comm]
    exact hcover'.correspondenceEGHDist_subtype_le
  have hlt : 2 * correspondenceEGHDist X Z < (δ : ℝ≥0∞) := by
    refine lt_of_le_of_lt (mul_le_mul_right hnet 2) ?_
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ENNReal.coe_lt_coe, two_mul]
    exact lt_add_of_pos_right _ hε
  obtain ⟨I⟩ := vietorisRipsLe_interleaving_of_correspondenceEGHDist_lt hlt (ModuleCat.{u} k)
    (ModuleCat.of k k) i
  exact finite_range_of_interleaving I (finite_ripsPersistence k i Z) hrs.le hcut

end Tame

section Union

variable {ι : Type u}

/-- Every homology class of the realization of an increasing union of subcomplexes comes from one of
the subcomplexes. -/
theorem exists_homologyMap_eq_of_iUnion {K : ℕ → AbstractSimplicialComplex ι} (hK : Monotone K)
    {L : AbstractSimplicialComplex ι} (hKL : ∀ n, K n ≤ L) (hL : ∀ σ ∈ L, ∃ n, σ ∈ K n)
    {k : Type u} [Ring k] (i : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj
      (TopCat.of (Realization L))) :
    ∃ n, x ∈ (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).map
      (TopCat.ofHom ⟨realizationMap (hKL n), continuous_realizationMap _⟩)).hom.range := by
  let H := (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)
  obtain ⟨S, hS, y, rfl⟩ := TauCeti.exists_isCompact_singularHomologyMap_subtypeVal_eq _ _ x
  have hfin := finite_image_support_of_isCompact hS
  have hface (z : Realization L) : z.1.support ∈ L := support_mem L z
  have hn : ∃ n, ∀ σ ∈ (fun z : Realization L ↦ z.1.support) '' S, σ ∈ K n := by
    have h1 (σ : Finset ι) : ∃ n, σ ∈ (fun z : Realization L ↦ z.1.support) '' S → σ ∈ K n := by
      by_cases h : σ ∈ (fun z : Realization L ↦ z.1.support) '' S
      · obtain ⟨z, -, rfl⟩ := h
        obtain ⟨n, hn⟩ := hL _ (hface z)
        exact ⟨n, fun _ ↦ hn⟩
      · exact ⟨0, fun h' ↦ (h h').elim⟩
    choose f hf using h1
    refine ⟨hfin.toFinset.sup f, fun σ hσ ↦ hK (Finset.le_sup (hfin.mem_toFinset.2 hσ)) (hf σ hσ)⟩
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, ?_⟩
  have hmem (z : S) : ∃ w : Realization (K n), realizationMap (hKL n) w = z := by
    refine ⟨⟨z.1.1, mem_realization_iff.2 ⟨z.1.1.support, hn _ ⟨z, z.2, rfl⟩, ?_⟩⟩, Subtype.ext ?_⟩
    · have h := mem_convexHull_carrier L z.1
      rwa [carrier_val] at h
    · rw [realizationMap_val]
  choose g hg using hmem
  have hcont : Continuous g := by
    rw [(isClosedEmbedding_realizationMap (hKL n)).isEmbedding.isInducing.continuous_iff]
    exact continuous_subtype_val.congr fun z ↦ (hg z).symm
  refine ⟨H.map (TopCat.ofHom ⟨g, hcont⟩) y, ?_⟩
  change (H.map (TopCat.ofHom ⟨g, hcont⟩) ≫ H.map (TopCat.ofHom _)) y = _
  rw [← H.map_comp]
  have : TopCat.ofHom ⟨g, hcont⟩ ≫
        TopCat.ofHom ⟨realizationMap (hKL n), continuous_realizationMap _⟩ =
      TopCat.ofHom (ContinuousMap.subtypeVal S) := by
    ext z : 1
    exact hg z
  rw [this]

/-- A vector space that is the union of the images of countably many linear maps of finite rank has
countable dimension. -/
theorem rank_le_aleph0_of_iUnion_range {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (W : ℕ → Submodule k V) (hW : ∀ n, Module.Finite k (W n)) (h : ∀ x, ∃ n, x ∈ W n) :
    Module.rank k V ≤ Cardinal.aleph0 := by
  choose s hs using fun n ↦ Submodule.fg_iff_finiteDimensional _ |>.2 (hW n)
  have htop : Submodule.span k (⋃ n, (s n : Set V)) = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨n, hn⟩ := h x
    rw [← hs n] at hn
    exact Submodule.span_mono (subset_iUnion (fun n ↦ (s n : Set V)) n) hn
  rw [← rank_top, ← htop]
  exact (rank_span_le _).trans
    (Cardinal.le_aleph0_iff_set_countable.2 (countable_iUnion fun n ↦ (s n).countable_toSet))

end Union

/-- **Countable dimension** (Proposition 5.10 of arXiv:1207.3885): for a totally bounded metric
space `X` and `a > 0`, every homology group of the Vietoris–Rips complex of the finite subsets of
`X` of diameter less than `a` has countable dimension. -/
theorem rank_homology_vietorisRipsLt_le_aleph0 {X : Type u} [MetricSpace X]
    (hX : TotallyBounded (univ : Set X)) {a : ℝ} (ha : 0 < a) (k : Type u) [Field k] (i : ℕ) :
    Module.rank k (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj
      (TopCat.of (Realization (vietorisRipsLtComplex X ha)))) ≤ Cardinal.aleph0 := by
  let H := (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)
  let r (n : ℕ) : ℝ≥0 := ⟨a * (1 - 1 / (n + 1)), mul_nonneg ha.le (by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
  have hr : StrictMono r := fun n m h ↦ by
    change a * (1 - 1 / ((n : ℝ) + 1)) < a * (1 - 1 / ((m : ℝ) + 1))
    gcongr
  have hra (n : ℕ) : (r n : ℝ) < a := by
    change a * (1 - 1 / ((n : ℝ) + 1)) < a
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    nlinarith
  let K (n : ℕ) := vietorisRipsLeFiltration X (r n)
  have hK : Monotone K := (monotone_vietorisRipsLeFiltration X).comp hr.monotone
  have hKL (n : ℕ) : K n ≤ vietorisRipsLtComplex X ha := fun σ hσ ↦
    ⟨hσ.1, fun x hx y hy ↦ (hσ.2 x hx y hy).trans_lt (hra n)⟩
  refine rank_le_aleph0_of_iUnion_range (fun n ↦ (H.map (TopCat.ofHom
    ⟨realizationMap (hKL n), continuous_realizationMap _⟩)).hom.range) (fun n ↦ ?_)
    (exists_homologyMap_eq_of_iUnion hK hKL (fun σ hσ ↦ ?_) i)
  · -- The map factors through a structure map of a q-tame module.
    have hq := isQTame_vietorisRipsLe_realization k i hX (hr n.lt_succ_self)
    let f : TopCat.of (Realization (K n)) ⟶ TopCat.of (Realization (K (n + 1))) :=
      (realizationFunctor _ (monotone_vietorisRipsLeFiltration X)).map
      (homOfLE (hr n.lt_succ_self).le)
    let g : TopCat.of (Realization (K (n + 1))) ⟶
        TopCat.of (Realization (vietorisRipsLtComplex X ha)) :=
      TopCat.ofHom ⟨realizationMap (hKL (n + 1)), continuous_realizationMap _⟩
    have he : (TopCat.ofHom ⟨realizationMap (hKL n), continuous_realizationMap _⟩ :
        TopCat.of (Realization (K n)) ⟶ TopCat.of (Realization (vietorisRipsLtComplex X ha))) =
        f ≫ g := by
      ext z : 1
      apply Subtype.ext
      change (realizationMap (hKL n) z).1 =
        (realizationMap (hKL (n + 1)) (realizationMap (hK n.le_succ) z)).1
      rw [realizationMap_val, realizationMap_val, realizationMap_val]
    rw [he, H.map_comp, ModuleCat.hom_comp, LinearMap.range_comp]
    have : Module.Finite k (H.map f).hom.range := hq
    exact Module.Finite.map _ _
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r n := by
      obtain ⟨b, hb, hb'⟩ : ∃ b < a, ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ b := by
        obtain ⟨p, hp, hmax⟩ := (σ ×ˢ σ).exists_max_image (fun p ↦ dist p.1 p.2)
          (hσ.1.product hσ.1)
        rw [Finset.mem_product] at hp
        exact ⟨_, hσ.2 _ hp.1 _ hp.2, fun x hx y hy ↦ hmax (x, y) (Finset.mk_mem_product hx hy)⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.2 hb) ha)
      refine ⟨n, fun x hx y hy ↦ (hb' x hx y hy).trans ?_⟩
      change b ≤ a * (1 - 1 / ((n : ℝ) + 1))
      rw [lt_div_iff₀ ha] at hn
      nlinarith
    exact ⟨n, hσ.1, hn⟩

end MetricReconstruction
