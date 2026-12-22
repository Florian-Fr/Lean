module

public import KushkuleyBalanov.Chapter3.GeneralPosition
public import TopComb.Index.EquivHopf.ManifoldBall
public import TopComb.TransformationGroups.CylinderData
import TopComb.Homotopy.Freudenthal.Product
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Chapter 3. General position on a cylinder

These results are ingredients of Lemma 3.8, which is not formalized as
printed: its conditions (i)–(vi) are not stated. For the free part of the
cylinder, first perturb on M × ℝ and then restrict to M × I. The dimension
estimate includes the case of equally dimensional source and target, when
general position gives finitely many zeros. Each subspace can have its own
closed test region. In particular, zeros can be made regular on the whole
cylinder while other subspaces are tested only outside a neighbourhood of the
prescribed data. The group acts trivially on the time coordinate.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace Module Metric unitInterval TauCeti TopComb
open TopComb.EquivHopf
open scoped Manifold ContDiff

namespace KushkuleyBalanov

variable {E M V : Type} {G ι : Type*} [Group G] [Finite G] [Finite ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [MetrizableSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (τ : G →* Equiv.Perm M) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
  (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
  (L : ι → Submodule ℝ V)

/-- Action on the cylinder, leaving the time coordinate fixed. -/
def cylinderPerm (τ : G →* Equiv.Perm M) (T : Type*) : G →* Equiv.Perm (M × T) where
  toFun g := Equiv.prodCongr (τ g) (Equiv.refl _)
  map_one' := by ext p <;> simp [Equiv.Perm.one_apply]
  map_mul' g h := by ext p <;> simp [Equiv.Perm.mul_apply]

/-- Inclusion of the closed cylinder in the infinite cylinder. -/
def cylinderIncl (M : Type*) : M × I → M × ℝ := Prod.map id Subtype.val

variable [CompactSpace M]

local instance cylinderChartedSpace : ChartedSpace (E × ℝ) (M × ℝ) := prodChartedSpace E M ℝ ℝ

include hτ hρ in
/-- Smooth approximation on the infinite cylinder with simultaneous
general position on a compact free part of the closed cylinder. -/
theorem lemma_B_cylinder_approx {F : C(M × I, V)}
    (he : ∀ g x t, F (τ g x, t) = ρ g (F (x, t)))
    {C : Set (M × I)} (hC : IsCompact C)
    (hfree : ∀ p ∈ C, ∀ g, τ g p.1 = p.1 → g = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : M × ℝ → V, ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) ∞ H ∧
      (∀ g x t, H (τ g x, t) = ρ g (H (x, t))) ∧
      (∀ p, ‖H (cylinderIncl M p) - F p‖ < ε) ∧
      (∀ i, L i = ⊥ → ∀ p ∈ C, H (cylinderIncl M p) = 0 →
        IsRegularPoint 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) H (cylinderIncl M p)) ∧
      ∀ i, GeneralPositionInDim (finrank ℝ E + 1) (L i)
        (subspaceTrace ρ (L i) C (H ∘ cylinderIncl M)) := by
  let := Fintype.ofFinite G
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof E M
  have : IsManifold 𝓘(ℝ, E × ℝ) ∞ (M × ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod («I» := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) M ℝ
  have ht (g : G) : ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) ∞ (cylinderPerm τ ℝ g) := by
    rw [modelWithCornersSelf_prod]
    exact ((hτ g).comp contMDiff_fst).prodMk contMDiff_snd
  let A (p : M × ℝ) := F (p.1, projIcc 0 1 zero_le_one p.2)
  have hA : Continuous A :=
    F.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  obtain ⟨S, hS, hSe, hsd⟩ := exists_contMDiff_equivariant_approx (cylinderPerm τ ℝ) ht ρ hρ
    hA (fun g p => he g _ _) (half_pos hε)
  have hi : IsEmbedding (cylinderIncl M) := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hf : ∀ p ∈ cylinderIncl M '' C, ∀ g, cylinderPerm τ ℝ g p = p → g = 1 := by
    rintro _ ⟨p, hp, rfl⟩ g hg
    exact hfree p hp g (congrArg Prod.fst hg)
  obtain ⟨H, hH, hHe, hd, hr, hg⟩ :=
    lemma_B_approx_in_dim (cylinderPerm τ ℝ) ht ρ L hS hSe (hC.image hi.continuous) hf
      (half_pos hε)
  refine ⟨H, hH, fun g x t => hHe g (x,t), ?_,
    fun i hi p hp => hr i hi _ (mem_image_of_mem _ hp), ?_⟩
  · intro p
    have h : A (cylinderIncl M p) = F p := by
      change F (p.1, projIcc 0 1 zero_le_one p.2.val) = _
      rw [projIcc_of_mem _ p.2.2]
    rw [← h]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add (hd _) (hsd _)).trans_eq (add_halves _))
  · intro i
    rw [← finrank_self ℝ, ← finrank_prod]
    exact (hg i).of_embedding hi fun _ h => ⟨mem_image_of_mem _ h.1, h.2⟩

/-- Cut off an interpolation equivariantly, prescribing an invariant zero
set and a disjoint closed set on which the cutoff is one. -/
private theorem exists_invariant_cutoff {X : Type} [TopologicalSpace X] [NormalSpace X]
    (act : G →* Equiv.Perm X) (hs : ∀ g, Continuous (act g))
    {K D : Set X} (hc : IsClosed K) (hK : ∀ g x, x ∈ K → act g x ∈ K) (hd : IsClosed D)
    (hdis : Disjoint K D) :
    ∃ u : C(X, ℝ), (∀ g x, u (act g x) = u x) ∧ (∀ x ∈ K, u x = 0) ∧
      (∀ x ∈ D, u x = 1) ∧ ∀ x, u x ∈ Icc 0 1 := by
  let := Fintype.ofFinite G
  obtain ⟨f, hf, hf', hfI⟩ := exists_continuous_zero_one_of_isClosed hc hd hdis
  let w (x : X) := ∑ g : G, f (act g x)
  have hw : Continuous w := continuous_finsetSum _ fun g _ => f.continuous.comp (hs g)
  refine ⟨⟨fun x => min 1 (w x), continuous_const.min hw⟩, ?_, ?_, ?_, ?_⟩
  · intro g x
    change min 1 (w (act g x)) = min 1 (w x)
    refine congrArg (min 1) (Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_)
    rw [Equiv.coe_mulRight, map_mul]
    rfl
  · intro x hx
    have h (g : G) : f (act g x) = 0 := hf (hK g x hx)
    simp [w, h]
  · intro x hx
    refine min_eq_left ?_
    calc
      (1 : ℝ) = f (act 1 x) := by rw [map_one]; exact (hf' hx).symm
      _ ≤ w x := Finset.single_le_sum (f := fun g => f (act g x))
        (fun _ _ => (hfI _).1) (Finset.mem_univ _)
  · intro x
    exact ⟨le_min zero_le_one (Finset.sum_nonneg fun _ _ => (hfI _).1), min_le_left _ _⟩

variable {K : Set (M × I)} (hc : IsClosed K)
  (hK : ∀ g p, p ∈ K → (τ g p.1, p.2) ∈ K)
  (hf : ∀ p ∉ K, ∀ g, τ g p.1 = p.1 → g = 1)
  (f : C(K, V)) (he : ∀ g (p : K), f ⟨(τ g p.val.1, p.val.2), hK g p p.2⟩ = ρ g (f p))
  (hb : ∀ p, ‖f p‖ ≤ 1)

omit [Finite G] [MetrizableSpace M] [FiniteDimensional ℝ V] [CompactSpace M] in
include hρ hb in
/-- Given an equivariant cutoff zero on K, interpolate with a second map
and return to the ball along rays. -/
private theorem cylinder_glue
    (A : C(M × I, V)) (hA : ∀ g x t, A (τ g x, t) = ρ g (A (x, t)))
    (ha : ∀ p : K, A p = f p)
    (u : C(M × I, ℝ)) (hu : ∀ g x t, u (τ g x, t) = u (x, t))
    (hu0 : ∀ p ∈ K, u p = 0)
    (H : M × I → V) (hH : Continuous H) (hHe : ∀ g x t, H (τ g x, t) = ρ g (H (x, t))) :
    ∃ F : C(M × I, V), (∀ g x t, F (τ g x, t) = ρ g (F (x, t))) ∧
      (∀ p : K, F p = f p) ∧ (∀ p, ‖F p‖ ≤ 1) ∧
      ∀ p, F p = FrProd.ballRetract (A p + u p • (H p - A p)) := by
  let B (p : M × I) := A p + u p • (H p - A p)
  have hB : Continuous B := A.continuous.add (u.continuous.smul (hH.sub A.continuous))
  let F : C(M × I, V) := ⟨fun p => FrProd.ballRetract (B p),
    FrProd.continuous_ballRetract.comp hB⟩
  refine ⟨F, ?_, ?_, fun _ => mem_closedBall_zero_iff.mp (FrProd.ballRetract_mem _), fun _ => rfl⟩
  · intro g x t
    have heq : B (τ g x, t) = ρ g (B (x,t)) := by
      simp only [B, hA, hHe, hu, map_add, map_smul, map_sub]
    change FrProd.ballRetract (B (τ g x, t)) = ρ g (FrProd.ballRetract (B (x,t)))
    rw [heq, FrProd.ballRetract, FrProd.ballRetract, hρ, map_smul]
  · intro p
    change FrProd.ballRetract (B p) = _
    rw [show B p = f p by simp [B, hu0 p p.2, ha]]
    exact FrProd.ballRetract_of_mem (mem_closedBall_zero_iff.mpr (hb p))

include hτ hρ hc hf he hb

/-- Ingredient of Lemma 3.8 (not formalized as printed): general position on
a compact free part of the cylinder. All data on K are preserved. Off any
given open neighbourhood of K the extension is the restriction of a smooth map
on the infinite cylinder. -/
theorem lemma_3_8_cylinder_free_complement {W : Set (M × I)} (ho : IsOpen W) (hKW : K ⊆ W) :
    ∃ F : C(M × I, V), (∀ g x t, F (τ g x, t) = ρ g (F (x, t))) ∧
      (∀ p : K, F p = f p) ∧ (∀ p, ‖F p‖ ≤ 1) ∧
      (∃ H : M × ℝ → V, ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) ∞ H ∧
        EqOn F (H ∘ cylinderIncl M) Wᶜ) ∧
      ∀ i, GeneralPositionInDim (finrank ℝ E + 1) (L i) (subspaceTrace ρ (L i) Wᶜ F) := by
  have ht (g : G) : Continuous (cylinderPerm τ I g) :=
    ((hτ g).continuous.comp continuous_fst).prodMk continuous_snd
  obtain ⟨A, hA, ha⟩ :=
    exists_equivariant_vector_extension (cylinderPerm τ I) ht ρ hc hK f he
  obtain ⟨u, hu, hu0, hu1, -⟩ :=
    exists_invariant_cutoff (cylinderPerm τ I) ht hc hK ho.isClosed_compl
      (disjoint_compl_right.mono_left hKW)
  obtain ⟨H, hH, hHe, hd, -, hg⟩ :=
    lemma_B_cylinder_approx τ hτ ρ hρ L (F := 0) (fun _ _ _ => (map_zero _).symm)
      ho.isClosed_compl.isCompact (fun p hp => hf p fun h => hp (hKW h)) one_pos
  have hi : Continuous (cylinderIncl M) := continuous_id.prodMap continuous_subtype_val
  obtain ⟨F, hF, hFK, hFn, hFx⟩ :=
    cylinder_glue τ ρ hρ f hb A (fun g x t => hA g (x,t)) ha u
      (fun g x t => hu g (x,t)) hu0 (H ∘ cylinderIncl M) (hH.continuous.comp hi)
      (fun g x t => hHe g x t)
  have heq : EqOn F (H ∘ cylinderIncl M) Wᶜ := by
    intro p hp
    rw [hFx, hu1 _ hp, one_smul, add_sub_cancel]
    exact FrProd.ballRetract_of_mem (mem_closedBall_zero_iff.mpr
      (le_of_lt (by simpa using hd p)))
  refine ⟨F, hF, hFK, hFn, ⟨H, hH, heq⟩, fun i => ?_⟩
  have he' : subspaceTrace ρ (L i) Wᶜ F = subspaceTrace ρ (L i) Wᶜ (H ∘ cylinderIncl M) := by
    ext p
    exact and_congr_right fun hp => by rw [heq hp]
  rw [he']
  exact hg i

/-- General position can be prescribed on a different closed region for
each subspace. At zeros in a region assigned to the zero subspace,
the extension locally agrees with an ambient smooth regular map. -/
theorem lemma_3_8_cylinder_regions (D : ι → Set (M × I)) (hd : ∀ i, IsClosed (D i))
    (hn : ∀ i (p : K), p.val ∈ D i → ∀ g, ρ g⁻¹ (f p) ∉ L i) :
    ∃ F : C(M × I, V), (∀ g x t, F (τ g x, t) = ρ g (F (x, t))) ∧
      (∀ p : K, F p = f p) ∧ (∀ p, ‖F p‖ ≤ 1) ∧
      (∀ i, GeneralPositionInDim (finrank ℝ E + 1) (L i) (subspaceTrace ρ (L i) (D i) F)) ∧
      ∃ H : M × ℝ → V, ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) ∞ H ∧
        ∀ i, L i = ⊥ → ∀ p ∈ D i, F p = 0 →
          F =ᶠ[𝓝 p] H ∘ cylinderIncl M ∧
          IsRegularPoint 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) H (cylinderIncl M p) := by
  have ht (g : G) : Continuous (cylinderPerm τ I g) :=
    ((hτ g).continuous.comp continuous_fst).prodMk continuous_snd
  obtain ⟨A, hA, ha⟩ :=
    exists_equivariant_vector_extension (cylinderPerm τ I) ht ρ hc hK f he
  let Z (i : ι) := {v : V | ∃ g, ρ g⁻¹ v ∈ L i}
  have hZ (i) : IsClosed (Z i) := by
    have hz : Z i = ⋃ g, (ρ g⁻¹) ⁻¹' (L i : Set V) := by ext; simp [Z]
    rw [hz]
    exact isClosed_iUnion_of_finite fun g =>
      (L i).isClosed_of_finiteDimensional.preimage (ρ g⁻¹).continuous
  let R := ⋃ i, D i ∩ A ⁻¹' Z i
  have hR : IsClosed R :=
    isClosed_iUnion_of_finite fun i => (hd i).inter ((hZ i).preimage A.continuous)
  have hdis : Disjoint K R := by
    rw [disjoint_left]
    intro p hp h
    obtain ⟨i, hdi, g, hg⟩ := mem_iUnion.mp h
    exact hn i ⟨p, hp⟩ hdi g (by rwa [← ha])
  obtain ⟨w, hw, hw0, hw1, hwI⟩ :=
    exists_invariant_cutoff (cylinderPerm τ I) ht hc hK hR hdis
  let u : C(M × I, ℝ) := ⟨fun p => min 1 (w p + w p),
    continuous_const.min (w.continuous.add w.continuous)⟩
  have hu (g : G) (p : M × I) : u (cylinderPerm τ I g p) = u p := by simp [u, hw]
  have hu0 (p) (hp : p ∈ K) : u p = 0 := by simp [u, hw0 _ hp]
  have huI (p) : u p ∈ Icc 0 1 :=
    ⟨le_min zero_le_one (add_nonneg (hwI p).1 (hwI p).1), min_le_left _ _⟩
  let C := {p | 1 ≤ w p + w p}
  have hC : IsCompact C :=
    (isClosed_le continuous_const (w.continuous.add w.continuous)).isCompact
  have hfree : ∀ p ∈ C, ∀ g, τ g p.1 = p.1 → g = 1 := by
    intro p hp
    apply hf p
    intro hk
    have h : 1 ≤ w p + w p := hp
    norm_num [hw0 _ hk] at h
  let Q (i : ι) := D i ∩ {p | w p + w p ≤ 1}
  have hQ (i) : IsCompact (Q i) :=
    ((hd i).inter (isClosed_le (w.continuous.add w.continuous) continuous_const)).isCompact
  have hsafe (i) : A '' Q i ⊆ (Z i)ᶜ := by
    rintro _ ⟨p, hp, rfl⟩ hz
    have h : w p + w p ≤ 1 := hp.2
    norm_num [hw1 p (mem_iUnion.mpr ⟨i, hp.1, hz⟩)] at h
  choose r hr hsep using fun i => ((hQ i).image A.continuous).exists_thickening_subset_open
    (hZ i).isOpen_compl (hsafe i)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, δ < r i :=
    eventually_all.mpr fun i => mem_of_superset (Ioo_mem_nhdsGT (hr i)) fun _ h => h.2
  obtain ⟨δ, hδ, hsmall⟩ := (eventually_mem_nhdsWithin.and hev).exists
  obtain ⟨H, hH, hHe, hdist, hreg, hgen⟩ :=
    lemma_B_cylinder_approx τ hτ ρ hρ L (F := A) (fun g x t => hA g (x,t)) hC hfree hδ
  have hi : Continuous (cylinderIncl M) := continuous_id.prodMap continuous_subtype_val
  obtain ⟨F, hF, hFK, hFn, hFx⟩ :=
    cylinder_glue τ ρ hρ f hb A (fun g x t => hA g (x,t)) ha u
      (fun g x t => hu g (x,t)) hu0 (H ∘ cylinderIncl M) (hH.continuous.comp hi)
      (fun g x t => hHe g x t)
  let B (p) := A p + u p • (H (cylinderIncl M p) - A p)
  have hB (p) (hp : 1 ≤ w p + w p) : B p = H (cylinderIncl M p) := by
    simp [B, u, min_eq_left hp]
  have htrace (i) (p) (hp : p ∈ D i) (hz : F p ∈ Z i) :
      1 < w p + w p ∧ H (cylinderIncl M p) ∈ Z i := by
    obtain ⟨g, hg⟩ := hz
    have hb' : ρ g⁻¹ (B p) ∈ L i := by
      have hpos : (0 : ℝ) < max 1 ‖B p‖ := one_pos.trans_le (le_max_left _ _)
      rw [hFx] at hg
      change ρ g⁻¹ ((max 1 ‖B p‖)⁻¹ • B p) ∈ L i at hg
      rwa [map_smul, (L i).smul_mem_iff (inv_pos.mpr hpos).ne'] at hg
    have hpc : 1 < w p + w p := by
      by_contra! hlt
      have hh : dist (B p) (A p) < r i := by
        rw [dist_eq_norm, show B p - A p = u p • (H (cylinderIncl M p) - A p) by simp [B],
          norm_smul, Real.norm_of_nonneg (huI p).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (huI p).2).trans_lt
          ((hdist p).trans (hsmall i))
      exact hsep i (mem_thickening_iff.mpr ⟨A p, ⟨p, ⟨hp, hlt⟩, rfl⟩, hh⟩) ⟨g, hb'⟩
    rw [hB p hpc.le] at hb'
    exact ⟨hpc, g, hb'⟩
  refine ⟨F, hF, hFK, hFn, fun i => (hgen i).of_embedding IsEmbedding.id ?_, H, hH, ?_⟩
  · intro p hp
    obtain ⟨hpc, hz⟩ := htrace i p hp.1 hp.2
    exact ⟨hpc.le, hz⟩
  · intro i hiL p hp hz
    obtain ⟨hpc, g, hg⟩ := htrace i p hp ⟨1, by rw [hz, map_zero]; exact (L i).zero_mem⟩
    rw [hiL, Submodule.mem_bot, map_eq_zero_iff _ (ρ g⁻¹).injective] at hg
    refine ⟨?_, hreg i hiL p hpc.le hg⟩
    have hU := isOpen_lt (continuous_const (y := (1 : ℝ))) (w.continuous.add w.continuous)
    have hl : ‖H (cylinderIncl M p)‖ < 1 := by simp [hg]
    filter_upwards [hU.mem_nhds hpc,
      ((hH.continuous.comp hi).norm.continuousAt.eventually (Iio_mem_nhds hl))] with q hq hq'
    rw [hFx]
    change FrProd.ballRetract (B q) = _
    rw [hB q (le_of_lt hq)]
    exact FrProd.ballRetract_of_mem (mem_closedBall_zero_iff.mpr (le_of_lt hq'))

/-- Ingredient of Lemma 3.8 (not formalized as printed): general position on
a closed part D of the cylinder where the prescribed data avoid all
translates of the subspaces. The rest of the prescribed data are
unrestricted. -/
theorem lemma_3_8_cylinder_on {D : Set (M × I)} (hd : IsClosed D)
    (hn : ∀ i (p : K), p.val ∈ D → ∀ g, ρ g⁻¹ (f p) ∉ L i) :
    ∃ F : C(M × I, V), (∀ g x t, F (τ g x, t) = ρ g (F (x, t))) ∧
      (∀ p : K, F p = f p) ∧ (∀ p, ‖F p‖ ≤ 1) ∧
      ∀ i, GeneralPositionInDim (finrank ℝ E + 1) (L i) (subspaceTrace ρ (L i) D F) := by
  obtain ⟨F, hF, hFK, hFn, hgen, -⟩ :=
    lemma_3_8_cylinder_regions τ hτ ρ hρ L hc hK hf f he hb (fun _ => D) (fun _ => hd) hn
  exact ⟨F, hF, hFK, hFn, hgen⟩

/-- Ingredient of Lemma 3.8 (not formalized as printed): simultaneous general
position on the entire cylinder if the prescribed data miss the
arrangement. -/
theorem lemma_3_8_cylinder_relative (hn : ∀ i p, f p ∉ L i) :
    ∃ F : C(M × I, V), (∀ g x t, F (τ g x, t) = ρ g (F (x, t))) ∧
      (∀ p : K, F p = f p) ∧ (∀ p, ‖F p‖ ≤ 1) ∧
      ∀ i, GeneralPositionInDim (finrank ℝ E + 1) (L i) (subspaceTrace ρ (L i) univ F) :=
  lemma_3_8_cylinder_on τ hτ ρ hρ L hc hK hf f he hb isClosed_univ fun i p _ g =>
    by rw [← he]; exact hn _ _

/-- Ingredient of Lemma 3.8 (not formalized as printed): the free part in
equal dimensions. For nonzero prescribed data one has finitely many regular
zeros globally, even when the other subspace conditions are imposed only
outside W. -/
theorem lemma_3_8_cylinder_regular (hdim : finrank ℝ E + 1 = finrank ℝ V)
    (hn : ∀ p, f p ≠ 0) {W : Set (M × I)} (ho : IsOpen W) (hKW : K ⊆ W) :
    ∃ F : C(M × I, V), (∀ g x t, F (τ g x, t) = ρ g (F (x, t))) ∧
      (∀ p : K, F p = f p) ∧ (∀ p, ‖F p‖ ≤ 1) ∧
      (∀ i, GeneralPositionInDim (finrank ℝ E + 1) (L i) (subspaceTrace ρ (L i) Wᶜ F)) ∧
      (F ⁻¹' {0}).Finite ∧
      ∃ H : M × ℝ → V, ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) ∞ H ∧
        ∀ p, F p = 0 → p ∉ K ∧ F =ᶠ[𝓝 p] H ∘ cylinderIncl M ∧
          IsRegularPoint 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) H (cylinderIncl M p) := by
  let A : Option ι → Submodule ℝ V := fun i => i.elim ⊥ L
  let D : Option ι → Set (M × I) := fun i => i.elim univ (fun _ => Wᶜ)
  have hd (i) : IsClosed (D i) := by
    cases i
    · exact isClosed_univ
    · exact ho.isClosed_compl
  have havoid : ∀ i (p : K), p.val ∈ D i → ∀ g, ρ g⁻¹ (f p) ∉ A i := by
    rintro (_ | i) p hp g
    · exact fun h => hn p ((map_eq_zero_iff _ (ρ g⁻¹).injective).mp (show ρ g⁻¹ (f p) = 0 from h))
    · exact (hp (hKW p.2)).elim
  obtain ⟨F, heq, hfk, hb, hg, H, hH, hr⟩ :=
    lemma_3_8_cylinder_regions τ hτ ρ hρ A hc hK hf f he hb D hd havoid
  refine ⟨F, heq, hfk, hb, fun i => hg (some i), ?_, H, hH, fun p hp => ⟨?_, ?_⟩⟩
  · have hd0 : finrank ℝ E + 1 = finrank ℝ (V ⧸ A none) := by
      have h := (A none).finrank_quotient_add_finrank
      have hzero : finrank ℝ (A none) = 0 := finrank_bot ℝ V
      rw [hzero, add_zero] at h
      exact hdim.trans h.symm
    exact ((hg none).2.2 hd0).subset fun p hp =>
      ⟨mem_univ _, 1, by rw [show F p = 0 from hp, map_zero]; exact (A none).zero_mem⟩
  · exact fun hk => hn ⟨p, hk⟩ ((hfk ⟨p, hk⟩).symm.trans hp)
  · exact hr none rfl p (mem_univ _) hp

omit hc hf he hb in
/-- Ingredient of Lemma 3.8 (not formalized as printed): the cylinder with
specified end maps and a homotopy on a closed invariant subspace containing
the nonfree points. In equal dimensions the extension has finitely many
regular zeros, all on free orbits and away from the ends. The nonfree part of
the cylinder carries no zeros, so the conditions of Lemma 3.8 on zeros in
nonfree strata do not arise. -/
theorem lemma_3_8_cylinder_ends (hdim : finrank ℝ E + 1 = finrank ℝ V)
    {N : Set M} (hN : IsClosed N) (hi : ∀ g x, x ∈ N → τ g x ∈ N)
    (hfree : ∀ x ∉ N, ∀ g, τ g x = x → g = 1)
    (φ ψ : C(M, V)) (hφ : ∀ g x, φ (τ g x) = ρ g (φ x)) (hψ : ∀ g x, ψ (τ g x) = ρ g (ψ x))
    (P : C(N × I, V)) (hP : ∀ g (x : N) t, P (⟨τ g x, hi g x x.2⟩, t) = ρ g (P (x, t)))
    (h₀ : ∀ x : N, P (x, 0) = φ x) (h₁ : ∀ x : N, P (x, 1) = ψ x)
    (hbφ : ∀ x, ‖φ x‖ = 1) (hbψ : ∀ x, ‖ψ x‖ = 1) (hbP : ∀ p, ‖P p‖ = 1)
    {W : Set (M × I)} (ho : IsOpen W) (hw : cylinderDataSet N ⊆ W) :
    ∃ F : C(M × I, V), (∀ g x t, F (τ g x, t) = ρ g (F (x, t))) ∧
      (∀ x, F (x, 0) = φ x) ∧ (∀ x, F (x, 1) = ψ x) ∧
      (∀ (x : N) t, F (x, t) = P (x, t)) ∧ (∀ p, ‖F p‖ ≤ 1) ∧
      (∀ i, GeneralPositionInDim (finrank ℝ E + 1) (L i) (subspaceTrace ρ (L i) Wᶜ F)) ∧
      (F ⁻¹' {0}).Finite ∧
      ∃ H : M × ℝ → V, ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) ∞ H ∧
        ∀ p, F p = 0 → p ∉ cylinderDataSet N ∧ F =ᶠ[𝓝 p] H ∘ cylinderIncl M ∧
          IsRegularPoint 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) H (cylinderIncl M p) := by
  let _ : MulAction G M := MulAction.compHom M τ
  let _ : MulAction G V :=
    { smul := fun g v => ρ g v
      one_smul := by
        intro v
        change ρ 1 v = v
        rw [map_one]
        rfl
      mul_smul := by
        intro g h v
        change ρ (g * h) v = ρ g (ρ h v)
        rw [map_mul]
        rfl }
  have hN' : ∀ (g : G) x, x ∈ N → g • x ∈ N := hi
  obtain ⟨f, he, h0, h1, hn⟩ := exists_cylinder_data hN hN' φ ψ hφ hψ P hP h₀ h₁
  have hnorm : ∀ p, ‖f p‖ = 1 := by
    rintro ⟨⟨x, t⟩, hx⟩
    rcases hx with hx | ht | ht
    · rw [hn ⟨x, hx⟩ t, hbP]
    · change t = 0 at ht
      subst t
      rw [h0, hbφ]
    · change t = 1 at ht
      subst t
      rw [h1, hbψ]
  obtain ⟨F, hFe, hFk, hFn, hg, hfin, hr⟩ :=
    lemma_3_8_cylinder_regular τ hτ ρ hρ L (isClosed_cylinderDataSet hN)
      (cylinderDataSet_invariant hN') (fun p hp => hfree _ (fun h => hp (Or.inl h))) f he
      (fun p => (hnorm p).le) hdim (fun p => norm_pos_iff.mp (by rw [hnorm]; exact one_pos)) ho hw
  exact ⟨F, hFe, fun x => (hFk ⟨_, Or.inr (Or.inl rfl)⟩).trans (h0 x),
    fun x => (hFk ⟨_, Or.inr (Or.inr rfl)⟩).trans (h1 x),
    fun x t => (hFk ⟨_, Or.inl x.2⟩).trans (hn x t), hFn, hg, hfin, hr⟩

end KushkuleyBalanov
