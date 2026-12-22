module

public import TopComb.Index.EquivHopf.ManifoldComparison
import TopComb.Homotopy.Freudenthal.Product

/-!
# Perturbation relative to the sphere-valued part of a cylinder

The free-part case of Kushkuley and Balanov, Lemma 2.2, needs the given homotopy
on a closed invariant set and the end maps to remain unchanged. On the open
cylinder perturb the original extension to have finitely many zeros at small values
of the original map. Cut off the change at norm `3/4` and retract into the closed
unit ball. The two operations commute with isometries and preserve the perturbed zeros.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module unitInterval
open scoped ContDiff Manifold

namespace TopComb.EquivHopf

section Cutoff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Interpolate between a reference value and a perturbed value. Below norm `1/2`
use the perturbed value and above norm `3/4` use the reference value. -/
private def cutoff (v w : V) : V :=
  v + max 0 (min 1 (3 - 4 * ‖v‖)) • (w - v)

private theorem cutoff_eq_left {v : V} (w : V) (hv : 3 / 4 ≤ ‖v‖) :
    cutoff v w = v := by
  have h : min 1 (3 - 4 * ‖v‖) ≤ 0 := min_le_of_right_le (by linarith)
  simp [cutoff, max_eq_left h]

private theorem cutoff_eq_right {v : V} (w : V) (hv : ‖v‖ ≤ 1 / 2) :
    cutoff v w = w := by
  have h : 1 ≤ 3 - 4 * ‖v‖ := by linarith
  simp [cutoff, min_eq_left h]

private theorem norm_le_of_cutoff_eq_zero {v w : V} (hz : cutoff v w = 0) :
    ‖v‖ ≤ ‖w - v‖ := by
  let a := max 0 (min 1 (3 - 4 * ‖v‖))
  have ha : a ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have he : v = -(a • (w - v)) := eq_neg_of_add_eq_zero_left hz
  calc
    ‖v‖ = ‖-(a • (w - v))‖ := congrArg norm he
    _ = a * ‖w - v‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) ha

private theorem cutoff_map (ρ : V ≃L[ℝ] V) (hρ : ∀ v, ‖ρ v‖ = ‖v‖) (v w : V) :
    cutoff (ρ v) (ρ w) = ρ (cutoff v w) := by
  rw [cutoff, cutoff, hρ, map_add, map_smul, map_sub]

/-- Pasting a perturbation defined only on an open part of the space. -/
private theorem continuous_cutoff_extend {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {i : X → Y} (hi : IsOpenEmbedding i) (F : C(Y, V)) (H : C(X, V))
    (hb : ∀ y ∉ range i, ‖F y‖ = 1) :
    Continuous (fun y => cutoff (F y) (Function.extend i H F y)) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases h : y ∈ range i
  · obtain ⟨x, rfl⟩ := h
    apply hi.continuousAt_iff.mp
    simp only [Function.comp_def, hi.injective.extend_apply, cutoff]
    have := hi.continuous
    fun_prop
  · have hlt : 3 / 4 < ‖F y‖ := by rw [hb y h]; norm_num
    refine F.continuous.continuousAt.congr ?_
    filter_upwards [F.continuous.norm.continuousAt.eventually (lt_mem_nhds hlt)] with z hz
    exact (cutoff_eq_left _ (le_of_lt hz)).symm

private theorem ballRetract_ne_zero {v : V} (hv : v ≠ 0) : FrProd.ballRetract v ≠ 0 := by
  have h : 0 < max 1 ‖v‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact smul_ne_zero (inv_ne_zero h.ne') hv

end Cutoff

variable {M E V : Type} {G : Type*} [Group G] [Fintype G]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- An equivariant cylinder map with sphere-valued ends and free zeros can be replaced
by one into the closed unit ball with finitely many free zeros, preserving every
sphere-valued point. The source is a closed smooth manifold and the acting group is
finite. No orientability or connectivity is needed. -/
theorem exists_equivariant_finite_cylinder_zeros
    (hdim : finrank ℝ E + 1 = finrank ℝ V)
    (τ : G →* Equiv.Perm M) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
    (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (F : C(M × I, V)) (h0 : ∀ x, ‖F (x, 0)‖ = 1) (h1 : ∀ x, ‖F (x, 1)‖ = 1)
    (he : ∀ g x t, F (τ g x, t) = ρ g (F (x, t)))
    (hf : ∀ x t, F (x, t) = 0 → ∀ g, τ g x = x → g = 1) :
    ∃ L : C(M × I, V), (∀ p, ‖F p‖ = 1 → L p = F p) ∧
      (∀ g x t, L (τ g x, t) = ρ g (L (x, t))) ∧
      (∀ p, ‖L p‖ ≤ 1) ∧ (L ⁻¹' {0}).Finite ∧
      ∀ x t, L (x, t) = 0 → ∀ g, τ g x = x → g = 1 := by
  obtain ⟨δ, hd, hc, hfree⟩ := exists_free_cylinder_sublevel τ (fun g => (hτ g).continuous)
    F (fun x => norm_pos_iff.mp (by rw [h0]; exact one_pos))
    (fun x => norm_pos_iff.mp (by rw [h1]; exact one_pos)) hf
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof E M
  have : IsManifold 𝓘(ℝ, E × ℝ) ∞ (M × ioo) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod («I» := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) M ioo
  have ht (g : G) : ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) ∞ (cylinderAction τ g) := by
    rw [modelWithCornersSelf_prod]
    exact ((hτ g).comp contMDiff_fst).prodMk contMDiff_snd
  have hp : finrank ℝ (E × ℝ) = finrank ℝ V := by rw [finrank_prod, finrank_self, hdim]
  obtain ⟨H, -, hHe, hdist, hfin⟩ := exists_equivariant_finite_zeros hp (cylinderAction τ)
    ht ρ hρ (F.comp ⟨cylι M, continuous_cylι M⟩) (fun g p => he g _ _) hc hfree
    (lt_min hd (by norm_num : (0 : ℝ) < 1 / 2))
  have hbdry (p : M × I) (hx : p ∉ range (cylι M)) : ‖F p‖ = 1 := by
    rcases mem_compl_range_cylι M |>.mp hx with h | h
    · exact (show p = (p.1, 0) from Prod.ext rfl (Subtype.ext h)).symm ▸ h0 p.1
    · exact (show p = (p.1, 1) from Prod.ext rfl (Subtype.ext h)).symm ▸ h1 p.1
  let K (p : M × I) := cutoff (F p) (Function.extend (cylι M) H F p)
  have hι := isOpenEmbedding_cylι M
  have hK : Continuous K := continuous_cutoff_extend hι F H hbdry
  have hKin (p : M × ioo) : K (cylι M p) = cutoff (F (cylι M p)) (H p) := by
    unfold K
    rw [hι.injective.extend_apply]
  have hK1 (p : M × I) (h : ‖F p‖ = 1) : K p = F p :=
    cutoff_eq_left _ (by rw [h]; norm_num)
  let L : C(M × I, V) := ⟨fun p => FrProd.ballRetract (K p),
    FrProd.continuous_ballRetract.comp hK⟩
  have hL1 (p : M × I) (h : ‖F p‖ = 1) : L p = F p := by
    change FrProd.ballRetract (K p) = _
    rw [hK1 p h]
    exact FrProd.ballRetract_of_mem (mem_closedBall_zero_iff.mpr h.le)
  have hz (p : M × I) (he : L p = 0) :
      p ∈ cylι M '' {q | ‖F (cylι M q)‖ ≤ δ ∧ H q = 0} := by
    have hmem : p ∈ range (cylι M) := by
      by_contra hm
      have h := hbdry p hm
      rw [hL1 p h] at he
      simp [he] at h
    obtain ⟨q, rfl⟩ := hmem
    have hq : K (cylι M q) = 0 := by
      by_contra hne
      exact ballRetract_ne_zero hne he
    rw [hKin] at hq
    have hsmall := (norm_le_of_cutoff_eq_zero hq).trans_lt (hdist q)
    rw [cutoff_eq_right _ (lt_min_iff.mp hsmall).2.le] at hq
    exact ⟨q, ⟨(lt_min_iff.mp hsmall).1.le, hq⟩, rfl⟩
  refine ⟨L, hL1, ?_, fun p => mem_closedBall_zero_iff.mp (FrProd.ballRetract_mem (K p)),
    (hfin.image _).subset hz, ?_⟩
  · intro g x t
    by_cases hx : (x, t) ∈ range (cylι M)
    · obtain ⟨q, eq⟩ := hx
      have hq : cylι M (cylinderAction τ g q) = (τ g x, t) :=
        congrArg (Prod.map (τ g) id) eq
      change FrProd.ballRetract (K (τ g x, t)) = ρ g (FrProd.ballRetract (K (x, t)))
      rw [← hq, ← eq, hKin, hKin, show F (cylι M (cylinderAction τ g q)) =
        ρ g (F (cylι M q)) from he g _ _, hHe, cutoff_map _ (hρ g)]
      simp only [FrProd.ballRetract, hρ, map_smul]
    · have hn := hbdry (x, t) hx
      rw [hL1 _ (by rw [he, hρ, hn]), hL1 _ hn, he]
  · intro x t h g hg
    obtain ⟨q, ⟨hq, -⟩, eq⟩ := hz (x, t) h
    have heq : q.1 = x := congrArg Prod.fst eq
    exact hfree q hq g (Prod.ext (show τ g q.1 = q.1 by rw [heq, hg]) rfl)

end TopComb.EquivHopf
