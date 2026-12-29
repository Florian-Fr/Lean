module

public import TopComb.Tverberg.UniqueRadonFiber
public import TopComb.FairDivision.Basic
public import TopComb.Dimension.PaperLib
public import PaperLib.Topology.Dimension.ZeroDimensional
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-!
# Connectedness of the affine Radon set

The set of Radon points of an affine map is the continuous image of the
punctured space of its affine dependencies, by taking the normalized
positive part. If this space of dependencies has dimension at least two,
the Radon set is connected. A zero-dimensional Radon set then consists of
one point. Combined with the disjoint extreme-point fibers this proves the
high-multiplicity partition of Theorem 6 of arXiv:2605.21305v2.
-/

noncomputable section
open Set Finset Module

namespace TopComb
open FairDivision

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Radon set is the image of the punctured affine-dependence space. -/
theorem radonPoints_eq_image_dependence (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E) :
    let K := (augmentedWeightMap L).ker
    radonPoints L = (fun w : K => L ((posMass w.1)⁻¹ • posCoords w.1)) '' ({0}ᶜ : Set K) := by
  classical
  let K := (augmentedWeightMap L).ker
  ext p
  constructor
  · intro hp
    obtain ⟨a, b, ha, hb, hab, hpa, hpb, -⟩ := hp
    let w := a - b
    have hw0 : w ≠ 0 := by
      intro he
      have heq : a = b := sub_eq_zero.mp he
      obtain ⟨i, hi⟩ := supp_nonempty_of_mem_Simplex ha
      exact Finset.disjoint_left.mp hab hi (heq ▸ hi)
    have hws : ∑ i, w i = 0 := by simp [w, Finset.sum_sub_distrib, ha.2, hb.2]
    have hwL : L w = 0 := by simp [w, hpa, hpb]
    have hwK : w ∈ K := by rw [LinearMap.mem_ker, augmentedWeightMap_apply, hwL, hws]; rfl
    have hpos : posCoords w = a := by
      funext i
      have hd := (Finset.disjoint_left.mp hab : ∀ ⦃i⦄, i ∈ supp a → i ∈ supp b → False)
      by_cases h : a i = 0
      · simp only [posCoords, w, Pi.sub_apply, h, zero_sub]
        exact max_eq_right (by linarith [hb.1 i])
      · have hb0 : b i = 0 := by
          by_contra hne
          exact hd (mem_supp.mpr h) (mem_supp.mpr hne)
        simp only [posCoords, w, Pi.sub_apply, hb0, sub_zero]
        exact max_eq_left (ha.1 i)
    have hm : posMass w = 1 := by
      change ∑ i, posCoords w i = 1
      rw [hpos, ha.2]
    refine ⟨⟨w, hwK⟩, fun h => hw0 (congrArg Subtype.val h), ?_⟩
    change L ((posMass w)⁻¹ • posCoords w) = p
    rw [hm, hpos, inv_one, one_smul, hpa]
  · rintro ⟨w, hw, rfl⟩
    have h : (L w.1, ∑ i, w.1 i) = 0 := by
      rw [← augmentedWeightMap_apply]
      exact LinearMap.mem_ker.mp w.2
    have hw0 : w.1 ≠ 0 := fun h => hw (Subtype.ext h)
    obtain ⟨ha, hb, hab, he⟩ := pos_neg_normalized_radon L hw0 (congrArg Prod.snd h)
      (congrArg Prod.fst h)
    exact ⟨_, _, ha, hb, hab, rfl, he.symm, by simp⟩

/-- The common-point map is continuous on the punctured dependence space. -/
theorem continuousOn_radon_dependence (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E) :
    let K := (augmentedWeightMap L).ker
    ContinuousOn (fun w : K => L ((posMass w.1)⁻¹ • posCoords w.1)) ({0}ᶜ : Set K) := by
  let K := (augmentedWeightMap L).ker
  have hpos (w : K) (hw : w ∈ ({0}ᶜ : Set K)) : 0 < posMass w.1 := by
    have h : (L w.1, ∑ i, w.1 i) = 0 := by
      rw [← augmentedWeightMap_apply]
      exact LinearMap.mem_ker.mp w.2
    exact posMass_pos_of_sum_eq_zero (congrArg Prod.snd h) (fun h => hw (Subtype.ext h))
  refine L.continuous_of_finiteDimensional.comp_continuousOn ?_
  exact (((continuous_posMass.comp continuous_subtype_val).continuousOn.inv₀
    fun w hw => (hpos w hw).ne').smul (continuous_posCoords.comp continuous_subtype_val).continuousOn)

/-- An affine Radon set is connected if the affine-dependence space has
dimension at least two. -/
theorem isConnected_radonPoints (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E)
    (hK : 1 < finrank ℝ (augmentedWeightMap L).ker) : IsConnected (radonPoints L) := by
  rw [radonPoints_eq_image_dependence L]
  have h : 1 < Module.rank ℝ (augmentedWeightMap L).ker := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hK
  exact (isConnected_compl_singleton_of_one_lt_rank h 0).image _ (continuousOn_radon_dependence L)

/-- A zero-dimensional affine Radon set with at least two dimensions of
affine dependencies is a singleton. -/
theorem exists_radonPoints_eq_singleton (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E)
    (hK : 1 < finrank ℝ (augmentedWeightMap L).ker)
    (hdim : CoveringDimLE (radonPoints L) 0) :
    ∃ p, radonPoints L = {p} := by
  have hconn := isConnected_radonPoints L hK
  have : ConnectedSpace (radonPoints L) := isConnected_iff_connectedSpace.mp hconn
  have : ZeroDimensionalSpace (radonPoints L) :=
    zeroDimensionalSpace_of_hasCoveringDimLE_zero (coveringDimLE_iff_hasCoveringDimLE.mp hdim)
  have : Subsingleton (radonPoints L) := subsingleton_of_preconnected_totallyDisconnected
  obtain ⟨p, hp⟩ := hconn.1
  exact ⟨p, Subset.antisymm (fun x hx => congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : radonPoints L) ⟨p, hp⟩))
    (singleton_subset_iff.mpr hp)⟩

/-- The number of affine dependencies is at least the number of vertices
minus one more than the ambient dimension. -/
theorem le_finrank_augmentedWeightMap_ker [FiniteDimensional ℝ E]
    (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E) :
    n - finrank ℝ E ≤ finrank ℝ (augmentedWeightMap L).ker := by
  have hr := (augmentedWeightMap L).finrank_range_add_finrank_ker
  have hle := Submodule.finrank_le (augmentedWeightMap L).range
  simp [Module.finrank_prod] at hr hle
  omega

/-- A nonzero affine-dependence space guarantees a Radon pair. -/
theorem exists_radonWitness_of_finrank_ker_pos
    (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E)
    (hK : 0 < finrank ℝ (augmentedWeightMap L).ker) :
    ∃ (p : E) (a b : Fin (n + 1) → ℝ), a ∈ affineFiber L p ∧ b ∈ affineFiber L p ∧
      Disjoint (supp a) (supp b) := by
  let K := (augmentedWeightMap L).ker
  have : Nontrivial K := Module.finrank_pos_iff.mp hK
  obtain ⟨w, hw⟩ := exists_ne (0 : K)
  have h : (L w.1, ∑ i, w.1 i) = 0 := by
    rw [← augmentedWeightMap_apply]
    exact LinearMap.mem_ker.mp w.2
  have hw0 : w.1 ≠ 0 := fun h => hw (Subtype.ext h)
  obtain ⟨ha, hb, hab, he⟩ := pos_neg_normalized_radon L hw0 (congrArg Prod.snd h)
    (congrArg Prod.fst h)
  exact ⟨_, _, _, ⟨ha, rfl⟩, ⟨hb, he.symm⟩, hab⟩

/-- A zero-dimensional Radon set has a Tverberg point for one more than the
nullity of the augmented map many pairwise disjoint nonempty faces. This
includes the independent and one-dependence cases. -/
theorem exists_tverberg_of_zero_dim_radon_nullity
    (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E)
    (hdim : CoveringDimLE (radonPoints L) 0) :
    ∃ (p : E) (a : Fin (finrank ℝ (augmentedWeightMap L).ker + 1) → Fin (n + 1) → ℝ),
      (∀ i, a i ∈ affineFiber L p) ∧
      ∀ i j, i ≠ j → Disjoint (supp (a i)) (supp (a j)) := by
  by_cases hK : 1 < finrank ℝ (augmentedWeightMap L).ker
  · obtain ⟨p, hp⟩ := exists_radonPoints_eq_singleton L hK hdim
    obtain ⟨a, ha, hd⟩ := exists_disjoint_affineFiber_of_unique_radon L
      (show p ∈ radonPoints L by rw [hp]; exact mem_singleton p) (by rw [hp])
    exact ⟨p, a, ha, hd⟩
  · rcases Nat.eq_zero_or_pos (finrank ℝ (augmentedWeightMap L).ker) with h0 | hpos
    · let a := barycenter (Fin (n + 1))
      refine ⟨L a, fun _ => a, fun _ => ⟨barycenter_mem, rfl⟩, fun i j hij => ?_⟩
      exact (hij (Fin.ext (by omega))).elim
    · have hk : finrank ℝ (augmentedWeightMap L).ker = 1 := by omega
      obtain ⟨p, a, b, ha, hb, hab⟩ := exists_radonWitness_of_finrank_ker_pos L hpos
      let e : Fin (finrank ℝ (augmentedWeightMap L).ker + 1) ≃ Fin 2 := finCongr (by omega)
      let x : Fin 2 → Fin (n + 1) → ℝ := ![a, b]
      refine ⟨p, x ∘ e, fun i => ?_, fun i j hij => ?_⟩
      · change x (e i) ∈ affineFiber L p
        rcases (show e i = 0 ∨ e i = 1 by omega) with h | h
        · simpa [x, h] using ha
        · simpa [x, h] using hb
      · change Disjoint (supp (x (e i))) (supp (x (e j)))
        have he : e i ≠ e j := e.injective.ne hij
        rcases (show e i = 0 ∨ e i = 1 by omega) with hi | hi <;>
          rcases (show e j = 0 ∨ e j = 1 by omega) with hj | hj
        · exact (he (hi.trans hj.symm)).elim
        · simpa [x, hi, hj] using hab
        · simpa [x, hi, hj] using hab.symm
        · exact (he (hi.trans hj.symm)).elim

/-- **Theorem 6 of arXiv:2605.21305v2**: an affine map from a simplex with
`d+t+2` or more vertices into a real normed vector space of dimension `d`,
with zero-dimensional Radon set, has a Tverberg point for `t+2` disjoint
faces. -/
theorem exists_tverberg_of_zero_dim_radon [FiniteDimensional ℝ E]
    (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E) {t : ℕ}
    (hn : finrank ℝ E + t + 1 ≤ n)
    (hdim : CoveringDimLE (radonPoints L) 0) :
    ∃ (p : E) (a : Fin (t + 2) → Fin (n + 1) → ℝ),
      (∀ i, a i ∈ affineFiber L p) ∧
      ∀ i j, i ≠ j → Disjoint (supp (a i)) (supp (a j)) := by
  have hK := le_finrank_augmentedWeightMap_ker L
  obtain ⟨p, a, ha, hd⟩ := exists_tverberg_of_zero_dim_radon_nullity L hdim
  let e : Fin (t + 2) → Fin (finrank ℝ (augmentedWeightMap L).ker + 1) :=
    Fin.castLE (by omega)
  exact ⟨p, a ∘ e, fun i => ha (e i), fun i j hij => hd _ _ (Fin.castLE_injective _ |>.ne hij)⟩

end TopComb
