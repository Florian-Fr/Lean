module

public import TopComb.Index.GroupGenus
public import Mathlib.Topology.PartitionOfUnity
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Indexed
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

@[expose] public section

/-!
# Genus and equivariant maps to finite joins

For a finite group `G`, a normal `G`-space has genus at most `n` exactly when it admits an
equivariant continuous map to the join of `n` copies of `G`. The target is TauCeti's indexed-join
realization, and equivariance is expressed on its barycentric coordinates.

A partition of unity subordinate to the translates of the orbit slices gives the coordinates.
Averaging over the group makes the coordinates equivariant. At most one coordinate in each row
is nonzero, because the translates of each slice are disjoint.

This is the join characterization following Definition 2.1 of P. V. M. Blagojević and
R. N. Karasev, *The Schwarz genus of the Stiefel manifold and counting geometric configurations*,
arXiv:1211.5003. The paper states it for paracompact spaces; here `X` is normal, which includes
every paracompact Hausdorff space. The genus is due to A. S. Schwarz, *The genus of a fiber
space*, Amer. Math. Soc. Transl. (2) 55 (1966).
-/

noncomputable section

open Set Topology
open scoped BigOperators

namespace TopComb.GroupGenus

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]

/-- An equivariant map to the join of `n` copies of `G` gives a genus bound, by taking the
positive coordinate sets at the identity label. This is the map-to-cover direction of the join
characterization following Definition 2.1 of arXiv:1211.5003. -/
theorem genusLE_of_indexedJoin_map {n : ℕ}
    (f : C(X, (TauCeti.indexedJoin (fun _ : Fin n => G)).Realization))
    (hf : ∀ g x i h, (f (g • x)).1 ⟨i, h⟩ = (f x).1 ⟨i, g⁻¹ * h⟩) :
    GenusLE G X n := by
  let K := TauCeti.indexedJoin (fun _ : Fin n => G)
  have hcoord (i : Fin n) (g : G) : Continuous fun x => (f x).1 ⟨i, g⟩ :=
    ((continuous_apply (⟨i, g⟩ : Σ _ : Fin n, G)).comp
      (AbstractSimplicialComplex.continuous_realization_coe K)).comp f.continuous
  refine ⟨fun i => {x | 0 < (f x).1 ⟨i, 1⟩},
    fun i => ⟨isOpen_lt continuous_const (hcoord i 1), fun g x hx hgx => ?_⟩, ?_⟩
  · change 0 < (f x).1 ⟨i, 1⟩ at hx
    change 0 < (f (g • x)).1 ⟨i, 1⟩ at hgx
    rw [hf] at hgx
    simp only [mul_one] at hgx
    have heq := TauCeti.realization_support_injOn_fst (f x)
      (Finsupp.mem_support_iff.mpr hx.ne') (Finsupp.mem_support_iff.mpr hgx.ne') rfl
    have hinv : g⁻¹ = 1 := congrArg (fun v : Σ _ : Fin n, G => v.2) heq.symm
    exact inv_eq_one.mp hinv
  · intro x
    obtain ⟨v, hv⟩ := (TauCeti.mem_indexedJoin_iff.mp (K.support_mem (f x))).1
    have hne : (f x).1 v ≠ 0 := Finsupp.mem_support_iff.mp hv
    have hnonneg := (TauCeti.mem_indexedJoin_realization_iff.mp (f x).2).1 v
    have hpos : 0 < (f x).1 v := lt_of_le_of_ne hnonneg hne.symm
    refine ⟨v.1, v.2⁻¹, ?_⟩
    change 0 < (f (v.2⁻¹ • x)).1 ⟨v.1, 1⟩
    simpa only [hf, inv_inv, mul_one, Sigma.eta] using hpos

/-- A genus cover gives an equivariant map to the join of `n` copies of a finite group.
The construction averages a subordinate partition of unity over `G`. This is the cover-to-join
direction of the characterization following Definition 2.1 of arXiv:1211.5003; the paper states
it for paracompact spaces, here `X` is normal, which includes every paracompact Hausdorff
space. -/
theorem GenusLE.exists_indexedJoin_map [Finite G] [NormalSpace X]
    [ContinuousConstSMul G X] {n : ℕ} (hc : GenusLE G X n) :
    ∃ f : C(X, (TauCeti.indexedJoin (fun _ : Fin n => G)).Realization),
      ∀ g x i h, (f (g • x)).1 ⟨i, h⟩ = (f x).1 ⟨i, g⁻¹ * h⟩ := by
  classical
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨V, hs, hcover⟩ := hc
  have ho := fun i => (hs i).1
  have hd := fun i => (hs i).2
  let U : Fin n × G → Set X := fun p => (fun x => p.2⁻¹ • x) ⁻¹' V p.1
  have hUo (p : Fin n × G) : IsOpen (U p) :=
    (ho p.1).preimage (continuous_const_smul p.2⁻¹)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ
    U hUo (locallyFinite_of_finite U) (fun x _ => by
      obtain ⟨i, g, hg⟩ := hcover x
      exact mem_iUnion.mpr ⟨(i, g⁻¹), by simpa [U] using hg⟩)
  let a : Fin n → G → X → ℝ := fun i g x => ∑ h : G, ρ (i, h) (h • (g⁻¹ • x))
  have ha_nonneg (i : Fin n) (g : G) (x : X) : 0 ≤ a i g x :=
    Finset.sum_nonneg fun h _ => ρ.nonneg (i, h) _
  have ha_cont (i : Fin n) (g : G) : Continuous (a i g) := by
    apply continuous_finsetSum
    intro h _
    exact (ρ (i, h)).continuous.comp
      ((continuous_const_smul h).comp (continuous_const_smul g⁻¹))
  have ha_smul (i : Fin n) (g k : G) (x : X) : a i g (k • x) = a i (k⁻¹ * g) x := by
    simp only [a, mul_inv_rev, inv_inv, smul_smul, mul_assoc]
  have ha_support (i : Fin n) (g : G) (x : X) (ha : a i g x ≠ 0) : g⁻¹ • x ∈ V i := by
    obtain ⟨h, -, hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    have hm := hρ (i, h) (subset_tsupport _ hh)
    simpa only [U, mem_preimage, inv_smul_smul] using hm
  have ha_sum (x : X) : ∑ i : Fin n, ∑ g : G, a i g x = (Fintype.card G : ℝ) := by
    calc
      ∑ i : Fin n, ∑ g : G, a i g x =
          ∑ i : Fin n, ∑ h : G, ∑ g : G, ρ (i, h) ((h * g⁻¹) • x) := by
        simp only [a, smul_smul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ h : G, ∑ k : G, ρ (i, h) (k • x) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro h _
        exact ((Equiv.inv G).trans (Equiv.mulLeft h)).sum_comp (fun k => ρ (i, h) (k • x))
      _ = ∑ i : Fin n, ∑ k : G, ∑ h : G, ρ (i, h) (k • x) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : G, ∑ i : Fin n, ∑ h : G, ρ (i, h) (k • x) := Finset.sum_comm
      _ = ∑ _k : G, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro k _
        simpa only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type] using
          ρ.sum_eq_one (mem_univ (k • x))
      _ = (Fintype.card G : ℝ) := by simp
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  let w : Fin n → G → X → ℝ := fun i g x => a i g x / Fintype.card G
  have hw_nonneg (i : Fin n) (g : G) (x : X) : 0 ≤ w i g x :=
    div_nonneg (ha_nonneg i g x) hcard.le
  have hw_cont (i : Fin n) (g : G) : Continuous (w i g) :=
    (ha_cont i g).div_const _
  have hw_sum (x : X) : ∑ i : Fin n, ∑ g : G, w i g x = 1 := by
    simp only [w, div_eq_mul_inv, ← Finset.sum_mul]
    rw [ha_sum, mul_inv_cancel₀ hcard.ne']
  have hw_support (i : Fin n) (g : G) (x : X) (hw : w i g x ≠ 0) :
      g⁻¹ • x ∈ V i :=
    ha_support i g x fun ha => hw (by simp only [w, ha, zero_div])
  let c (x : X) : (Σ _ : Fin n, G) →₀ ℝ :=
    Finsupp.equivFunOnFinite.symm fun v => w v.1 v.2 x
  let K := TauCeti.indexedJoin (fun _ : Fin n => G)
  have hc_mem (x : X) : c x ∈ K.standardGeometricComplex.space := by
    refine TauCeti.mem_indexedJoin_realization_iff.mpr ⟨?_, ?_, ?_⟩
    · intro v
      exact hw_nonneg v.1 v.2 x
    · simp only [c, Finsupp.equivFunOnFinite_symm_sum, Fintype.sum_sigma]
      exact hw_sum x
    · rintro ⟨i, g⟩ ⟨j, h⟩ hg hh hij
      dsimp only at hij
      subst j
      have hxg := hw_support i g x hg
      have hxh := hw_support i h x hh
      have heq : h⁻¹ * g = 1 := hd i (h⁻¹ * g) (g⁻¹ • x) hxg (by
        simpa only [mul_smul, smul_inv_smul] using hxh)
      exact congrArg (fun k : G => (⟨i, k⟩ : Σ _ : Fin n, G))
        (inv_mul_eq_one.mp heq).symm
  let f : X → K.Realization := fun x => ⟨c x, hc_mem x⟩
  have hfc : Continuous f := by
    have he := (K.isClosedEmbedding_realization_coe (Set.toFinite K.faces)).isEmbedding
    rw [he.isInducing.continuous_iff]
    exact continuous_pi fun v => hw_cont v.1 v.2
  refine ⟨⟨f, hfc⟩, ?_⟩
  intro g x i h
  change w i h (g • x) = w i (g⁻¹ * h) x
  exact congrArg (fun z : ℝ => z / Fintype.card G) (ha_smul i h g x)

/-- Schwarz's join characterization of genus: a normal space with a continuous action of a
finite group has genus at most `n` exactly when it maps equivariantly to `G^{*n}`. The coordinate
identity expresses left multiplication on the group labels. This is the characterization
following Definition 2.1 of arXiv:1211.5003; the paper states it for paracompact spaces, here `X`
is normal, which includes every paracompact Hausdorff space. -/
theorem genusLE_iff_exists_indexedJoin_map [Finite G] [NormalSpace X]
    [ContinuousConstSMul G X] {n : ℕ} :
    GenusLE G X n ↔
      ∃ f : C(X, (TauCeti.indexedJoin (fun _ : Fin n => G)).Realization),
        ∀ g x i h, (f (g • x)).1 ⟨i, h⟩ = (f x).1 ⟨i, g⁻¹ * h⟩ :=
  ⟨GenusLE.exists_indexedJoin_map, fun ⟨f, hf⟩ => genusLE_of_indexedJoin_map f hf⟩

/-- The numerical genus bound is equivalent to an equivariant map to `G^{*n}`, for normal `X`
(which includes every paracompact Hausdorff space); see the paragraph after Definition 2.1 of
arXiv:1211.5003. -/
theorem genus_le_iff_exists_indexedJoin_map [Finite G] [NormalSpace X]
    [ContinuousConstSMul G X] {n : ℕ} :
    genus G X ≤ n ↔
      ∃ f : C(X, (TauCeti.indexedJoin (fun _ : Fin n => G)).Realization),
        ∀ g x i h, (f (g • x)).1 ⟨i, h⟩ = (f x).1 ⟨i, g⁻¹ * h⟩ := by
  rw [genus_le_iff, genusLE_iff_exists_indexedJoin_map]

end TopComb.GroupGenus
