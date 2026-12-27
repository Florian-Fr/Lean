module

public import TopComb.ConfigurationCoincidences.Dimension
public import TopComb.Homotopy.MooreSpaces.ConeHomology
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The dimension of the set of coincidences for acyclic manifolds and for spheres

Special cases of the lower bound for the covering dimension of the set of coincidences on the orbits
of an elementary abelian `p`-group `G` with `p ^ k` elements. Put
`N = (d - 1) (p ^ k - p ^ (k - 1))`, and let `V` be a real vector space of dimension `d`.

* If `M` is a path connected `m`-manifold with `H^i(M; 𝔽_p) = 0` for `1 ≤ i ≤ N`, then the set
  `{x | f x = f (g x) for some g ≠ 1}` has dimension at least `m - N - 1`, for every action of `G`
  on `M` and every continuous map `f : M → V` (`le_coveringDim_coincidenceSet_of_subsingleton`).
* This applies to all actions of `G` on spheres `Sᵐ` with `N < m`
  (`le_coveringDim_coincidenceSet_sphere`).
* For `p ^ k = 2` this is a theorem of Bourgin and Yang type: for every involution `T` of `Sᵐ` and
  every continuous map `f : Sᵐ → V`, `d ≤ m`, the set `{x | f x = f (T x)}` has dimension at least
  `m - d` (`le_coveringDim_of_involutive`).

C. T. Yang, *On theorems of Borsuk–Ulam, Kakutani–Yamabe–Yujobô and Dyson, I*, Ann. of Math. 60
(1954).
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti Metric

namespace TopComb.ConfigurationCoincidences

variable {p k d m : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [Finite G]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Coincidences on acyclic manifolds.** Let `M` be a path connected normal Hausdorff `m`-manifold
without boundary with `H^i(M; 𝔽_p) = 0` for `1 ≤ i ≤ N = (d - 1) (p ^ k - p ^ (k - 1))`, with an
action of an elementary abelian group `G` with `p ^ k` elements, `k ≥ 1`. Then for every continuous
map `f` from `M` to a real vector space of dimension `d` the set of the points `x` with
`f x = f (g x)` for some `g ≠ 1` has covering dimension at least `m - N - 1`. -/
theorem le_coveringDim_coincidenceSet_of_subsingleton {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [PathConnectedSpace M] [MulAction G M] [ContinuousConstSMul G M]
    (hexp : ∀ g : G, g ^ p = 1) (hG : Nat.card G = p ^ k) (hk : 0 < k)
    (hV : Module.finrank ℝ V = d) (hm : Module.finrank ℝ E = m)
    (hX : ∀ i, 1 ≤ i → i ≤ (d - 1) * (p ^ k - p ^ (k - 1)) →
      Subsingleton (CohomologyGroup (ZMod p) (TopCat.of M) i))
    {f : M → V} (hf : Continuous f) :
    (m : WithBot ℕ∞) ≤
      coveringDim (coincidenceSet G f) + ((d - 1) * (p ^ k - p ^ (k - 1)) + 1 : ℕ) :=
  le_coveringDim_coincidenceSet hexp hG hk hV hm (fun i hi hi' ↦
    have := hX i hi hi'
    isFilteredInduced_of_subsingleton) hf

/-- **Coincidences on spheres.** Let `G` be an elementary abelian group with `p ^ k` elements,
`k ≥ 1`, that acts on the sphere `Sᵐ`, and let `V` be a real vector space of dimension `d`. If
`N = (d - 1) (p ^ k - p ^ (k - 1))` is less than `m`, then for every continuous map `f : Sᵐ → V` the
set of the points `x` with `f x = f (g x)` for some `g ≠ 1` has covering dimension at least
`m - N - 1`. -/
theorem le_coveringDim_coincidenceSet_sphere
    [MulAction G (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)]
    [ContinuousConstSMul G (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)]
    (hexp : ∀ g : G, g ^ p = 1) (hG : Nat.card G = p ^ k) (hk : 0 < k)
    (hV : Module.finrank ℝ V = d) (hN : (d - 1) * (p ^ k - p ^ (k - 1)) < m)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → V} (hf : Continuous f) :
    (m : WithBot ℕ∞) ≤
      coveringDim (coincidenceSet G f) + ((d - 1) * (p ^ k - p ^ (k - 1)) + 1 : ℕ) := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < m + 1)
  have := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere hr (0 : EuclideanSpace ℝ (Fin (m + 1))) zero_le_one)
  refine le_coveringDim_coincidenceSet_of_subsingleton (E := EuclideanSpace ℝ (Fin m)) hexp hG hk hV
    finrank_euclideanSpace_fin (fun i hi hi' ↦ ?_) hf
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact MooreSpace.subsingleton_cohomology_sphere (ZMod p) (by omega)

/-- **Coincidences for involutions of spheres.** Let `T` be a continuous involution of `Sᵐ`, for
example the antipodal map, and `f` a continuous map from `Sᵐ` to a real vector space of dimension
`d` with `1 ≤ d ≤ m`. Then the set of the points `x` with `f x = f (T x)` has covering dimension at
least `m - d`. -/
theorem le_coveringDim_of_involutive (hV : Module.finrank ℝ V = d) (h1 : 1 ≤ d) (hd : d ≤ m)
    {T : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hT : Continuous T) (hTT : Function.Involutive T)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → V} (hf : Continuous f) :
    (m : WithBot ℕ∞) ≤ coveringDim {x | f x = f (T x)} + d := by
  let τ : {φ : ℤ →+ Additive (Equiv.Perm (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) //
      φ (2 : ℕ) = 0} := ⟨zmultiplesHom _ (Additive.ofMul hTT.toPerm), by
    rw [zmultiplesHom_apply, natCast_zsmul, two_nsmul]
    exact congrArg Additive.ofMul (Equiv.ext hTT)⟩
  let σ : Multiplicative (ZMod 2) →* Equiv.Perm (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    AddMonoidHom.toMultiplicativeLeft (ZMod.lift 2 τ)
  have hσ : σ (Multiplicative.ofAdd 1) = hTT.toPerm := by
    have h := ZMod.lift_coe 2 τ 1
    rw [Int.cast_one] at h
    exact h.trans (one_zsmul (Additive.ofMul hTT.toPerm))
  let _ : MulAction (Multiplicative (ZMod 2)) (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    MulAction.compHom _ σ
  have hs : ∀ g : Multiplicative (ZMod 2), g ≠ 1 → g = Multiplicative.ofAdd 1 := by decide
  have h1' : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      Multiplicative.ofAdd (1 : ZMod 2) • x = T x := fun x ↦ congrArg (· x) hσ
  have : ContinuousConstSMul (Multiplicative (ZMod 2))
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := ⟨fun g ↦ by
    by_cases hg : g = 1
    · rw [hg]
      exact continuous_id.congr fun x ↦ (one_smul _ x).symm
    · rw [hs g hg]
      exact hT.congr fun x ↦ (h1' x).symm⟩
  have h := le_coveringDim_coincidenceSet_sphere (p := 2) (k := 1) (G := Multiplicative (ZMod 2))
    (by decide) (by simp) one_pos hV (by omega) hf
  have hA : coincidenceSet (Multiplicative (ZMod 2)) f = {x | f x = f (T x)} := by
    ext x
    refine ⟨fun ⟨g, hg, hx⟩ ↦ ?_, fun hx ↦ ⟨Multiplicative.ofAdd 1, by decide, ?_⟩⟩
    · rw [hs g hg, h1'] at hx
      exact hx
    · rw [h1']
      exact hx
  rw [hA] at h
  convert h using 3
  omega

end TopComb.ConfigurationCoincidences
