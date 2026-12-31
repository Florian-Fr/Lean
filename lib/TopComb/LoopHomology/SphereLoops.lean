module

public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sphere.Basic
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.AlgebraicTopology.Sphere.Equator
public import TauCeti.AlgebraicTopology.Sphere.Puncture
public import TauCeti.Topology.Homotopy.HomotopyEquiv
public import TopComb.LoopHomology.Clutching
public import TopComb.LoopHomology.PontryaginPowers
public import TopComb.LoopHomology.SphereProduct

@[expose] public section

/-!
# The Pontryagin algebra of the loop space of a sphere

Let `S` be a sphere of dimension `k + 1`, `k ≥ 1`, let `Y` be the topological monoid of Moore loops
of `S` at a point `b`, and let `R` be a commutative ring.

* `isFreeGenerator_clutching`: let `X = U ∪ V` with `U`, `V` open and contractible, and let the
  homology of `U ∩ V` be free on the class of a point and a class `z` of degree `k ≠ 0`. If the
  loop space of `X` is path connected with projective homology, then right multiplication by the
  image `x` of `z` under the clutching family of loops is an isomorphism
  `H_m(Y; R) → H_{m+k}(Y; R)`, and `Hₙ(Y; R) = 0` for `0 < n < k`.
* `isFreeGenerator_sphere`: **every basis `x` of `H_k(Y; R)` is a free generator**, and
  `exists_isFreeGenerator_sphere`: there is one. So `H_{kj}(Y; R)` is free on `xʲ`, and the
  homology vanishes in the other degrees (`bijective_smul_pow_sphere`,
  `subsingleton_homol_sphereLoops`): `H_*(ΩS^{k+1}; R) = R[x]`.

The additive statement is in TauCeti.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Proposition 3.22 and Section 4.J.
-/

noncomputable section

open CategoryTheory Set TauCeti Module Metric AlgebraicTopology
open TopCat (singularHomologyCrossBilinear)
open ContinuousMap (singularHomologyMap singularHomologyMap_comp)

universe u

namespace TopComb.LoopHomology

variable {R : Type u} [CommRing R]

section Clutching

variable {X : Type u} [TopologicalSpace X] {b : X} {U V : Set X}
  (g : C(U, MoorePathFrom X b)) (hg : ∀ u, MoorePathFrom.endpoint X b (g u) = u)
  (h : C(V, MoorePathFrom X b)) (hh : ∀ u, MoorePathFrom.endpoint X b (h u) = u)

/-- **Right multiplication by the clutching class is an isomorphism.** -/
theorem isFreeGenerator_clutching (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    [ContractibleSpace U] [ContractibleSpace V] [PathConnectedSpace (MooreLoopSpace X b)]
    (hY : ∀ p, Module.Projective R (Homol R (MooreLoopSpace X b) p)) {k : ℕ} {u₀ : ↥(U ∩ V)}
    {z : Homol R ↥(U ∩ V) k} (hz : IsHomologySphereBasis (pointClass R u₀) z) :
    IsFreeGenerator (singularHomologyMap R k (clutchingLoop g hg h hh) z) := by
  set ℓ := clutchingLoop g hg h hh
  have hact : ContinuousMap.fst.comp (shear g hg h hh) = mulFamily (.id _) ℓ := rfl
  have hbij {n : ℕ} (hn : n ≠ 0) := bijective_clutching g hg h hh hU hV hUV R hn
  rw [hact] at hbij
  have h0 {n : ℕ} (a : Homol R (MooreLoopSpace X b) n) :
      singularHomologyMap R n (mulFamily (.id _) ℓ)
        (singularHomologyCrossBilinear R (TopCat.of (MooreLoopSpace X b)) (TopCat.of ↥(U ∩ V))
          n 0 n rfl a (pointClass R u₀)) = a := by
    rw [← pontryagin_map_map, ContinuousMap.singularHomologyMap_id, singularHomologyMap_pointClass,
      pointClass_eq (ℓ u₀) 1, pontryagin_one]
  have h1 {m n : ℕ} (e : m + k = n) (c : Homol R (MooreLoopSpace X b) m) :
      singularHomologyMap R n (mulFamily (.id _) ℓ)
        (singularHomologyCrossBilinear R (TopCat.of (MooreLoopSpace X b)) (TopCat.of ↥(U ∩ V))
          m k n e c z) =
        pontryagin m k n e c (singularHomologyMap R k ℓ z) := by
    rw [← pontryagin_map_map, ContinuousMap.singularHomologyMap_id]
  have h2 {m n : ℕ} (e : m + k = n) (c : Homol R (MooreLoopSpace X b) m) :
      singularHomologyMap R n (ContinuousMap.fst : C(MooreLoopSpace X b × ↥(U ∩ V), _))
        (singularHomologyCrossBilinear R
          (TopCat.of (MooreLoopSpace X b)) (TopCat.of ↥(U ∩ V)) m k n e c z) = 0 :=
    TopCat.singularHomologyMap_fst_singularHomologyCrossBilinear_eq_zero R e hz.ne_zero c z
  have h3 {n : ℕ} (a : Homol R (MooreLoopSpace X b) n) :
      singularHomologyMap R n (ContinuousMap.fst : C(MooreLoopSpace X b × ↥(U ∩ V), _))
        (singularHomologyCrossBilinear R (TopCat.of (MooreLoopSpace X b)) (TopCat.of ↥(U ∩ V))
          n 0 n rfl a (pointClass R u₀)) = a :=
    singularHomologyMap_fst_cross_pointClass u₀ a
  refine ⟨hz.ne_zero, fun m ↦ ⟨?_, fun d ↦ ?_⟩, fun n hn hnk ↦ ?_⟩
  · refine (injective_iff_map_eq_zero ((pontryagin m k (m + k) rfl).flip
      (singularHomologyMap R k ℓ z))).2 fun c hc ↦ ?_
    refine hz.eq_zero_of_cross_eq_zero hY rfl ((hbij (n := m + k) ?_).injective ?_)
    · have := hz.ne_zero
      omega
    · exact Prod.ext ((h2 rfl c).trans (map_zero _).symm)
        (((h1 rfl c).trans hc).trans (map_zero _).symm)
  · obtain ⟨w, hw⟩ := (hbij (n := m + k) (by have := hz.ne_zero; omega)).surjective (0, d)
    obtain ⟨a, c, rfl⟩ := hz.exists_eq_cross_add_cross hY rfl w
    have e1 := congrArg Prod.fst hw
    have e2 := congrArg Prod.snd hw
    simp only [map_add, h0, h1, h2, add_zero, h3] at e1 e2
    exact ⟨c, by rw [← e2, e1, zero_add]⟩
  · refine subsingleton_of_forall_eq 0 fun d ↦ ?_
    obtain ⟨w, hw⟩ := (hbij hn).surjective (0, d)
    obtain ⟨a, rfl⟩ := hz.exists_eq_cross hY hnk w
    have e1 := congrArg Prod.fst hw
    have e2 := congrArg Prod.snd hw
    simp only [h0, h3] at e1 e2
    rw [← e2, e1]

end Clutching

/-! ### Spheres -/

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}

/-- The homology of the unit sphere of a space of dimension `k + 1`, `k ≥ 1`, is free on the class
of a point and a class of degree `k`. -/
theorem exists_isHomologySphereBasis_sphere (hE : finrank ℝ E = k + 1) (hk : k ≠ 0)
    {Z : Type u} [TopologicalSpace Z] (e : ContinuousMap.HomotopyEquiv Z (sphere (0 : E) 1))
    (u₀ : Z) : ∃ z : Homol R Z k, IsHomologySphereBasis (pointClass R u₀) z := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hS : PathConnectedSpace (sphere (0 : E) 1) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← finrank_eq_rank, hE]
    exact_mod_cast (by omega : 1 < k + 1 + 1)
  have hZ : PathConnectedSpace Z := e.symm.pathConnectedSpace
  let i (q : ℕ) : Homol R Z q ≃ₗ[R] Homol R (sphere (0 : E) 1) q :=
    (e.singularHomologyIso (ModuleCat.of R R) q).toLinearEquiv
  let r (q : ℕ) := (reducedSingularHomologySuccIso (ModuleCat.of R R) q).app
    (TopCat.of (sphere (0 : E) 1))
  let t : Homol R Z (k + 1) ≃ₗ[R] R := (i (k + 1)).trans ((r k).symm ≪≫
    reducedSingularHomologySphereIso (ModuleCat.of R R)
      ((stdOrthonormalBasis ℝ E).reindex (finCongr hE))).toLinearEquiv
  refine ⟨t.symm 1, hk, bijective_smul_pointClass u₀, ?_, fun q h0 hq ↦ ?_⟩
  · refine (congrArg Function.Bijective (funext fun s ↦ ?_)).mpr t.symm.bijective
    rw [← map_smul, smul_eq_mul, mul_one]
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have h1 := (isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of R R) hE hq).of_iso
      (r q).symm
    have : Subsingleton (Homol R (sphere (0 : E) 1) (q + 1)) :=
      ModuleCat.isZero_iff_subsingleton.1 h1
    exact (i (q + 1)).toEquiv.subsingleton

/-- The Moore loop space of a sphere of dimension `k + 1 ≥ 2` is path connected. -/
theorem pathConnectedSpace_sphereLoops (hE : finrank ℝ E = k + 2) (hk : k ≠ 0)
    (b : sphere (0 : E) 1) : PathConnectedSpace (MooreLoopSpace (sphere (0 : E) 1) b) :=
  have := pathConnectedSpace_loopSpace_sphere (n := k + 1) hE (by omega) b
  (MooreLoopSpace.homotopyEquivPath b).symm.pathConnectedSpace

/-- The homology of the Moore loop space of a sphere of dimension `k + 1 ≥ 2` is free. -/
theorem projective_homol_sphereLoops (hE : finrank ℝ E = k + 2) (hk : k ≠ 0)
    (b : sphere (0 : E) 1) (p : ℕ) :
    Module.Projective R (Homol R (MooreLoopSpace (sphere (0 : E) 1) b) p) := by
  by_cases h : k ∣ p
  · obtain ⟨j, rfl⟩ := h
    rw [mul_comm k j]
    exact .of_equiv (singularHomologyMooreLoopSpaceSphereIso (n := k + 1) hE (by omega) b R
      j).toLinearEquiv.symm
  · have : Subsingleton (Homol R (MooreLoopSpace (sphere (0 : E) 1) b) p) :=
      ModuleCat.isZero_iff_subsingleton.1
        (isZero_singularHomology_mooreLoopSpace_sphere (n := k + 1) hE (by omega) b R h)
    infer_instance

/-- **The homology of the loop space of a sphere of dimension `k + 1 ≥ 2` has a free generator in
degree `k`.** -/
theorem exists_isFreeGenerator_sphere (hE : finrank ℝ E = k + 2) (hk : k ≠ 0)
    (b : sphere (0 : E) 1) :
    ∃ x : Homol R (MooreLoopSpace (sphere (0 : E) 1) b) k, IsFreeGenerator x := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : PathConnectedSpace (sphere (0 : E) 1) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← finrank_eq_rank, hE]
    exact_mod_cast (by omega : 1 < k + 2)
  have := pathConnectedSpace_sphereLoops hE hk b
  have := contractibleSpace_sphere_compl_singleton b
  have := contractibleSpace_sphere_compl_singleton (-b)
  obtain ⟨g, hg⟩ := exists_pathFamily b _ (nullhomotopic_inclusion_sphere_compl_singleton b)
  obtain ⟨h, hh⟩ := exists_pathFamily b _ (nullhomotopic_inclusion_sphere_compl_singleton (-b))
  have hF : finrank ℝ (ℝ ∙ (b : E))ᗮ = k + 1 := by
    have h0 : (b : E) ≠ 0 := ne_zero_of_mem_unit_sphere b
    have : Fact (finrank ℝ E = (k + 1) + 1) := ⟨hE⟩
    exact Submodule.finrank_orthogonal_span_singleton h0
  have hS : PathConnectedSpace (sphere (0 : (ℝ ∙ (b : E))ᗮ) 1) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← finrank_eq_rank, hF]
    exact_mod_cast (by omega : 1 < k + 1)
  obtain ⟨u₀⟩ : Nonempty ↥({b}ᶜ ∩ {-b}ᶜ : Set (sphere (0 : E) 1)) :=
    hS.nonempty.map (equatorHomotopyEquiv b).symm
  obtain ⟨z, hz⟩ := exists_isHomologySphereBasis_sphere (R := R) hF hk (equatorHomotopyEquiv b) u₀
  refine ⟨_, isFreeGenerator_clutching g hg h hh isOpen_compl_singleton isOpen_compl_singleton ?_
    (projective_homol_sphereLoops hE hk b) hz⟩
  refine (compl_inter _ _).symm.trans
    ((congrArg compl (singleton_inter_eq_empty.2 ?_)).trans compl_empty)
  exact fun e ↦ ne_neg_of_mem_unit_sphere ℝ b (mem_singleton_iff.1 e)

/-- **Every basis of `H_k(ΩS^{k+1}; R)` is a free generator**, `k ≥ 1`: right multiplication by it
is an isomorphism `H_m → H_{m+k}` for all `m`. -/
theorem isFreeGenerator_sphere (hE : finrank ℝ E = k + 2) (hk : k ≠ 0) (b : sphere (0 : E) 1)
    {x : Homol R (MooreLoopSpace (sphere (0 : E) 1) b) k}
    (hx : Function.Bijective fun r : R ↦ r • x) : IsFreeGenerator x := by
  have := pathConnectedSpace_sphereLoops hE hk b
  obtain ⟨y, hy⟩ := exists_isFreeGenerator_sphere (R := R) hE hk b
  exact hy.of_bijective hx

/-- **`H_{kj}(ΩS^{k+1}; R)` is free on `xʲ`** for every basis `x` of `H_k(ΩS^{k+1}; R)`. -/
theorem bijective_smul_pow_sphere (hE : finrank ℝ E = k + 2) (hk : k ≠ 0) (b : sphere (0 : E) 1)
    {x : Homol R (MooreLoopSpace (sphere (0 : E) 1) b) k}
    (hx : Function.Bijective fun r : R ↦ r • x) (j : ℕ) :
    Function.Bijective fun r : R ↦ r • pontryaginPow x j :=
  have := pathConnectedSpace_sphereLoops hE hk b
  (isFreeGenerator_sphere hE hk b hx).bijective_smul_pow j

/-- **`Hₙ(ΩS^{k+1}; R) = 0`** if `k` does not divide `n`. -/
theorem subsingleton_homol_sphereLoops (hE : finrank ℝ E = k + 2) (hk : k ≠ 0)
    (b : sphere (0 : E) 1) {n : ℕ} (hn : ¬k ∣ n) :
    Subsingleton (Homol R (MooreLoopSpace (sphere (0 : E) 1) b) n) :=
  have ⟨_, hy⟩ := exists_isFreeGenerator_sphere (R := R) hE hk b
  hy.subsingleton hn

/-- **The homology of `ΩS^{k+1}`**, `k ≥ 1`, over any commutative ring `R`: there is a class
`x ∈ H_k` whose Pontryagin power `xʲ` is a basis of `H_{kj}` for every `j`, and the homology
vanishes in all degrees that are not divisible by `k`. -/
theorem exists_homology_sphereLoops (hE : finrank ℝ E = k + 2) (hk : k ≠ 0)
    (b : sphere (0 : E) 1) : ∃ x : Homol R (MooreLoopSpace (sphere (0 : E) 1) b) k,
      (∀ j, Function.Bijective fun r : R ↦ r • pontryaginPow x j) ∧
      ∀ n, ¬k ∣ n → Subsingleton (Homol R (MooreLoopSpace (sphere (0 : E) 1) b) n) := by
  have := pathConnectedSpace_sphereLoops hE hk b
  obtain ⟨x, hx⟩ := exists_isFreeGenerator_sphere (R := R) hE hk b
  exact ⟨x, hx.bijective_smul_pow, fun _ hn ↦ subsingleton_homol_sphereLoops hE hk b hn⟩

end TopComb.LoopHomology
