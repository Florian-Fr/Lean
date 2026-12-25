module

public import TopComb.LeraySchauder.FixedRows
import TopComb.Index.OrbitDegree.NormalModelExists
import TopComb.LeraySchauder.SubspaceReduction
import TopComb.Obstruction.DegreeCalculus

/-!
# Local models for the zeros of equivariant maps

A group `G` acts by linear isometries `τ` on `V` and `ρ` on `W`, two Euclidean spaces. Near a zero
with isotropy group `K` an equivariant map is described by its restriction to the vectors fixed by
`K` and by a map of the directions normal to them. If `V^K` and `W^K` have the same dimension, the
normal directions can be described by an **isotropy model** `TopComb.LeraySchauder.IsotropyModel`: a
`K`-equivariant map `V → W` that vanishes only at zero and is a linear isomorphism along `V^K`.

* `TopComb.LeraySchauder.exists_isotropyModel`: models exist if for the subgroups `L` of `K` that
  are isotropy groups in `K` the dimension of `V^L` is at most that of `W^L`;
* `TopComb.LeraySchauder.IsotropyModel.orbitCoeff`: the coefficient of the orbit type of `K` in the
  degree on the vectors fixed by `H`, a sum over the points of `G ⧸ K` fixed by `H`;
* `TopComb.LeraySchauder.IsotropyModel.rowDegree_ball`: the contribution of one zero to the degree
  on the vectors fixed by `H`;
* `TopComb.LeraySchauder.brouwerDegree_comp_of_unique_zero`: the degree of a composition whose outer
  map has one zero.

The coefficients are the numbers `α(K, H)` in Theorem 3.1 of A. Kushkuley and Z. Balanov, *Geometric
Methods in Degree Theory for Equivariant Maps* (1996), for maps of linear representations.
-/

@[expose] public section

noncomputable section

open Set Metric Module TauCeti TopComb.OrbitDegree TopologicalSpace

namespace TopComb.LeraySchauder

section Composition

private theorem brouwerDegree_comp_euclidean {d : ℕ}
    {h f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : Continuous h)
    (h0 : ∀ x, h x = 0 ↔ x = 0) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hf : ContinuousOn f Ω) (hK : IsCompact {x ∈ Ω | f x = 0}) :
    brouwerDegree (fun x => h (f x)) Ω 0 = brouwerDegree f Ω 0 * brouwerDegree h univ 0 := by
  let o := TopComb.euclidOrientation d
  have hd := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)
  have h1 : h 0 = 0 := (h0 0).2 rfl
  let U : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Ω, hΩ⟩
  let g : C(U, EuclideanSpace ℝ (Fin d)) :=
    ⟨fun x => f x.1, hf.comp_continuous continuous_subtype_val fun x => x.2⟩
  let h' : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) := ⟨h, hh⟩
  have hfib : h' ⁻¹' {h' 0} = {0} := by
    ext y
    change h y = h 0 ↔ y = 0
    rw [h1, h0]
  have hc : IsCompact (g ⁻¹' {0}) := by
    refine U.isOpenEmbedding'.isInducing.isCompact_iff.2 ?_
    convert hK using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · exact fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  change brouwerDegree (h ∘ f) Ω 0 = _
  rw [brouwerDegree_euclideanSpace_eq_localDegree o hΩ (hh.comp_continuousOn hf),
    brouwerDegree_euclideanSpace_eq_localDegree o hΩ hf,
    brouwerDegree_euclideanSpace_eq_localDegree o isOpen_univ hh.continuousOn]
  have h2 := HomologicalOrientation.localDegree_comp_of_fiber
    (o.comap U.isOpenEmbedding') o hd hd g h' hfib hc
  rw [show h' 0 = 0 from h1] at h2
  refine h2.trans ?_
  congr 1
  let Uu : Opens (EuclideanSpace ℝ (Fin d)) := ⟨univ, isOpen_univ⟩
  have hj : Topology.IsOpenEmbedding (⟨Subtype.val, continuous_subtype_val⟩ :
      C(Uu, EuclideanSpace ℝ (Fin d))) := Uu.isOpenEmbedding'
  rw [← HomologicalOrientation.localDegree_comap_comp o o hd hd hj h']
  · rfl
  · exact fun y _ => ⟨⟨y, mem_univ _⟩, rfl⟩

/-- **Composition with a map that has one zero.** If the continuous map `h` vanishes only at zero
and the zeros of `f` in the open set `Ω` form a compact set, the degree of `h ∘ f` on `Ω` is the
product of the degrees of `f` on `Ω` and of `h`. -/
theorem brouwerDegree_comp_of_unique_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {h f : E → E} (hh : Continuous h) (h0 : ∀ x, h x = 0 ↔ x = 0)
    {Ω : Set E} (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hK : IsCompact {x ∈ Ω | f x = 0}) :
    brouwerDegree (fun x => h (f x)) Ω 0 = brouwerDegree f Ω 0 * brouwerDegree h univ 0 := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := TopComb.euclidCoord E
  have key (k : E → E) (U : Set E) : brouwerDegree k U 0 =
      brouwerDegree (fun y => e (k (e.symm y))) (e '' U) 0 := by
    have h1 := brouwerDegree_conj_continuousLinearEquiv e k U 0
    rw [map_zero] at h1
    exact h1.symm
  rw [key _ Ω, key f Ω, key h univ, image_univ, e.surjective.range_eq]
  have h1 := brouwerDegree_comp_euclidean (h := fun y => e (h (e.symm y)))
    (f := fun y => e (f (e.symm y))) (Ω := e '' Ω) (by fun_prop)
    (fun x => by rw [map_eq_zero_iff _ e.injective, h0, map_eq_zero_iff _ e.symm.injective])
    (e.toHomeomorph.isOpen_image.2 hΩ) ?_ ?_
  · simpa only [ContinuousLinearEquiv.symm_apply_apply] using h1
  · refine e.continuous.comp_continuousOn (hf.comp e.symm.continuous.continuousOn ?_)
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  · convert hK.image e.continuous using 1
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h1⟩
      rw [ContinuousLinearEquiv.symm_apply_apply, map_eq_zero_iff _ e.injective] at h1
      exact ⟨x, ⟨hx, h1⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h1⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by rw [ContinuousLinearEquiv.symm_apply_apply, h1, map_zero]⟩

end Composition

variable {G V W : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **An isotropy model** for a subgroup `K`: a continuous `K`-equivariant map between two
orthogonal representations that vanishes only at zero and that is a linear isomorphism along the
vectors fixed by `K`. -/
structure IsotropyModel (τ : G →* (V ≃ₗᵢ[ℝ] V)) (ρ : G →* (W ≃ₗᵢ[ℝ] W)) (K : Subgroup G) where
  /-- The isomorphism of the spaces of fixed vectors. -/
  A : fixedVec τ K ≃L[ℝ] fixedVec ρ K
  /-- The map of the model. -/
  c : C(V, W)
  c_zero : c 0 = 0
  c_smul : ∀ k ∈ K, ∀ v, c (τ k v) = ρ k (c v)
  c_add : ∀ (u : fixedVec τ K) (v : V), c (u + v) = A u + c v
  eq_zero_of_c_eq_zero : ∀ v, c v = 0 → v = 0

namespace IsotropyModel

variable {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)} {K : Subgroup G}
  (D : IsotropyModel τ ρ K)

theorem c_eq_zero_iff {v : V} : D.c v = 0 ↔ v = 0 :=
  ⟨D.eq_zero_of_c_eq_zero v, fun h => h ▸ D.c_zero⟩

/-- The model at the point `g` of the orbit. -/
def translate (g : G) (x : V) : W := ρ g (D.c (τ g⁻¹ x))

theorem continuous_translate (g : G) : Continuous (D.translate g) :=
  (ρ g).continuous.comp (D.c.continuous.comp (τ g⁻¹).continuous)

theorem translate_eq_zero_iff (g : G) {x : V} : D.translate g x = 0 ↔ x = 0 := by
  rw [translate, LinearIsometryEquiv.map_eq_zero_iff, c_eq_zero_iff,
    LinearIsometryEquiv.map_eq_zero_iff]

theorem translate_mul (g : G) {k : G} (hk : k ∈ K) : D.translate (g * k) = D.translate g := by
  funext x
  rw [translate, translate, mul_inv_rev, rep_mul_apply k⁻¹, D.c_smul _ (K.inv_mem hk),
    rep_mul_apply g, rep_apply_inv_self]

/-- The translated model is equivariant under the conjugate group. -/
theorem translate_smul {g a : G} (ha : g⁻¹ * a * g ∈ K) (x : V) :
    D.translate g (τ a x) = ρ a (D.translate g x) := by
  have h1 : g⁻¹ * a = g⁻¹ * a * g * g⁻¹ := by group
  have h2 : g * (g⁻¹ * a * g) = a * g := by group
  rw [translate, translate, ← rep_mul_apply, h1, rep_mul_apply, D.c_smul _ ha, ← rep_mul_apply,
    h2, rep_mul_apply]

theorem translate_mem_fixedVec {H : Subgroup G} {g : G} (hg : ∀ a ∈ H, g⁻¹ * a * g ∈ K) {x : V}
    (hx : x ∈ fixedVec τ H) : D.translate g x ∈ fixedVec ρ H := fun a ha => by
  rw [← D.translate_smul (hg a ha), hx a ha]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {H : Subgroup G}

open Classical in
/-- **The coefficient of an orbit type.** The sum, over the points `g K` of the orbit `G ⧸ K` that
are fixed by `H`, of the degree on the vectors fixed by `H` of the model at this point. This is the
number `∑ α(K, g⁻¹ H g)` in the degree formula. -/
def orbitCoeff (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) : ℤ :=
  ∑ᶠ q : G ⧸ K, if ∀ a ∈ H, q.out⁻¹ * a * q.out ∈ K then
    rowDegree L (D.translate q.out) univ else 0

/-- **The contribution of a zero.** Let `h` be a map from the vectors fixed by `K` to vectors fixed
by `K` with only one zero `z` in the closed ball of radius `s`. Extend it by the model in the normal
directions, and translate the map by `g`. If `g⁻¹ H g ≤ K`, the degree on the vectors fixed by `H`
of the resulting map near `g z` is the product of the degree of `h` and of the degree of the
translated model. -/
theorem rowDegree_ball (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) {g : G}
    (hg : ∀ a ∈ H, g⁻¹ * a * g ∈ K) {h : fixedVec τ K → fixedVec ρ K} (hh : Continuous h)
    {z : fixedVec τ K} {s : ℝ} (hs : 0 < s) (hz : ∀ x ∈ closedBall z s, h x = 0 → x = z)
    {Θ : V → W} (hΘ : ∀ x ∈ ball (τ g z) s, Θ x = ρ g (D.c
      ((D.A.symm (h ((fixedVec τ K).orthogonalProjectionOnto (τ g⁻¹ x))) : V) +
        (τ g⁻¹ x - (fixedVec τ K).orthogonalProjectionOnto (τ g⁻¹ x))))) :
    rowDegree L Θ (ball (τ g z) s) =
      brouwerDegree (fun x => D.A.symm (h x)) (ball z s) 0 *
        rowDegree L (D.translate g) univ := by
  set P := (fixedVec τ K).orthogonalProjectionOnto with hP
  -- the source coordinate change
  let j : fixedVec τ K →ₗᵢ[ℝ] fixedVec τ H :=
    { toFun := fun u => ⟨τ g u, apply_mem_fixedVec hg u.2⟩
      map_add' := fun u v => Subtype.ext (map_add (τ g) _ _)
      map_smul' := fun c u => Subtype.ext (map_smul (τ g) _ _)
      norm_map' := fun u => (τ g).norm_map u }
  let k : fixedVec τ H → fixedVec τ K := fun x =>
    P (τ g⁻¹ x) - D.A.symm (h (P (τ g⁻¹ x)))
  have hk : Continuous k := by
    have h1 : Continuous fun x : fixedVec τ H => P (τ g⁻¹ x) :=
      P.continuous.comp ((τ g⁻¹).continuous.comp continuous_subtype_val)
    exact h1.sub (D.A.symm.continuous.comp (hh.comp h1))
  have hPj (q : fixedVec τ K) : P (τ g⁻¹ (j q)) = q := by
    change P (τ g⁻¹ (τ g q)) = q
    rw [rep_inv_apply_self]
    exact (fixedVec τ K).orthogonalProjectionOnto_mem_subspace_eq_self q
  let c : fixedVec τ H := j z
  have hset : (((↑) : fixedVec τ H → V) ⁻¹' ball (τ g z) s) = ball c s := by
    ext x
    rfl
  have hcz (x : fixedVec τ H) (hx : x ∈ closedBall c s) (h1 : x - j (k x) = 0) : x = c := by
    have h2 : x = j (k x) := sub_eq_zero.1 h1
    have h3 : P (τ g⁻¹ x) = k x := by conv_lhs => rw [h2, hPj]
    have h4 : D.A.symm (h (P (τ g⁻¹ x))) = 0 := by
      have : k x = P (τ g⁻¹ x) - D.A.symm (h (P (τ g⁻¹ x))) := rfl
      rw [← h3] at this
      exact sub_eq_self.1 this.symm
    have h5 : k x ∈ closedBall z s := by
      rw [mem_closedBall, ← j.dist_map]
      rw [h2] at hx
      exact hx
    rw [h3, map_eq_zero_iff _ D.A.symm.injective] at h4
    rw [h2, hz _ h5 h4]
  have hc0 : IsCompact {x ∈ ball c s | x - j (k x) = 0} := by
    have h1 : {x ∈ ball c s | x - j (k x) = 0} ⊆ {c} := fun x hx =>
      hcz x (ball_subset_closedBall hx.1) hx.2
    exact ((finite_singleton c).subset h1).isCompact
  have h1 : rowDegree L Θ (ball (τ g z) s) = brouwerDegree
      (fun x => rowMap L (D.translate g) (x - j (k x))) (ball c s) 0 := by
    rw [rowDegree, hset]
    refine brouwerDegree_congr_on fun x hx => ?_
    simp only [rowMap]
    rw [hΘ x hx]
    congr 3
    change _ = D.c (τ g⁻¹
      ((x : V) - τ g (P (τ g⁻¹ x) - D.A.symm (h (P (τ g⁻¹ x))) : fixedVec τ K)))
    congr 1
    rw [map_sub, rep_inv_apply_self, Submodule.coe_sub]
    abel
  rw [h1, brouwerDegree_comp_of_unique_zero (f := fun x => x - j (k x)) ?_ (fun x => ?_)
    isOpen_ball (continuous_id.sub (j.continuous.comp hk)).continuousOn hc0]
  · congr 1
    rw [brouwerDegree_id_sub_linearIsometry j isOpen_ball isBounded_ball hk.continuousOn
      fun x hx h2 => ?_]
    · have h2 : j ⁻¹' ball c s = ball z s := by
        ext q
        rw [mem_preimage, mem_ball, mem_ball, j.dist_map]
      rw [h2]
      refine brouwerDegree_congr_on fun q _ => ?_
      simp only [k]
      rw [hPj, sub_sub_cancel]
    · have h3 := hcz x (frontier_subset_closure.trans closure_ball_subset_closedBall hx)
        (sub_eq_zero.2 h2)
      rw [isOpen_ball.frontier_eq, h3] at hx
      exact hx.2 (mem_ball_self hs)
  · have := continuousOn_rowMap (U := univ) L (D.continuous_translate g).continuousOn
    rwa [preimage_univ, continuousOn_univ] at this
  · rw [rowMap_eq_zero_iff L (D.translate_mem_fixedVec hg x.2), translate_eq_zero_iff]
    exact Submodule.coe_eq_zero

end IsotropyModel

/-- **Existence of isotropy models.** Let `V^K` and `W^K` have the same dimension, and let
`dim V^L ≤ dim W^L` for the isotropy groups `L` of the action of `K` on `V`. There is an isotropy
model for `K`. -/
theorem exists_isotropyModel {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (τ : G →* (V ≃ₗᵢ[ℝ] V)) (ρ : G →* (W ≃ₗᵢ[ℝ] W)) (K : Subgroup G) [Finite K]
    (hK : finrank ℝ (fixedVec τ K) = finrank ℝ (fixedVec ρ K))
    (h : ∀ t : V, finrank ℝ (fixedVec τ (K ⊓ isotropyGroup τ t)) ≤
      finrank ℝ (fixedVec ρ (K ⊓ isotropyGroup τ t))) : Nonempty (IsotropyModel τ ρ K) := by
  have htop {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (σ : G →* (X ≃ₗᵢ[ℝ] X)) :
      fixedVec (σ.comp K.subtype) ⊤ = fixedVec σ K :=
    Submodule.ext fun v => ⟨fun hv k hk => hv ⟨k, hk⟩ (Subgroup.mem_top _),
      fun hv k _ => hv k k.2⟩
  let τK := τ.comp K.subtype
  let ρK := ρ.comp K.subtype
  have hsub {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (σ : G →* (X ≃ₗᵢ[ℝ] X))
      (t : V) (M : Subgroup K) (hM : ∀ k, k ∈ M ↔ τK k t = t) :
      fixedVec (σ.comp K.subtype) M = fixedVec σ (K ⊓ isotropyGroup τ t) :=
    Submodule.ext fun v => ⟨fun hv k hk => hv ⟨k, hk.1⟩ ((hM _).2 hk.2),
      fun hv k hk => hv k ⟨k.2, (hM k).1 hk⟩⟩
  obtain ⟨F, hF⟩ := exists_equivariant_sphere_map (restrictOrthogonal τK)
    (restrictOrthogonal ρK) fun t _ M hM => by
      have hM' (k : K) : k ∈ M ↔ τK k t = t := (hM k).trans Subtype.ext_iff
      have h1 := h t
      rw [← hsub τ t M hM', ← hsub ρ t M hM'] at h1
      have h2 := finrank_fixedVec_restrictOrthogonal τK M
      have h3 := finrank_fixedVec_restrictOrthogonal ρK M
      have h4 : finrank ℝ (fixedVec τK ⊤) = finrank ℝ (fixedVec τ K) := by rw [htop τ]
      have h5 : finrank ℝ (fixedVec ρK ⊤) = finrank ℝ (fixedVec ρ K) := by rw [htop ρ]
      change finrank ℝ (fixedVec τK M) ≤ finrank ℝ (fixedVec ρK M) at h1
      omega
  let S := fixedVec τK ⊤
  have hS : S = fixedVec τ K := htop τ
  let P := (fixedVec τ K).orthogonalProjectionOnto
  have hPu (u : fixedVec τ K) : P u = u :=
    (fixedVec τ K).orthogonalProjectionOnto_mem_subspace_eq_self u
  have hPk (k : G) (hk : k ∈ K) (v : V) : P (τ k v) = P v :=
    Subtype.ext (starProjection_rep (ρ := τ) hk v)
  let N (t : V) : Sᗮ := ⟨t - P t, by
    rw [hS]
    exact (fixedVec τ K).sub_starProjection_mem_orthogonal t⟩
  have hNk (k : K) (t : V) : N (τ k t) = restrictOrthogonal τK k (N t) := Subtype.ext (by
    change τ k t - (P (τ k t) : V) = τ k (t - P t)
    rw [hPk k k.2, map_sub, (P t).2 k k.2])
  have hNc : Continuous N := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_id.sub (continuous_subtype_val.comp P.continuous)
  have hcone (k : K) (x : Sᗮ) : EquivHopf.normalCone F (restrictOrthogonal τK k x) =
      restrictOrthogonal ρK k (EquivHopf.normalCone F x) := by
    by_cases hx : x = 0
    · rw [hx, map_zero, EquivHopf.normalCone_zero, map_zero]
    · let z : sphere (0 : Sᗮ) 1 := ⟨NormedSpace.normalize x,
        mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hx)⟩
      let z' : sphere (0 : Sᗮ) 1 := ⟨restrictOrthogonal τK k z, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp z.2⟩
      have hxz : x = ‖x‖ • (z : Sᗮ) := (NormedSpace.norm_smul_normalize x).symm
      have hxz' : restrictOrthogonal τK k x = ‖x‖ • (z' : Sᗮ) := by
        conv_lhs => rw [hxz, map_smul]
      rw [hxz', EquivHopf.normalCone_smul_coe F (norm_nonneg _)]
      conv_rhs => rw [hxz, EquivHopf.normalCone_smul_coe F (norm_nonneg _), map_smul]
      exact congrArg _ (hF k z z' rfl)
  let A : fixedVec τ K ≃L[ℝ] fixedVec ρ K := ContinuousLinearEquiv.ofFinrankEq hK
  have hdisj (a : fixedVec ρ K) (b : (fixedVec ρK ⊤)ᗮ) (hab : (a : W) + b = 0) :
      a = 0 ∧ b = 0 := by
    have hb : (b : W) ∈ (fixedVec ρ K)ᗮ := Submodule.orthogonal_le (htop ρ).ge b.2
    have h1 : (a : W) = -b := eq_neg_of_add_eq_zero_left hab
    have h2 : (a : W) = 0 := Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint _) _ a.2
      (h1 ▸ Submodule.neg_mem _ hb)
    refine ⟨Subtype.ext h2, Subtype.ext ?_⟩
    rw [h2, zero_add] at hab
    exact hab
  exact ⟨{
    A := A
    c := ⟨fun t => (A (P t) : W) + (EquivHopf.normalCone F (N t) : W), by fun_prop⟩
    c_zero := by
      have h1 : N 0 = 0 := Subtype.ext (by
        change (0 : V) - (P 0 : V) = 0
        rw [map_zero, Submodule.coe_zero, sub_zero])
      simp [h1]
    c_smul := fun k hk v => by
      change (A (P (τ k v)) : W) + (EquivHopf.normalCone F (N (τ k v)) : W) =
        ρ k ((A (P v) : W) + (EquivHopf.normalCone F (N v) : W))
      rw [hPk k hk, map_add, (A (P v)).2 k hk, hNk ⟨k, hk⟩ v, hcone]
      rfl
    c_add := fun u v => by
      have h1 : N (u + v) = N v := Subtype.ext (by
        change (u : V) + v - (P (u + v) : V) = v - P v
        rw [map_add, hPu, Submodule.coe_add]
        abel)
      change (A (P (u + v)) : W) + (EquivHopf.normalCone F (N (u + v)) : W) =
        A u + ((A (P v) : W) + (EquivHopf.normalCone F (N v) : W))
      rw [h1, map_add, hPu, map_add, Submodule.coe_add, add_assoc]
    eq_zero_of_c_eq_zero := fun v hv => by
      obtain ⟨h1, h2⟩ := hdisj _ _ hv
      rw [map_eq_zero_iff _ A.injective] at h1
      have h3 : v - (P v : V) = 0 :=
        congrArg Subtype.val ((EquivHopf.normalCone_eq_zero_iff F _).1 h2)
      rwa [h1, Submodule.coe_zero, sub_zero] at h3 }⟩

end TopComb.LeraySchauder
