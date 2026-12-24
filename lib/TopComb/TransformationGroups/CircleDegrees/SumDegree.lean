module

public import TopComb.TransformationGroups.CircleDegrees.RepresentationDegree
public import TopComb.TransformationGroups.CircleDegrees.DirectSums

/-!
# Direct sums of unitary representations and joins of equivariant maps

Let `f : S(V) → S(W)` and `f' : S(V') → S(W')` be equivariant maps between unit spheres of unitary
representations. Their join is an equivariant map `S(V ⊕ V') → S(W ⊕ W')`, and
`d((f * f')^H) = d(f^H) d(f'^H)` if `dim V^H = dim W^H` and `dim V'^H = dim W'^H`.
-/

@[expose] public section

noncomputable section

open Metric Module

namespace TopComb

section ComplexDegree

variable {V W V' W' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V'] [NormedAddCommGroup W']
  [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']

private theorem degree_prod_euclidean {m n : ℕ}
    (f : RadialMap (EuclideanSpace ℂ (Fin m)) (EuclideanSpace ℂ (Fin m)))
    (f' : RadialMap (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))) :
    (f.prod f').degree = f.degree * f'.degree := by
  have hd (k : ℕ) : finrank ℝ (EuclideanSpace ℂ (Fin k)) = 2 * k := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [RadialMap.degree_prod_of_subsingleton, RadialMap.degree_of_subsingleton f, one_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let e : WithLp 2 (EuclideanSpace ℂ (Fin m) × EuclideanSpace ℂ (Fin 0)) ≃ₗᵢ[ℝ]
        WithLp 2 (EuclideanSpace ℂ (Fin 0) × EuclideanSpace ℂ (Fin m)) :=
      LinearIsometryEquiv.withLpProdComm 2 ℝ _ _
    rw [← RadialMap.degree_conj e (f.prod f') (f'.prod f) fun x ↦ rfl,
      RadialMap.degree_prod_of_subsingleton, RadialMap.degree_of_subsingleton f', mul_one]
  · exact RadialMap.degree_prod (by rw [hd]; omega) (by rw [hd]; omega) f f'

/-- The degree of the direct sum of two radial maps is the product of the degrees, for spaces with
`dim V = dim W` and `dim V' = dim W'`. -/
theorem RadialMap.complexDegree_prod (h : finrank ℂ V = finrank ℂ W)
    (h' : finrank ℂ V' = finrank ℂ W') (f : RadialMap V W) (f' : RadialMap V' W') :
    RadialMap.complexDegree (V := WithLp 2 (V × V')) (W := WithLp 2 (W × W')) (f.prod f') =
      f.complexDegree * f'.complexDegree := by
  let J := isometryOfFinrankEq h
  let J' := isometryOfFinrankEq h'
  let e := (stdOrthonormalBasis ℂ V).repr
  let e' := (stdOrthonormalBasis ℂ V').repr
  let i := realIsometry e
  let i' := realIsometry e'
  let j := realIsometry (J.symm.trans e)
  let j' := realIsometry (J'.symm.trans e')
  rw [complexDegree_eq J i j (fun v ↦ congrArg e (J.symm_apply_apply v)) f,
    complexDegree_eq J' i' j' (fun v ↦ congrArg e' (J'.symm_apply_apply v)) f',
    ← degree_prod_euclidean,
    complexDegree_eq (LinearIsometryEquiv.withLpProdCongr 2 J J')
      (realIsometry (LinearIsometryEquiv.withLpProdCongr 2 e e'))
      (realIsometry (LinearIsometryEquiv.withLpProdCongr 2 (J.symm.trans e) (J'.symm.trans e')))
      (fun v ↦ by
        change WithLp.toLp 2 (e (J.symm (J v.fst)), e' (J'.symm (J' v.snd))) =
          WithLp.toLp 2 (e v.fst, e' v.snd)
        rw [J.symm_apply_apply, J'.symm_apply_apply])]
  exact congrArg degree (RadialMap.ext fun x ↦ rfl)

end ComplexDegree

namespace UnitaryRep

variable {G : Type*} [Group G] {V W X V' W' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)} {τ : G →* (X ≃ₗᵢ[ℂ] X)}
  {ρ' : G →* (V' ≃ₗᵢ[ℂ] V')} {σ' : G →* (W' ≃ₗᵢ[ℂ] W')}

/-- The map of unit spheres given by an equivariant radial map. -/
def ofRadial (F : RadialMap V W) (hF : ∀ g v, F (ρ g v) = σ g (F v)) :
    EquivariantMap G (Sphere ρ) (Sphere σ) where
  toFun := F.sphereMap
  continuous_toFun := F.sphereMap.continuous
  map_smul' g x := Subtype.ext (hF g (x : V))

/-- The radial extension of the map of spheres given by an equivariant radial map `F` is `F`. -/
@[simp]
theorem radial_ofRadial (F : RadialMap V W) (hF : ∀ g v, F (ρ g v) = σ g (F v)) :
    radial (ofRadial F hF) = F :=
  RadialMap.ext_sphere fun x ↦ RadialMap.ofSphereMap_coe _ x

/-- The composition of equivariant maps of unit spheres. -/
def compMap (g : EquivariantMap G (Sphere σ) (Sphere τ))
    (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    EquivariantMap G (Sphere ρ) (Sphere τ) :=
  ofRadial ((radial g).comp (radial f)) fun z v ↦ by
    change radial g (radial f (ρ z v)) = τ z (radial g (radial f v))
    rw [radial_equivariant, radial_equivariant]

/-- The value of a composition of equivariant maps of unit spheres. -/
theorem compMap_apply (g : EquivariantMap G (Sphere σ) (Sphere τ))
    (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (x : Sphere ρ) : compMap g f x = g (f x) :=
  Sphere.ext (by
    change radial g (radial f x) = _
    rw [radial_coe, radial_coe])

variable (ρ ρ') in
/-- The direct sum of two unitary representations. -/
def sumRep : G →* (WithLp 2 (V × V') ≃ₗᵢ[ℂ] WithLp 2 (V × V')) where
  toFun g := LinearIsometryEquiv.withLpProdCongr 2 (ρ g) (ρ' g)
  map_one' := LinearIsometryEquiv.ext fun x ↦ by
    change WithLp.toLp 2 (ρ 1 x.fst, ρ' 1 x.snd) = x
    rw [map_one, map_one]
    rfl
  map_mul' g h := LinearIsometryEquiv.ext fun x ↦ by
    change WithLp.toLp 2 (ρ (g * h) x.fst, ρ' (g * h) x.snd) = _
    rw [map_mul, map_mul]
    rfl

/-- The action of `G` on a direct sum of representations. -/
theorem sumRep_apply (g : G) (x : WithLp 2 (V × V')) :
    sumRep ρ ρ' g x = WithLp.toLp 2 (ρ g x.fst, ρ' g x.snd) := rfl

/-- The join `S(V ⊕ V') → S(W ⊕ W')` of two equivariant maps. -/
def joinMap (f : EquivariantMap G (Sphere ρ) (Sphere σ))
    (f' : EquivariantMap G (Sphere ρ') (Sphere σ')) :
    EquivariantMap G (Sphere (sumRep ρ ρ')) (Sphere (sumRep σ σ')) :=
  ofRadial ((radial f).prod (radial f')) fun g x ↦ by
    change WithLp.toLp 2 (radial f (ρ g x.fst), radial f' (ρ' g x.snd)) =
      WithLp.toLp 2 (σ g (radial f x.fst), σ' g (radial f' x.snd))
    rw [radial_equivariant, radial_equivariant]

/-- The identification `(V ⊕ V')^H = V^H ⊕ V'^H`. -/
def fixedSumEquiv (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (ρ' : G →* (V' ≃ₗᵢ[ℂ] V')) (H : Subgroup G) :
    fixed (sumRep ρ ρ') H ≃ₗᵢ[ℂ] WithLp 2 (fixed ρ H × fixed ρ' H) where
  toFun x := WithLp.toLp 2
    (⟨(x : WithLp 2 (V × V')).fst, fun g hg ↦ congrArg (WithLp.fst (p := 2)) (x.2 g hg)⟩,
      ⟨(x : WithLp 2 (V × V')).snd, fun g hg ↦ congrArg (WithLp.snd (p := 2)) (x.2 g hg)⟩)
  invFun y := ⟨WithLp.toLp 2 ((y.fst : V), (y.snd : V')), fun g hg ↦
    congrArg (WithLp.toLp 2) (Prod.ext (y.fst.2 g hg) (y.snd.2 g hg))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    exact (WithLp.prod_norm_sq_eq_of_L2 _).trans
      (WithLp.prod_norm_sq_eq_of_L2 (x : WithLp 2 (V × V'))).symm

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ X]
  [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']

/-- A map `f` with `d(f^H) ≠ 0` can only exist if `dim V^H = dim W^H`. -/
theorem finrank_fixed_eq_of_fixedDegree_ne_zero {f : EquivariantMap G (Sphere ρ) (Sphere σ)}
    {H : Subgroup G} (h : fixedDegree f H ≠ 0) :
    finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H) := by
  by_contra hne
  exact h (RadialMap.complexDegree_of_finrank_ne (Ne.symm hne) _)

/-- The dimension of the fixed space of a direct sum is the sum of the dimensions. -/
theorem finrank_fixed_sumRep (H : Subgroup G) : finrank ℂ (fixed (sumRep ρ ρ') H) =
    finrank ℂ (fixed ρ H) + finrank ℂ (fixed ρ' H) := by
  rw [(fixedSumEquiv ρ ρ' H).toLinearEquiv.finrank_eq,
    (WithLp.linearEquiv 2 ℂ (fixed ρ H × fixed ρ' H)).finrank_eq, finrank_prod]

/-- The degrees of the fixed point maps are multiplicative under composition. -/
theorem fixedDegree_compMap {H : Subgroup G} (h : finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    (h' : finrank ℂ (fixed σ H) = finrank ℂ (fixed τ H))
    (g : EquivariantMap G (Sphere σ) (Sphere τ)) (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    fixedDegree (compMap g f) H = fixedDegree g H * fixedDegree f H := by
  rw [fixedDegree_eq, fixedDegree_eq, fixedDegree_eq, ← RadialMap.complexDegree_comp h h']
  refine congrArg RadialMap.complexDegree (RadialMap.ext fun v ↦ Subtype.ext ?_)
  exact DFunLike.congr_fun (radial_ofRadial ((radial g).comp (radial f)) _) (v : V)

/-- The degrees of the fixed point maps are multiplicative for joins. -/
theorem fixedDegree_joinMap {H : Subgroup G} (h : finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    (h' : finrank ℂ (fixed ρ' H) = finrank ℂ (fixed σ' H))
    (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (f' : EquivariantMap G (Sphere ρ') (Sphere σ')) :
    fixedDegree (joinMap f f') H = fixedDegree f H * fixedDegree f' H := by
  rw [fixedDegree_eq, fixedDegree_eq, fixedDegree_eq, ← RadialMap.complexDegree_prod h h']
  refine (RadialMap.complexDegree_congr (fixedSumEquiv ρ ρ' H) (fixedSumEquiv σ σ' H) _ _
    fun v ↦ (fixedSumEquiv σ σ' H).symm.injective (Subtype.ext ?_)).symm
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact (DFunLike.congr_fun (radial_ofRadial ((radial f).prod (radial f')) _)
    (v : WithLp 2 (V × V'))).symm

/-- The identity has degree one on all fixed point sets. -/
theorem fixedDegree_id (H : Subgroup G) :
    fixedDegree (ofRadial (ρ := ρ) (σ := ρ) (RadialMap.id V) fun _ _ ↦ rfl) H = 1 := by
  rw [fixedDegree_eq, ← RadialMap.complexDegree_id (V := fixed ρ H)]
  refine congrArg RadialMap.complexDegree (RadialMap.ext fun v ↦ Subtype.ext ?_)
  exact DFunLike.congr_fun (radial_ofRadial (RadialMap.id V) _) (v : V)

end UnitaryRep

end TopComb
