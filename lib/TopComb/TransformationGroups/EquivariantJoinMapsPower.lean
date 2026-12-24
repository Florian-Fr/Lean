module

public import TopComb.TransformationGroups.EquivariantJoinMapsBasic
public import TopComb.LensSpace.JoinDegree

@[expose] public section

/-!
# Power maps and elements of finite order in homotopy groups

* `TopComb.sphereDegree_sphereRestrict_prod_real`: the degree of `f ⊕ id` on the unit sphere of
  `E ⊕ ℝ` is the degree of `f` on the unit sphere of `E`, for a norm-preserving and positively
  homogeneous map `f` of `E`, `dim E ≥ 2`.
* `TopComb.nullhomotopic_comp_of_pow_eq_one`: let `f : S → M` be a map on a sphere of dimension
  `N ≥ 1` and `r : S → S` a map of degree `d`. If `aᵈ = 1` for all `a ∈ π_N(M)`, then `f ∘ r` is
  null-homotopic.
* `TopComb.cylinderPow`: the power map `(v, s) ↦ (v⁽ᵠ⁾, s)` of the boundary of the cylinder
  `D(n) × [-1, 1]`, of degree `qⁿ`.
* `TopComb.JoinedOverSphere.exists_joinedOverDisk_pow`: let `x` and `y` be fixed points of a circle
  action on `M` which are joined over `S(n)`, `n ≥ 1`. If `π_{2n}(M)` is finite, then there is
  `q ≥ 1` such that `x` and `y` are joined over `D(n)` for the action `(c, z) ↦ cᵠ z`
  (G. E. Bredon, *Introduction to Compact Transformation Groups*, p. 364).
-/

noncomputable section

open Metric Set Topology unitInterval WithLp Module TauCeti

namespace TopComb

/-! ### The degree of `f ⊕ id` -/

section Suspension

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The map `f ⊕ g` on the `L²`-product. -/
def prodMapL2 {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (f : C(E₁, E₁))
    (g : C(E₂, E₂)) : C(WithLp 2 (E₁ × E₂), WithLp 2 (E₁ × E₂)) :=
  ⟨fun x => toLp 2 (f x.fst, g x.snd), (prod_continuous_toLp 2 _ _).comp
    ((f.continuous.comp (WithLp.continuous_fst 2 _ _)).prodMk
      (g.continuous.comp (WithLp.continuous_snd 2 _ _)))⟩

theorem norm_prodMapL2 {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : C(E₁, E₁)} {g : C(E₂, E₂)} (hf : ∀ x, ‖f x‖ = ‖x‖) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (x : WithLp 2 (E₁ × E₂)) : ‖prodMapL2 f g x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖f x.fst‖ ^ 2 + ‖g x.snd‖ ^ 2 = _
  rw [hf, hg]

/-- The isometry `(E ⊕ ℝ) ⊕ ℂ = E ⊕ (ℝ ⊕ ℂ)`. -/
def assocIsometry (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    WithLp 2 (WithLp 2 (E × ℝ) × ℂ) ≃ₗᵢ[ℝ] WithLp 2 (E × WithLp 2 (ℝ × ℂ)) where
  toFun x := toLp 2 (x.fst.fst, toLp 2 (x.fst.snd, x.snd))
  invFun y := toLp 2 (toLp 2 (y.fst, y.snd.fst), y.snd.snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2 x, WithLp.prod_norm_sq_eq_of_L2 x.fst]
    refine (WithLp.prod_norm_sq_eq_of_L2 _).trans ?_
    refine (congrArg (‖x.fst.fst‖ ^ 2 + ·) (WithLp.prod_norm_sq_eq_of_L2 _)).trans ?_
    exact (add_assoc _ _ _).symm

/-- **The degree of `f ⊕ id` on the unit sphere of `E ⊕ ℝ`** is the degree of `f`. -/
theorem sphereDegree_sphereRestrict_prod_real [Nontrivial E] (hE : 2 ≤ finrank ℝ E) {f : C(E, E)}
    (hf : ∀ x, ‖f x‖ = ‖x‖) (hs : ∀ c : ℝ, 0 ≤ c → ∀ x, f (c • x) = c • f x) :
    (sphereRestrict (prodMapL2 f (.id ℝ)) (norm_prodMapL2 hf fun _ => rfl)).sphereDegree =
      (sphereRestrict f hf).sphereDegree := by
  have h1 : 2 ≤ finrank ℝ (WithLp 2 (E × ℝ)) := by
    rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, finrank_prod, finrank_self]
    omega
  have h2 : 2 ≤ finrank ℝ (WithLp 2 (ℝ × ℂ)) := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq, finrank_prod, finrank_self,
      Complex.finrank_real_complex]
    omega
  have hid : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [Nontrivial V], (sphereRestrict (.id V) fun _ => rfl).sphereDegree = 1 := fun {V} _ _ _ _ =>
    ContinuousMap.sphereDegree_id
  let F := prodMapL2 (prodMapL2 f (.id ℝ)) (.id ℂ)
  have hF : ∀ x, ‖F x‖ = ‖x‖ := norm_prodMapL2 (norm_prodMapL2 hf fun _ => rfl) fun _ => rfl
  have ha : (sphereRestrict F hF).sphereDegree =
      (sphereRestrict (prodMapL2 f (.id ℝ)) (norm_prodMapL2 hf fun _ => rfl)).sphereDegree *
        (sphereRestrict (.id ℂ) fun _ => rfl).sphereDegree :=
    sphereDegree_sphereRestrict_prod (.refl ℝ _) h1 Complex.finrank_real_complex.ge hF _ _
      (fun c hc x => congrArg (fun z => toLp 2 (z, c • x.snd)) (hs c hc x.fst))
      (fun _ _ _ => rfl) fun _ => rfl
  have hb : (sphereRestrict F hF).sphereDegree = (sphereRestrict f hf).sphereDegree *
        (sphereRestrict (.id (WithLp 2 (ℝ × ℂ))) fun _ => rfl).sphereDegree :=
    sphereDegree_sphereRestrict_prod (assocIsometry E) hE h2 hF _ _ hs
      (fun _ _ _ => rfl) fun _ => rfl
  rw [hid, mul_one] at ha hb
  exact ha.symm.trans hb

end Suspension

/-! ### Composition with a map of given degree -/

section Order

variable {M : Type*} [TopologicalSpace M]

theorem nullhomotopic_comp_sphereDegreeMap {m : ℕ} {d : ℤ}
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, M))
    (h : ∀ a : HomotopyGroup (Fin (m + 1)) M (f (sphereNorthPole (m + 1))), a ^ d = 1) :
    (f.comp (sphereDegreeMap (m + 1) d)).Nullhomotopic := by
  let ι : HomotopyGroup (Fin (m + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
    (sphereNorthPole (m + 1)) := Quotient.mk _ (sphereGenLoop (m + 1))
  let p := (Additive.toMul (d • Additive.ofMul ι)).out
  have hp : (⟦p⟧ : HomotopyGroup (Fin (m + 1)) _ _) = ι ^ d := Quotient.out_eq _
  have h1 : f.comp (sphereDegreeMap (m + 1) d) = GenLoop.toSphere (GenLoop.map f rfl p) := by
    rw [GenLoop.toSphere_map, sphereDegreeMap_def]
  rw [h1, ← HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere]
  have h2 : (⟦GenLoop.map f rfl p⟧ : HomotopyGroup (Fin (m + 1)) M _) =
      HomotopyGroup.mapHom f rfl (⟦p⟧ : HomotopyGroup (Fin (m + 1)) _ _) := rfl
  rw [h2, hp, map_zpow, h]

/-- **Composition with a map whose degree annihilates the homotopy group.** Let `f` be a map on a
sphere of dimension `N ≥ 1` and `r` a self-map of the sphere of degree `d`. If `aᵈ = 1` for all
elements of the groups `π_N(M, z)`, then `f ∘ r` is null-homotopic: its class is `f_*(d ι)` for the
class `ι` of the identity. -/
theorem nullhomotopic_comp_of_pow_eq_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {m : ℕ} (hE : finrank ℝ E = m + 2)
    (f : C(sphere (0 : E) 1, M)) (r : C(sphere (0 : E) 1, sphere (0 : E) 1))
    (h : ∀ z : M, ∀ a : HomotopyGroup (Fin (m + 1)) M z, a ^ r.sphereDegree = 1) :
    (f.comp r).Nullhomotopic := by
  let e : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ≃ₜ sphere (0 : E) 1 :=
    sphereHomeomorphOfFinrankEq (finrank_euclideanSpace_fin.trans hE.symm)
  let r' := ContinuousMap.comp ⟨e.symm, e.symm.continuous⟩ (r.comp ⟨e, e.continuous⟩)
  have h1 : r'.sphereDegree = r.sphereDegree := r.sphereDegree_conj_homeomorph e.symm
  have h2 : r'.Homotopic (sphereDegreeMap (m + 1) r.sphereDegree) :=
    (ContinuousMap.homotopic_iff_sphereDegree_eq_euclideanSpace_succ).2
      (h1.trans (sphereDegree_sphereDegreeMap_succ m _).symm)
  let f' : C(_, M) := f.comp ⟨e, e.continuous⟩
  have h3 : f.comp r = (f'.comp r').comp ⟨e.symm, e.symm.continuous⟩ := by
    ext z
    change f (r z) = f (e (e.symm (r (e (e.symm z)))))
    rw [e.apply_symm_apply, e.apply_symm_apply]
  obtain ⟨c, hc⟩ := nullhomotopic_comp_sphereDegreeMap f' (h _)
  rw [h3]
  exact ContinuousMap.Nullhomotopic.comp_left
    ⟨c, (ContinuousMap.Homotopic.comp (.refl f') h2).trans hc⟩ _

end Order

/-! ### The power map of the boundary of the cylinder -/

section Power

variable {n : ℕ}

/-- The power map `(v, s) ↦ (v⁽ᵠ⁾, s)` of `ℂⁿ × ℝ`. -/
def cylinderPowFun (n q : ℕ) :
    C(EuclideanSpace ℂ (Fin n) × ℝ, EuclideanSpace ℂ (Fin n) × ℝ) :=
  (coordPow fun _ => (q : ℤ)).prodMap (.id ℝ)

theorem norm_cylinderPowFun (n q : ℕ) (x : EuclideanSpace ℂ (Fin n) × ℝ) :
    ‖cylinderPowFun n q x‖ = ‖x‖ :=
  congrArg (max · ‖x.2‖) (norm_coordPow _ x.1)

/-- The power map `(v, s) ↦ (v⁽ᵠ⁾, s)` of the boundary of the cylinder `D(n) × [-1, 1]`. -/
def cylinderPow (n q : ℕ) : C(CylinderBoundary n, CylinderBoundary n) :=
  sphereRestrict (cylinderPowFun n q) (norm_cylinderPowFun n q)

/-- The linear isomorphism from `ℂⁿ × ℝ` with the maximum norm to the `L²`-product. -/
def cylinderEquivL2 (n : ℕ) :
    (EuclideanSpace ℂ (Fin n) × ℝ) ≃L[ℝ] WithLp 2 (EuclideanSpace ℂ (Fin n) × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm

/-- **The degree of the power map** of the boundary of the cylinder is `qⁿ`. -/
theorem sphereDegree_cylinderPow (q : ℕ) :
    (cylinderPow (n + 1) q).sphereDegree = (q : ℤ) ^ (n + 1) := by
  let f : C(EuclideanSpace ℂ (Fin (n + 1)), EuclideanSpace ℂ (Fin (n + 1))) :=
    coordPow fun _ => (q : ℤ)
  have hf : ∀ x, ‖f x‖ = ‖x‖ := norm_coordPow _
  let f' := sphereRestrict (prodMapL2 f (.id ℝ)) (norm_prodMapL2 hf fun _ => rfl)
  have hd : f'.sphereDegree = (q : ℤ) ^ (n + 1) := by
    have h1 := sphereDegree_sphereRestrict_prod_real
      (by rw [finrank_real_euclideanSpace_complex]; omega) hf fun c hc x => coordPow_smul _ hc x
    have h2 := sphereDegree_spherePow (k := n) fun _ => (q : ℤ)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    exact h1.trans h2
  let e := unitSphereHomeomorph (cylinderEquivL2 (n + 1))
  have h3 : ContinuousMap.comp ⟨e, e.continuous⟩
      ((cylinderPow (n + 1) q).comp ⟨e.symm, e.symm.continuous⟩) = f' := by
    ext1 z
    obtain ⟨x, rfl⟩ := e.surjective z
    change e (cylinderPow (n + 1) q (e.symm (e x))) = f' (e x)
    rw [e.symm_apply_apply]
    refine Subtype.ext ?_
    set L := cylinderEquivL2 (n + 1)
    have h4 : L (cylinderPow (n + 1) q x) = prodMapL2 f (.id ℝ) (L x) := rfl
    have h5 : ‖prodMapL2 f (.id ℝ) (L x)‖ = ‖L x‖ := norm_prodMapL2 hf (fun _ => rfl) _
    change ‖L (cylinderPow (n + 1) q x)‖⁻¹ • L (cylinderPow (n + 1) q x) =
      prodMapL2 f (.id ℝ) (‖L x‖⁻¹ • L x)
    rw [h4, h5]
    have h6 : 0 ≤ ‖L x‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
    exact (congrArg (fun z => toLp 2 (z, ‖L x‖⁻¹ • (L x).snd)) (coordPow_smul _ h6 (L x).fst)).symm
  rw [← hd, ← h3]
  exact ((cylinderPow (n + 1) q).sphereDegree_conj_homeomorph e).symm

variable {M : Type*} [TopologicalSpace M] {x y : M}

theorem spherePow_smul (q : ℕ) (c : UnitC) (v : CSphere n) :
    spherePow (fun _ => (q : ℤ)) (c • v) = c ^ q • spherePow (fun _ => (q : ℤ)) v := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [spherePow_apply]
  change radialPow q ((c : ℂ) * (v : EuclideanSpace ℂ (Fin n)) i) =
    ((c ^ q : UnitC) : ℂ) * (spherePow (fun _ => (q : ℤ)) v : EuclideanSpace ℂ (Fin n)) i
  rw [radialPow_mul _ (mem_sphere_zero_iff_norm.1 c.2), spherePow_apply, zpow_natCast,
    Metric.unitSphere.coe_pow]

/-- **Elements of finite order do not obstruct after a change of the action.** Let `x` and `y` be
joined over the sphere `S(n)`, `n ≥ 1`, where the circle acts on `M` by `a`. If `π_{2n}(M)` is
finite, then there is `q ≥ 1` such that `x` and `y` are joined over the disk `D(n)` for the action
`c ↦ a(c^q)` (G. E. Bredon, *Introduction to Compact Transformation Groups*, p. 364). -/
theorem JoinedOverSphere.exists_joinedOverDisk_pow {a : UnitC → M → M}
    (h : JoinedOverSphere (fun c : UnitC => c) a (n + 1) x y)
    (hM : ∃ q : ℕ, 0 < q ∧ ∀ z : M, ∀ b : HomotopyGroup (Fin (2 * n + 1 + 1)) M z, b ^ q = 1) :
    ∃ q : ℕ, 0 < q ∧ JoinedOverDisk (fun c : UnitC => c) (fun c => a (c ^ q)) (n + 1) x y := by
  obtain ⟨F, hF, h0, h1⟩ := h
  obtain ⟨q, hq, hb⟩ := hM
  let F' : C(CSphere (n + 1) × I, M) :=
    ⟨fun p => F (spherePow (fun _ => (q : ℤ)) p.1, p.2), by fun_prop⟩
  have hF' : ∀ v t, F' (v, t) = F (spherePow (fun _ => (q : ℤ)) v, t) := fun _ _ => rfl
  have h0' : ∀ v, F' (v, 0) = x := fun v => h0 _
  have h1' : ∀ v, F' (v, 1) = y := fun v => h1 _
  have h2 : boundaryMap F' h0' h1' = (boundaryMap F h0 h1).comp (cylinderPow (n + 1) q) := by
    ext p
    have hp : ‖(cylinderPow (n + 1) q p).1.1‖ = ‖p.1.1‖ := norm_coordPow _ _
    change cylinderBoundaryFun F' x y p = cylinderBoundaryFun F x y (cylinderPow (n + 1) q p)
    by_cases h3 : ‖p.1.1‖ = 1
    · rw [cylinderBoundaryFun_of_norm F' h3, cylinderBoundaryFun_of_norm F (hp.trans h3)]
      rfl
    · rcases (cylinderBoundary_cases p).resolve_left h3 with h4 | h4
      · exact (cylinderBoundaryFun_top F' h1' h4).trans
          (cylinderBoundaryFun_top F h1 (p := cylinderPow (n + 1) q p) h4).symm
      · exact (cylinderBoundaryFun_bottom F' h0' h4).trans
          (cylinderBoundaryFun_bottom F h0 (p := cylinderPow (n + 1) q p) h4).symm
  have h3 : (boundaryMap F' h0' h1').Nullhomotopic := by
    rw [h2]
    refine nullhomotopic_comp_of_pow_eq_one (m := 2 * n + 1) (finrank_cylinder _) _ _ fun z b => ?_
    rw [sphereDegree_cylinderPow, ← Nat.cast_pow, zpow_natCast, pow_succ', pow_mul, hb, one_pow]
  obtain ⟨Φ, hΦ, h4, h5⟩ := exists_extension_of_nullhomotopic F' h0' h1' h3
  refine ⟨q, hq, Φ, fun c v t => ?_, h4, h5⟩
  rw [hΦ, hΦ, hF', hF', spherePow_smul, hF]

end Power

end TopComb
