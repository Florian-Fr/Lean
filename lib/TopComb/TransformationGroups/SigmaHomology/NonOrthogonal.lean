module

public import TopComb.TransformationGroups.SigmaHomology.Homology
public import TopComb.TransformationGroups.SigmaSpaceFixed
public import TopComb.TransformationGroups.SigmaSpaceSpheres
public import TopComb.TransformationGroups.SigmaSpaceSymmetry
public import TopComb.TransformationGroups.HalfTurnPieces
public import TopComb.TransformationGroups.OverHigherDisksFrames

/-!
# The actions on `Σ_k^{2n-1}` which are not orthogonal

Section I.7 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 52–54. An action of a group `G` on a space `X` is **orthogonal**
(`TopComb.IsOrthogonalSphere G X`) if `X` is equivariantly homeomorphic to the unit sphere of a
finite-dimensional orthogonal representation of `G`. The fixed point sets of such an action are
spheres (`TopComb.IsOrthogonalSphere.exists_fixedPoints_homeomorph`), whereas the fixed point set
of a subgroup `H ⊆ O(n)` with `F(H, ℝⁿ) = ℝʳ` on `Σ_k^{2n-1}` is `Σ_k^{2r-1}`, whose homology is not
that of a sphere for even `r ≥ 2` and `k ≠ ±1`.

* `TopComb.not_isOrthogonalSphere_sigmaSpace`: the general statement, for every subgroup of `O(n)`
  containing `H`.
* `TopComb.isOrthogonalSphere_sigmaSpace_iff`: the action of `O(n)` on `Σ_k^{2n-1}`, `n ≥ 2`, is
  orthogonal if and only if `k = ±1`.
* `TopComb.not_isOrthogonalSphere_orthogonalStabilizer`: the restrictions to `O(r)`, `r ≥ 1`, for
  odd `n`.
* `TopComb.not_isOrthogonalSphere_specialStabilizer`: the restrictions to `SO(r)`, `r ≥ 3`, for odd
  `n ≥ 5`.
* `TopComb.SigmaSpace.orbit_special_eq`: `SO(n)` and `O(n)` have the same orbits on `Σ_k^{2n-1}`,
  `n ≥ 3`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix Module TauCeti

open scoped RealInnerProductSpace

namespace TopComb

open IntegralHomology

/-! ### Homology of unit spheres of all dimensions -/

/-- `H_q(S^{d-1}; ℤ) = 0` for `q ≠ 0, d - 1`, `d ≥ 0`. -/
theorem UnitSph.subsingleton_homology_of_ne {d q : ℕ} (h₀ : q ≠ 0) (h₁ : q + 1 ≠ d) :
    Subsingleton (IntegralHomology q (UnitSph d)) := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    have h : CategoryTheory.Limits.IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ)
        (m + 1)).obj (TopCat.of (UnitSph d))) := by
      interval_cases d
      · have : IsEmpty (UnitSph 0) :=
          Set.isEmpty_coe_sort.2 (sphere_eq_empty_of_subsingleton one_ne_zero)
        exact isZero_reducedSingularHomologyFunctor_of_isEmpty _ _ _
      · exact isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of ℤ ℤ)
          (E := EuclideanSpace ℝ (Fin 1)) (n := 0) finrank_euclideanSpace_fin h₀
    exact ModuleCat.subsingleton_of_isZero (h.of_iso
      ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) m).app (TopCat.of (UnitSph d))).symm)
  · exact UnitSph.subsingleton_homology hd h₀ (by omega)

/-- A positive-dimensional homology group of a sphere is trivial or infinite cyclic. -/
theorem UnitSph.subsingleton_or_nonempty_addEquiv {d q : ℕ} (h₀ : q ≠ 0) :
    Subsingleton (IntegralHomology q (UnitSph d)) ∨
      Nonempty (IntegralHomology q (UnitSph d) ≃+ ℤ) := by
  by_cases h : q + 1 = d
  · subst h
    exact .inr (UnitSph.nonempty_addEquiv_int (n := q + 1) (by omega))
  · exact .inl (UnitSph.subsingleton_homology_of_ne h₀ h)

/-- **`Σ_k^{2r-1}` is not homeomorphic to a sphere** for even `r ≥ 2` and `k ≠ ±1`: its homology
`H_{r-1}` is `ℤ/k`, and for `k = 0` both `H_{r-1}` and `H_r` are `ℤ`. -/
theorem SigmaSpace.isEmpty_homeomorph_unitSph {r : ℕ} (hr : 2 ≤ r) (he : Even r) {k : ℤ}
    (hk : k.natAbs ≠ 1) (d : ℕ) : IsEmpty (SigmaSpace r k ≃ₜ UnitSph d) := by
  refine ⟨fun e => ?_⟩
  have E (q : ℕ) := equivOfHomotopyEquiv q e.toHomotopyEquiv
  rcases eq_or_ne k 0 with rfl | hk₀
  · obtain ⟨⟨f⟩, ⟨g⟩⟩ := SigmaSpace.nonempty_addEquiv_int hr (.inl rfl)
    by_cases h : r = d
    · have := UnitSph.subsingleton_homology_of_ne (d := d) (q := r) (by omega) (by omega)
      exact not_subsingleton ℤ ((g.symm.trans (E r)).toEquiv.subsingleton)
    · have := UnitSph.subsingleton_homology_of_ne (d := d) (q := r - 1) (by omega) (by omega)
      exact not_subsingleton ℤ ((f.symm.trans (E (r - 1))).toEquiv.subsingleton)
  · obtain ⟨f⟩ := SigmaSpace.nonempty_addEquiv_zmod hr he k
    have : NeZero k.natAbs := ⟨Int.natAbs_ne_zero.2 hk₀⟩
    rcases UnitSph.subsingleton_or_nonempty_addEquiv (d := d) (q := r - 1) (by omega) with
      h | ⟨⟨g⟩⟩
    · have h' : Subsingleton (ZMod k.natAbs) := (f.symm.trans (E (r - 1))).toEquiv.subsingleton
      exact hk (ZMod.subsingleton_iff.1 h')
    · exact not_finite_iff_infinite.2 (inferInstance : Infinite ℤ)
        (Finite.of_equiv (ZMod k.natAbs) ((f.symm.trans (E (r - 1))).trans g).toEquiv)

/-! ### Orthogonal actions on spheres -/

/-- **An orthogonal action on a sphere**: `X` is equivariantly homeomorphic to the unit sphere of a
finite-dimensional real inner product space on which `G` acts through a homomorphism into the
group of linear isometries. (No continuity of the homomorphism is required.) -/
def IsOrthogonalSphere (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (e : X ≃ₜ sphere (0 : V) 1),
    ∀ (g : G) (x : X), (e (g • x) : V) = ρ g (e x)

/-- The unit sphere of a finite-dimensional inner product space is homeomorphic to a standard
sphere. -/
theorem nonempty_homeomorph_unitSph (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Nonempty (sphere (0 : V) 1 ≃ₜ UnitSph (finrank ℝ V)) :=
  ⟨(stdOrthonormalBasis ℝ V).repr.toHomeomorph.subtype fun v => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
    exact (congrArg (· = 1) ((stdOrthonormalBasis ℝ V).repr.norm_map v)).to_iff.symm⟩

/-- **The fixed point sets of an orthogonal action on a sphere are spheres** (possibly empty). -/
theorem IsOrthogonalSphere.exists_fixedPoints_homeomorph {G X : Type} [Group G]
    [TopologicalSpace X] [MulAction G X] (h : IsOrthogonalSphere G X) (H : Subgroup G) :
    ∃ d : ℕ, Nonempty (fixedPoints H X ≃ₜ UnitSph d) := by
  obtain ⟨V, _, _, _, ρ, e, he⟩ := h
  let W : Submodule ℝ V := ⨅ g : H, LinearMap.eqLocus (ρ g).toLinearEquiv.toLinearMap .id
  have hW (v : V) : v ∈ W ↔ ∀ g : H, ρ g v = v := Submodule.mem_iInf _
  have hX (x : X) : x ∈ fixedPoints H X ↔ (e x : V) ∈ W := by
    rw [hW]
    refine forall_congr' fun g => ?_
    rw [← he, ← Subtype.ext_iff, e.injective.eq_iff]
    rfl
  let f : fixedPoints H X ≃ₜ sphere (0 : W) 1 :=
    { toFun := fun x => ⟨⟨e x, (hX _).1 x.2⟩, by
        rw [mem_sphere_zero_iff_norm]
        exact mem_sphere_zero_iff_norm.1 (e x).2⟩
      invFun := fun w => ⟨e.symm ⟨w.1, by
        rw [mem_sphere_zero_iff_norm]
        exact mem_sphere_zero_iff_norm.1 w.2⟩, by
          rw [hX, e.apply_symm_apply]
          exact w.1.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
      right_inv := fun w => Subtype.ext (Subtype.ext (show (e (e.symm _) : V) = _ by
        rw [e.apply_symm_apply]))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨g⟩ := nonempty_homeomorph_unitSph W
  exact ⟨_, ⟨f.trans g⟩⟩

variable {n r : ℕ} {k : ℤ}

/-- **Actions on `Σ_k^{2n-1}` which are not orthogonal** (Bredon, *Introduction to Compact
Transformation Groups*, Section I.7, pp. 52–54). Let `H ⊆ K` be subgroups of `O(n)` such that the
vectors of `ℝⁿ` fixed by `H` are those of `ℝʳ`, with `r ≥ 2` even, and let `k ≠ ±1`. Then the action
of `K` on `Σ_k^{2n-1}` is not orthogonal. -/
theorem not_isOrthogonalSphere_sigmaSpace {H K : Subgroup (orthogonalGroup (Fin n) ℝ)}
    (hHK : H ≤ K) (hrn : r ≤ n) (hr : 2 ≤ r) (he : Even r) (hk : k.natAbs ≠ 1)
    (hH : ∀ w : EuclideanSpace ℝ (Fin n),
      (∀ A ∈ H, A • w = w) ↔ ∀ i : Fin n, r ≤ (i : ℕ) → w i = 0) :
    ¬IsOrthogonalSphere K (SigmaSpace n k) := fun h => by
  obtain ⟨d, ⟨e⟩⟩ := h.exists_fixedPoints_homeomorph (H.subgroupOf K)
  have hfix : fixedPoints H (SigmaSpace n k) = fixedPoints (H.subgroupOf K) (SigmaSpace n k) := by
    ext x
    exact ⟨fun hx g => hx ⟨g.1.1, g.2⟩, fun hx g => hx ⟨⟨g.1, hHK g.2⟩, g.2⟩⟩
  exact (SigmaSpace.isEmpty_homeomorph_unitSph hr he hk d).false
    (((SigmaSpace.fixedHomeomorph hrn k H hH).trans (Homeomorph.setCongr hfix)).trans e)

/-! ### The action of `O(n)` -/

/-- The linear isometry `(u, v) ↦ (A u, A v)` of `ℝⁿ × ℝⁿ`. -/
def diagonalPairIsometry (n : ℕ) : orthogonalGroup (Fin n) ℝ →*
    (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) where
  toFun A :=
    { toFun := fun p => WithLp.toLp 2 (A • p.fst, A • p.snd)
      invFun := fun p => WithLp.toLp 2 (A⁻¹ • p.fst, A⁻¹ • p.snd)
      left_inv := fun p => WithLp.ofLp_injective 2
        (Prod.ext (inv_smul_smul A p.fst) (inv_smul_smul A p.snd))
      right_inv := fun p => WithLp.ofLp_injective 2
        (Prod.ext (smul_inv_smul A p.fst) (smul_inv_smul A p.snd))
      map_add' := fun p q => WithLp.ofLp_injective 2
        (Prod.ext (smul_add A p.fst q.fst) (smul_add A p.snd q.snd))
      map_smul' := fun c p => WithLp.ofLp_injective 2
        (Prod.ext (smul_comm A c p.fst) (smul_comm A c p.snd))
      norm_map' := fun p => by
        change ‖WithLp.toLp 2 (A • p.fst, A • p.snd)‖ = ‖p‖
        rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
        change √(‖A • p.fst‖ ^ 2 + ‖A • p.snd‖ ^ 2) = _
        rw [norm_orthogonalGroup_smul, norm_orthogonalGroup_smul] }
  map_one' := LinearIsometryEquiv.ext fun p => WithLp.ofLp_injective 2
    (Prod.ext (one_smul _ p.fst) (one_smul _ p.snd))
  map_mul' A B := LinearIsometryEquiv.ext fun p => WithLp.ofLp_injective 2
    (Prod.ext (mul_smul A B p.fst) (mul_smul A B p.snd))

/-- **`Σ_{±1}^{2n-1}` is an orthogonal sphere** (Bredon, *Introduction to Compact Transformation
Groups*, Section I.7, p. 51): it is the unit sphere of `ℝⁿ × ℝⁿ`. -/
theorem isOrthogonalSphere_sigmaSpace_one (hk : k.natAbs = 1) :
    IsOrthogonalSphere (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) := by
  have h₁ : Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k)
      (RoundSphere n)) := by
    rcases Int.natAbs_eq k with h | h <;> rw [hk] at h <;> subst h
    · exact ⟨SigmaSpace.oneEquiv⟩
    · exact ⟨(SigmaSpace.swapEquiv 1).symm.trans SigmaSpace.oneEquiv⟩
  obtain ⟨f⟩ := h₁
  let e : RoundSphere n ≃ₜ sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n))) 1 :=
    (WithLp.homeomorphProd 2 _ _).symm.subtype (p := fun q => q ∈ roundSphereSet n) fun q => by
      rw [mem_sphere_zero_iff_norm, WithLp.prod_norm_eq_of_L2, Real.sqrt_eq_one]
      rfl
  exact ⟨_, _, _, inferInstance, diagonalPairIsometry n, f.toHomeomorph.trans e, fun g x =>
    congrArg (fun y => (e y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
      (f.map_smul g x)⟩

/-- **The action of `O(n)` on `Σ_k^{2n-1}`** (Bredon, *Introduction to Compact Transformation
Groups*, Section I.7, pp. 52–54), `n ≥ 2`, is orthogonal if and only if `k = ±1`. -/
theorem isOrthogonalSphere_sigmaSpace_iff (hn : 2 ≤ n) :
    IsOrthogonalSphere (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) ↔ k.natAbs = 1 := by
  refine ⟨fun h => by_contra fun hk => ?_, isOrthogonalSphere_sigmaSpace_one⟩
  obtain ⟨V, i₁, i₂, i₃, ρ, e, he⟩ := h
  exact not_isOrthogonalSphere_sigmaSpace (H := orthogonalStabilizer n 2) le_top hn le_rfl
    even_two hk (forall_smul_eq_iff n 2)
      ⟨V, i₁, i₂, i₃, ρ.comp (⊤ : Subgroup _).subtype, e, fun g x => he g x⟩

/-! ### The restrictions to `O(r)` and `SO(r)` -/

/-- **The restricted actions of `O(n - j)`** on `Σ_k^{2n-1}` (Bredon, *Introduction to Compact
Transformation Groups*, Section I.7, p. 54) are not orthogonal for odd `n ≥ 3`, `j < n` and
`k ≠ ±1`: the group `O(1) ⊆ O(n - j)` has the fixed point set `Σ_k^{2n-3}`. -/
theorem not_isOrthogonalSphere_orthogonalStabilizer (hn : 3 ≤ n) (ho : Odd n) (hk : k.natAbs ≠ 1)
    {j : ℕ} (hj : j < n) : ¬IsOrthogonalSphere (orthogonalStabilizer n j) (SigmaSpace n k) :=
  not_isOrthogonalSphere_sigmaSpace (H := orthogonalStabilizer n (n - 1))
    (orthogonalStabilizer_antitone n (by omega)) (by omega) (by omega)
      (Nat.Odd.sub_odd ho odd_one) hk (forall_smul_eq_iff n (n - 1))

variable (n r) in
/-- **The subgroup `SO(n - r) ⊆ O(n)`** of the matrices of determinant 1 fixing the first `r` basis
vectors. -/
def specialStabilizer : Subgroup (orthogonalGroup (Fin n) ℝ) where
  carrier := {A | A ∈ orthogonalStabilizer n r ∧ (A : Matrix (Fin n) (Fin n) ℝ).det = 1}
  one_mem' := ⟨one_mem _, det_one⟩
  mul_mem' := fun {A B} hA hB => ⟨mul_mem hA.1 hB.1, by
    change (A.1 * B.1).det = 1
    rw [det_mul, hA.2, hB.2, one_mul]⟩
  inv_mem' := fun {A} hA => ⟨inv_mem hA.1, by
    change (A.1ᵀ).det = 1
    rw [det_transpose, hA.2]⟩

theorem mem_specialStabilizer {A : orthogonalGroup (Fin n) ℝ} : A ∈ specialStabilizer n r ↔
    A ∈ orthogonalStabilizer n r ∧ (A : Matrix (Fin n) (Fin n) ℝ).det = 1 :=
  Iff.rfl

theorem specialStabilizer_antitone (n : ℕ) {l l' : ℕ} (h : l ≤ l') :
    specialStabilizer n l' ≤ specialStabilizer n l :=
  fun _ hA => ⟨orthogonalStabilizer_antitone n h hA.1, hA.2⟩

theorem det_coordReflection (j : Fin n) :
    (coordReflection j : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  change (Matrix.diagonal fun i => if i = j then (-1 : ℝ) else 1).det = -1
  rw [det_diagonal, Finset.prod_ite_eq' Finset.univ j fun _ => (-1 : ℝ)]
  exact ite_eq_left (Finset.mem_univ j)

theorem coordReflection_smul_apply (j i : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    (coordReflection j • w) i = if i = j then -w i else w i := by
  have h := congrFun (ofLp_orthogonalGroup_smul (coordReflection j) w) i
  refine h.trans ?_
  change (Matrix.diagonal _ *ᵥ w.ofLp) i = _
  rw [mulVec_diagonal]
  split_ifs
  · exact neg_one_mul _
  · exact one_mul _

/-- **The vectors fixed by `SO(n - r)`, `n - r ≥ 2`, are those of `ℝʳ`.** -/
theorem forall_specialStabilizer_smul_eq_iff (hr : r + 2 ≤ n) (w : EuclideanSpace ℝ (Fin n)) :
    (∀ A ∈ specialStabilizer n r, A • w = w) ↔ ∀ i : Fin n, r ≤ (i : ℕ) → w i = 0 := by
  refine ⟨fun h i hi => ?_, fun h A hA => smul_eq_of_mem_orthogonalStabilizer hA.1 h⟩
  obtain ⟨j, hj, hij⟩ : ∃ j : Fin n, r ≤ (j : ℕ) ∧ i ≠ j := by
    by_cases h₀ : (i : ℕ) = r
    · exact ⟨⟨r + 1, by omega⟩, Nat.le_succ r, fun h => by
        have := congrArg Fin.val h
        change (i : ℕ) = r + 1 at this
        omega⟩
    · exact ⟨⟨r, by omega⟩, le_rfl, fun h => h₀ (congrArg Fin.val h)⟩
  have hA : coordReflection i * coordReflection j ∈ specialStabilizer n r :=
    ⟨mul_mem (coordReflection_mem i hi) (coordReflection_mem j hj), by
      change ((coordReflection i).1 * (coordReflection j).1).det = 1
      rw [det_mul, det_coordReflection, det_coordReflection]
      norm_num⟩
  have h' := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) (h _ hA)
  dsimp only at h'
  rw [mul_smul, coordReflection_smul_apply, ite_eq_left rfl, coordReflection_smul_apply,
    ite_eq_right hij] at h'
  linarith

/-- **The restricted actions of `SO(n - j)`** on `Σ_k^{2n-1}` (Bredon, *Introduction to Compact
Transformation Groups*, Section I.7, p. 54) are not orthogonal for odd `n ≥ 5`, `n - j ≥ 3` and
`k ≠ ±1`: the group `SO(3) ⊆ SO(n - j)` has the fixed point set `Σ_k^{2n-7}`. -/
theorem not_isOrthogonalSphere_specialStabilizer (hn : 5 ≤ n) (ho : Odd n) (hk : k.natAbs ≠ 1)
    {j : ℕ} (hj : j + 3 ≤ n) : ¬IsOrthogonalSphere (specialStabilizer n j) (SigmaSpace n k) :=
  not_isOrthogonalSphere_sigmaSpace (H := specialStabilizer n (n - 3))
    (specialStabilizer_antitone n (by omega)) (by omega) (by omega)
      (Nat.Odd.sub_odd ho (by decide)) hk
        (forall_specialStabilizer_smul_eq_iff (by omega))

/-! ### The orbits of `O(n)` and of `SO(n)` -/

/-- For `n ≥ 3` every isotropy group of `O(n)` on `S^{n-1} × Dⁿ` contains a reflection. -/
theorem SigmaPiece.exists_det_neg_one_smul_eq (hn : 3 ≤ n) (p : SigmaPiece n) :
    ∃ A : orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = -1 ∧ A • p = p := by
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨B, hB⟩ := exists_smul_eq_sigmaCrossSection hn₂ p
  let R : orthogonalGroup (Fin n) ℝ := coordReflection ⟨2, by omega⟩
  refine ⟨B⁻¹ * R * B, ?_, ?_⟩
  · change ((B.1ᵀ * R.1) * B.1).det = -1
    have h := congrArg det ((mem_orthogonalGroup_iff (Fin n) ℝ).1 B.2)
    rw [det_mul, det_one, det_transpose] at h
    change B.1.det * B.1.det = 1 at h
    rw [det_mul, det_mul, det_transpose, det_coordReflection]
    linear_combination -h
  · rw [mul_smul, mul_smul, hB, smul_sigmaCrossSection_of_mem_two hn₂ (coordReflection_mem _
      le_rfl), ← hB, inv_smul_smul]

/-- **`SO(n)` and `O(n)` have the same orbits on `Σ_k^{2n-1}`**, `n ≥ 3` (Bredon, *Introduction to
Compact Transformation Groups*, Section I.7, p. 54, for `n = 3`). -/
theorem SigmaSpace.orbit_special_eq (hn : 3 ≤ n) (z : SigmaSpace n k) :
    orbit (specialStabilizer n 0) z = orbit (orthogonalGroup (Fin n) ℝ) z := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨g, rfl⟩
    exact ⟨g.1, rfl⟩
  rintro _ ⟨g, rfl⟩
  obtain ⟨R, hR, hz⟩ : ∃ R : orthogonalGroup (Fin n) ℝ,
      (R : Matrix (Fin n) (Fin n) ℝ).det = -1 ∧ R • z = z := by
    rcases inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    all_goals
      obtain ⟨R, hR, h⟩ := p.exists_det_neg_one_smul_eq hn
    · exact ⟨R, hR, congrArg inl h⟩
    · exact ⟨R, hR, congrArg inr h⟩
  have h₀ (A : orthogonalGroup (Fin n) ℝ) : A ∈ orthogonalStabilizer n 0 :=
    Subgroup.mem_iInf.2 fun i => Subgroup.mem_iInf.2 fun hi => absurd hi (Nat.not_lt_zero _)
  have hg : (g : Matrix (Fin n) (Fin n) ℝ).det * (g : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    have := congrArg det ((mem_orthogonalGroup_iff (Fin n) ℝ).1 g.2)
    rwa [det_mul, det_transpose, det_one] at this
  rcases mul_self_eq_one_iff.1 hg with h | h
  · exact ⟨⟨g, h₀ g, h⟩, rfl⟩
  · refine ⟨⟨g * R, h₀ _, ?_⟩, ?_⟩
    · change (g.1 * R.1).det = 1
      rw [det_mul, h, hR]
      norm_num
    · change (g * R) • z = g • z
      rw [mul_smul, hz]

end TopComb
