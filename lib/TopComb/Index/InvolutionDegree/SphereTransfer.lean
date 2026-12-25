module

public import TopComb.Index.InvolutionDegree.ManifoldVanishing
public import TopComb.Index.InvolutionDegree.Transfer
public import TopComb.Manifold.FundamentalClassModTwo
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The transfer of the fundamental class of a linear sphere

Let `T` be an isometric linear involution of a Euclidean space `W` of dimension `n + 1 ≥ 2`, whose
space of fixed vectors has dimension `m + 1`. The nonzero class of degree `n` of the unit sphere of
`W` has a transfer whose component of degree `m` is a nonzero class of the fixed sphere that
vanishes under the map to a point (`TopComb.InvolutionDegree.exists_isTransfer_sphere`).

The transfer is constructed from the fixed sphere: a cycle of degree `j < n` that vanishes under the
map to a point is a boundary `∂c`, and `s c` is an invariant cycle of degree `j + 1` for which this
cycle belongs to a tower.
-/

@[expose] public section

open CategoryTheory Limits Set TauCeti Metric Module AlgebraicTopology
open scoped Manifold ContDiff

namespace TopComb.InvolutionDegree

/-! ### Towers from below -/

namespace SmithComplex

variable {C : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module (ZMod 2) (C n)]
  (K : SmithComplex C)

theorem tower_zero (n : ℕ) : K.Tower n 0 fun _ => 0 := by
  induction n with
  | zero => exact ⟨zero_mem _, 0, by rw [map_zero, add_zero]⟩
  | succ n ih => exact ⟨zero_mem _, 0, by rw [map_zero, add_zero], by rwa [map_zero]⟩

/-- A fixed cycle has a tower with itself as the top fixed chain. -/
theorem exists_tower_of_mem {m : ℕ} {x : C m} (hx : x ∈ K.F m) :
    ∃ z, K.Tower m x z ∧ z m = x := by
  classical
  refine ⟨fun j => if h : j = m then h ▸ x else 0, ?_, by simp⟩
  cases m with
  | zero => exact ⟨by simpa using hx, 0, by simp⟩
  | succ m =>
    refine ⟨by simpa using hx, 0, by simp, ?_⟩
    rw [map_zero]
    refine (K.tower_zero m).congr fun j hj => ?_
    have hj' : j ≠ m + 1 := (Nat.lt_succ_of_le hj).ne
    simp [hj']

variable {K} in
/-- If the bottom chain of a tower is a boundary `∂c`, then `s c` is a cycle with a tower that has
the same fixed chains in the lower degrees. -/
theorem Tower.step {n : ℕ} {c : C (n + 1)} {z : ∀ j, C j} (h : K.Tower n (K.d n c) z) :
    K.IsCycle (n + 1) (K.s (n + 1) c) ∧
      ∃ z', K.Tower (n + 1) (K.s (n + 1) c) z' ∧ ∀ j ≤ n, z' j = z j := by
  refine ⟨(K.d_s n c).trans h.s_eq_zero, fun j => if j = n + 1 then 0 else z j,
    ⟨?_, c, ?_, h.congr fun j hj => ?_⟩, fun j hj => ?_⟩
  · simp
  · simp
  · have hj' : j ≠ n + 1 := (Nat.lt_succ_of_le hj).ne
    simp [hj']
  · have hj' : j ≠ n + 1 := (Nat.lt_succ_of_le hj).ne
    simp [hj']

/-- If the fixed cycle `x` of degree `m` bounds, and all cycles of the degrees between `m` and
`m + r` bound, then there is a tower of height `m + r` with `x` in degree `m`. -/
theorem exists_tower_add {m : ℕ} {x : C m} (hx : x ∈ K.F m) (hc : K.IsCycle m x) (r : ℕ)
    (h0 : 0 < r → ∃ y, x = K.d m y)
    (h1 : ∀ j, m < j → j < m + r → ∀ y, K.IsCycle j y → ∃ y', y = K.d j y') :
    ∃ ζ z, K.IsCycle (m + r) ζ ∧ K.Tower (m + r) ζ z ∧ z m = x := by
  obtain ⟨z, hz, hzm⟩ := K.exists_tower_of_mem hx
  cases r with
  | zero => exact ⟨x, z, hc, hz, hzm⟩
  | succ r =>
    induction r with
    | zero =>
      obtain ⟨y, rfl⟩ := h0 Nat.one_pos
      obtain ⟨h2, z', h3, h4⟩ := hz.step
      exact ⟨_, z', h2, h3, (h4 m le_rfl).trans hzm⟩
    | succ r ih =>
      obtain ⟨ζ, z', h2, h3, h4⟩ := ih (fun _ => h0 (Nat.succ_pos _))
        fun j hj hj' => h1 j hj (hj'.trans (Nat.lt_succ_self _))
      obtain ⟨c, rfl⟩ := h1 (m + (r + 1)) (by omega) (by omega) ζ h2
      obtain ⟨h5, z'', h6, h7⟩ := h3.step
      exact ⟨_, z'', h5, h6, (h7 m (by omega)).trans h4⟩

end SmithComplex

noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Classes that vanish under the map to a point -/

/-- The map of homology induced by the map to a point. -/
abbrev aug (X : Type) [TopologicalSpace X] (n : ℕ) : H X n →ₗ[ZMod 2] H PUnit n :=
  hmap (.const X PUnit.unit) n

/-- The map of homology induced by the inclusion of a point. -/
abbrev ptMap (x : X) (n : ℕ) : H PUnit n →ₗ[ZMod 2] H X n := hmap (.const PUnit x) n

theorem aug_hmap (f : C(X, Y)) (n : ℕ) (a : H X n) : aug Y n (hmap f n a) = aug X n a :=
  hmap_hmap _ _ _

/-- If `X` has no reduced homology in degree `n`, then only the zero class vanishes under the map to
a point. -/
theorem aug_injective {n : ℕ}
    (h : IsZero ((reducedSingularHomologyFunctor coeffTwo n).obj (TopCat.of X))) :
    Function.Injective (aug X n) :=
  (ModuleCat.mono_iff_injective _).1
    ((TopCat.ofHom (.const X PUnit.unit)).mono_singularHomologyMap_of_isZero coeffTwo h)

/-- If the reduced homology of `X` in degree `n` is not zero, there is a nonzero class that vanishes
under the map to a point. -/
theorem exists_aug_eq_zero {n : ℕ}
    (e : (reducedSingularHomologyFunctor coeffTwo n).obj (TopCat.of X) ≅ coeffTwo) :
    ∃ a : H X n, a ≠ 0 ∧ aug X n a = 0 := by
  let ι := reducedSingularHomologyι coeffTwo n
  let g : (reducedSingularHomologyFunctor coeffTwo n).obj (TopCat.of X) := e.inv.hom (1 : ZMod 2)
  have hg : g ≠ 0 := fun h => by
    have h1 : e.hom.hom g = (1 : ZMod 2) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.inv_hom_id) (1 : ZMod 2)
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  refine ⟨(ι.app (TopCat.of X)).hom g, fun h => hg ?_, ?_⟩
  · exact (ModuleCat.mono_iff_injective (ι.app (TopCat.of X))).1 inferInstance
      (h.trans (map_zero _).symm)
  · have h1 := ι.naturality (TopCat.ofHom (.const X PUnit.unit))
    have h2 : (reducedSingularHomologyFunctor coeffTwo n).map
        (TopCat.ofHom (.const X PUnit.unit)) = 0 :=
      (isZero_reducedSingularHomologyFunctor_of_contractibleSpace coeffTwo
        (TopCat.of PUnit) n).eq_of_tgt _ _
    rw [h2, zero_comp] at h1
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) g).symm

/-- If the complement of a point `p` is contractible, then a map that misses `p` induces the map
over a point in homology. -/
theorem exists_hmap_eq_ptMap (p : X) [ContractibleSpace ({p}ᶜ : Set X)] :
    ∃ x : X, ∀ (Z : Type) [TopologicalSpace Z] (g : C(Z, X)), (∀ z, g z ≠ p) → ∀ n (a : H Z n),
      hmap g n a = ptMap x n (aug Z n a) := by
  obtain ⟨x, hx⟩ := id_nullhomotopic ({p}ᶜ : Set X)
  refine ⟨x, fun Z _ g hg n a => ?_⟩
  let g' : C(Z, ({p}ᶜ : Set X)) := ⟨fun z => ⟨g z, hg z⟩, g.continuous.subtype_mk _⟩
  have h1 : g.Homotopic (.const Z x.1) :=
    ((ContinuousMap.Homotopic.refl (incl _)).comp (hx.comp (.refl g')) :)
  rw [hmap_hmap]
  exact LinearMap.congr_fun (hmap_congr h1) a

/-! ### The sphere of a linear involution -/

section Sphere

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (T : W →ₗᵢ[ℝ] W)

omit [FiniteDimensional ℝ W] in
theorem apply_mem_sphere (w : sphere (0 : W) 1) : T w ∈ sphere (0 : W) 1 := by
  rw [mem_sphere_zero_iff_norm, T.norm_map, norm_eq_of_mem_sphere]

/-- The map of the unit sphere given by a linear isometry. -/
def sphereMap : C(sphere (0 : W) 1, sphere (0 : W) 1) :=
  ⟨fun w => ⟨T w, apply_mem_sphere T w⟩,
    (T.continuous.comp continuous_subtype_val).subtype_mk _⟩

omit [FiniteDimensional ℝ W] in
theorem sphereMap_sphereMap (hT : ∀ w, T (T w) = w) (w : sphere (0 : W) 1) :
    sphereMap T (sphereMap T w) = w := Subtype.ext (hT w)

/-- The fixed vectors. -/
abbrev fixedVectors : Submodule ℝ W := LinearMap.eqLocus T.toLinearMap LinearMap.id

/-- The fixed set of the sphere is the unit sphere of the space of fixed vectors. -/
def fixSphereHomeomorph : Fix (sphereMap T) ≃ₜ sphere (0 : fixedVectors T) 1 where
  toFun w := ⟨⟨w.1, congrArg Subtype.val (show sphereMap T w.1 = w.1 from w.2)⟩,
    mem_sphere_zero_iff_norm.2 (norm_eq_of_mem_sphere w.1)⟩
  invFun w := ⟨⟨w.1, mem_sphere_zero_iff_norm.2 (norm_eq_of_mem_sphere w)⟩, Subtype.ext w.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

omit [FiniteDimensional ℝ W] in
/-- The complement of a point of the fixed sphere is contractible. -/
theorem contractibleSpace_compl_fixSphere (p : Fix (sphereMap T)) :
    ContractibleSpace ({p}ᶜ : Set (Fix (sphereMap T))) := by
  have := contractibleSpace_sphere_compl_singleton (fixSphereHomeomorph T p)
  have h : ((fixSphereHomeomorph T) '' {p}ᶜ : Set (sphere (0 : fixedVectors T) 1)) =
      {fixSphereHomeomorph T p}ᶜ := by
    rw [image_compl_eq (fixSphereHomeomorph T).bijective, image_singleton]
  exact (((fixSphereHomeomorph T).image {p}ᶜ).trans (Homeomorph.setCongr h)).contractibleSpace

variable {n m : ℕ} (hW : finrank ℝ W = n + 1) (hn : 1 ≤ n)

include hW in
/-- The complex `s C` of the unit sphere has no homology in degree `n + 1`. -/
theorem vanishes_sphere (hT : ∀ w, T (T w) = w) :
    (smith (sphereMap T) (sphereMap_sphereMap T hT)).Vanishes (n + 1) := by
  have : Fact (finrank ℝ W = n + 1) := ⟨hW⟩
  have : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hW
  have : Nonempty (sphere (0 : W) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : IsManifold (𝓡 n) ∞ (sphere (0 : W) 1) := .of_le (n := ω) le_top
  refine vanishes_of_contMDiff (E := EuclideanSpace ℝ (Fin n)) _ ?_ finrank_euclideanSpace_fin
  exact ContMDiff.codRestrict_sphere
    (T.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_coe_sphere) _

include hW hn in
/-- The unit sphere of dimension `n ≥ 1` has only one nonzero class of degree `n`. -/
theorem eq_of_ne_zero_sphere {ν ν' : H (sphere (0 : W) 1) n} (hν : ν ≠ 0) (hν' : ν' ≠ 0) :
    ν = ν' := by
  have : Fact (finrank ℝ W = n + 1) := ⟨hW⟩
  have h1 : 1 < Module.rank ℝ W := by
    rw [← finrank_eq_rank, hW]
    exact_mod_cast Nat.lt_succ_of_le hn
  have : ConnectedSpace (sphere (0 : W) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere h1 0 zero_le_one)
  obtain ⟨x⟩ : Nonempty (sphere (0 : W) 1) := inferInstance
  let e := singularHomologyZModTwoEquiv (M := sphere (0 : W) 1) (EuclideanSpace ℝ (Fin n))
    finrank_euclideanSpace_fin x
  have h2 : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b := by decide
  exact e.injective (h2 _ _ (e.map_ne_zero_iff.2 hν) (e.map_ne_zero_iff.2 hν'))

include hW hn in
/-- **The transfer of the nonzero class of a linear sphere.** -/
theorem exists_isTransfer_sphere (hT : ∀ w, T (T w) = w)
    (hm : finrank ℝ (fixedVectors T) = m + 1) {ν : H (sphere (0 : W) 1) n} (hν : ν ≠ 0) :
    ∃ w, IsTransfer (sphereMap_sphereMap T hT) ν w ∧ w m ≠ 0 ∧ aug _ m (w m) = 0 := by
  have hmn : m ≤ n := by
    have := (fixedVectors T).finrank_le
    omega
  -- the class of the fixed sphere
  obtain ⟨a, ha, ha0⟩ : ∃ a : H (Fix (sphereMap T)) m, a ≠ 0 ∧ aug _ m a = 0 :=
    exists_aug_eq_zero (((fixSphereHomeomorph T).toHomotopyEquiv.reducedSingularHomologyIso
      coeffTwo m).trans (reducedSingularHomologySphereIso coeffTwo
        ((stdOrthonormalBasis ℝ (fixedVectors T)).reindex (finCongr hm))))
  obtain ⟨x, hx⟩ := exists_isCls a
  -- cycles of lower degree bound in the sphere if they vanish over a point
  have h1 : ∀ j < n, Function.Injective (aug (sphere (0 : W) 1) j) := fun j hj =>
    aug_injective (isZero_reducedSingularHomologyFunctor_sphere_of_ne coeffTwo hW hj.ne)
  have h2 : m < n → ∃ y, push (incl _) m x = bd _ m y := fun hr => by
    refine (hx.map (incl _)).eq_zero_iff.1 (h1 m hr ?_)
    rw [map_zero]
    exact (aug_hmap _ _ _).trans ha0
  have h3 : ∀ j, m < j → j < n → ∀ y : Chain (sphere (0 : W) 1) j,
      (smith (sphereMap T) (sphereMap_sphereMap T hT)).IsCycle j y → ∃ y', y = bd _ j y' := by
    intro j hj hj' y hy
    obtain ⟨b, hb⟩ := ((smith_isCycle_iff _).1 hy).exists_isCls
    refine hb.eq_zero_iff.1 (h1 j hj' ?_)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hj))
    have h6 : IsZero (H PUnit (j + 1)) :=
      (isZero_reducedSingularHomologyFunctor_of_contractibleSpace coeffTwo
        (TopCat.of PUnit) (j + 1)).of_iso ((reducedSingularHomologySuccIso coeffTwo j).app _).symm
    have := ModuleCat.subsingleton_of_isZero h6
    exact Subsingleton.elim _ _
  obtain ⟨ζ, z, h4, h5, h6⟩ : ∃ ζ z,
      (smith (sphereMap T) (sphereMap_sphereMap T hT)).IsCycle n ζ ∧
      (smith (sphereMap T) (sphereMap_sphereMap T hT)).Tower n ζ z ∧ z m = push (incl _) m x := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact (smith (sphereMap T) (sphereMap_sphereMap T hT)).exists_tower_add
      (mem_supp_iff_exists.2 ⟨x, rfl⟩) ((smith_isCycle_iff _).2 (hx.isCyc.push _)) r
      (fun hr => h2 (by omega)) h3
  obtain ⟨ν', hν'⟩ := ((smith_isCycle_iff _).1 h4).exists_isCls
  obtain ⟨w, hw⟩ := exists_isCls_tower h5 h4
  have h7 : IsTransfer (sphereMap_sphereMap T hT) ν' w := ⟨ζ, z, hν', h5, hw⟩
  have h8 : w m = a := by
    obtain ⟨x', hx', hw'⟩ := hw m hmn
    rw [push_incl_injective _ _ (hx'.trans h6)] at hw'
    exact hw'.unique hx
  have h9 : ν' ≠ 0 := by
    rintro rfl
    exact ha (h8.symm.trans (h7.eq_zero (vanishes_sphere T hW hT) hmn))
  rw [eq_of_ne_zero_sphere hW hn hν h9]
  exact ⟨w, h7, h8 ▸ ha, h8 ▸ ha0⟩

end Sphere

end

end TopComb.InvolutionDegree
