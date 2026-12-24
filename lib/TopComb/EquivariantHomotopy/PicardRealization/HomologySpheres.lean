module

public import TopComb.GCW.PrescribedFixedDegree.Degree
public import TopComb.EquivariantHomotopy.HomotopyRepPicard.LinearDegrees
public import TopComb.EquivariantHomotopy.StableStem.SelfDegree
public import TopComb.Cohomology.OpenCodimOne

/-!
# Homology and the degrees of maps between homotopy spheres

* `TopComb.IsCyclicGenerator x`: the element `x` generates an infinite cyclic group.
* `TopComb.HomotopySphere.hasIndex_of_homology`: a simply connected space of the homotopy type of a
  CW complex, whose integral homology in degrees at least `2` is infinite cyclic in one degree
  `n + 2` and zero otherwise, is homotopy equivalent to the sphere `S^{n+2}`.
* `TopComb.HomotopySphere.associated_coneDegree_of_homology`: if a map between homotopy spheres
  sends a generator `x` of the homology to `k • y` for a generator `y`, then its degree is `±k`.
* `TopComb.singularHomologyMap_eq_selfMapDegree_smul`: a self-map of a sphere acts on the homology
  as multiplication by its cohomological degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology Set Metric TauCeti AlgebraicTopology Function
open scoped Topology.Homotopy ContinuousMap

namespace TopComb

/-! ### Generators of infinite cyclic groups -/

/-- The element `x` is a generator of an infinite cyclic group: each element is `k • x` for exactly
one integer `k`. -/
def IsCyclicGenerator {A : Type*} [AddCommGroup A] (x : A) : Prop := Bijective fun k : ℤ ↦ k • x

namespace IsCyclicGenerator

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {x x' : A}

theorem map (hx : IsCyclicGenerator x) (e : A ≃+ B) : IsCyclicGenerator (e x) := by
  have h : (fun k : ℤ ↦ k • e x) = e ∘ fun k : ℤ ↦ k • x := funext fun k ↦ (map_zsmul e k x).symm
  rw [IsCyclicGenerator, h]
  exact e.bijective.comp hx

/-- Two generators of an infinite cyclic group differ by a sign. -/
theorem exists_unit (hx : IsCyclicGenerator x) (hx' : IsCyclicGenerator x') :
    ∃ u : ℤˣ, x' = (u : ℤ) • x := by
  obtain ⟨k, hk⟩ := hx.2 x'
  obtain ⟨l, hl⟩ := hx'.2 x
  have h : k * l = 1 := hx'.1 (show (k * l) • x' = (1 : ℤ) • x' by
    rw [mul_smul, show l • x' = x from hl, one_smul]
    exact hk)
  exact ⟨⟨k, l, h, (mul_comm l k).trans h⟩, hk.symm⟩

theorem smul_eq_smul (hx : IsCyclicGenerator x) {k l : ℤ} (h : k • x = l • x) : k = l := hx.1 h

end IsCyclicGenerator

/-! ### The sphere -/

/-- The sphere `S^{m+2}`. -/
abbrev Sph (m : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1

/-- The integral singular homology of a space. -/
abbrev HZ (q : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  ((singularChains ℤ).obj (TopCat.of X)).homology q

/-- The generator of the homology of the sphere, as an element of `HZ`. -/
def sphGen (m : ℕ) : HZ (m + 2) (Sph m) := sphereGenerator m

theorem exists_zsmul_sphGen (m : ℕ) (b : HZ (m + 2) (Sph m)) : ∃ z : ℤ, z • sphGen m = b := by
  obtain ⟨z, hz⟩ := exists_zsmul_hurewicz_sphereGenLoop (m + 1) b
  exact ⟨z, hz⟩

theorem isCyclicGenerator_sphGen (m : ℕ) : IsCyclicGenerator (sphGen m) := by
  refine ⟨fun k l hkl ↦ ?_, exists_zsmul_sphGen m⟩
  have hd (d : ℤ) : (ContinuousMap.id (Sph m)).sphereDegree = d ↔
      (ContinuousMap.id (Sph m)).singularHomologyMap ℤ (m + 2) = d • LinearMap.id :=
    ContinuousMap.sphereDegree_eq_iff_singularHomologyMap _ (m := m + 1) (by simp)
  have hkl' : k • sphGen m = l • sphGen m := hkl
  have h1 := (hd (1 + (k - l))).2 (LinearMap.ext fun b ↦ by
    obtain ⟨z, rfl⟩ := exists_zsmul_sphGen m b
    have h2 : (k - l) • sphGen m = 0 := by rw [sub_zsmul, hkl', add_neg_cancel]
    refine (ContinuousMap.singularHomologyMap_id _).trans ?_
    change z • sphGen m = (1 + (k - l)) • z • sphGen m
    rw [add_zsmul, one_zsmul, zsmul_comm, h2, zsmul_zero, add_zero])
  have h4 := (hd 1).2 (LinearMap.ext fun b ↦ by
    rw [ContinuousMap.singularHomologyMap_id, one_smul, LinearMap.id_apply])
  omega

/-- A self-map of the sphere which sends the generator `x` to `k • x` has degree `k`. -/
theorem sphereDegree_eq_of_generator {m : ℕ} (f : C(Sph m, Sph m)) {k : ℤ}
    (h : f.singularHomologyMap ℤ (m + 2) (sphGen m) = k • sphGen m) :
    f.sphereDegree = k := by
  rw [ContinuousMap.sphereDegree_eq_iff_singularHomologyMap _ (m := m + 1) (by simp)]
  refine LinearMap.ext fun b ↦ ?_
  obtain ⟨z, rfl⟩ := (isCyclicGenerator_sphGen m).2 b
  refine (map_zsmul (f.singularHomologyMap ℤ (m + 2)) z _).trans ?_
  exact (congrArg (z • ·) h).trans (smul_comm z k (sphGen m))

/-- **The action of a self-map on the homology** is the multiplication by the cohomological
degree. -/
theorem singularHomologyMap_eq_selfMapDegree_smul {m : ℕ} {U : Type} [TopologicalSpace U]
    (e : U ≃ₜ Sph m) (f : C(U, U)) (x : HZ (m + 2) U) :
    f.singularHomologyMap ℤ (m + 2) x = selfMapDegree (m + 2) f • x := by
  let e' : C(U, Sph m) := e
  let g : C(Sph m, Sph m) := (e'.comp f).comp e.symm
  have hg : g.comp e' = e'.comp f := ContinuousMap.ext fun x ↦
    congrArg (fun z ↦ e (f z)) (e.symm_apply_apply x)
  have : Nontrivial (EuclideanSpace ℝ (Fin (m + 3))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  obtain ⟨o⟩ := nonempty_sphere_cohomologyOrientation (V := EuclideanSpace ℝ (Fin (m + 3)))
    (n := m) (by simp)
  have h1 : g.sphereDegree = selfMapDegree (m + 2) f := by
    rw [← mapDegree_eq_sphereDegree (by simp) o g, ← selfMapDegree_eq]
    exact (selfMapDegree_eq_of_semiconj e fun x ↦ (DFunLike.congr_fun hg x).symm).symm
  have h2 : g.singularHomologyMap ℤ (m + 2) = selfMapDegree (m + 2) f • LinearMap.id :=
    (ContinuousMap.sphereDegree_eq_iff_singularHomologyMap _ (m := m + 1) (by simp)).1 h1
  refine (e.toHomotopyEquiv.bijective_singularHomologyMap ℤ (m + 2)).1 ?_
  change e'.singularHomologyMap ℤ (m + 2) _ = e'.singularHomologyMap ℤ (m + 2) _
  rw [← ContinuousMap.singularHomologyMap_comp, ← hg, ContinuousMap.singularHomologyMap_comp, h2]
  exact (map_zsmul (e'.singularHomologyMap ℤ (m + 2)) _ x).symm

namespace HomotopySphere

open ConeCohomology HomotopyRep

/-! ### Recognition of homotopy spheres -/

/-- A simply connected space with vanishing homology in the degrees from `2` to `n - 1` has
vanishing homotopy groups in the degrees less than `n`. -/
theorem subsingleton_homotopyGroup_of_homology {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] {n : ℕ}
    (h : ∀ q, 2 ≤ q → q < n → Subsingleton (HZ q X)) (k : ℕ)
    (hk : k < n) (x : X) : Subsingleton (HomotopyGroup (Fin k) X x) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | m
    · exact CodimOne.subsingleton_homotopyGroup_of_le_one x (by lia)
    · exact CodimOne.subsingleton_homotopyGroup_of_le_one x (by lia)
    · have : Subsingleton ((intHomology (m + 2)).obj (TopCat.of X)) := h (m + 2) (by lia) hk
      have h₂ := (HomotopyGroup.hurewiczAddEquiv (n := m) (x := x)
        fun j hj ↦ ih j hj (hj.trans hk)).injective.subsingleton
      exact Additive.ofMul.injective.subsingleton

/-- **Recognition of homotopy spheres** by the integral homology. -/
theorem hasIndex_of_homology {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] [CWType X]
    {n : ℕ} {x : HZ (n + 2) X} (hx : IsCyclicGenerator x)
    (h : ∀ q, 2 ≤ q → q ≠ n + 2 → Subsingleton (HZ q X)) :
    HasIndex X (n + 3) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x₀) := fun k hk ↦
    subsingleton_homotopyGroup_of_homology (fun q h2 hq ↦ h q h2 hq.ne) k hk x₀
  obtain ⟨p, hp⟩ : ∃ p : Ω^ (Fin (n + 2)) X x₀,
      (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom 1 = x := by
    obtain ⟨a, ha⟩ := (HomotopyGroup.hurewiczAddEquiv hX).surjective x
    obtain ⟨p, hp⟩ := Quotient.exists_rep a.toMul
    refine ⟨p, ?_⟩
    rw [← ha, ← HomotopyGroup.hurewiczAddEquiv_ofMul_mk hX]
    exact congrArg _ (congrArg Additive.ofMul hp)
  let f : C(Sph n, X) := GenLoop.toSphere p
  have hf : f.singularHomologyMap ℤ (n + 2) (sphGen n) = x := by
    rw [← hp, GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp]
    rfl
  have : SimplyConnectedSpace (Sph n) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := n + 2) (by omega)
  have hbij : ∀ k ≥ 2, Bijective (f.singularHomologyMap ℤ k) := by
    intro k hk
    by_cases hkn : k = n + 2
    · subst hkn
      have h1 (z : ℤ) : f.singularHomologyMap ℤ (n + 2) (z • sphGen n) = z • x :=
        (map_zsmul (f.singularHomologyMap ℤ (n + 2)) z _).trans (congrArg (z • ·) hf)
      refine (Bijective.of_comp_iff _ (isCyclicGenerator_sphGen n)).1 ?_
      have h2 : (f.singularHomologyMap ℤ (n + 2) ∘ fun z : ℤ ↦ z • sphGen n) =
          fun z : ℤ ↦ z • x := funext h1
      rw [h2]
      exact hx
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have h2 : IsZero ((intHomology (k + 1 + 1)).obj (TopCat.of (Sph n))) := by
        refine (isZero_singularHomologyFunctor_topCatSphere_of_ne.{0} (ModuleCat.of ℤ ℤ)
          (n := n + 2) (q := k + 1) (by omega)).of_iso ?_
        exact (intHomology (k + 1 + 1)).mapIso (TopCat.isoOfHomeo Homeomorph.ulift).symm
      have h3 := h (k + 2) (by omega) hkn
      have h4 := ModuleCat.subsingleton_of_isZero h2
      exact ⟨fun x y _ ↦ h4.elim x y, fun x ↦ ⟨0, h3.elim _ _⟩⟩
  obtain ⟨E, -⟩ := (ContinuousMap.exists_homotopyEquiv_iff_singularHomologyMap_int f).2 hbij
  exact ⟨E.symm⟩

/-! ### The degree of a map between homotopy spheres -/

/-- The degree of a self-map of the sphere in terms of the cohomology of the cone. -/
theorem coneDegree_sphere {n : ℕ} (t : ConeOrientation (Sph n) (n + 3)) (g : C(Sph n, Sph n)) :
    coneDegree t t g = g.sphereDegree := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (n + 3))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have hi : HasIndex (Sph n) (n + 1 + 2) := ⟨ContinuousMap.HomotopyEquiv.refl _⟩
  obtain ⟨s⟩ := HomotopySphere.nonempty_sphere_cohomologyOrientation (n + 1)
  have hs : HasIndex (TopCat.sphere.{0} (n + 1 + 1)) (n + 1 + 2) :=
    ⟨Homeomorph.ulift.toHomotopyEquiv⟩
  obtain ⟨r⟩ := nonempty_equiv_int hs
  obtain ⟨a, ha⟩ := exists_orientationsAgree s r hi t
  rw [← mapDegree_eq_coneDegree ha ha g, mapDegree_eq_sphereDegree (by simp)]

/-- **The degree of a map between homotopy spheres** is given, up to a sign, by its action on the
homology. -/
theorem associated_coneDegree_of_homology {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} (hX : HasIndex X (n + 3)) (hY : HasIndex Y (n + 3)) (a : ConeOrientation X (n + 3))
    (b : ConeOrientation Y (n + 3)) (f : C(X, Y)) {x : HZ (n + 2) X}
    {y : HZ (n + 2) Y} (hx : IsCyclicGenerator x)
    (hy : IsCyclicGenerator y) {k : ℤ} (h : f.singularHomologyMap ℤ (n + 2) x = k • y) :
    Associated k (coneDegree a b f) := by
  obtain ⟨eX⟩ : Nonempty (X ≃ₕ Sph n) := hX
  obtain ⟨eY⟩ : Nonempty (Y ≃ₕ Sph n) := hY
  let g : C(Sph n, Sph n) := (eY.toFun.comp f).comp eX.invFun
  let HX := AddEquiv.ofBijective (eX.toFun.singularHomologyMap ℤ (n + 2)).toAddMonoidHom
    (eX.bijective_singularHomologyMap ℤ (n + 2))
  let HY := AddEquiv.ofBijective (eY.toFun.singularHomologyMap ℤ (n + 2)).toAddMonoidHom
    (eY.bijective_singularHomologyMap ℤ (n + 2))
  have hs := isCyclicGenerator_sphGen n
  obtain ⟨u, hu⟩ := (hx.map HX).exists_unit hs
  obtain ⟨v, hv⟩ := hs.exists_unit (hy.map HY)
  have hgf : (g.comp eX.toFun).Homotopic (eY.toFun.comp f) :=
    (ContinuousMap.Homotopic.refl (eY.toFun.comp f)).comp eX.left_inv
  have h1 : g.singularHomologyMap ℤ (n + 2) (HX x) = k • HY y := by
    refine (ContinuousMap.singularHomologyMap_comp g eX.toFun x).symm.trans ?_
    refine (LinearMap.congr_fun
      (ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ (n + 2) hgf) x).trans ?_
    refine (ContinuousMap.singularHomologyMap_comp eY.toFun f x).trans ?_
    refine (congrArg (eY.toFun.singularHomologyMap ℤ (n + 2)) h).trans ?_
    exact map_zsmul (eY.toFun.singularHomologyMap ℤ (n + 2)) k y
  have h2 : g.sphereDegree = u * k * v := by
    refine sphereDegree_eq_of_generator g ?_
    have h2 : g.singularHomologyMap ℤ (n + 2) ((u : ℤ) • HX x) = (u : ℤ) • k • HY y :=
      (map_zsmul (g.singularHomologyMap ℤ (n + 2)) (u : ℤ) (HX x)).trans
        (congrArg ((u : ℤ) • ·) h1)
    refine (congrArg (g.singularHomologyMap ℤ (n + 2)) hu).trans (h2.trans ?_)
    refine (congrArg (fun w ↦ (u : ℤ) • k • w) hv).trans ?_
    rw [mul_smul, mul_smul]
  obtain ⟨t⟩ := nonempty_equiv_int (n := n + 3) (X := Sph n) ⟨ContinuousMap.HomotopyEquiv.refl _⟩
  have h3 : coneDegree t t g * coneDegree a t eX.toFun =
      coneDegree b t eY.toFun * coneDegree a b f := by
    rw [← coneDegree_comp, ← coneDegree_comp]
    exact coneDegree_homotopic a t hgf
  rw [coneDegree_sphere, h2] at h3
  obtain ⟨p, hp⟩ := isUnit_coneDegree a t eX
  obtain ⟨q, hq⟩ := isUnit_coneDegree b t eY
  rw [← hp, ← hq] at h3
  refine ⟨u * v * p * q⁻¹, ?_⟩
  have h4 : coneDegree a b f = (q⁻¹ : ℤˣ) * (q * coneDegree a b f) := by
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [h4, ← h3]
  push_cast
  ring

end HomotopySphere

end TopComb
