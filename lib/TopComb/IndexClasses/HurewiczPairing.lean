module

public import TopComb.IndexClasses.Integrals
public import TopComb.FramedManifolds.IntegralModel
public import TopComb.FramedManifolds.LoopCopies
public import TopComb.FramedManifolds.SphereLoops
public import TopComb.IndexClasses.HurewiczTorsion
import TopComb.FramedManifolds.TopClass

@[expose] public section

/-!
# Hurewicz classes and integrals

Let `p` be a map of the cube `I^L` to a space `Y` that maps the boundary to a point `y`, let
`C ⊆ Y` be a set that contains `y`, and let `z ∈ H^L(Y, C; ℝ)`. The composition of `p` and the
retraction `ℝ^L → I^L` pulls `z` back to a class with bounded support. Its integral is, up to a
constant factor that depends only on `L` and on the generator of `ℝ^L`, the value of `z` on the
Hurewicz class of `p` (`TopComb.IndexClasses.exists_evalInt_hurewicz_eq`).

The values of the real cohomology classes on the integral homology classes are all homomorphisms
`H_L(Y; ℤ) → ℝ` (`TopComb.IndexClasses.exists_evalInt_eq`), and they determine the cohomology class
(`TopComb.IndexClasses.eq_zero_of_evalInt`).
-/

noncomputable section

open Set Function Topology Module TauCeti CategoryTheory AlgebraicTopology
open TopComb.FramedManifolds
open scoped Topology.Homotopy unitInterval

namespace TopComb.IndexClasses

/-- The homology group `Hₙ(X; ℤ)`. -/
abbrev IntHom (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

theorem injective_intCoeff_real : CategoryTheory.Injective (intCoeff ℝ) := by
  have : DivisibleBy ℝ ℤ := divisibleByIntOfCharZero
  have := (Module.Baer.of_divisible ℝ).injective
  exact Module.injective_object_of_injective_module ℤ ℝ

section Universal

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- **Universal coefficients**: each homomorphism `Hₙ(X; ℤ) → ℝ` is given by a class of `Hⁿ(X; ℝ)`.
-/
theorem exists_evalInt_eq (ψ : IntHom X n →+ ℝ) :
    ∃ a : AbsH ℝ X n, ∀ z : IntHom X n, evalInt z a = ψ z := by
  have := injective_intCoeff_real
  let f : IntHom X n →ₗ[ℤ] intCoeff ℝ :=
    { toFun := ψ
      map_add' := ψ.map_add
      map_smul' := fun a z ↦ by
        refine (congrArg ψ (int_smul_eq_zsmul _ a z)).trans ((map_zsmul ψ a z).trans ?_)
        exact (int_smul_eq_zsmul _ a (ψ z)).symm }
  obtain ⟨b, hb⟩ := ((TopCat.of X).singularKroneckerEquiv (R := ModuleCat.of ℤ ℤ)
    (M := intCoeff ℝ) ℤ n).surjective (ModuleCat.ofHom f)
  obtain ⟨a, rfl⟩ := bijective_toInt.2 b
  rw [TopCat.singularKroneckerEquiv_apply] at hb
  exact ⟨a, fun z ↦ ConcreteCategory.congr_hom hb z⟩

/-- The values on the integral homology classes determine a real cohomology class. -/
theorem eq_zero_of_evalInt {a : AbsH ℝ X n} (h : ∀ z : IntHom X n, evalInt z a = 0) : a = 0 := by
  have := injective_intCoeff_real
  refine (injective_iff_map_eq_zero _).1 bijective_toInt.1 a ?_
  refine ((TopCat.of X).singularKroneckerEquiv (R := ModuleCat.of ℤ ℤ)
    (M := intCoeff ℝ) ℤ n).injective ?_
  rw [map_zero, TopCat.singularKroneckerEquiv_apply]
  exact ModuleCat.hom_ext (LinearMap.ext h)

theorem evalInt_add (z z' : IntHom X n) (a : AbsH ℝ X n) :
    evalInt (z + z') a = evalInt z a + evalInt z' a := map_add (ModuleCat.Hom.hom
      ((TopCat.of X).singularKronecker (R := ModuleCat.of ℤ ℤ) (M := intCoeff ℝ) ℤ n
        (toInt n a))) z z'

/-- The values of a class on the integral homology classes. -/
def evalHom (a : AbsH ℝ X n) : IntHom X n →+ ℝ :=
  AddMonoidHom.mk' (fun z ↦ evalInt z a) fun z z' ↦ evalInt_add z z' a

end Universal

section Cube

variable {L : ℕ}

/-- The quotient map `ℝᴸ → I^L → Sᴸ` that maps the complement of the open cube to a point. -/
def cubeMap (L : ℕ) : C(Fin L → ℝ, Sph L) := (cubeToSphere L).comp (clamp L)

theorem cubeMap_eq_iff {x y : Fin L → ℝ} (hx : x ∈ openCube L) : cubeMap L y = cubeMap L x ↔
    y = x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hx' : clamp L x ∉ Cube.boundary (Fin L) := by
    rintro ⟨j, hj | hj⟩
    · exact (hx j).1.ne' ((coe_clamp hx j).symm.trans (congrArg Subtype.val hj))
    · exact (hx j).2.ne ((coe_clamp hx j).symm.trans (congrArg Subtype.val hj))
  rcases cubeToSphere_eq_cubeToSphere_iff.1 h with h | h
  · have hy : y ∈ openCube L := by
      by_contra hy
      exact hx' (h ▸ clamp_mem_boundary hy)
    funext j
    rw [← coe_clamp hx j, ← coe_clamp hy j, h]
  · exact absurd h.2 hx'

theorem cubeMap_of_notMem {x : Fin L → ℝ} (hx : x ∉ openCube L) :
    cubeMap L x = TauCeti.sphereNorthPole L :=
  cubeToSphere_eq_sphereNorthPole_iff.2 (clamp_mem_boundary hx)

theorem cubeMap_ne [NeZero L] {x : Fin L → ℝ} (hx : x ∈ openCube L) :
    cubeMap L x ≠ TauCeti.sphereNorthPole L := by
  intro h
  have hy : (0 : Fin L → ℝ) ∉ openCube L := fun h₀ ↦ lt_irrefl _ (h₀ 0).1
  exact hy ((cubeMap_eq_iff hx).1 ((cubeMap_of_notMem hy).trans h.symm) ▸ hx)

/-- The map from the open cube to the sphere is an open embedding. -/
theorem isOpenEmbedding_cubeMap [NeZero L] :
    IsOpenEmbedding ((cubeMap L).comp (inclMap (openCube L))) := by
  refine .of_continuous_injective_isOpenMap (map_continuous _)
    (fun x y h ↦ Subtype.ext ((cubeMap_eq_iff y.2).1 h)) fun U hU ↦ ?_
  refine (isQuotientMap_cubeToSphere L).isOpen_preimage.1 ?_
  have h₁ : IsOpen (Subtype.val '' U : Set (Fin L → ℝ)) :=
    (isOpen_openCube L).isOpenMap_subtype_val U hU
  let v : C(Fin L → I, Fin L → ℝ) := ⟨fun t j ↦ t j, by fun_prop⟩
  convert h₁.preimage v.continuous using 1
  have hv (t : Fin L → I) : clamp L (v t) = t :=
    funext fun j ↦ projIcc_of_mem zero_le_one (t j).2
  ext t
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    refine ((cubeMap_eq_iff x.2).1 (Eq.trans ?_ h.symm)).symm
    exact congrArg (cubeToSphere L) (hv t)
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    change cubeToSphere L (clamp L x) = _
    rw [h, hv]

end Cube

section Pairing

variable {L : ℕ}

theorem isBounded_openCube (L : ℕ) : Bornology.IsBounded (openCube L) :=
  (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun x hx ↦ mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hx j).1]
      exact (hx j).2.le)

theorem mapsTo_cubeMap (L : ℕ) : MapsTo (cubeMap L) (openCube L)ᶜ {TauCeti.sphereNorthPole L} :=
  fun _ hx ↦ cubeMap_of_notMem hx

/-- The pull back of a class of the pair of a sphere and a point has a nonzero integral. -/
theorem exists_integ_cubeMap_ne_zero [NeZero L] {u : PairH ℝ (Fin L → ℝ) {0}ᶜ L}
    (hu : IsGenerator u) : ∃ w : PairH ℝ (Sph L) {TauCeti.sphereNorthPole L} L,
      integ u (openCube L) (pairPull (cubeMap L) (mapsTo_cubeMap L) L w) ≠ 0 := by
  let p : Fin L → ℝ := fun _ ↦ 1 / 2
  have hp : p ∈ openCube L := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hp' : ({p} : Set (Fin L → ℝ)) ⊆ openCube L := singleton_subset_iff.2 hp
  let T : C(Fin L → ℝ, Fin L → ℝ) := ⟨fun x ↦ x + -p, by fun_prop⟩
  have hT : MapsTo T {p}ᶜ {0}ᶜ := fun x hx h ↦ hx (add_neg_eq_zero.1 h)
  let w₀ : PairH ℝ (Fin L → ℝ) {p}ᶜ L := pairPull T hT L u
  have h₀ : integ u {p} w₀ = 1 := by
    have h₁ := integ_affine hu Bornology.isBounded_singleton T (.refl ℝ _) (-p) (fun _ ↦ rfl)
      (A' := {p}) (fun x ↦ add_neg_eq_zero.symm) hT u
    rwa [linPull_refl, integ_self hu] at h₁
  let j : C(openCube L, Sph L) := (cubeMap L).comp (inclMap (openCube L))
  have hj : MapsTo j {z | z.1 ∉ ({p} : Set (Fin L → ℝ))} {cubeMap L p}ᶜ :=
    fun x hx h ↦ hx ((cubeMap_eq_iff hp).1 h)
  obtain ⟨v, hv⟩ := (bijective_pairPull_of_isOpenEmbedding (k := ℝ) isOpenEmbedding_cubeMap
    (K := {cubeMap L p}) isClosed_singleton (by rintro _ rfl; exact ⟨⟨p, hp⟩, rfl⟩) hj
    (fun x hx h ↦ hx (congrArg (cubeMap L) h)) L).2 (BaseBordism.res (openCube L) L w₀)
  have hc : MapsTo (cubeMap L) {p}ᶜ {cubeMap L p}ᶜ := fun x hx h ↦ hx ((cubeMap_eq_iff hp).1 h)
  have h₁ : pairPull (cubeMap L) hc L v = w₀ := by
    refine (BaseBordism.bijective_res (k := ℝ) isClosed_singleton (isOpen_openCube L) hp' L).1 ?_
    exact (pairPull_pairPull _ _ _ _ _ _).trans hv
  have hn : MapsTo (ContinuousMap.id (Sph L)) {TauCeti.sphereNorthPole L} {cubeMap L p}ᶜ :=
    fun x hx h ↦ cubeMap_ne hp (Eq.trans (Eq.symm h) hx)
  refine ⟨pairPull (ContinuousMap.id _) hn L v, ?_⟩
  have h₂ : pairPull (cubeMap L) (mapsTo_cubeMap L) L (pairPull (ContinuousMap.id _) hn L v) =
      widen hp' L w₀ := by
    rw [← h₁]
    exact pairPull_square (mapsTo_cubeMap L) hn (mapsTo_id_compl hp') hc (fun _ ↦ rfl) L v
  rw [h₂, integ_widen hu _ (isBounded_openCube L), h₀]
  exact one_ne_zero

/-- The integral of the pull back of a class along a composition, for two bounds of the support. -/
theorem integ_pairPull_comp {X S Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace S] [TopologicalSpace Y] {n : ℕ} {u : PairH ℝ X {0}ᶜ n} (hu : IsGenerator u)
    {A B : Set X} (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) {D : Set S} {C : Set Y}
    {c : C(X, S)} (hc : MapsTo c Bᶜ D) {q : C(S, Y)} (hq : MapsTo q D C) {f : C(X, Y)}
    (hf : MapsTo f Aᶜ C) (h : q.comp c = f) (z : PairH ℝ Y C n) :
    integ u B (pairPull c hc n (pairPull q hq n z)) = integ u A (pairPull f hf n z) := by
  subst h
  have h₁ : MapsTo (q.comp c) (A ∪ B)ᶜ C := fun x hx ↦ hf fun hx' ↦ hx (.inl hx')
  rw [← integ_widen hu subset_union_left (hA.union hB), widen_pairPull _ _ _ h₁, pairPull_pairPull,
    ← integ_widen hu subset_union_right (hA.union hB), widen_pairPull _ _ _ h₁]

/-- **Hurewicz classes and integrals**: there is a constant `κ` such that for all maps `p` of the
cube to a space `Y` with the value `y` on the boundary, and all classes `z ∈ H^L(Y, C; ℝ)`, `y ∈ C`,
the value of `z` on the Hurewicz class of `p` is `κ` times the integral of the pull back of `z`. -/
theorem exists_evalInt_hurewicz_eq {l : ℕ} {u : PairH ℝ (Fin (l + 1) → ℝ) {0}ᶜ (l + 1)}
    (hu : IsGenerator u) : ∃ κ : ℝ, ∀ {Y : Type} [TopologicalSpace Y] {y : Y}
      (p : Ω^ (Fin (l + 1)) Y y) {C : Set Y} (_ : y ∈ C) {A : Set (Fin (l + 1) → ℝ)}
      (_ : Bornology.IsBounded A)
      (h : MapsTo ((p : C(Fin (l + 1) → I, Y)).comp (clamp (l + 1))) Aᶜ C)
      (z : PairH ℝ Y C (l + 1)),
      evalInt (HomotopyGroup.hurewiczIntHom Y y l (Additive.ofMul (loopClass p)))
        (toAbs C (l + 1) z) =
          κ * integ u A
            (pairPull ((p : C(Fin (l + 1) → I, Y)).comp (clamp (l + 1))) h (l + 1) z) := by
  have hl : 2 ≤ l + 1 := hu.two_le
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  have hS := hasSphereCohomology_sph (k := ℝ) (l + 1 + 1) (by omega)
  let s₀ := HomotopyGroup.hurewiczIntHom (Sph (l + 1 + 1)) (TauCeti.sphereNorthPole _) (l + 1)
    (Additive.ofMul (loopClass (sphereGenLoop (l + 1 + 1))))
  let g : PairH ℝ (Sph (l + 1 + 1)) {TauCeti.sphereNorthPole (l + 1 + 1)} (l + 1 + 1) →ₗ[ℝ] ℝ :=
    integ u (openCube _) ∘ₗ pairPull (cubeMap _) (mapsTo_cubeMap _) _
  let f : PairH ℝ (Sph (l + 1 + 1)) {TauCeti.sphereNorthPole (l + 1 + 1)} (l + 1 + 1) →ₗ[ℝ] ℝ :=
    evalInt s₀ ∘ₗ toAbs _ _
  obtain ⟨s, hs, hs'⟩ := hS.exists_pairH_generator (by omega) (TauCeti.sphereNorthPole _)
  have hgs : g s ≠ 0 := fun h₀ ↦ by
    obtain ⟨w, hw⟩ := exists_integ_cubeMap_ne_zero hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hs' ▸ Submodule.mem_top (x := w))
    exact hw (((g.map_smul c s).trans (congrArg (c • ·) h₀)).trans (smul_zero c))
  have hfg (w) : f w = f s / g s * g w := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hs' ▸ Submodule.mem_top (x := w))
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    field_simp
  refine ⟨f s / g s, fun {Y} _ {y} p {C} hy {A} hA h z ↦ ?_⟩
  let q : C(Sph (l + 1 + 1), Y) := GenLoop.toSphere p
  have hq₀ : q (TauCeti.sphereNorthPole _) = y := GenLoop.toSphere_sphereNorthPole p
  have hq : MapsTo q {TauCeti.sphereNorthPole _} C := by
    rintro _ rfl
    exact hq₀.symm ▸ hy
  have hqc : q.comp (cubeMap _) = (p : C(Fin (l + 1 + 1) → I, Y)).comp (clamp _) :=
    ContinuousMap.ext fun x ↦ GenLoop.toSphere_cubeToSphere p _
  have h₁ := hfg (pairPull q hq _ z)
  have h₂ : f (pairPull q hq _ z) = evalInt (HomotopyGroup.hurewiczIntHom Y y (l + 1)
      (Additive.ofMul (loopClass p))) (toAbs C _ z) := by
    change evalInt s₀ (toAbs _ _ (pairPull q hq _ z)) = _
    rw [toAbs_pairPull, evalInt_absPull]
    have h₃ := HomotopyGroup.hurewiczIntHom_map q hq₀ (loopClass (sphereGenLoop (l + 1 + 1)))
    have h₄ : HomotopyGroup.map q hq₀ (loopClass (sphereGenLoop (l + 1 + 1))) = loopClass p :=
      congrArg loopClass (GenLoop.map_toSphere_sphereGenLoop p)
    rw [h₄] at h₃
    exact congrArg (fun z' ↦ evalInt z' (toAbs C _ z)) h₃.symm
  have h₅ : g (pairPull q hq _ z) = integ u A (pairPull ((p : C(Fin (l + 1 + 1) → I, Y)).comp
      (clamp _)) h _ z) := by
    exact integ_pairPull_comp hu hA (isBounded_openCube _) (mapsTo_cubeMap _) hq h hqc z
  rw [← h₂, ← h₅]
  exact h₁

end Pairing

end TopComb.IndexClasses
