module

public import TopComb.CechBorel.ProjectivePGroup
public import TopComb.CechBorel.CayleyPlane.ConnectingNaturality
public import TopComb.CechBorel.CayleyPlane.HopfSpaceRing
public import TopComb.KTheory.HopfInvariant.SphereProductCohomology

/-!
# The bidegree of a homogeneous map which is the identity on the diagonal

Let `B : V × V → V` be a map as in the Hopf construction, `V = ℝᵏ⁺¹`, `k ≥ 1`, with `B(x, x) = x`
for `|x| = 1`. Then the actions of the two maps `b ↦ B(s, b)` and `a ↦ B(a, s)` of the disk on
`Ȟᵏ⁺¹(D, ∂D; R)` add up to the identity, for every commutative ring `R`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology Metric Module TopComb.Cech
open scoped OnePoint

namespace TopComb.KTheory

/-- The unit sphere of `ℝᵏ⁺¹`. -/
local notation "𝕊" n:max => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

variable {k : ℕ} {R : Type} [CommRing R]

/-- The sphere `Sᵏ` as the one-point compactification of `ℝᵏ`. -/
def onePointHomeomorphSphere (k : ℕ) : OnePoint (EuclideanSpace ℝ (Fin k)) ≃ₜ 𝕊 k :=
  (poleHomeomorph _).trans (TauCeti.sphereHomeomorphOfFinrankEq (by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin k) × ℝ)).finrank_eq, finrank_prod,
      finrank_self, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]))

theorem bijective_groupMap_sphere (i : ℕ) : Function.Bijective
    (groupMap (R := R) (onePointHomeomorphSphere k).continuous i) :=
  bijective_groupMap_homeomorph _ i

theorem isModuleGenerator_one_sphere (hk : k ≠ 0) :
    IsModuleGenerator R (one PUnit.{1} (𝕊 k) R) :=
  .of_map (bijective_groupMap_sphere (R := R) 0) (by
    have h : groupMap (R := R) (onePointHomeomorphSphere k).continuous 0
        (one PUnit.{1} (𝕊 k) R) = one PUnit.{1} (OnePoint (EuclideanSpace ℝ (Fin k))) R :=
      groupMap_one _
    rw [h]
    exact isModuleGenerator_one_onePoint finrank_euclideanSpace_fin hk)

theorem subsingleton_groupSphere {i : ℕ} (h0 : i ≠ 0) (hi : i ≠ k) :
    Subsingleton (CohomologyGroup R (𝕊 k) i) :=
  have := subsingleton_onePoint (R := R)
    (V := EuclideanSpace ℝ (Fin k)) finrank_euclideanSpace_fin h0 hi
  (bijective_groupMap_sphere (R := R) i).1.subsingleton

theorem exists_isModuleGenerator_sphere (hk : k ≠ 0) :
    ∃ g : CohomologyGroup R (𝕊 k) k, IsModuleGenerator R g := by
  obtain ⟨g, hg⟩ := exists_isModuleGenerator_onePoint (R := R)
    (V := EuclideanSpace ℝ (Fin k)) finrank_euclideanSpace_fin hk
  obtain ⟨g', rfl⟩ := (bijective_groupMap_sphere (R := R) k).2 g
  exact ⟨g', .of_map (bijective_groupMap_sphere (R := R) k) hg⟩

theorem _root_.TopComb.Cech.IsModuleGenerator.free {M : Type} [AddCommGroup M] [Module R M] {x : M}
    (hx : IsModuleGenerator R x) : Module.Free R M :=
  .of_equiv (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M x) hx)

theorem free_groupSphere (hk : k ≠ 0) (i : ℕ) : Module.Free R (RelCohomology R (𝕊 k) ∅ i) := by
  by_cases h0 : i = 0
  · subst h0
    exact IsModuleGenerator.free (isModuleGenerator_one_sphere hk)
  by_cases hi : i = k
  · subst hi
    obtain ⟨g, hg⟩ := exists_isModuleGenerator_sphere (R := R) hk
    exact IsModuleGenerator.free hg
  have : Subsingleton (RelCohomology R (𝕊 k) ∅ i) := subsingleton_groupSphere (R := R) h0 hi
  infer_instance

/-- The pullback of a class of positive degree along a constant map is zero. -/
theorem groupMap_const_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (y : Y)
    {i : ℕ} (hi : i ≠ 0) (u : CohomologyGroup R Y i) :
    groupMap (R := R) (continuous_const : Continuous fun _ : X => y) i u = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have : Subsingleton (CohomologyGroup R PUnit.{1} (j + 1)) :=
    subsingleton_cohomology_of_contractibleSpace _ j
  have h := groupMap_comp (R := R) (continuous_const : Continuous fun _ : X => PUnit.unit)
    (continuous_const : Continuous fun _ : PUnit.{1} => y) continuous_const u
  exact h.trans (by rw [Subsingleton.elim (groupMap _ _ u) 0, map_zero])

/-- **The two degrees of a map `h : Sᵏ × Sᵏ → Sᵏ` with `h(x, x) = x`**, `k ≥ 1`: the actions of
`h(·, s)` and `h(s, ·)` on `Ȟᵏ(Sᵏ; R)` add up to the identity. -/
theorem groupMap_axes_add (hk : k ≠ 0) {h : 𝕊 k × 𝕊 k → 𝕊 k} (hh : Continuous h)
    (hd : ∀ x, h (x, x) = x) (s : 𝕊 k) (u : CohomologyGroup R (𝕊 k) k) :
    groupMap (R := R) (hh.comp (continuous_id.prodMk continuous_const) :
        Continuous fun x => h (x, s)) k u +
      groupMap (R := R) (hh.comp (continuous_const.prodMk continuous_id) :
        Continuous fun x => h (s, x)) k u = u := by
  have := free_groupSphere (R := R) hk
  obtain ⟨a, b, e⟩ := exists_eq_add_of_surjective_crossMap
    (isModuleGenerator_one_sphere (R := R) hk).2 (fun i h0 hi => subsingleton_groupSphere h0 hi)
    (bijective_crossMap_sphere R (k + 1) isClosed_empty).2 (groupMap hh k u)
  have key {f₁ f₂ : 𝕊 k → 𝕊 k} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
      {g : 𝕊 k → 𝕊 k} (hg : Continuous g) (hfg : ∀ x, h (f₁ x, f₂ x) = g x) :
      groupMap (R := R) hg k u = groupMap (R := R) h₁ k a + groupMap (R := R) h₂ k b := by
    obtain rfl : g = fun x => h (f₁ x, f₂ x) := funext fun x => (hfg x).symm
    rw [groupMap_comp (h₁.prodMk h₂) hh hg, e, map_add]
    exact congrArg₂ (· + ·) (groupMap_comp (h₁.prodMk h₂) continuous_fst h₁ a).symm
      (groupMap_comp (h₁.prodMk h₂) continuous_snd h₂ b).symm
  have c (v : CohomologyGroup R (𝕊 k) k) := groupMap_const_eq_zero (X := 𝕊 k) s hk v
  have k1 := key continuous_id (continuous_const : Continuous fun _ => s)
    (hh.comp (continuous_id.prodMk continuous_const)) (fun x => rfl)
  have k2 := key (continuous_const : Continuous fun _ => s) continuous_id
    (hh.comp (continuous_const.prodMk continuous_id)) (fun x => rfl)
  have k3 := key continuous_id continuous_id continuous_id hd
  rw [k1, k2, c, c, add_zero, zero_add]
  exact k3.symm.trans (groupMap_id continuous_id u)

/-- The unit sphere as the boundary of the unit disk. -/
def boundaryHomeomorph (k : ℕ) : unitDiskBoundary (EuclideanSpace ℝ (Fin (k + 1))) ≃ₜ 𝕊 k where
  toFun x := ⟨x.1.1, mem_sphere_zero_iff_norm.2 x.2⟩
  invFun x := ⟨⟨x.1, sphere_subset_closedBall x.2⟩, mem_sphere_zero_iff_norm.1 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The bidegree of a map which is the identity on the diagonal**: if `B(x, x) = x` for unit
vectors `x` of `V = ℝᵏ⁺¹`, `k ≥ 1`, then the actions of the maps `a ↦ B(a, s)` and `b ↦ B(s, b)` of
the unit disk on `Ȟᵏ⁺¹(D, ∂D; R)` add up to the identity. -/
theorem relPull_diskRight_add_diskLeft (hk : k ≠ 0)
    (B : BiradialMap (EuclideanSpace ℝ (Fin (k + 1)))) (hB : ∀ x, ‖x‖ = 1 → B.toFun (x, x) = x)
    {s : EuclideanSpace ℝ (Fin (k + 1))} (hs : ‖s‖ = 1)
    (e : RelCohomology R (UnitDisk (EuclideanSpace ℝ (Fin (k + 1))))
      (unitDiskBoundary (EuclideanSpace ℝ (Fin (k + 1)))) (k + 1)) :
    relPull R (B.continuous_diskRight hs) (B.diskRight_boundary hs) (k + 1) e +
      relPull R (B.continuous_diskLeft hs) (B.diskLeft_boundary hs) (k + 1) e = e := by
  let V := EuclideanSpace ℝ (Fin (k + 1))
  have hT : IsClosed (unitDiskBoundary V) := isClosed_unitDiskBoundary
  have : Subsingleton (RelCohomology R (UnitDisk V) ∅ (k + 1)) := by
    have : ContractibleSpace (UnitDisk V) :=
      (convex_closedBall (0 : V) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    exact subsingleton_cohomology_of_contractibleSpace _ k
  obtain ⟨v, rfl⟩ := (exact_closedPair₃ (unitDiskBoundary V) (Smith.fieldCoeff.{0, 0} R) k hT e).1
    (Subsingleton.elim _ _)
  obtain ⟨u, rfl⟩ := (bijective_groupMap_homeomorph (R := R) (boundaryHomeomorph k) k).2 v
  let h : 𝕊 k × 𝕊 k → 𝕊 k := fun p => ⟨B.toFun (p.1, p.2), mem_sphere_zero_iff_norm.2 (by
    rw [B.norm_map', mem_sphere_zero_iff_norm.1 p.1.2, mem_sphere_zero_iff_norm.1 p.2.2,
      one_mul])⟩
  have hh : Continuous h := (B.continuous_toFun.comp (by fun_prop)).subtype_mk _
  let s' : 𝕊 k := ⟨s, mem_sphere_zero_iff_norm.2 hs⟩
  -- the maps of the disk and the maps of the sphere
  have key {f : UnitDisk V → UnitDisk V} (hf : Continuous f)
      (hf' : unitDiskBoundary V ⊆ f ⁻¹' unitDiskBoundary V) {g : 𝕊 k → 𝕊 k} (hg : Continuous g)
      (hfg : ∀ x : unitDiskBoundary V, (f x : V) = g (boundaryHomeomorph k x)) :
      relPull R hf hf' (k + 1) ((closedConnecting (unitDiskBoundary V)
        (Smith.fieldCoeff.{0, 0} R) k hT).hom
          (groupMap (R := R) (boundaryHomeomorph k).continuous k u)) =
        (closedConnecting (unitDiskBoundary V) (Smith.fieldCoeff.{0, 0} R) k hT).hom
          (groupMap (R := R) (boundaryHomeomorph k).continuous k (groupMap hg k u)) := by
    let f' : unitDiskBoundary V → unitDiskBoundary V := fun x => ⟨f x, hf' x.2⟩
    have hf'' : Continuous f' := (hf.comp continuous_subtype_val).subtype_mk _
    refine (relPull_closedConnecting hT hT hf hf' hf'' (fun _ => rfl) k _).trans ?_
    refine congrArg _ ?_
    have h1 : (boundaryHomeomorph k) ∘ f' = g ∘ (boundaryHomeomorph k) :=
      funext fun x => Subtype.ext (hfg x)
    have h2 {q q' : unitDiskBoundary V → 𝕊 k} (hq : Continuous q) (hq' : Continuous q')
        (h : q = q') : groupMap (R := R) hq k u = groupMap hq' k u := by subst h; rfl
    refine (groupMap_comp hf'' (boundaryHomeomorph k).continuous
      ((boundaryHomeomorph k).continuous.comp hf'') u).symm.trans ?_
    exact (h2 _ (hg.comp (boundaryHomeomorph k).continuous) h1).trans
      (groupMap_comp (boundaryHomeomorph k).continuous hg _ u)
  have k1 := key (B.continuous_diskRight hs) (B.diskRight_boundary hs)
    (hh.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : 𝕊 k => s')))
    (fun _ => rfl)
  have k2 := key (B.continuous_diskLeft hs) (B.diskLeft_boundary hs)
    (hh.comp ((continuous_const : Continuous fun _ : 𝕊 k => s').prodMk continuous_id))
    (fun _ => rfl)
  refine (congrArg₂ (· + ·) k1 k2).trans ?_
  rw [← map_add, ← map_add]
  exact congrArg _ (congrArg _ (groupMap_axes_add hk hh
    (fun x => Subtype.ext (hB x (mem_sphere_zero_iff_norm.1 x.2))) s' u))

end TopComb.KTheory
