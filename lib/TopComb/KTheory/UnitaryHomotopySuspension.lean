module

public import TopComb.TransformationGroups.SuspensionKTheorySpace
public import TopComb.Homotopy.Backport.SphereUnreducedSuspension
public import Mathlib.Topology.Compactification.OnePoint.Sphere

@[expose] public section

/-!
# The suspension of a sphere

* `TopComb.Suspension.homeomorphUnreduced`: the comparison of the two descriptions of the
  unreduced suspension;
* `TopComb.Suspension.congr`: the suspension of a homeomorphism;
* `TopComb.Suspension.sphereHomeomorph`: the suspension of the unit sphere of `E` is the unit
  sphere of `E × ℝ`;
* `TopComb.nonempty_sphere_homeomorph`: unit spheres of the same dimension are homeomorphic.
-/

noncomputable section

open Set Topology Metric Module
open scoped unitInterval

namespace TopComb

/-- The two descriptions of the unreduced suspension of a space. -/
def Suspension.homeomorphUnreduced (X : Type) [TopologicalSpace X] [Nonempty X] :
    Suspension X ≃ₜ TauCeti.UnreducedSuspension X := by
  let e : X := Classical.arbitrary X
  have h0 : ∀ x : X, TauCeti.UnreducedSuspension.mk X (x, 0) = .mk X (e, 0) := fun x =>
    TauCeti.UnreducedSuspension.mk_zero_eq x e
  have h1 : ∀ x : X, TauCeti.UnreducedSuspension.mk X (x, 1) = .mk X (e, 1) := fun x =>
    TauCeti.UnreducedSuspension.mk_one_eq x e
  let f : Suspension X → TauCeti.UnreducedSuspension X :=
    Suspension.lift _ _ (fun x t => TauCeti.UnreducedSuspension.mk X (x, t)) h0 h1
  let g : C(TauCeti.UnreducedSuspension X, Suspension X) :=
    TauCeti.UnreducedSuspension.lift ⟨fun p => .mk p.1 p.2, Suspension.continuous_mk⟩
      (fun x x' => (Suspension.mk_zero x).trans (Suspension.mk_zero x').symm)
      (fun x x' => (Suspension.mk_one x).trans (Suspension.mk_one x').symm)
  have hf : ∀ x t, f (.mk x t) = TauCeti.UnreducedSuspension.mk X (x, t) := fun _ _ => rfl
  have hg : ∀ p, g (TauCeti.UnreducedSuspension.mk X p) = .mk p.1 p.2 := fun p =>
    TauCeti.UnreducedSuspension.lift_mk _ _ _ p
  exact {
    toFun := f
    invFun := g
    left_inv := fun z => by
      induction z using Suspension.ind with
      | h0 => exact (hg (e, 0)).trans (Suspension.mk_zero e)
      | h1 => exact (hg (e, 1)).trans (Suspension.mk_one e)
      | h x t => rw [hf, hg]
    right_inv := fun z => by
      induction z using TauCeti.UnreducedSuspension.induction with
      | h p => rw [hg, hf]
    continuous_toFun := Suspension.continuous_iff.2 (TauCeti.UnreducedSuspension.mk X).continuous
    continuous_invFun := g.continuous }

/-- The map `[x, t] ↦ [f(x), t]` of suspensions. -/
def Suspension.mapFun {X Y : Type*} (f : X → Y) : Suspension X → Suspension Y :=
  Suspension.lift .bot .top (fun x t => .mk (f x) t) (fun x => Suspension.mk_zero (f x))
    fun x => Suspension.mk_one (f x)

theorem Suspension.mapFun_mapFun {X Y : Type*} {f : X → Y} {g : Y → X} (h : ∀ x, g (f x) = x)
    (z : Suspension X) : mapFun g (mapFun f z) = z := by
  induction z using Suspension.ind with
  | h0 => rfl
  | h1 => rfl
  | h x t => exact congrArg (Suspension.mk · t) (h x)

theorem Suspension.continuous_mapFun {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) : Continuous (mapFun f) :=
  Suspension.continuous_iff.2 (Suspension.continuous_mk.comp
    ((hf.comp continuous_fst).prodMk continuous_snd))

/-- **The suspension of a homeomorphism.** -/
def Suspension.congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Suspension X ≃ₜ Suspension Y where
  toFun := mapFun e
  invFun := mapFun e.symm
  left_inv := mapFun_mapFun e.symm_apply_apply
  right_inv := mapFun_mapFun e.apply_symm_apply
  continuous_toFun := continuous_mapFun e.continuous
  continuous_invFun := continuous_mapFun e.symm.continuous

section Spheres

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The suspension of a sphere is a sphere**: `S(S(E)) = S(E × ℝ)`. -/
def Suspension.sphereHomeomorph [Nontrivial E] :
    Suspension (sphere (0 : E) 1) ≃ₜ sphere (0 : WithLp 2 (E × ℝ)) 1 :=
  have : Nonempty (sphere (0 : E) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  (Suspension.homeomorphUnreduced _).trans (TauCeti.sphereUnreducedSuspensionHomeomorph E)

/-- The dimension of `E × ℝ`. -/
theorem finrank_withLp_prod_real : finrank ℝ (WithLp 2 (E × ℝ)) = finrank ℝ E + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, finrank_prod, finrank_self]

variable {E}

/-- **The unit spheres of Euclidean spaces of the same dimension are homeomorphic.** -/
theorem nonempty_sphere_homeomorph {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (h : finrank ℝ E = finrank ℝ F) :
    Nonempty (sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) :=
  ⟨((stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ F)
    (finCongr h)).toHomeomorph.subtype fun z => by simp⟩

/-- The one-point compactification of `V` is the unit sphere of a Euclidean space of dimension
`dim V + 1`. -/
theorem nonempty_onePoint_homeomorph_sphere {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [T2Space V] (h : finrank ℝ V + 1 = finrank ℝ E) :
    Nonempty (OnePoint V ≃ₜ sphere (0 : E) 1) := by
  obtain ⟨e⟩ := nonempty_sphere_homeomorph (E := EuclideanSpace ℝ (Fin (finrank ℝ E))) (F := E)
    (finrank_euclideanSpace_fin)
  exact ⟨(onePointEquivSphereOfFinrankEq (h.trans (Fintype.card_fin _).symm)).trans e⟩

end Spheres

end TopComb
