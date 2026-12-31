import RandomThresholds.TopologySurfaceEuler
import RandomThresholds.TopologyParity
import TauCeti.GroupTheory.SurfaceGroup.Abelianization
import Mathlib.Data.ZMod.Basic

/-! Actual normalized degree-two cores of Euler characteristic one are
projective-plane cores with fundamental group of order two; Euler
characteristic two cores are spheres. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds

/- The following two elementary low-genus identities are proved here.
The group presentation argument follows Tau Ceti's Apache-2.0
GroupTheory/SurfaceGroup/LowGenus.lean. -/
namespace LowGenus

open TauCeti.SurfaceGroup TauCeti.SurfaceGroup.Nonorientable Multiplicative Additive

private def rpInverse : Multiplicative (ZMod 2) →* Nonorientable 1 0 :=
  AddMonoidHom.toMultiplicativeLeft <| ZMod.lift 2
    ⟨zmultiplesHom _ (Additive.ofMul (c 1 0 0)), by
      have h := nonorientableWord_c_peripheral 1 0
      simp only [nonorientableWord_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one] at h
      simp [← ofMul_zpow, h]⟩

private theorem rpInverse_intCast (k : ℤ) :
    rpInverse (.ofAdd (k : ZMod 2)) = c 1 0 0 ^ k := by
  simp [rpInverse, ZMod.lift_coe]

def projectivePlaneEquiv : Nonorientable 1 0 ≃* Multiplicative (ZMod 2) :=
  MonoidHom.toMulEquiv
    (lift (fun _ => .ofAdd 1) Fin.elim0 (by simp [nonorientableWord_def]; rfl))
    rpInverse
    (hom_ext (fun i => by
      simpa [Subsingleton.elim i 0] using rpInverse_intCast 1) fun j => j.elim0)
    (MonoidHom.ext fun x => by
      obtain ⟨k,hk⟩ := ZMod.intCast_surjective x.toAdd
      rw [MonoidHom.comp_apply, ← ofAdd_toAdd x, ← hk, rpInverse_intCast, map_zpow,
        lift_c, ← ofAdd_zsmul, zsmul_one, MonoidHom.id_apply])

theorem sphere_subsingleton : Subsingleton (Orientable 0 0) := by
  refine ⟨fun a b => ?_⟩
  have h : (MonoidHom.id _ : Orientable 0 0 →* Orientable 0 0) = 1 :=
    TauCeti.SurfaceGroup.Orientable.hom_ext (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0
  exact (DFunLike.congr_fun h a).trans (DFunLike.congr_fun h b).symm

end LowGenus

namespace TriComplex

open TopComb.TriangulatedSurfaces

variable {V E F : Type} (X : TriComplex V E F)
variable [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq X.NormalVertex]
variable [Fintype V] [Fintype E] [Fintype F] [Fintype X.NormalVertex]

theorem edges_have_faces_of_degree_two (hd : ∀ e : E, X.degree e = 2) (e : E) :
    ∃ f i, (X.boundary f i).1 = e := by
  classical
  by_contra hh
  have hzero : X.degree e = 0 := by
    unfold degree
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hf).2
    exact hh ⟨f,i,hi⟩
  have hh' := hd e
  omega

/-- The actual normalized cell complex has the surface type determined
by its original cellular Euler characteristic. -/
theorem normalized_surface_type (hd : ∀ e : E, X.degree e = 2) (hc : X.DualConnected) :
    ∃ t : SurfaceType, Nonempty (TopComb.Nerve.Poly
      X.normalize.barycentric.toPreAbstractSimplicialComplex ≃ₜ WordSpace t.word) ∧
      t.eulerChar = X.normalize.chi := by
  have hs := X.normalized_isTriangulatedSurface hd
  have hconn := X.normalize.barycentric_connected
    (fun e => X.edges_have_faces_of_degree_two hd e)
    X.normalize_every_vertex_has_edge (X.normalize_dualConnected hc)
  obtain ⟨t,⟨e⟩,_⟩ := hs.existsUnique_surfaceType hconn
  refine ⟨t,⟨e⟩,?_⟩
  rw [hs.eulerChar_surfaceType e]
  exact X.normalize.barycentric_eulerChar (fun e => X.edges_have_faces_of_degree_two hd e)
    X.normalize_every_vertex_has_edge

/-- Exact projective-plane surface classification, with no unproved
surface-type hypothesis. -/
theorem normalized_projectivePlane (hd : ∀ e : E, X.degree e = 2) (hc : X.DualConnected)
    (hχ : X.normalize.chi = 1) :
    Nonempty (TopComb.Nerve.Poly X.normalize.barycentric.toPreAbstractSimplicialComplex ≃ₜ
      WordSpace (SurfaceType.nonorientable 0).word) := by
  obtain ⟨t,⟨e⟩,ht⟩ := X.normalized_surface_type hd hc
  rw [hχ] at ht
  have heq : t = .nonorientable 0 := by
    cases t with
    | orientable g => simp [SurfaceType.eulerChar] at ht; omega
    | nonorientable k =>
      have hk : k = 0 := by simp [SurfaceType.eulerChar] at ht; omega
      exact congrArg SurfaceType.nonorientable hk
  subst t
  exact ⟨e⟩

/-- The corresponding normalized spherical core. -/
theorem normalized_sphere (hd : ∀ e : E, X.degree e = 2) (hc : X.DualConnected)
    (hχ : X.normalize.chi = 2) :
    Nonempty (TopComb.Nerve.Poly X.normalize.barycentric.toPreAbstractSimplicialComplex ≃ₜ
      WordSpace (SurfaceType.orientable 0).word) := by
  obtain ⟨t,⟨e⟩,ht⟩ := X.normalized_surface_type hd hc
  rw [hχ] at ht
  have heq : t = .orientable 0 := by
    cases t with
    | orientable g =>
      have hg : g = 0 := by simp [SurfaceType.eulerChar] at ht; omega
      exact congrArg SurfaceType.orientable hg
    | nonorientable k => simp [SurfaceType.eulerChar] at ht; omega
  subst t
  exact ⟨e⟩

/-- Every actual normalized degree-two core of Euler characteristic one
has a genuine fundamental group isomorphic to C2. -/
theorem normalized_projectivePlane_pi1 (hd : ∀ e : E, X.degree e = 2) (hc : X.DualConnected)
    (hχ : X.normalize.chi = 1) (a : X.NormalVertex) :
    Nonempty (X.normalize.EdgeLoopClass a ≃* Multiplicative (ZMod 2)) := by
  obtain ⟨e⟩ := X.normalized_projectivePlane hd hc hχ
  let r := TopComb.Nerve.realizationHomeomorph X.normalize.barycentric
  let homeo := r.trans e
  let q := AbstractSimplicialComplex.vertex X.normalize.barycentric (.vertex a)
  obtain ⟨g⟩ := nonempty_fundamentalGroup_nonorientable 0 (homeo q)
  exact ⟨(X.normalize.realizationLoopEquiv a).trans
    ((FundamentalGroup.homeomorphMulEquiv homeo q).trans
      (g.trans LowGenus.projectivePlaneEquiv))⟩

/-- Every actual normalized degree-two core of Euler characteristic two
has trivial genuine edge-loop group. -/
theorem normalized_sphere_pi1 (hd : ∀ e : E, X.degree e = 2) (hc : X.DualConnected)
    (hχ : X.normalize.chi = 2) (a : X.NormalVertex) :
    Subsingleton (X.normalize.EdgeLoopClass a) := by
  obtain ⟨e⟩ := X.normalized_sphere hd hc hχ
  let r := TopComb.Nerve.realizationHomeomorph X.normalize.barycentric
  let homeo := r.trans e
  let q := AbstractSimplicialComplex.vertex X.normalize.barycentric (.vertex a)
  obtain ⟨g⟩ := nonempty_fundamentalGroup_orientable 0 (homeo q)
  let iso := (X.normalize.realizationLoopEquiv a).trans
    ((FundamentalGroup.homeomorphMulEquiv homeo q).trans g)
  have := LowGenus.sphere_subsingleton
  exact iso.injective.subsingleton

/-- Flag density equality forces normalized projective-plane core type
under dual connectivity and vanishing rational H2's Euler consequence. -/
theorem flag_closed_normalized_pi1
    (hdeg : ∀ e : E, 2 ≤ X.degree e) (hc : X.DualConnected)
    (hχ : X.normalize.chi ≤ 1)
    (hdense : (Fintype.card E : ℤ) ≤ 3 * ((Fintype.card X.NormalVertex : ℤ)-1))
    (a : X.NormalVertex) :
    Nonempty (X.normalize.EdgeLoopClass a ≃* Multiplicative (ZMod 2)) := by
  obtain ⟨ht,_,hdeg'⟩ := X.normalize.closed_equality (fun e => hdeg e) hχ hdense
  exact X.normalized_projectivePlane_pi1 (fun e => hdeg' e) hc ht a

/-- Strict LM face density forces the same normalized projective-plane
core type; the mod-two odd branch exclusion is already proved. -/
theorem lm_closed_normalized_pi1
    (hdeg : ∀ e : E, 2 ≤ X.degree e) (hc : X.DualConnected)
    (hχ : X.normalize.chi ≤ 1)
    (hdense : (Fintype.card F : ℤ) < 2 * Fintype.card X.NormalVertex)
    (a : X.NormalVertex) :
    Nonempty (X.normalize.EdgeLoopClass a ≃* Multiplicative (ZMod 2)) := by
  obtain ⟨ht,_,hdeg'⟩ := X.normalize.lm_closed_equality (fun e => hdeg e) hχ hdense
  exact X.normalized_projectivePlane_pi1 (fun e => hdeg' e) hc ht a

end TriComplex
end RandomThresholds
