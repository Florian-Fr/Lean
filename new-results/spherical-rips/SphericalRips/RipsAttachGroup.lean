import SphericalRips.RipsSymGroup
import SphericalRips.RipsAttHomPair
import SphericalRips.RipsLawBand
import TauCeti.Topology.Algebra.OrthogonalGroup
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The rotation group, the structure group `G⁺_X`, and the disk bundle `SO(d) ×_{G⁺} P(X)`

Manuscript, Lemma `lem:attach` and Section `sec:second` (the pentagonal disk bundle `D_*`).

* `SOg m`: the rotation group `SO(m)` as the real special orthogonal matrix group, a compact,
  path-connected Hausdorff topological group; `rot : SOg m →* OrthEu m` its action on `ℝ^m`
  (`rot_apply`, `continuous_rot_apply`, `isoDet_rot`), onto the orientation-preserving
  orthogonal maps (`exists_rot_eq`).
* For an injective configuration `X : ι → ℝ^m`: `attGrp X = G⁺_X`, the rotations preserving the
  point set of `X`, with its permutation action on the labels (`attPerm`, `rot_attPerm`); it is
  finite when `X` spans (`finite_attGrp`). If `X` has an orthogonal symmetry of determinant `-1`,
  every congruent copy of `X` is a rotated copy (`exists_rot_copy`), and two rotations give the
  same copy exactly when they differ by an element of `G⁺_X` (`mem_attGrp_of_range_eq`).
* The balancing polytope `P(X)` as a convex body in its direction space `plane X` (the affine
  dependences of `X`): an interior point `ctr` of `P(X)` fixed by `G⁺_X` (the average of an
  interior point over the group), the translate `pBody = P(X) - ctr`, its gauge `pGauge` (a disk
  gauge, `isDiskGauge_pGauge`, whose disk is `pBody`, `mem_diskSet_pGauge`), and the action
  `pRep` of `G⁺_X` on `plane X` by permuting coordinates, preserving the gauge (`pGauge_pRep`).
* `DStar hX ...` is the disk bundle `SO(d) ×_{G⁺_X} P(X)` of `lem:attach` in the form of
  `SphericalRips.AttHom.AttDisk`, with boundary `SStar = SO(d) ×_{G⁺_X} ∂P(X)`; the boundary is a
  cofibration, with explicit NDR data from the fibrewise radial push (`sStarNDR`,
  `hasHomotopyExtensionProperty_sStar`).
-/

noncomputable section

open Finset Topology Matrix
open scoped RealInnerProductSpace

namespace SphericalRips.Attach

open SphericalRips.AttHom

/-! ## The rotation group -/

/-- The rotation group `SO(m)`, as real special orthogonal matrices. -/
abbrev SOg (m : ℕ) := Matrix.specialOrthogonalGroup (Fin m) ℝ

variable {m : ℕ}

/-- The inclusion `SO(m) → O(m)` of matrix groups. -/
def soToUnitary (m : ℕ) : SOg m →* Matrix.unitaryGroup (Fin m) ℝ where
  toFun g := ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The action of a rotation matrix on `ℝ^m`. -/
def rot (m : ℕ) : SOg m →* OrthEu m :=
  UnitaryGroup.toLinearIsometryEquiv.comp (soToUnitary m)

theorem rot_apply (g : SOg m) (v : Eu m) :
    rot m g v = WithLp.toLp 2 ((g : Matrix (Fin m) (Fin m) ℝ) *ᵥ v.ofLp) := by
  rw [rot, MonoidHom.comp_apply, UnitaryGroup.toLinearIsometryEquiv_apply]
  rfl

theorem continuous_rot_apply : Continuous fun p : SOg m × Eu m => rot m p.1 p.2 := by
  have h1 : Continuous fun p : SOg m × Eu m => ((p.1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ p.2.ofLp) :=
    (continuous_subtype_val.comp continuous_fst).matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  exact ((PiLp.continuous_toLp 2 _).comp h1).congr fun p => (rot_apply p.1 p.2).symm

theorem continuous_rot_apply_pi {ι : Type*} :
    Continuous fun p : SOg m × (ι → Eu m) => fun i => rot m p.1 (p.2 i) := by
  refine continuous_pi fun i => ?_
  have h : Continuous fun p : SOg m × (ι → Eu m) => (p.1, p.2 i) :=
    continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
  exact continuous_rot_apply.comp (f := fun p : SOg m × (ι → Eu m) => (p.1, p.2 i)) h

theorem isoDet_rot (g : SOg m) : isoDet m (rot m g) = 1 := by
  rw [isoDet_apply]
  have := UnitaryGroup.det_toLinearIsometryEquiv (soToUnitary m g)
  change LinearMap.det (rot m g).toLinearIsometry.toLinearMap = _
  rw [show (rot m g).toLinearIsometry.toLinearMap =
    (UnitaryGroup.toLinearIsometryEquiv (soToUnitary m g)).toLinearIsometry.toLinearMap from rfl,
    this]
  exact (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2

/-- Every orientation-preserving orthogonal map is a rotation matrix. -/
theorem exists_rot_eq {L : OrthEu m} (hL : isoDet m L = 1) : ∃ g : SOg m, rot m g = L := by
  obtain ⟨A, hA⟩ := UnitaryGroup.toLinearIsometryEquiv_surjective L
  have hdet : (A : Matrix (Fin m) (Fin m) ℝ).det = 1 := by
    rw [← UnitaryGroup.det_toLinearIsometryEquiv, hA]
    rw [isoDet_apply] at hL
    exact hL
  exact ⟨⟨A, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨A.2, hdet⟩⟩,
    by rw [← hA]; rfl⟩

theorem norm_rot (g : SOg m) (v : Eu m) : ‖rot m g v‖ = ‖v‖ := (rot m g).norm_map v

theorem inner_rot (g : SOg m) (v w : Eu m) : ⟪rot m g v, rot m g w⟫ = ⟪v, w⟫ :=
  (rot m g).inner_map_map v w

theorem rot_inv_apply (g : SOg m) (v : Eu m) : rot m g⁻¹ (rot m g v) = v := by
  rw [map_inv]; exact orthEu_inv_self_apply _ v

theorem rot_apply_inv (g : SOg m) (v : Eu m) : rot m g (rot m g⁻¹ v) = v := by
  rw [map_inv]; exact orthEu_inv_apply_self _ v

/-! ## The structure group `G⁺_X` -/

section Struct

variable {ι : Type} {X : ι → Eu m}

/-- The structure group `G⁺_X`: rotations preserving the point set of `X`. -/
def attGrp (X : ι → Eu m) : Subgroup (SOg m) := (symmGroupPlus X).comap (rot m)

theorem mem_attGrp {g : SOg m} : g ∈ attGrp X ↔ rot m g ∈ symmGroup X :=
  ⟨fun h => h.1, fun h => ⟨h, isoDet_rot g⟩⟩

/-- `G⁺_X → G_X`. -/
def attToSymm (X : ι → Eu m) : attGrp X →* symmGroup X where
  toFun h := ⟨rot m h, h.2.1⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- The permutation of labels induced by `G⁺_X`. -/
def attPerm (hX : Function.Injective X) : attGrp X →* Equiv.Perm ι :=
  (symmPerm hX).comp (attToSymm X)

theorem rot_attPerm (hX : Function.Injective X) (h : attGrp X) (e : ι) :
    rot m h (X e) = X (attPerm hX h e) := by
  have := symmPerm_spec hX (attToSymm X h) e
  exact this.symm

theorem rot_attPerm_symm (hX : Function.Injective X) (h : attGrp X) (e : ι) :
    rot m h (X ((attPerm hX h).symm e)) = X e := by
  rw [rot_attPerm hX, Equiv.apply_symm_apply]

theorem attPerm_injective (hX : Function.Injective X)
    (hs : Submodule.span ℝ (Set.range X) = ⊤) : Function.Injective (attPerm hX) := by
  intro a b hab
  have h1 : rot m a = rot m b := by
    refine orthEu_ext_of_span hs ?_
    rintro _ ⟨e, rfl⟩
    rw [rot_attPerm hX, rot_attPerm hX, hab]
  apply Subtype.ext
  apply Subtype.ext
  have := UnitaryGroup.toLinearIsometryEquiv_injective (ι := Fin m) (𝕜 := ℝ)
    (show UnitaryGroup.toLinearIsometryEquiv (soToUnitary m a) =
      UnitaryGroup.toLinearIsometryEquiv (soToUnitary m b) from h1)
  exact congrArg (fun A : Matrix.unitaryGroup (Fin m) ℝ => (A : Matrix (Fin m) (Fin m) ℝ)) this

/-- `G⁺_X` is finite for a spanning injective configuration. -/
theorem finite_attGrp [Finite ι] (hX : Function.Injective X)
    (hs : Submodule.span ℝ (Set.range X) = ⊤) : Finite (attGrp X) :=
  Finite.of_injective _ (attPerm_injective hX hs)

/-- If `X` has a symmetry of determinant `-1`, every congruent copy of `X` is a rotated copy
(proof of `lem:attach`: the copies form one `SO(d)`-orbit). -/
theorem exists_rot_copy {s : OrthEu m} (hs : s ∈ symmGroup X) (hdet : isoDet m s = -1)
    (L : OrthEu m) : ∃ g : SOg m, Set.range (fun i => rot m g (X i)) =
      Set.range (fun i => L (X i)) := by
  obtain ⟨L', hL', hr⟩ := exists_rotation_copy hs hdet L
  obtain ⟨g, rfl⟩ := exists_rot_eq hL'
  exact ⟨g, hr⟩

/-- Two rotations giving the same copy of `X` differ by an element of `G⁺_X`. -/
theorem mem_attGrp_of_range_eq {g g' : SOg m}
    (h : Set.range (fun i => rot m g (X i)) = Set.range (fun i => rot m g' (X i))) :
    g⁻¹ * g' ∈ attGrp X := by
  rw [mem_attGrp]
  intro v
  simp only [map_mul, map_inv, orthEu_mul_apply]
  constructor
  · rintro ⟨e, he⟩
    have : rot m g' v ∈ Set.range fun i => rot m g' (X i) := by
      rw [← h]; exact ⟨e, by simp only; rw [he, orthEu_inv_apply_self]⟩
    obtain ⟨e', he'⟩ := this
    exact ⟨e', (rot m g').injective he'⟩
  · rintro ⟨e, rfl⟩
    have : rot m g' (X e) ∈ Set.range fun i => rot m g (X i) := by rw [h]; exact ⟨e, rfl⟩
    obtain ⟨e', he'⟩ := this
    refine ⟨e', ?_⟩
    simp only at he' ⊢
    rw [← he', orthEu_inv_self_apply]

end Struct

end SphericalRips.Attach
