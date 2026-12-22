module

public import TopComb.GroupTheory.ExteriorMultiplicative

/-!
# The moving summand for a cyclic group

A continuous representation of a compact group splits into the fixed
summand and an invariant complement. If integer powers of an element are
dense, its action on that complement has no nonzero fixed vectors. Thus
the exterior character of the complement is nonzero at the generator,
including for topologically cyclic groups.
-/

@[expose] public section

noncomputable section

open TauCeti CategoryTheory Limits Module

namespace TopComb.ExteriorCharacters

variable {k G H : Type*} [RCLike k] [Group G] [TopologicalSpace G]

/-- Restrict a continuous representation along a continuous homomorphism. -/
def restrict [Group H] [TopologicalSpace H] (φ : H →* G) (hφ : Continuous φ)
    (V : ContFDRep k G) : ContFDRep k H :=
  ⟨(Action.res (FGModuleCat k) φ).obj V.obj, FDRep.isContinuous_iff.mpr fun f v =>
    (FDRep.isContinuous_iff.mp V.property f v).comp hφ⟩

/-- A subrepresentation inherits continuity by extending functionals from the subspace. -/
def subrep (V : ContFDRep k G) (S : Subrepresentation V.obj.ρ) : ContFDRep k G :=
  ⟨FDRep.of S.toRepresentation, by
    rw [FDRep.isContinuous_iff]
    intro f v
    change Continuous fun g => f (S.toRepresentation g v)
    obtain ⟨l, hl⟩ := LinearMap.exists_extend (p := S.toSubmodule) f
    rw [← hl]
    exact FDRep.isContinuous_iff.mp V.property l v.val⟩

/-- The subrepresentation on the invariant subspace. -/
def fixedSub (V : ContFDRep k G) : Subrepresentation V.obj.ρ where
  toSubmodule := Representation.invariants V.obj.ρ
  apply_mem_toSubmodule g v hv := by
    rw [(Representation.mem_invariants V.obj.ρ v).mp hv g]
    exact hv

/-- The fixed summand. -/
def fixed (V : ContFDRep k G) : ContFDRep k G := subrep V (fixedSub V)

private theorem fixed_zpow (V : ContFDRep k G) (g : G) (v : V.obj.V)
    (hv : V.obj.ρ g v = v) (m : ℤ) : V.obj.ρ (g ^ m) v = v := by
  have hi : V.obj.ρ g⁻¹ v = v := by
    simpa only [hv] using Representation.inv_self_apply V.obj.ρ g v
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, map_one, one_apply_eq_self]
  | succ n ih => rw [zpow_add, zpow_one, map_mul, mul_apply_eq_comp, hv, ih]
  | pred n ih => rw [zpow_sub, zpow_one, map_mul, mul_apply_eq_comp, hi, ih]

/-- Invariance under a topological generator is invariance under the group. -/
theorem mem_fixed_iff (V : ContFDRep k G) {g : G} (hg : DenseRange (fun m : ℤ => g ^ m))
    (v : V.obj.V) : v ∈ (fixedSub V).toSubmodule ↔ V.obj.ρ g v = v := by
  rw [show (fixedSub V).toSubmodule = Representation.invariants V.obj.ρ from rfl,
    Representation.mem_invariants]
  refine ⟨fun hv => hv g, fun hv a => ?_⟩
  let b := Module.finBasis k V.obj.V
  apply b.ext_elem
  intro i
  have h := hg.equalizer (FDRep.isContinuous_iff.mp V.property (b.coord i) v)
    (continuous_const (y := b.coord i v)) (funext fun n =>
      congrArg (b.coord i) (fixed_zpow V g v hv n))
  exact congrFun h a

variable [IsTopologicalGroup G] [CompactSpace G]

/-- An invariant complement exists by complete reducibility. -/
theorem moving_exists (V : ContFDRep k G) :
    ∃ S : Subrepresentation V.obj.ρ, IsCompl (fixedSub V) S := by
  have := Representation.isSemisimpleRepresentation_of_continuous V.obj.ρ
    (FDRep.isContinuous_iff.mp V.property)
  exact exists_isCompl (fixedSub V)

/-- A choice of invariant complement. -/
def movingSub (V : ContFDRep k G) : Subrepresentation V.obj.ρ := (moving_exists V).choose

theorem moving_compl (V : ContFDRep k G) : IsCompl (fixedSub V) (movingSub V) :=
  (moving_exists V).choose_spec

/-- The moving summand, denoted by `V_C` in tom Dieck II §5. -/
def moving (V : ContFDRep k G) : ContFDRep k G := subrep V (movingSub V)

/-- The continuous representation splits as its fixed and moving summands. -/
theorem splitting (V : ContFDRep k G) : Nonempty (V ≅ fixed V ⊞ moving V) := by
  apply iso_of_character
  rw [character_biprod]
  exact (Subrepresentation.char_add_eq_of_isCompl (moving_compl V)).symm

theorem moving_class (V : ContFDRep k G) :
    SplitK0.of (moving V) = SplitK0.of V - SplitK0.of (fixed V) := by
  have h := SplitK0.of_congr (splitting V).some
  rw [SplitK0.of_biprod] at h
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h.symm)

theorem moving_dimension (V : ContFDRep k G) :
    finrank k (Representation.invariants V.obj.ρ) + finrank k (moving V).obj.V =
      finrank k V.obj.V :=
  Submodule.finrank_add_eq_of_isCompl
    (Subrepresentation.isCompl_toSubmodule.mpr (moving_compl V))

/-- Nonvanishing of the moving exterior character at any topological generator. -/
theorem moving_nonzero (V : ContFDRep k G) {g : G} (hg : DenseRange (fun m : ℤ => g ^ m)) :
    character k G (contLambda (moving V)) g ≠ 0 := by
  rw [character_contLambda_ne_zero]
  intro v hv
  change (movingSub V).toRepresentation g v = v at hv
  have h : V.obj.ρ g v.val = v.val := congrArg Subtype.val hv
  have hd := Subrepresentation.isCompl_toSubmodule.mpr (moving_compl V)
  exact Subtype.ext (Submodule.disjoint_def.mp hd.disjoint _
    ((mem_fixed_iff V hg v.val).mpr h) v.property)

end TopComb.ExteriorCharacters
