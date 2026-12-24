module

public import Mathlib.Algebra.Lie.InvariantForm

/-!
# Simple ideals of a Lie algebra with a definite invariant form

Let `L` be a finite-dimensional Lie algebra over a field with a symmetric invariant bilinear form
`Φ` that is anisotropic (`Φ x x = 0` only for `x = 0`), for instance the Lie algebra of a compact
Lie group with an `Ad`-invariant inner product. The *simple ideals* of `L` are its nonabelian
minimal ideals (`TopComb.CompactLieStructure.simpleIdeals`). This file proves the decomposition
`L = 𝔷 ⊕ 𝔤₁ ⊕ ⋯ ⊕ 𝔤ₖ` of `L` into its centre and its simple ideals, used for the structure
theorem of compact connected Lie groups (Bredon, *Introduction to Compact Transformation Groups*,
Theorem 0.6.9, p. 30).

* `TopComb.CompactLieStructure.center_sup_sSup_simpleIdeals`: `𝔷 ⊔ ⨆ 𝔤ᵢ = L`.
* `TopComb.CompactLieStructure.disjoint_simpleIdeal_sup`: each simple ideal meets the sum of the
  centre and the other simple ideals in `0`; `disjoint_center_sSup_simpleIdeals` for the centre.
* `TopComb.CompactLieStructure.finite_simpleIdeals`: there are finitely many simple ideals.
* `TopComb.CompactLieStructure.lie_eq_zero_of_ne`: distinct simple ideals commute.
* `TopComb.CompactLieStructure.mem_center_sup_iff`: the centralizer of the other simple ideals is
  `𝔷 ⊕ 𝔤ᵢ`.
* `TopComb.CompactLieStructure.eq_zero_of_forall_lie_eq_zero`: a simple ideal has zero centre.
-/

@[expose] public section

open LieAlgebra LieModule LieSubmodule

namespace TopComb.CompactLieStructure

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- **Simple ideals.** The simple ideals of a Lie algebra `L`: the minimal nonzero ideals (atoms
of the lattice of ideals) that are not abelian. -/
def simpleIdeals : Set (LieIdeal K L) := {I | IsAtom I ∧ ¬IsLieAbelian I}

variable {K L}

/-- **A simple ideal is perfect**: `⁅𝔤ᵢ, 𝔤ᵢ⁆ = 𝔤ᵢ`. -/
theorem lie_self_eq {I : LieIdeal K L} (hI : I ∈ simpleIdeals K L) : ⁅I, I⁆ = I :=
  lie_eq_self_of_isAtom_of_nonabelian I hI.1 hI.2

/-- **Distinct simple ideals meet in `0`.** -/
theorem inf_eq_bot_of_ne {I J : LieIdeal K L} (hI : I ∈ simpleIdeals K L)
    (hJ : J ∈ simpleIdeals K L) (hIJ : I ≠ J) : I ⊓ J = ⊥ :=
  (hI.1.disjoint_of_ne hJ.1 hIJ).eq_bot

/-- **Distinct simple ideals commute**: `⁅x, y⁆ = 0` for `x ∈ 𝔤ᵢ`, `y ∈ 𝔤ⱼ`, `i ≠ j`. -/
theorem lie_eq_zero_of_ne {I J : LieIdeal K L} (hI : I ∈ simpleIdeals K L)
    (hJ : J ∈ simpleIdeals K L) (hIJ : I ≠ J) {x y : L} (hx : x ∈ I) (hy : y ∈ J) :
    ⁅x, y⁆ = 0 := by
  have h : ⁅x, y⁆ ∈ I ⊓ J := lie_le_inf I J (lie_mem_lie (I := I) (N := J) hx hy)
  rwa [inf_eq_bot_of_ne hI hJ hIJ, LieSubmodule.mem_bot] at h

section Form

variable [Module.Finite K L] (Φ : LinearMap.BilinForm K L) (hΦ_inv : Φ.lieInvariant L)

/-- An anisotropic form: `Φ x x = 0` only for `x = 0`. -/
def IsAnisotropic : Prop := ∀ x, Φ x x = 0 → x = 0

variable {Φ}

omit [Module.Finite K L] in
include hΦ_inv in
/-- **An ideal meets its orthogonal in `0`** for an anisotropic form. -/
theorem disjoint_orthogonal (hΦ : IsAnisotropic Φ) (I : LieIdeal K L) :
    Disjoint I (InvariantForm.orthogonal Φ hΦ_inv I) := by
  rw [disjoint_iff, _root_.eq_bot_iff]
  intro x hx
  rw [LieSubmodule.mem_inf, InvariantForm.mem_orthogonal] at hx
  rw [LieSubmodule.mem_bot]
  exact hΦ x (hx.2 x hx.1)

include hΦ_inv in
/-- **An ideal and its orthogonal are complementary** for a reflexive anisotropic form. -/
theorem isCompl_orthogonal (hΦ_refl : Φ.IsRefl) (hΦ : IsAnisotropic Φ) (I : LieIdeal K L) :
    IsCompl I (InvariantForm.orthogonal Φ hΦ_inv I) := by
  rw [← LieSubmodule.isCompl_toSubmodule, InvariantForm.orthogonal_toSubmodule,
    LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hΦ_refl,
    ← InvariantForm.orthogonal_toSubmodule _ hΦ_inv, LieSubmodule.disjoint_toSubmodule]
  exact disjoint_orthogonal hΦ_inv hΦ I

include hΦ_inv in
/-- **Every ideal is the supremum of the minimal ideals below it**, for a reflexive anisotropic
invariant form. -/
theorem sSup_atoms_le_eq (hΦ_refl : Φ.IsRefl) (hΦ : IsAnisotropic Φ) :
    ∀ I : LieIdeal K L, sSup {J : LieIdeal K L | IsAtom J ∧ J ≤ I} = I := by
  intro I
  apply le_antisymm
  · exact sSup_le fun J hJ ↦ hJ.2
  by_cases hI : I = ⊥
  · exact hI.le.trans bot_le
  obtain ⟨J, hJ, hJI⟩ := (eq_bot_or_exists_atom_le I).resolve_left hI
  let J' := InvariantForm.orthogonal Φ hΦ_inv J
  suffices I ≤ J ⊔ (J' ⊓ I) by
    refine this.trans ?_
    apply sup_le
    · exact le_sSup ⟨hJ, hJI⟩
    rw [← sSup_atoms_le_eq hΦ_refl hΦ (J' ⊓ I)]
    apply sSup_le_sSup
    intro A hA
    exact ⟨hA.1, hA.2.trans inf_le_right⟩
  suffices J ⊔ J' = ⊤ by rw [← sup_inf_assoc_of_le _ hJI, this, top_inf_eq]
  exact (isCompl_orthogonal hΦ_inv hΦ_refl hΦ J).codisjoint.eq_top
termination_by I => Module.finrank K I
decreasing_by
  apply Submodule.finrank_lt_finrank_of_lt
  suffices ¬I ≤ J' by simpa
  intro hIJ'
  apply hJ.1
  rw [_root_.eq_bot_iff]
  exact disjoint_orthogonal hΦ_inv hΦ J le_rfl (hJI.trans hIJ')

omit [Module.Finite K L] in
include hΦ_inv in
/-- **An abelian ideal is central** for an anisotropic invariant form: for `j` in an abelian ideal
and any `x`, `Φ ⁅j, x⁆ ⁅j, x⁆ = -Φ x ⁅j, ⁅j, x⁆⁆ = 0`. -/
theorem le_center_of_isLieAbelian (hΦ : IsAnisotropic Φ) (J : LieIdeal K L)
    (hJ : IsLieAbelian J) : J ≤ center K L := by
  intro j hj
  rw [LieModule.mem_maxTrivSubmodule]
  intro x
  rw [← neg_eq_zero, lie_skew]
  apply hΦ
  have hjx : ⁅j, x⁆ ∈ J := by rw [← lie_skew]; exact neg_mem (J.lie_mem hj)
  have h0 : ⁅j, ⁅j, x⁆⁆ = 0 := by
    have := hJ.trivial ⟨j, hj⟩ ⟨⁅j, x⁆, hjx⟩
    exact congrArg Subtype.val this
  rw [hΦ_inv, h0, map_zero, neg_zero]

include hΦ_inv in
/-- **The centre and the simple ideals span `L`**: `𝔷 ⊔ ⨆ 𝔤ᵢ = L`, for a reflexive anisotropic
invariant form. -/
theorem center_sup_sSup_simpleIdeals (hΦ_refl : Φ.IsRefl) (hΦ : IsAnisotropic Φ) :
    center K L ⊔ sSup (simpleIdeals K L) = (⊤ : LieIdeal K L) := by
  rw [eq_top_iff, ← sSup_atoms_le_eq hΦ_inv hΦ_refl hΦ ⊤]
  refine sSup_le fun J hJ ↦ ?_
  by_cases hab : IsLieAbelian J
  · exact le_sup_of_le_left (le_center_of_isLieAbelian hΦ_inv hΦ J hab)
  · exact le_sup_of_le_right (le_sSup ⟨hJ.1, hab⟩)

omit [Module.Finite K L] in
include hΦ_inv in
/-- **A simple ideal is orthogonal to the centre.** -/
theorem simpleIdeal_le_orthogonal_center {I : LieIdeal K L} (hI : I ∈ simpleIdeals K L) :
    I ≤ InvariantForm.orthogonal Φ hΦ_inv (center K L) := by
  rw [← lie_self_eq hI, LieSubmodule.lieIdeal_oper_eq_span, LieSubmodule.lieSpan_le]
  rintro _ ⟨x, y, rfl⟩
  intro z hz
  have hz' : ∀ w : L, ⁅w, z⁆ = 0 := (LieModule.mem_maxTrivSubmodule K L L z).1 hz
  change Φ z ⁅(x : L), (y : L)⁆ = 0
  have hsk : Φ ⁅(x : L), z⁆ (y : L) = -Φ z ⁅(x : L), (y : L)⁆ := hΦ_inv _ _ _
  have hxz : ⁅(x : L), z⁆ = 0 := hz' x
  rw [hxz, map_zero, LinearMap.zero_apply, eq_comm, neg_eq_zero] at hsk
  exact hsk

omit [Module.Finite K L] in
include hΦ_inv in
/-- **Distinct simple ideals are orthogonal.** -/
theorem simpleIdeal_le_orthogonal {I J : LieIdeal K L} (hI : I ∈ simpleIdeals K L)
    (hJ : J ∈ simpleIdeals K L) (hIJ : J ≠ I) : J ≤ InvariantForm.orthogonal Φ hΦ_inv I := by
  rw [← lie_self_eq hJ, LieSubmodule.lieIdeal_oper_eq_span, LieSubmodule.lieSpan_le]
  rintro _ ⟨x, y, rfl⟩
  intro z hz
  change Φ z ⁅(x : L), (y : L)⁆ = 0
  have hsk : Φ ⁅(x : L), z⁆ (y : L) = -Φ z ⁅(x : L), (y : L)⁆ := hΦ_inv _ _ _
  have hxz : ⁅(x : L), z⁆ = 0 := lie_eq_zero_of_ne hJ hI hIJ x.2 hz
  rw [hxz, map_zero, LinearMap.zero_apply, eq_comm, neg_eq_zero] at hsk
  exact hsk

omit [Module.Finite K L] in
include hΦ_inv in
/-- **The centre is orthogonal to a simple ideal.** -/
theorem center_le_orthogonal (hΦ_symm : Φ.IsSymm) {I : LieIdeal K L}
    (hI : I ∈ simpleIdeals K L) : center K L ≤ InvariantForm.orthogonal Φ hΦ_inv I := by
  intro z hz x hx
  rw [hΦ_symm.eq]
  exact simpleIdeal_le_orthogonal_center hΦ_inv hI hx z hz

omit [Module.Finite K L] in
include hΦ_inv in
/-- **A simple ideal meets the sum of the centre and the other simple ideals in `0`.** -/
theorem disjoint_simpleIdeal_sup (hΦ_symm : Φ.IsSymm) (hΦ : IsAnisotropic Φ) {I : LieIdeal K L}
    (hI : I ∈ simpleIdeals K L) :
    Disjoint I (center K L ⊔ sSup (simpleIdeals K L \ {I})) := by
  refine (disjoint_orthogonal hΦ_inv hΦ I).mono_right (sup_le ?_ (sSup_le ?_))
  · exact center_le_orthogonal hΦ_inv hΦ_symm hI
  · rintro J ⟨hJ, hJI⟩
    exact simpleIdeal_le_orthogonal hΦ_inv hI hJ hJI

omit [Module.Finite K L] in
include hΦ_inv in
/-- **The centre meets the sum of the simple ideals in `0`.** -/
theorem disjoint_center_sSup_simpleIdeals (hΦ : IsAnisotropic Φ) :
    Disjoint (center K L) (sSup (simpleIdeals K L)) := by
  refine (disjoint_orthogonal hΦ_inv hΦ (center K L)).mono_right (sSup_le fun J hJ ↦ ?_)
  exact simpleIdeal_le_orthogonal_center hΦ_inv hJ

omit [Module.Finite K L] in
include hΦ_inv in
/-- **The simple ideals are independent.** -/
theorem sSupIndep_simpleIdeals (hΦ_symm : Φ.IsSymm) (hΦ : IsAnisotropic Φ) :
    sSupIndep (simpleIdeals K L) := fun _ hI ↦
  (disjoint_simpleIdeal_sup hΦ_inv hΦ_symm hΦ hI).mono_right le_sup_right

include hΦ_inv in
/-- **There are finitely many simple ideals.** -/
theorem finite_simpleIdeals (hΦ_symm : Φ.IsSymm) (hΦ : IsAnisotropic Φ) :
    (simpleIdeals K L).Finite :=
  WellFoundedGT.finite_of_sSupIndep (sSupIndep_simpleIdeals hΦ_inv hΦ_symm hΦ)

include hΦ_inv in
/-- **An element commuting with the centre and all simple ideals is central.** If
`⁅x, y⁆ = 0` for `y` in every simple ideal, then `x` lies in the centre. -/
theorem mem_center_of_forall_simpleIdeals (hΦ_symm : Φ.IsSymm) (hΦ : IsAnisotropic Φ) {x : L}
    (hx : ∀ J ∈ simpleIdeals K L, ∀ y ∈ J, ⁅x, y⁆ = 0) : x ∈ center K L := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro y
  have hy : y ∈ (⊤ : LieIdeal K L) := LieSubmodule.mem_top y
  rw [← center_sup_sSup_simpleIdeals hΦ_inv hΦ_symm.isRefl hΦ] at hy
  rw [← lie_skew, neg_eq_zero]
  let P : Submodule K L := (LieAlgebra.ad K L x).ker
  have hP : (center K L ⊔ sSup (simpleIdeals K L)).toSubmodule ≤ P := by
    rw [LieSubmodule.sup_toSubmodule, LieSubmodule.sSup_toSubmodule]
    refine sup_le (fun z hz ↦ ?_) (sSup_le fun J hJ z hz ↦ ?_)
    · rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hz
      exact hz x
    · obtain ⟨J', hJ', rfl⟩ := hJ
      exact hx J' hJ' z hz
  exact hP hy

include hΦ_inv in
/-- **The centralizer of the other simple ideals.** An element `x` satisfies `⁅x, y⁆ = 0` for `y`
in every simple ideal other than `𝔤ᵢ` if and only if `x ∈ 𝔷 ⊕ 𝔤ᵢ`. -/
theorem mem_center_sup_iff (hΦ_symm : Φ.IsSymm) (hΦ : IsAnisotropic Φ) {I : LieIdeal K L}
    (hI : I ∈ simpleIdeals K L) (x : L) :
    (∀ J ∈ simpleIdeals K L, J ≠ I → ∀ y ∈ J, ⁅x, y⁆ = 0) ↔ x ∈ center K L ⊔ I := by
  constructor
  · intro hx
    have hx' : x ∈ I ⊔ InvariantForm.orthogonal Φ hΦ_inv I := by
      rw [(isCompl_orthogonal hΦ_inv hΦ_symm.isRefl hΦ I).sup_eq_top]
      exact LieSubmodule.mem_top x
    obtain ⟨a, ha, b, hb, rfl⟩ := LieSubmodule.mem_sup _ _ _ |>.1 hx'
    have hbz : b ∈ center K L := by
      refine mem_center_of_forall_simpleIdeals hΦ_inv hΦ_symm hΦ fun J hJ y hy ↦ ?_
      by_cases hJI : J = I
      · subst hJI
        have h1 : ⁅b, y⁆ ∈ J := J.lie_mem hy
        have h2 : ⁅b, y⁆ ∈ InvariantForm.orthogonal Φ hΦ_inv J := by
          rw [← lie_skew]; exact neg_mem ((InvariantForm.orthogonal Φ hΦ_inv J).lie_mem hb)
        have := (disjoint_orthogonal hΦ_inv hΦ J).le_bot ⟨h1, h2⟩
        exact (LieSubmodule.mem_bot _).1 this
      · have h1 := hx J hJ hJI y hy
        rw [add_lie, lie_eq_zero_of_ne hI hJ (Ne.symm hJI) ha hy, zero_add] at h1
        exact h1
    rw [add_comm]
    exact LieSubmodule.mem_sup _ _ _ |>.2 ⟨b, hbz, a, ha, rfl⟩
  · intro hx J hJ hJI y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := LieSubmodule.mem_sup _ _ _ |>.1 hx
    rw [LieModule.mem_maxTrivSubmodule] at ha
    rw [add_lie, lie_eq_zero_of_ne hI hJ (Ne.symm hJI) hb hy, add_zero, ← lie_skew, ha, neg_zero]

include hΦ_inv in
/-- **A simple ideal has zero centre**: an element `x ∈ 𝔤ᵢ` with `⁅x, y⁆ = 0` for all `y ∈ 𝔤ᵢ`
is `0`. -/
theorem eq_zero_of_forall_lie_eq_zero (hΦ_symm : Φ.IsSymm) (hΦ : IsAnisotropic Φ)
    {I : LieIdeal K L} (hI : I ∈ simpleIdeals K L) {x : L} (hx : x ∈ I)
    (hxI : ∀ y ∈ I, ⁅x, y⁆ = 0) : x = 0 := by
  have hz : x ∈ center K L := by
    refine mem_center_of_forall_simpleIdeals hΦ_inv hΦ_symm hΦ fun J hJ y hy ↦ ?_
    by_cases hJI : J = I
    · subst hJI; exact hxI y hy
    · exact lie_eq_zero_of_ne hI hJ (Ne.symm hJI) hx hy
  have := (disjoint_center_sSup_simpleIdeals hΦ_inv hΦ).le_bot ⟨hz, le_sSup hI hx⟩
  exact (LieSubmodule.mem_bot _).1 this

end Form

end TopComb.CompactLieStructure
