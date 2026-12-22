module

public import NeuralCodes.CentralRel

/-!
# Identities among the centrality relators

If every defining word has central image, each original relator is central
modulo the center. Its commutator therefore defines a homomorphism to the
center. This homomorphism kills the gluing words, so perfectness forces it
to vanish. Thus the centrality relators themselves have trivial image.
-/

@[expose] public section

namespace NeuralCodes.Rabin

open scoped commutatorElement IsMulCommutative

variable {A G : Type} [Group G]

private def commutatorHom (x : G) (hx : ∀ y, ⁅x, y⁆ ∈ Subgroup.center G) :
    G →* Subgroup.center G where
  toFun y := ⟨⁅x, y⁆, hx y⟩
  map_one' := Subtype.ext (commutatorElement_one_right x)
  map_mul' y z := by
    apply Subtype.ext
    change ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆
    have h : Commute y ⁅x, z⁆ := Subgroup.mem_center_iff.mp (hx z) y
    rw [commutatorElement_mul_right_eq_mul_conj, h.right_comm, mul_inv_cancel_right]

/-- In every central extension of the presented group, arbitrary lifts of
the generators still satisfy the centrality relators. -/
theorem identity_rel {S : Set (FreeGroup A)} {d : L A → ℕ} {w : FreeGroup A}
    (f : FreeGroup (Bool × B A) →* G) (hf : Function.Surjective f)
    (h : ∀ r ∈ cover S d w, f r ∈ Subgroup.center G) :
    ∀ r ∈ centralize (old S), f r = 1 := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  have hq : Function.Surjective (q.comp f) :=
    (QuotientGroup.mk'_surjective _).comp hf
  apply (central_iff f hf _).mpr
  intro r hr
  have ha := (central_iff (q.comp f) hq (old S)).mp
    (fun t ht => (QuotientGroup.eq_one_iff _).mpr (h t (.inl ht))) r hr
  have hc (y : G) : ⁅f r, y⁆ ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅f r, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp ha (q y)).symm
  let φ := (commutatorHom (f r) hc).comp f
  have hk : Subgroup.normalClosure (relations ∅ d w) ≤ φ.ker := by
    apply Subgroup.normalClosure_le_normal
    intro t ht
    have hj : t ∈ Set.range (joinRel d w) := by simpa [relations] using ht
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (h t (.inr hj)) (f r))
  let ψ : PresentedGroup (relations ∅ d w) →* Subgroup.center G :=
    QuotientGroup.lift _ φ hk
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨t, rfl⟩ := hf y
  have ht : φ t = 1 := DFunLike.congr_fun (abelian_trivial ψ) (PresentedGroup.mk _ t)
  exact (commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val ht)).symm

end NeuralCodes.Rabin
