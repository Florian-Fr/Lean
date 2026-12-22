module

public import NeuralCodes.CentralRel
public import NeuralCodes.RabinBasis

/-!
# Adjusting lifts in a central extension

The values of the gluing words on arbitrary lifts lie in the kernel. Since the
kernel is central, these values can be cancelled simultaneously by multiplying
each generator by a kernel element obtained from the abelian basis.
-/

@[expose] public section

namespace NeuralCodes.Rabin

open scoped IsMulCommutative

variable {A G : Type} [Group G]

/-- Adjust a lift of the free generators so that all gluing words evaluate to one
without changing their projection to the group given by the cover presentation. -/
theorem adjust {S : Set (FreeGroup A)} {d : L A → ℕ} {w : FreeGroup A}
    (f : G →* PresentedGroup (cover S d w)) (hc : f.ker ≤ Subgroup.center G)
    (a : FreeGroup (Bool × B A) →* G) (ha : f.comp a = PresentedGroup.mk (cover S d w)) :
    ∃ b : FreeGroup (Bool × B A) →* G,
      f.comp b = PresentedGroup.mk (cover S d w) ∧ ∀ l, b (joinRel d w l) = 1 := by
  have : IsMulCommutative f.ker :=
    ⟨⟨fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hc y.property) x)⟩⟩
  have hk (l : L A) : a (joinRel d w l) ∈ f.ker := by
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, ha]
    exact PresentedGroup.one_of_mem (Or.inr ⟨l, rfl⟩)
  let u : L A → f.ker := fun l => ⟨(a (joinRel d w l))⁻¹, f.ker.inv_mem (hk l)⟩
  obtain ⟨v, hv⟩ := (basis (G := f.ker) d w).surjective u
  let t := f.ker.subtype.comp (FreeGroup.lift v)
  have ht (x : FreeGroup (L A)) : t x ∈ f.ker := (FreeGroup.lift v x).property
  let b : FreeGroup (L A) →* G :=
    { toFun := fun x => a x * t x
      map_one' := by simp
      map_mul' := fun x y => by
        rw [map_mul, map_mul, mul_assoc, ← mul_assoc (a y),
          Subgroup.mem_center_iff.mp (hc (ht x)) (a y), mul_assoc, ← mul_assoc] }
  refine ⟨b, ?_, ?_⟩
  · rw [← ha]
    apply MonoidHom.ext
    intro x
    change f (a x * t x) = f (a x)
    rw [map_mul, MonoidHom.mem_ker.mp (ht x), mul_one]
  intro l
  have hl : t (joinRel d w l) = (a (joinRel d w l))⁻¹ :=
    congrArg Subtype.val (congrFun hv l)
  exact (congrArg (a (joinRel d w l) * ·) hl).trans (mul_inv_cancel _)

end NeuralCodes.Rabin
