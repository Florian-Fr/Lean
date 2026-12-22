module

public import NeuralCodes.PresentationFamily

/-!
# Central extensions and relations invisible in abelian groups

A section of a central extension gives a homomorphism to the center which
fixes the kernel. Applied to the presentation in which the relators have
been made central, this detects any relator left in that kernel.
-/

@[expose] public section

namespace NeuralCodes.Cells

open Rabin

variable {G H I : Type} [Group G] [Group H]

/-- Splitting of central extensions is invariant under group isomorphism. -/
theorem splits_congr (e : G ≃* H) (h : SplitsCentral H) : SplitsCentral G := by
  intro A _ f hf hc
  let p := e.toMonoidHom.comp f
  have hp : p.ker ≤ Subgroup.center A := by
    intro a ha
    apply hc
    exact MonoidHom.mem_ker.mpr (e.injective ((MonoidHom.mem_ker.mp ha).trans (map_one e).symm))
  obtain ⟨g, hg⟩ := h p (e.surjective.comp hf) hp
  refine ⟨g.comp e.toMonoidHom, ?_⟩
  ext x
  exact e.injective (DFunLike.congr_fun hg (e x))

/-- Projecting along a section fixes every element of the central kernel. -/
private theorem central_projection (f : G →* H) (hc : f.ker ≤ Subgroup.center G)
    (g : H →* G) (hg : f.comp g = MonoidHom.id _) :
    ∃ p : G →* Subgroup.center G, ∀ x, f x = 1 → (p x).val = x := by
  have he (x : H) : f (g x) = x := DFunLike.congr_fun hg x
  have hz (x : G) : x * (g (f x))⁻¹ ∈ Subgroup.center G := by
    apply hc
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  let p : G →* Subgroup.center G :=
    { toFun := fun x => ⟨_, hz x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := by
        intro x y
        apply Subtype.ext
        change x * y * (g (f (x * y)))⁻¹ =
          x * (g (f x))⁻¹ * (y * (g (f y))⁻¹)
        rw [map_mul, map_mul, mul_inv_rev, ← mul_assoc, mul_assoc x y, mul_assoc x,
          ← Subgroup.mem_center_iff.mp (hz y) (g (f x))⁻¹, ← mul_assoc] }
  refine ⟨p, fun x hx => ?_⟩
  change x * (g (f x))⁻¹ = x
  rw [hx, map_one, inv_one, mul_one]

/-- A null word which vanishes under every abelian evaluation already vanishes
when the relators are only required to be central. -/
theorem central_vanish {R : Set (FreeGroup I)} (hs : SplitsCentral (PresentedGroup R))
    (w : FreeGroup I) (h : PresentedGroup.mk R w = 1)
    (ha : ∀ (A : Type) [CommGroup A] (f : FreeGroup I →* A), f w = 1) :
    PresentedGroup.mk (centralize R) w = 1 := by
  let P := PresentedGroup (centralize R)
  let a := PresentedGroup.mk (centralize R)
  have hr : Subgroup.normalClosure (centralize R) ≤ (PresentedGroup.mk R).ker := by
    apply Subgroup.normalClosure_le_normal
    intro r hmem
    apply MonoidHom.mem_ker.mpr
    apply (central_iff _ (PresentedGroup.mk_surjective R) R).mpr _ r hmem
    intro v hv
    rw [PresentedGroup.one_of_mem hv]
    exact Subgroup.one_mem _
  let f : P →* PresentedGroup R := QuotientGroup.lift _ (PresentedGroup.mk R) hr
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective R x
    exact ⟨a v, rfl⟩
  have hc : f.ker ≤ Subgroup.center P := by
    have he : Subgroup.normalClosure R ≤ (Subgroup.center P).comap a := by
      apply Subgroup.normalClosure_le_normal
      exact (central_iff a (PresentedGroup.mk_surjective _) R).mp
        (fun _ hv => PresentedGroup.one_of_mem hv)
    intro x hx
    obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective (centralize R) x
    exact he (PresentedGroup.mk_eq_one_iff.mp (MonoidHom.mem_ker.mp hx))
  obtain ⟨g, hg⟩ := hs f hf hc
  obtain ⟨p, hp⟩ := central_projection f hc g hg
  let : CommGroup (Subgroup.center P) :=
    { (inferInstance : Group (Subgroup.center P)) with
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp y.property x.val) }
  exact (hp (a w) h).symm.trans (congrArg Subtype.val (ha _ (p.comp a)))

end NeuralCodes.Cells
