module

public import NeuralCodes.RabinAction
public import NeuralCodes.RabinAmalgam
public import NeuralCodes.RabinCollapse

/-!
# The nontrivial case of the two-copy construction

When the test word is nontrivial, the gluing words act freely in the permutation
representation. Amalgamating two copies of the permutation group along those
words embeds the original group in the resulting presentation.
-/

@[expose] public section

namespace NeuralCodes.Rabin

variable {A : Type} {S : Set (FreeGroup A)} {d : L A → ℕ} {w : FreeGroup A}

/-- Each copy of the original group embeds if the test word is nontrivial. -/
theorem embeds (hd : Function.Injective d) (hw : PresentedGroup.mk S w ≠ 1) (b : Bool) :
    ∃ f : PresentedGroup S →* PresentedGroup (relations S d w), Function.Injective f ∧
      ∀ i, f (PresentedGroup.of i) = PresentedGroup.of (b, some (some i)) := by
  obtain ⟨Y, v, ρ, j, hρ, hj, hv, hg⟩ := action d hd PresentedGroup.of _ hw
  obtain ⟨K, hK, f, hf, hglue⟩ := amalgam d v _ j hj hg
  let u : L A → K := fun p => f p.1 (v p.2)
  have hu (t : Bool) :
      FreeGroup.lift (original (side u t)) = (f t).comp (ρ.comp (PresentedGroup.mk S)) := by
    apply FreeGroup.ext_hom
    intro i
    rw [FreeGroup.lift_apply_of]
    exact congrArg (f t) (hv i)
  have hr : ∀ r ∈ relations S d w, FreeGroup.lift u r = 1 := by
    refine lift_relations u ?_ ?_
    · intro t r h
      rw [hu, MonoidHom.comp_apply, MonoidHom.comp_apply, PresentedGroup.one_of_mem h,
        map_one, map_one]
    intro l
    simpa only [hu, MonoidHom.comp_apply, map_glue] using! hglue l
  let g : A → PresentedGroup (relations S d w) :=
    original (side PresentedGroup.of b)
  have hmk : FreeGroup.lift g = (PresentedGroup.mk (relations S d w)).comp (image b) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [image, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    rfl
  have h : ∀ r ∈ S, FreeGroup.lift g r = 1 := by
    intro r h
    rw [hmk, MonoidHom.comp_apply]
    apply PresentedGroup.one_of_mem
    cases b
    · exact .inl (.inl ⟨_, h, rfl⟩)
    · exact .inl (.inr ⟨_, h, rfl⟩)
  have he : (PresentedGroup.toGroup hr).comp (PresentedGroup.toGroup h) = (f b).comp ρ := by
    apply PresentedGroup.ext
    intro i
    rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of]
    change PresentedGroup.toGroup hr (PresentedGroup.of (b, some (some i))) = _
    rw [PresentedGroup.toGroup.of]
    exact congrArg (f b) (hv i)
  refine ⟨PresentedGroup.toGroup h, ?_, fun i => PresentedGroup.toGroup.of h⟩
  intro x y hxy
  apply hρ
  apply hf b
  change ((f b).comp ρ) x = ((f b).comp ρ) y
  rw [← he, MonoidHom.comp_apply, MonoidHom.comp_apply, hxy]

/-- The two-copy presentation is trivial exactly when the test word is trivial. -/
theorem trivial_iff (hd : Function.Injective d) :
    Subsingleton (PresentedGroup (relations S d w)) ↔ PresentedGroup.mk S w = 1 := by
  refine ⟨fun h => ?_, collapse⟩
  by_contra hn
  obtain ⟨f, hf, -⟩ := embeds hd hn false
  exact hn (hf (h.elim _ _))

end NeuralCodes.Rabin
