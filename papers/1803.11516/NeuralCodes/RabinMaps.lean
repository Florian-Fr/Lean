module

public import NeuralCodes.Rabin

/-!
# Homomorphisms from the Adian–Rabin presentation

An assignment of elements to the letters respects the presentation exactly
when its two restrictions respect the original relators and the gluing
words agree after exchanging the two families.
-/

@[expose] public section

namespace NeuralCodes.Rabin

variable {A K G : Type} [Group G] [Group K]

theorem map_body (f : G →* K) (v : B A → G) (w : G) (l : L A) :
    f (body v w l) = body (f ∘ v) (f w) l := by
  rcases l with ⟨(_ | _), (_ | (_ | i))⟩ <;> simp [body]

/-- Homomorphisms preserve both families of gluing words. -/
theorem map_glue (f : G →* K) (d : L A → ℕ) (v : B A → G) (w : G) (l : L A) :
    f (glue d v w l) = glue d (f ∘ v) (f w) l := by
  simp only [glue, map_mul, map_inv, map_pow, map_body, Function.comp_apply]

/-- Evaluation on a copy of the old generators is evaluation on the corresponding side. -/
theorem lift_image (v : Bool × B A → G) (b : Bool) (w : FreeGroup A) :
    FreeGroup.lift v (image b w) = FreeGroup.lift (original (side v b)) w := by
  have h : (FreeGroup.lift v).comp (image b) = FreeGroup.lift (original (side v b)) := by
    apply FreeGroup.ext_hom
    intro i
    simp [image, side, original]
  exact DFunLike.congr_fun h w

private theorem lift_side (v : Bool × B A → G) (b : Bool) :
    FreeGroup.lift v ∘ side FreeGroup.of b = side v b := by
  funext i
  exact FreeGroup.lift_apply_of

theorem lift_joinRel_iff (v : Bool × B A → G) (d : L A → ℕ) (w : FreeGroup A) (l : L A) :
    FreeGroup.lift v (joinRel d w l) = 1 ↔
      glue d (side v false) (FreeGroup.lift (original (side v false)) w) l =
        glue d (side v true) (FreeGroup.lift (original (side v true)) w) (turn l) := by
  rw [joinRel, map_mul, map_inv, mul_inv_eq_one, map_glue, map_glue, lift_side, lift_side,
    lift_image, lift_image]

/-- The original equations on each side and agreement on the gluing words are
necessary and sufficient to respect all relators. -/
theorem lift_relations_iff (S : Set (FreeGroup A)) (d : L A → ℕ) (w : FreeGroup A)
    (v : Bool × B A → G) :
    (∀ r ∈ relations S d w, FreeGroup.lift v r = 1) ↔
    (∀ b, ∀ r ∈ S, FreeGroup.lift (original (side v b)) r = 1) ∧
    ∀ l, glue d (side v false) (FreeGroup.lift (original (side v false)) w) l =
      glue d (side v true) (FreeGroup.lift (original (side v true)) w) (turn l) := by
  constructor
  · intro h
    constructor
    · intro b r hr
      rw [← lift_image]
      cases b
      · exact h _ (.inl (.inl ⟨r, hr, rfl⟩))
      · exact h _ (.inl (.inr ⟨r, hr, rfl⟩))
    exact fun l => (lift_joinRel_iff v d w l).mp (h _ (.inr ⟨l, rfl⟩))
  · rintro ⟨hs, hg⟩ _ ((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨l, rfl⟩)
    · rw [lift_image, hs false r hr]
    · rw [lift_image, hs true r hr]
    · exact (lift_joinRel_iff v d w l).mpr (hg l)

theorem lift_relations {S : Set (FreeGroup A)} {d : L A → ℕ} {w : FreeGroup A}
    (v : Bool × B A → G) (hs : ∀ b, ∀ r ∈ S, FreeGroup.lift (original (side v b)) r = 1)
    (hg : ∀ l, glue d (side v false) (FreeGroup.lift (original (side v false)) w) l =
      glue d (side v true) (FreeGroup.lift (original (side v true)) w) (turn l)) :
    ∀ r ∈ relations S d w, FreeGroup.lift v r = 1 :=
  (lift_relations_iff S d w v).mpr ⟨hs, hg⟩

end NeuralCodes.Rabin
