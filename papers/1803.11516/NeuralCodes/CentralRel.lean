module

public import NeuralCodes.RabinCollapse

/-!
# Centralizing the original relators

A relator commutes with the whole presented group if it commutes with each generator.
In the two-copy presentation the gluing words alone suffice for perfectness. Hence
the group remains perfect when the original relators are made central.
-/

@[expose] public section

namespace NeuralCodes.Rabin

variable {I A : Type}

/-- A word forcing a relator to commute with a specified generator. -/
def centralRel (r : FreeGroup I) (i : I) :=
  (r * FreeGroup.of i) * (FreeGroup.of i * r)⁻¹

/-- Require every word of `T` to commute with every generator. -/
def centralize (T : Set (FreeGroup I)) : Set (FreeGroup I) :=
  {u | ∃ r ∈ T, ∃ i, centralRel r i = u}

/-- Original relators on the two sides. -/
def old (S : Set (FreeGroup A)) := image false '' S ∪ image true '' S

/-- Centralize the original relators while imposing the gluing relations. -/
def cover (S : Set (FreeGroup A)) (d : L A → ℕ) (w : FreeGroup A) :=
  centralize (old S) ∪ Set.range (joinRel d w)

/-- Under a surjection, the commutator relations characterize centrality. -/
theorem central_iff {G : Type} [Group G] (f : FreeGroup I →* G)
    (hf : Function.Surjective f) (T : Set (FreeGroup I)) :
    (∀ r ∈ centralize T, f r = 1) ↔ ∀ r ∈ T, f r ∈ Subgroup.center G := by
  constructor
  · intro h r hr
    apply Subgroup.mem_center_iff.mpr
    have hc (x : FreeGroup I) : Commute (f r) (f x) := by
      induction x using FreeGroup.induction_on with
      | one => rw [map_one]; exact Commute.one_right _
      | of i =>
        have he := h _ ⟨r, hr, i, rfl⟩
        rwa [centralRel, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul] at he
      | inv_of i ih => rw [map_inv]; exact ih.inv_right
      | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy
    intro g
    obtain ⟨x, rfl⟩ := hf g
    exact (hc x).eq.symm
  · rintro h _ ⟨r, hr, i, rfl⟩
    rw [centralRel, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul]
    exact (Subgroup.mem_center_iff.mp (h r hr) _).symm

/-- A presentation including the gluing relations defines a quotient of the perfect
group obtained from the empty set of original relators. -/
theorem perfect_of_range {d : L A → ℕ} {w : FreeGroup A}
    {T : Set (FreeGroup (Bool × B A))} (h : Set.range (joinRel d w) ⊆ T) :
    Group.IsPerfect (PresentedGroup T) := by
  have hm : Set.MapsTo (MonoidHom.id _) (relations ∅ d w) T := by
    simpa [Set.MapsTo, relations, Set.subset_def] using h
  let f := PresentedGroup.map (MonoidHom.id _) hm
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective T y
    exact ⟨PresentedGroup.mk _ x, rfl⟩
  let _ := perfect ∅ d w
  exact Group.IsPerfect.ofSurjective hf

/-- The presentation with central original relators is perfect for every test word. -/
theorem cover_perfect (S : Set (FreeGroup A)) (d : L A → ℕ) (w : FreeGroup A) :
    Group.IsPerfect (PresentedGroup (cover S d w)) :=
  perfect_of_range (d := d) (w := w) Set.subset_union_right

end NeuralCodes.Rabin
