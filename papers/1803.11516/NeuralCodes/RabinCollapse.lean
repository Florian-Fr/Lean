module

public import NeuralCodes.RabinMaps
public import Mathlib.GroupTheory.IsPerfect

/-!
# Triviality and perfectness of the two-copy presentation

When the test word is trivial on both sides, so are the commutators in the gluing
relations. This kills the words normally generating each opposite side. The same
argument applies to every abelian image, independently of the test word.
-/

@[expose] public section

namespace NeuralCodes.Rabin

variable {A G : Type} {S : Set (FreeGroup A)} {d : L A → ℕ} {w : FreeGroup A}

section

variable [Group G]

private theorem conjugate_one {a b : G} (h : a⁻¹ * b * a = 1) : b = 1 :=
  mul_right_cancel ((inv_mul_eq_one.mp ((mul_assoc _ _ _).symm.trans h)).symm.trans
    (one_mul _).symm)

private theorem glue_true {v : B A → G} {x : G} (hx : Commute x (v (some none)))
    (i : B A) : glue d v x (true, i) = 1 := by
  have he : body v x (true, i) = 1 := by
    rw [body, mul_assoc x⁻¹, ← hx.eq, inv_mul_cancel_left, mul_inv_cancel]
  rw [glue, he, mul_one, inv_mul_cancel]

private theorem side_one {v : B A → G} {x : G} (h : ∀ i, glue d v x (false, i) = 1)
    (i : B A) : v i = 1 := by
  have hb : v (some none) = 1 := conjugate_one (h (some none))
  have hi : body v x (false, i) = 1 := conjugate_one (h i)
  rcases i with _ | (_ | i)
  · exact conjugate_one hi
  · exact hb
  · simpa [body, hb] using hi

private theorem trivial_of_commute (f : PresentedGroup (relations S d w) →* G)
    (hc : ∀ (v : B A → G), (∀ r ∈ S, FreeGroup.lift (original v) r = 1) →
      Commute (FreeGroup.lift (original v) w) (v (some none))) : f = 1 := by
  let v : Bool × B A → G := fun x => f (PresentedGroup.of x)
  have hv : ∀ r ∈ relations S d w, FreeGroup.lift v r = 1 := by
    have he : f.comp (PresentedGroup.mk (relations S d w)) = FreeGroup.lift v :=
      FreeGroup.ext_hom _ _ (fun _ => FreeGroup.lift_apply_of.symm)
    intro r hr
    rw [← he, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]
  obtain ⟨ho, hg⟩ := (lift_relations_iff S d w v).mp hv
  apply PresentedGroup.ext
  rintro ⟨b, i⟩
  change side v b i = 1
  cases b
  · exact side_one (d := d) (x := FreeGroup.lift (original (side v false)) w)
      (fun j => (hg (false, j)).trans (glue_true (hc _ (ho true)) j)) i
  · exact side_one (d := d) (x := FreeGroup.lift (original (side v true)) w)
      (fun j => (hg (true, j)).symm.trans (glue_true (hc _ (ho false)) j)) i

end

/-- Triviality of the test word forces the whole presentation to collapse. -/
theorem collapse (hw : PresentedGroup.mk S w = 1) :
    Subsingleton (PresentedGroup (relations S d w)) := by
  have he : MonoidHom.id (PresentedGroup (relations S d w)) = 1 := by
    refine trivial_of_commute _ (fun v hv => ?_)
    rw [PresentedGroup.to_group_eq_one_of_mem_closure hv w (PresentedGroup.mk_eq_one_iff.mp hw)]
    exact Commute.one_left _
  have hone (x : PresentedGroup (relations S d w)) : x = 1 := DFunLike.congr_fun he x
  exact ⟨fun x y => (hone x).trans (hone y).symm⟩

/-- Every homomorphism from this presentation to an abelian group is trivial. -/
theorem abelian_trivial [CommGroup G] (f : PresentedGroup (relations S d w) →* G) : f = 1 :=
  trivial_of_commute f (fun _ _ => Commute.all _ _)

/-- Every group produced by the construction is perfect. -/
theorem perfect (S : Set (FreeGroup A)) (d : L A → ℕ) (w : FreeGroup A) :
    Group.IsPerfect (PresentedGroup (relations S d w)) := by
  let P := PresentedGroup (relations S d w)
  apply Group.subsingleton_abelianization_iff_isPerfect.mp
  have ht (x : Group.Abelianization P) : x = 1 := by
    obtain ⟨g, rfl⟩ := Group.Abelianization.surjective_of P x
    exact DFunLike.congr_fun (abelian_trivial Group.Abelianization.of) g
  exact ⟨fun x y => (ht x).trans (ht y).symm⟩

end NeuralCodes.Rabin
