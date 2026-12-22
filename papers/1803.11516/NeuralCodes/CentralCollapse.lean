module

public import NeuralCodes.CentralRel

/-!
# Centralization preserves triviality in the Adian–Rabin construction

When the original presentation is trivial, the images of its relators in the
modified group normally generate that group. Those images are central. Thus
the modified group is abelian and, by perfectness, trivial. The converse
follows because killing a word makes it commute with every generator.
-/

@[expose] public section

namespace NeuralCodes.Rabin

variable {I A : Type}

private theorem trivial_of_centralize {T U : Set (FreeGroup I)}
    (h : Subsingleton (PresentedGroup (centralize T ∪ U))) :
    Subsingleton (PresentedGroup (T ∪ U)) := by
  have incl : Subgroup.normalClosure (centralize T ∪ U) ≤ Subgroup.normalClosure (T ∪ U) := by
    apply Subgroup.normalClosure_le_normal
    rintro r (⟨s, hs, i, rfl⟩ | hu)
    · have he : PresentedGroup.mk (T ∪ U) s = 1 := PresentedGroup.one_of_mem (.inl hs)
      exact PresentedGroup.mk_eq_one_iff.mp (by simp [centralRel, he])
    · exact Subgroup.subset_normalClosure (.inr hu)
  have eq (x : PresentedGroup (T ∪ U)) : x = 1 := by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
    exact PresentedGroup.mk_eq_one_iff.mpr
      (incl (PresentedGroup.mk_eq_one_iff.mp (h.elim _ _)))
  exact ⟨fun x y => (eq x).trans (eq y).symm⟩

private theorem comm_of_trivial {T U : Set (FreeGroup I)}
    (h : Subsingleton (PresentedGroup (T ∪ U))) :
    IsMulCommutative (PresentedGroup (centralize T ∪ U)) := by
  let P := PresentedGroup (centralize T ∪ U)
  let π : FreeGroup I →* P := PresentedGroup.mk (centralize T ∪ U)
  have incl : Subgroup.normalClosure (T ∪ U) ≤ (Subgroup.center P).comap π := by
    apply Subgroup.normalClosure_le_normal
    rintro r (ht | hu)
    · exact (central_iff π (PresentedGroup.mk_surjective _) T).mp
        (fun _ hr => PresentedGroup.one_of_mem (.inl hr)) r ht
    · have hr : π r = 1 := PresentedGroup.one_of_mem (.inr hu)
      exact Subgroup.mem_comap.mpr (hr.symm ▸ (Subgroup.center P).one_mem)
  apply Subgroup.center_eq_top_iff.mp
  apply top_unique
  intro g _
  obtain ⟨r, rfl⟩ := PresentedGroup.mk_surjective _ g
  exact incl (PresentedGroup.mk_eq_one_iff.mp (h.elim _ _))

/-- Centralizing the old relators leaves the triviality question unchanged. -/
theorem cover_iff (S : Set (FreeGroup A)) (d : L A → ℕ) (w : FreeGroup A) :
    Subsingleton (PresentedGroup (cover S d w)) ↔
      Subsingleton (PresentedGroup (relations S d w)) := by
  refine ⟨trivial_of_centralize (T := old S) (U := Set.range (joinRel d w)), ?_⟩
  intro h
  have hp := cover_perfect S d w
  have hc : IsMulCommutative (PresentedGroup (cover S d w)) :=
    comm_of_trivial (T := old S) (U := Set.range (joinRel d w)) h
  exact Group.IsPerfect.subsingleton_of_isMulCommutative

end NeuralCodes.Rabin
