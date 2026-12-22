module

public import TopComb.TransformationGroups.BorelComparisonRestricted

/-!
# Invariance of the three comparison sets

For a `G`-map which is a homotopy equivalence on underlying spaces, the Borel
map is a homotopy equivalence. The induced maps between the three sets of
I(8.19) are bijective even if no equivariant inverse on the original spaces
is available.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelComparison

open MilnorJoin EquivariantHomotopyClasses

universe u

variable {G N N' M M' : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace N] [TopologicalSpace N'] [TopologicalSpace M] [TopologicalSpace M']
  [MulAction G N] [MulAction G N'] [ContinuousSMul G N] [ContinuousSMul G N']
  (s : ContinuousMap.HomotopyEquiv N' N) (hs : ∀ (a : G) x, s (a • x) = a • s x)
  (t : ContinuousMap.HomotopyEquiv M M')

/-- The Borel functor sends an underlying equivalence to a homotopy equivalence. -/
theorem map_equiv :
    ∃ e : ContinuousMap.HomotopyEquiv (P G N') (P G N),
      e.toFun = map (⟨s.toFun, hs⟩ : EquivariantMap G N' N) :=
  orbit_equiv (prodMap ⟨s.toFun, hs⟩) (prod_equiv s hs)

/-- Change the two representing spaces on ordinary classes. -/
def changeClasses (v : Classes (P G N) M) : Classes (P G N') M' :=
  (Classes.mk t.toFun).comp (v.comp (Classes.mk (map (⟨s.toFun, hs⟩ : EquivariantMap G N' N))))

/-- Changing both representing spaces by equivalences gives a bijection. -/
theorem changeClasses_bijective : Function.Bijective (changeClasses s hs t) := by
  obtain ⟨e, he⟩ := map_equiv s hs
  have h := (Classes.bijective_precomp (Z := M) e)
  rw [he] at h
  exact (Classes.bijective_post t).comp h

/-- Bijectivity on principal spaces is reflected as well as preserved by the change. -/
theorem tests_change (v : Classes (P G N) M) :
    Tests (changeClasses s hs t v) ↔ Tests v := by
  let f : EquivariantMap G N' N := ⟨s.toFun, hs⟩
  have he (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
      (hX : IsNumerablePrincipal G X) :
      Function.Bijective (fun c : EquivariantHomotopyClasses G X N' =>
        (changeClasses s hs t v).comp (PMap c)) ↔
      Function.Bijective (fun c : EquivariantHomotopyClasses G X N => v.comp (PMap c)) := by
    have hw : (fun c : EquivariantHomotopyClasses G X N' =>
        (changeClasses s hs t v).comp (PMap c)) = Classes.comp (Classes.mk t.toFun) ∘
          (fun c : EquivariantHomotopyClasses G X N => v.comp (PMap c)) ∘ postcomp f := by
      funext c
      induction c using EquivariantHomotopyClasses.ind with
      | _ k =>
        simp only [changeClasses, f, Function.comp_apply, Classes.comp_assoc, PMap_mk,
          postcomp_mk, map_comp, Classes.comp_mk]
    rw [hw]
    exact ((Classes.bijective_post t).of_comp_iff' _).trans
      (Function.Bijective.of_comp_iff _ (bijective_on_principal s hs hX))
  exact ⟨fun h X _ _ _ hX => (he X hX).mp (h X hX),
    fun h X _ _ _ hX => (he X hX).mpr (h X hX)⟩

/-- Change of comparison classes is bijective. -/
theorem C.change_bijective : Function.Bijective (C.change s hs t) := by
  constructor
  · intro v w h
    apply Subtype.ext
    exact (changeClasses_bijective s hs t).injective (congrArg Subtype.val h)
  · intro w
    obtain ⟨v, hv⟩ := (changeClasses_bijective s hs t).surjective w.val
    have h := (tests_iff_comparison _).mpr w.property
    rw [← hv, tests_change] at h
    exact ⟨⟨v, (tests_iff_comparison _).mp h⟩, Subtype.ext hv⟩

/-- Change of natural transformations is bijective. -/
theorem A.change_bijective : Function.Bijective (A.change s hs t) := by
  apply (evaluateEquiv.bijective.of_comp_iff' _).mp
  rw [show evaluateEquiv ∘ A.change s hs t = C.change s hs t ∘ evaluateEquiv from
    funext (evaluate_natural s hs t)]
  exact (C.change_bijective s hs t).comp evaluateEquiv.bijective

/-- Change of natural bijections on `G-Bun` is bijective. -/
theorem B.change_bijective : Function.Bijective (B.change s hs t) := by
  apply (principalEquiv.bijective.of_comp_iff' _).mp
  rw [show principalEquiv ∘ B.change s hs t = C.change s hs t ∘ principalEquiv from
    funext (principal_natural s hs t)]
  exact (C.change_bijective s hs t).comp principalEquiv.bijective

end TopComb.BorelComparison
