module

public import TopComb.TransformationGroups.BorelComparisonFiberClasses

/-!
# Naturality of the comparison bijections

Tom Dieck I(8.19). A change of representing spaces consists of an equivariant
map `N' → N` and a map `M → M'`, both ordinary homotopy equivalences. The first
map need only be a homotopy equivalence after forgetting the action. Proposition
I(8.18)(ii) makes this sufficient on numerable principal test spaces.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelComparison

open MilnorJoin EquivariantHomotopyClasses

universe u

variable {G N N' M M' : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace N] [TopologicalSpace N'] [TopologicalSpace M] [TopologicalSpace M']
  [MulAction G N] [MulAction G N'] [ContinuousSMul G N] [ContinuousSMul G N']

/-- Postcomposition with an ordinary homotopy equivalence is a bijection. -/
theorem Classes.bijective_post {X : Type*} [TopologicalSpace X]
    (e : ContinuousMap.HomotopyEquiv M M') :
    Function.Bijective (Classes.comp (X := X) (Classes.mk e.toFun)) := by
  have left (f : Classes X M) :
      (mk e.invFun).comp ((mk e.toFun).comp f) = f := by
    rw [← comp_assoc, comp_mk, mk_eq_iff.mpr e.left_inv, id_comp]
  have right (f : Classes X M') :
      (mk e.toFun).comp ((mk e.invFun).comp f) = f := by
    rw [← comp_assoc, comp_mk, mk_eq_iff.mpr e.right_inv, id_comp]
  exact ⟨Function.LeftInverse.injective (g := Classes.comp (mk e.invFun)) left,
    fun f => ⟨_, right f⟩⟩

variable (s : ContinuousMap.HomotopyEquiv N' N) (hs : ∀ (a : G) x, s (a • x) = a • s x)
    (t : ContinuousMap.HomotopyEquiv M M')

/-- Postcomposition on `[X,−]_G` for a principal test space only requires the forward
map of the homotopy equivalence to be equivariant. -/
theorem bijective_on_principal {X : Type u} [TopologicalSpace X] [MulAction G X]
    (hX : IsNumerablePrincipal G X) :
    Function.Bijective (postcomp (X := X) (⟨s.toFun, hs⟩ : EquivariantMap G N' N)) := by
  let f : EquivariantMap G N' N := ⟨s.toFun, hs⟩
  have he : postcomp f ∘ postcomp (X := X) (snd G N') =
      postcomp (snd G N) ∘ postcomp (prodMap f) := by
    funext c
    induction c using EquivariantHomotopyClasses.ind
    rfl
  apply (Function.Bijective.of_comp_iff (postcomp f) (bijective_snd hX)).mp
  rw [he]
  exact (bijective_snd hX).comp (bijective_postcomp _ (prod_equiv s hs))

/-- Contravariant change in `N` and covariant change in `M` for transformations
on all `G`-spaces. -/
def A.change (a : A G N M) : A G N' M' where
  app X _ _ _ c := (Classes.mk t.toFun).comp (a.app X (postcomp ⟨s.toFun,hs⟩ c))
  natural := by
    intro X Y _ _ _ _ _ _ f c
    rw [postcomp_precomp, a.natural, Classes.comp_assoc]
  bijective := by
    intro X _ _ _ hX
    exact (Classes.bijective_post t).comp ((a.bijective hX).comp (bijective_on_principal s hs hX))

/-- The corresponding change for natural bijections on principal spaces. -/
def B.change (b : B G N M) : B G N' M' where
  app X _ _ _ hX :=
    ((Equiv.ofBijective _ (bijective_on_principal s hs hX)).trans (b.app X hX)).trans
      (Equiv.ofBijective _ (Classes.bijective_post t))
  natural := by
    intro X Y _ _ _ _ _ _ hX hY f c
    let k : EquivariantMap G N' N := ⟨s.toFun, hs⟩
    change (Classes.mk t.toFun).comp (b.app X hX (postcomp k (precomp f c))) =
      ((Classes.mk t.toFun).comp (b.app Y hY (postcomp k c))).comp (Classes.mk (orbitMap f))
    rw [postcomp_precomp, b.natural hX hY, Classes.comp_assoc]

/-- Action on a comparison by `u ↦ t ∘ u ∘ P s`. -/
def C.change (v : C G N M) : C G N' M' := by
  let f : EquivariantMap G N' N := ⟨s.toFun, hs⟩
  refine ⟨(Classes.mk t.toFun).comp (v.val.comp (Classes.mk (map f))), ?_⟩
  apply (tests_iff_comparison _).mp
  intro X _ _ _ hX
  have hv := (tests_iff_comparison _).mpr v.property X hX
  have he : (fun c : EquivariantHomotopyClasses G X N' =>
      ((Classes.mk t.toFun).comp (v.val.comp (Classes.mk (map f)))).comp (PMap c)) =
      Classes.comp (Classes.mk t.toFun) ∘
        (fun c : EquivariantHomotopyClasses G X N => v.val.comp (PMap c)) ∘ postcomp f := by
    funext c
    induction c using EquivariantHomotopyClasses.ind with
    | _ k =>
      simp only [Function.comp_apply, Classes.comp_assoc, PMap_mk, postcomp_mk, map_comp,
        Classes.comp_mk]
  rw [he]
  exact (Classes.bijective_post t).comp (hv.comp (bijective_on_principal s hs hX))

/-- The first bijection is natural in both representing spaces. -/
theorem restrict_natural (a : A G N M) :
    restrictEquiv (A.change s hs t a) = B.change s hs t (restrictEquiv a) := by
  apply B.ext
  funext X _ _ _ hX
  apply Equiv.ext
  intro c
  apply (rEquiv hX).injective
  let k : EquivariantMap G N' N := ⟨s.toFun, hs⟩
  change rEquiv hX ((rEquiv hX).symm ((Classes.mk t.toFun).comp (a.app X (postcomp k c)))) =
    rEquiv hX ((Classes.mk t.toFun).comp ((rEquiv hX).symm (a.app X (postcomp k c))))
  rw [Equiv.apply_symm_apply, rEquiv_apply, Classes.comp_assoc,
    ← rEquiv_apply hX, Equiv.apply_symm_apply]

/-- The map classified by the changed transformation is `t ∘ u ∘ P s`. -/
theorem evaluate_natural (a : A G N M) :
    evaluateEquiv (A.change s hs t a) = C.change s hs t (evaluateEquiv a) := by
  apply Subtype.ext
  exact congrArg (Classes.comp (Classes.mk t.toFun))
    (evaluateEquiv_natural a (⟨s.toFun,hs⟩ : EquivariantMap G N' N)).symm

/-- The second bijection is natural in both representing spaces. -/
theorem principal_natural (b : B G N M) :
    principalEquiv (B.change s hs t b) = C.change s hs t (principalEquiv b) := by
  obtain ⟨a, rfl⟩ := restrictEquiv.surjective b
  rw [← restrict_natural, principalEquiv_restrict, principalEquiv_restrict, evaluate_natural]

end TopComb.BorelComparison
