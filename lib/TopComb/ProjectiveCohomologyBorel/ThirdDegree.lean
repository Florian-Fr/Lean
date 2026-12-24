module

public import TopComb.Cohomology.OpenCodimOne
public import TopComb.ProjectiveCohomologyBorel.ClassifyingDegrees
public import TopComb.SerreGeneralGroups.SecondPage
public import TopComb.SerreSecondPageNatural.FundamentalGroup

/-!
# The third cohomology group of a classifying space

Let `G` be a path connected topological group. Then `BG` is simply connected, so
`H¹(BG; N) = 0` for every module `N` (`TopComb.JoinBorel.subsingleton_cohomology_base_one`). If
`H²(G; k) = 0`, then `H³(BG; k) = 0` (`TopComb.JoinBorel.subsingleton_cohomology_base_three`): in
the Leray–Serre spectral sequence of `EG → BG` the group `E₂^{3,0}` receives differentials from
`E₂^{1,1} = H¹(BG; H¹(G; k)) = 0` and from a subgroup of `E₂^{0,2} = H²(G; k) = 0` only. The proof
uses cochains. It follows that projective classes of `G`-spaces are restrictions of classes of
`H²(X_G; k)` (`TopComb.JoinBorel.exists_extension_of_subsingleton`).

References: T. tom Dieck, *Transformation Groups*, III.1, p. 183.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial SSet TauCeti HomologicalComplex TopCat MulAction

namespace TopComb

/-- Let `H²(Q; k) = 0` and `H¹(B; H¹(Q; k)) = 0`, where the group acts trivially on `H¹(Q; k)`. Then
a relative cochain `x` of degree two with `d x ∈ F³` can be replaced by an element of `F²` with the
same coboundary. -/
theorem ChartSystem.exists_vanishesOn_two {k : Type} [CommRing k] {P Q : SSetPair.{0}}
    {B : SSet.{0}} {π : P.right ⟶ B} {G : Type} {act : G → (Q ⟶ Q)} (S : ChartSystem k π act)
    (hact : invariants act k 1 = ⊤) [Subsingleton ((relCochains k Q).homology 2)]
    [Subsingleton ((moduleCochains B ((relCochains k Q).homology 1)).homology 1)]
    {x : P.right _⦋2⦌ → k} (hx : VanishesOn (pairSub P) x)
    (hx' : VanishesOn (stageSub π 3) (simplexCobd _ 2 x)) :
    ∃ y, VanishesOn (stageSub π 2) y ∧ simplexCobd _ 2 y = simplexCobd _ 2 x := by
  have hd {y z : P.right _⦋2⦌ → k} {K : P.right.Subcomplex} (h : IsRelCobd K (y - z)) :
      simplexCobd _ 2 z = simplexCobd _ 2 y := by
    obtain ⟨v, -, hv⟩ := h
    have h := congrArg (simplexCobd _ 2) hv
    rw [simplexCobd_simplexCobd, map_sub] at h
    exact (sub_eq_zero.1 h.symm).symm
  obtain ⟨y, hy, h⟩ := S.exists_isRelCobd_of_subsingleton (zero_add 2)
    ⟨x, vanishesOn_stageSub_zero hx, hx'.mono (stageSub_mono (by omega))⟩
  have hy' := hd h
  obtain ⟨z, hz, h'⟩ := (S.exists_isRelCobd_iff_normalizedClass_eq_zero (p := 1) (q := 1) rfl hact
    ⟨y, hy, hy' ▸ hx'⟩).2 (Subsingleton.elim _ _)
  exact ⟨z, hz, (hd h').trans hy'⟩

namespace JoinBorel

open MilnorJoin

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PathConnectedSpace G]

/-- The classifying space of a path connected topological group is simply connected. -/
theorem simplyConnectedSpace_base : SimplyConnectedSpace (MilnorJoin.Base G) := by
  have := (isUniversalPrincipal_iff.1 (isUniversalPrincipal_milnorJoin (G := G))).2
  have h : PathConnectedSpace (MilnorJoin.Base G) :=
    inferInstanceAs (PathConnectedSpace (Quotient _))
  obtain ⟨e⟩ := nonempty_milnorJoin (G := G)
  have hG : Subsingleton (G ⧸ Subgroup.pathComponentOne G) := ⟨fun a b ↦ by
    induction a using QuotientGroup.induction_on with | H a =>
    induction b using QuotientGroup.induction_on with | H b =>
    exact QuotientGroup.eq.2 (PathConnectedSpace.joined (1 : G) (a⁻¹ * b))⟩
  have := (fundamentalGroupEquiv e).toEquiv.subsingleton
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup (Quotient.mk _ e : MilnorJoin.Base G)

/-- `H¹(BG; N) = 0` for a path connected topological group `G` and every module `N`. -/
theorem subsingleton_cohomology_base_one {k : Type} [CommRing k] (N : ModuleCat.{0} k) :
    Subsingleton ((of (MilnorJoin.Base G)).singularCohomology (ModuleCat.of k k) k N 1) := by
  have := simplyConnectedSpace_base G
  obtain ⟨b⟩ : Nonempty (MilnorJoin.Base G) := inferInstance
  let f : C(PUnit.{1}, MilnorJoin.Base G) := .const _ b
  have hf : f.IsNConnected 1 :=
    { exists_joined := fun y ↦ ⟨⟨⟩, PathConnectedSpace.joined _ _⟩
      injective := fun m hm x ↦ by
        have := CodimOne.subsingleton_homotopyGroup_of_le_one x hm.le
        exact fun a b _ ↦ Subsingleton.elim a b
      surjective := fun m hm x ↦ by
        have := CodimOne.subsingleton_homotopyGroup_of_le_one (f x) hm
        exact fun b ↦ ⟨default, Subsingleton.elim _ _⟩ }
  have h := (ModuleCat.mono_iff_injective _).1
    (hf.mono_singularCohomologyMap k k N le_rfl)
  have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_contractibleSpace
    (ModuleCat.of k k) k N (of PUnit.{1}) one_ne_zero)
  exact h.subsingleton

/-- Let `G` be a path connected topological group with `H²(G; k) = 0`. Then `H³(BG; k) = 0`. -/
theorem subsingleton_cohomology_base_three (k : Type) [CommRing k]
    (hG : Subsingleton (CohomologyGroup k (of G) 2)) :
    Subsingleton (CohomologyGroup k (of (MilnorJoin.Base G)) 3) := by
  have := subsingleton_cohomology_space_self G k (Nat.succ_ne_zero 2)
  refine (injective_projHom_of_exists (X := G) (m := 2) (bijective_smul_one k)
    fun x hx hx' ↦ ?_).subsingleton
  have h₂ : Subsingleton (pairCohomology (emptySub G G) k 2) :=
    (emptyEquiv G G k 2).toEquiv.subsingleton
  have h₁ := subsingleton_cohomology_base_one G
    (ModuleCat.of k (pairCohomology (emptySub G G) k 1))
  exact (chartSystem (emptySub G G) k).exists_vanishesOn_two (eq_top_iff.2 fun v _ g ↦
    singularCohomologyMap_smulPairMap_of_pathConnected _ g 1 v) hx hx'

variable {G} {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {k : Type}
  [CommRing k] {n : ℕ} {u : CohomologyGroup k (of X) 2}

/-- Let `G` be a path connected topological group with `H²(G; k) = 0`. Then every projective class
of a `G`-space `X` is the restriction of a class of `H²(X_G; k)`. -/
theorem exists_extension_of_subsingleton (hu : IsProjectiveClass n u)
    (hG : Subsingleton (CohomologyGroup k (of G) 2)) (e : MilnorJoin G) :
    ∃ y, cohomologyMap (fiberIncl G X e) 2 y = u :=
  have := subsingleton_cohomology_base_three G k hG
  exists_extension hu (fun g ↦ cohomologyMap_translation g 2 u) (fun t _ ↦ Subsingleton.elim t 0) e

end JoinBorel

end TopComb
