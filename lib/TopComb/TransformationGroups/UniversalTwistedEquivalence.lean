module

public import TopComb.TransformationGroups.UniversalTwistedLift
public import TopComb.TransformationGroups.DoldAssociated

/-!
# Equivariant homotopy equivalences of principal spaces

Tom Dieck, *Transformation Groups*, I(8.18) and the second part of I(8.15.1).
We exhibit the inverse and homotopies equivariantly for all three assertions of
I(8.18). The two comparison maps in I(8.15.1) are ordinary homotopy equivalences.
-/

@[expose] public section

noncomputable section

open MulAction TauCeti
open scoped unitInterval

namespace TopComb.MilnorJoin

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

/-- The map-to-`EG` characterization of a numerable principal space. -/
def IsNumerablePrincipal (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] : Prop :=
  ∃ l : C(X, MilnorJoin G), ∀ (g : G) x, l (g • x) = g • l x

/-- Equivalence with countable numeration by equivariant coordinates on the total space. -/
theorem isNumerablePrincipal_iff :
    IsNumerablePrincipal G X ↔
    ∃ π : PartitionOfUnity ℕ X, (∀ n (g : G) x, π n (g • x) = π n x) ∧
      ∀ n, ∃ s : C({x : X // 0 < π n x}, G),
        ∀ (g : G) x (hx : 0 < π n (g • x.val)), s ⟨g • x.val, hx⟩ = g * s x := by
  constructor
  · rintro ⟨l, hl⟩
    exact numeration l hl
  · rintro ⟨π, hi, hs⟩
    choose s he using hs
    let l : X → MilnorJoin G := fun x => {
      weight := fun n => π n x
      nonneg := fun n => π.nonneg n _
      finite := π.locallyFinite.point_finite _
      sum := by
        rw [← π.sum_finsupport (Set.mem_univ x)]
        exact hasSum_sum_of_ne_finset_zero (fun n hn => not_not.mp
          (fun h => hn ((π.mem_finsupport _).mpr h)))
      label := fun n hx => s n ⟨x, hx⟩ }
    have hc : Continuous l := continuous (fun n => (π n).continuous) (fun n => (s n).continuous)
    refine ⟨⟨l,hc⟩, fun g x => ext (fun n => hi n g x) (fun n h _ => ?_)⟩
    exact he n g ⟨x, by change 0 < π n (g • x) at h; rwa [hi] at h⟩ h

/-- An equivariant map admitting an equivariant inverse up to equivariant homotopy. -/
def IsEquivariantHomotopyEquiv (G : Type*) [Group G] [MulAction G X] [MulAction G Y]
    (f : C(X, Y)) : Prop :=
  (∀ (g : G) x, f (g • x) = g • f x) ∧
    ∃ u : C(Y, X), (∀ (g : G) y, u (g • y) = g • u y) ∧
      (u.comp f).HomotopicWith (ContinuousMap.id X) (fun p => ∀ (g : G) x, p (g • x) = g • p x) ∧
      (f.comp u).HomotopicWith (ContinuousMap.id Y) (fun p => ∀ (g : G) y, p (g • y) = g • p y)

/-- **Tom Dieck I(8.18)(iii).** The second projection is a `G`-homotopy equivalence. -/
theorem snd_equiv (hX : IsNumerablePrincipal G X) :
    IsEquivariantHomotopyEquiv G (ContinuousMap.snd : C(MilnorJoin G × X, X)) := by
  obtain ⟨l, hl⟩ := hX
  obtain ⟨s, he, hs, ht⟩ := projection_equiv l hl
  refine ⟨fun _ _ => rfl, s, he, ht, ?_⟩
  rw [hs]
  exact ContinuousMap.HomotopicWith.refl _ (fun _ _ => rfl)

variable [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G Y]

/-- Lift the right inverse homotopy on orbit spaces. The bundle over the source is
the pullback of the target bundle, so the last map of the lifted homotopy factors
through the original map. -/
private theorem right_inverse (hX : IsNumerablePrincipal G X) (hY : IsNumerablePrincipal G Y)
    (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (b : ContinuousMap.HomotopyEquiv (orbitRel.Quotient G X) (orbitRel.Quotient G Y))
    (hb : ∀ x, b (Quotient.mk _ x) = Quotient.mk _ (f x)) :
    ∃ u : C(Y, X), (∀ (g : G) y, u (g • y) = g • u y) ∧
      (∀ y, b.invFun (Quotient.mk _ y) = Quotient.mk _ (u y)) ∧
      (f.comp u).HomotopicWith (ContinuousMap.id Y) (fun p => ∀ (g : G) y, p (g • y) = g • p y) := by
  obtain ⟨l, hl⟩ := hX
  obtain ⟨m, hm⟩ := hY
  have h := principal m hm
  let q := Quotient.mk (orbitRel G Y)
  let := InducedBundle.mulAction (f := b.toFun) h.proj_smul
  obtain ⟨e, he, hhome⟩ := h.isHomeomorph_toInducedBundle (principal l hl)
    b.toFun.continuous ⟨f, hf⟩ (fun x => (hb x).symm)
  obtain ⟨H⟩ := b.right_inv
  obtain ⟨F, h0, hG, hF⟩ := lift_homotopy m hm H.symm
  have h1 (y : Y) : q (F (1,y)) = b (b.invFun (q y)) :=
    (hF 1 y).trans (H.symm.map_one_left _)
  let w : C(Y, InducedBundle q b.toFun) := ⟨fun y => ⟨(b.invFun (q y), F (1,y)), (h1 y).symm⟩,
    ((b.invFun.continuous.comp continuous_quotient_mk').prodMk
      (F.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let u : C(Y, X) := ⟨hhome.homeomorph.symm ∘ w, hhome.homeomorph.symm.continuous.comp w.continuous⟩
  have hu (y : Y) : e (u y) = w y := hhome.homeomorph.apply_symm_apply _
  have hw (y : Y) : f (u y) = F (1,y) :=
    (he _).2.symm.trans (congrArg InducedBundle.toTotal (hu y))
  refine ⟨u, fun g y => hhome.injective ?_, fun y =>
    (congrArg InducedBundle.proj (hu y)).symm.trans (he _).1, ?_⟩
  · rw [hu, e.map_smul, hu]
    exact InducedBundle.ext (congrArg b.invFun (h.proj_smul g y)) (hG 1 g y)
  · apply ContinuousMap.HomotopicWith.symm
    exact ⟨⟨⟨F, h0, fun y => (hw y).symm⟩, hG⟩⟩

/-- **Tom Dieck I(8.18)(i).** Orbit spaces detect `G`-homotopy equivalences in `G-Bun`. -/
theorem equiv_of_orbits (hX : IsNumerablePrincipal G X) (hY : IsNumerablePrincipal G Y)
    (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (b : ContinuousMap.HomotopyEquiv (orbitRel.Quotient G X) (orbitRel.Quotient G Y))
    (hb : ∀ x, b (Quotient.mk _ x) = Quotient.mk _ (f x)) :
    IsEquivariantHomotopyEquiv G f := by
  obtain ⟨u, hu, hbu, hfu⟩ := right_inverse hX hY f hf b hb
  obtain ⟨k, hk, -, huk⟩ := right_inverse hY hX u hu b.symm hbu
  refine ⟨hf, u, hu, ?_, hfu⟩
  obtain ⟨H⟩ := hfu
  obtain ⟨K⟩ := huk
  let A := (ContinuousMap.Homotopy.refl (u.comp f)).comp K.toHomotopy
  let B := (ContinuousMap.Homotopy.refl u).comp
    (H.toHomotopy.comp (ContinuousMap.Homotopy.refl k))
  have ha : ((u.comp f).comp (u.comp k)).HomotopicWith (u.comp f)
      (fun p => ∀ (g : G) x, p (g • x) = g • p x) := by
    refine ⟨⟨A, fun t g x => ?_⟩⟩
    change u (f (K (t, g • x))) = g • u (f (K (t, x)))
    exact (congrArg (u ∘ f) (K.prop' t g x)).trans
      ((congrArg u (hf g _)).trans (hu g _))
  have hb' : ((u.comp f).comp (u.comp k)).HomotopicWith (u.comp k)
      (fun p => ∀ (g : G) x, p (g • x) = g • p x) := by
    refine ⟨⟨B, fun t g x => ?_⟩⟩
    change u (H (t, k (g • x))) = g • u (H (t, k x))
    rw [hk]
    exact (congrArg u (H.prop' t g _)).trans (hu g _)
  exact ha.symm.trans (hb'.trans ⟨K⟩)

/-- **Tom Dieck I(8.18)(ii).** Multiplication by `EG` upgrades an ordinary homotopy
equivalence of equivariant maps to an equivariant homotopy equivalence. -/
theorem prod_equiv (f : ContinuousMap.HomotopyEquiv X Y)
    (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    IsEquivariantHomotopyEquiv G ((ContinuousMap.id (MilnorJoin G)).prodMap f.toFun) := by
  obtain ⟨π, hi, hs⟩ := numeration (ContinuousMap.id (MilnorJoin G)) (fun (_ : G) _ => rfl)
  obtain ⟨b, hb⟩ := Dold.associated G π hi hs f hf
  exact equiv_of_orbits ⟨ContinuousMap.fst, fun _ _ => rfl⟩
    ⟨ContinuousMap.fst, fun _ _ => rfl⟩ _ (fun g z => Prod.ext rfl (hf g z.2))
    b (fun z => hb z.1 z.2)

end TopComb.MilnorJoin

namespace TopComb.TwistedBundle

open MilnorJoin

/-- **Tom Dieck I(8.15.1).** The fixed comparison map `j` is a homotopy equivalence,
and so is its Borel construction `J = id ×_Γ j`. The equality on representatives
specifies the forward map of each equivalence. -/
theorem exists_comparisons (Γ G : Type*) [Group Γ] [Group G] [TopologicalSpace Γ]
    [TopologicalSpace G] [IsTopologicalGroup Γ] [IsTopologicalGroup G]
    [CompactSpace Γ] [T2Space G] :
    let α : Γ →* MulAut G := 1
    letI := leftAction α (JoinTotal α)
    letI := rightAction α (JoinTotal α)
    letI := joinBaseAction α
    letI := trivialAction Γ (Base G)
    ∃ (F : C(MilnorJoin G, JoinTotal α)) (j : ContinuousMap.HomotopyEquiv (Base G) (JoinBase α))
      (J : ContinuousMap.HomotopyEquiv (BalancedProduct Γ (MilnorJoin Γ) (Base G))
        (BalancedProduct Γ (MilnorJoin Γ) (JoinBase α))),
      (∀ (g : G) x, F (g • x) = g • F x) ∧ (∀ (γ : Γ) x, γ • F x = F x) ∧
      (∀ x, j (proj G x) = joinProj α (F x)) ∧ (∀ (γ : Γ) b, γ • j b = j b) ∧
      ∀ e b, J (BalancedProduct.mk Γ e b) = BalancedProduct.mk Γ e (j b) := by
  let α : Γ →* MulAut G := 1
  let := joinBaseAction α
  let := trivialAction Γ (Base G)
  have := continuous_join_base (α := α) continuous_snd
  have : ContinuousSMul Γ (Base G) := ⟨continuous_snd⟩
  obtain ⟨F, j, he, hf, hj, hfix⟩ := exists_comparison Γ G
  obtain ⟨π, hi, hs⟩ := numeration (ContinuousMap.id (MilnorJoin Γ)) (fun (_ : Γ) _ => rfl)
  obtain ⟨J, hJ⟩ := Dold.associated Γ π hi hs j (fun γ b => (hfix γ b).symm)
  exact ⟨F, j, J, he, hf, hj, hfix, hJ⟩

end TopComb.TwistedBundle
