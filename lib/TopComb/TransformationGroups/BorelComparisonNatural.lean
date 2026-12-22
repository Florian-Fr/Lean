module

public import TopComb.TransformationGroups.BorelComparisonClasses

/-!
# Restriction of natural transformations to principal spaces

T. tom Dieck, *Transformation Groups*, I(8.19), pp. 62–64. A transformation into
`[P(−),M]` can be restricted to the numerable principal spaces. On these, `P` and
the orbit functor `Q` are homotopy equivalent. The inverse construction evaluates a
transformation on `EG × X`, which is always a numerable principal space.
-/

@[expose] public section

noncomputable section

open TauCeti

namespace TopComb.BorelComparison

open MilnorJoin EquivariantHomotopyClasses

universe u

section Projection

variable {G X Y : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

/-- Projection to the original space, with diagonal action on the source. -/
def snd (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] :
    EquivariantMap G (MilnorJoin G × X) X := ⟨ContinuousMap.snd, fun _ _ => rfl⟩

/-- Multiplication by `EG` sends every space to a numerable principal space. -/
theorem prod_principal : IsNumerablePrincipal G (MilnorJoin G × X) :=
  ⟨ContinuousMap.fst, fun _ _ => rfl⟩

/-- The two projections `EG × EG × X → EG × X` descend to homotopic maps. -/
theorem map_snd_homotopic [IsTopologicalGroup G] [ContinuousConstSMul G X] :
    (map (snd G X)).Homotopic (r G (MilnorJoin G × X)) := by
  let a := (ContinuousMap.fst : C(MilnorJoin G × MilnorJoin G × X, MilnorJoin G))
  let b := (ContinuousMap.fst : C(MilnorJoin G × X, MilnorJoin G)).comp
    (ContinuousMap.snd : C(MilnorJoin G × MilnorJoin G × X, _))
  let c := (ContinuousMap.snd : C(MilnorJoin G × X, X)).comp
    (ContinuousMap.snd : C(MilnorJoin G × MilnorJoin G × X, _))
  obtain ⟨H⟩ := equivariant_homotopy (f := a) (g := b)
    (fun (_ : G) _ => rfl) (fun _ _ => rfl)
  let K := H.toHomotopy.prodMk (ContinuousMap.Homotopy.refl c)
  have he (t : unitInterval) (g : G) (z : MilnorJoin G × MilnorJoin G × X) :
      K (t, g • z) = g • K (t, z) := Prod.ext (H.prop' t g z) rfl
  exact homotopy_onOrbits (fun _ => rfl) (fun _ => rfl) ⟨⟨K, he⟩⟩

/-- The functor `G`-spaces → numerable principal spaces on morphisms. -/
def prodMap (f : EquivariantMap G X Y) :
    EquivariantMap G (MilnorJoin G × X) (MilnorJoin G × Y) :=
  ⟨(ContinuousMap.id _).prodMap f.toContinuousMap, fun g z => Prod.ext rfl (f.map_smul g z.2)⟩

end Projection

variable {G N M : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace N]
  [TopologicalSpace M] [MulAction G N]

/-- The natural transformations `[−,N]_G → [P(−),M]` on `G`-spaces which are bijections
when evaluated on numerable principal spaces. -/
@[ext]
structure A (G N M : Type u) [Group G] [TopologicalSpace G] [TopologicalSpace N]
    [TopologicalSpace M] [MulAction G N] where
  app : ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X],
    EquivariantHomotopyClasses G X N → Classes (P G X) M
  natural : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y]
    (f : EquivariantMap G X Y) (c : EquivariantHomotopyClasses G Y N),
    app X (precomp f c) = (app Y c).comp (Classes.mk (map f))
  bijective : ∀ {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X],
    IsNumerablePrincipal G X → Function.Bijective (app X)

/-- Natural bijections `[−,N]_G ≅ [Q(−),M]` on `G-Bun`. -/
@[ext]
structure B (G N M : Type u) [Group G] [TopologicalSpace G] [TopologicalSpace N]
    [TopologicalSpace M] [MulAction G N] where
  app : ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X],
    IsNumerablePrincipal G X → (EquivariantHomotopyClasses G X N ≃ Classes (Q G X) M)
  natural : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y]
    (hX : IsNumerablePrincipal G X) (hY : IsNumerablePrincipal G Y)
    (f : EquivariantMap G X Y) (c : EquivariantHomotopyClasses G Y N),
    app X hX (precomp f c) = (app Y hY c).comp (Classes.mk (orbitMap f))

variable [IsTopologicalGroup G]

/-- Precomposition with `r` on a principal space. -/
def rEquiv {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X]
    (hX : IsNumerablePrincipal G X) : Classes (Q G X) M ≃ Classes (P G X) M :=
  Equiv.ofBijective _ (bijective_r hX)

theorem rEquiv_apply {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X]
    (hX : IsNumerablePrincipal G X) (c : Classes (Q G X) M) :
    rEquiv hX c = c.comp (Classes.mk (r G X)) := rfl

/-- Restrict to principal spaces and use the inverse of precomposition by `r`. -/
def restrict (a : A G N M) : B G N M where
  app X _ _ _ hX := (Equiv.ofBijective _ (a.bijective hX)).trans (rEquiv hX).symm
  natural := by
    intro X Y _ _ _ _ _ _ hX hY f c
    change (rEquiv hX).symm (a.app X (precomp f c)) =
      ((rEquiv hY).symm (a.app Y c)).comp (Classes.mk (orbitMap f))
    apply (rEquiv hX).injective
    rw [Equiv.apply_symm_apply, a.natural, rEquiv_apply, Classes.comp_assoc, Classes.comp_mk,
      ← r_natural, ← Classes.comp_mk, ← Classes.comp_assoc, ← rEquiv_apply hY,
      Equiv.apply_symm_apply]

theorem restrict_apply (a : A G N M) {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (hX : IsNumerablePrincipal G X) (c : EquivariantHomotopyClasses G X N) :
    (restrict a).app X hX c = (rEquiv hX).symm (a.app X c) := rfl

/-- Extend from `G-Bun` by applying the transformation to the pullback along `EG × X → X`. -/
def extend (b : B G N M) : A G N M where
  app X _ _ _ c := b.app (MilnorJoin G × X) prod_principal (precomp (snd G X) c)
  natural := by
    intro X Y _ _ _ _ _ _ f c
    induction c using EquivariantHomotopyClasses.ind with
    | _ k =>
      exact b.natural prod_principal prod_principal (prodMap f)
        (mk (k.comp (snd G Y)))
  bijective := by
    intro X _ _ _ hX
    have he : Function.Bijective (fun c : EquivariantHomotopyClasses G X N =>
        (b.app X hX c).comp (Classes.mk (r G X))) := (bijective_r hX).comp (b.app X hX).bijective
    exact (show (fun c => (b.app X hX c).comp (Classes.mk (r G X))) =
      (fun c => b.app (MilnorJoin G × X) prod_principal (precomp (snd G X) c)) from
        funext fun c => (b.natural prod_principal hX (snd G X) c).symm) ▸ he

/-- **Tom Dieck I(8.19), first bijection.** Restriction and extension are inverse. -/
def restrictEquiv : A G N M ≃ B G N M where
  toFun := restrict
  invFun := extend
  left_inv a := by
    apply A.ext
    funext X _ _ _ c
    change (restrict a).app (MilnorJoin G × X) prod_principal (precomp (snd G X) c) = a.app X c
    rw [restrict_apply, a.natural, Classes.mk_eq_iff.mpr map_snd_homotopic,
      ← rEquiv_apply prod_principal, Equiv.symm_apply_apply]
  right_inv b := by
    apply B.ext
    funext X _ _ _ hX
    apply Equiv.ext
    intro c
    rw [restrict_apply]
    apply (rEquiv hX).injective
    rw [Equiv.apply_symm_apply]
    exact b.natural prod_principal hX (snd G X) c

end TopComb.BorelComparison
