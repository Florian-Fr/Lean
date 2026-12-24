module

public import TopComb.EquivariantHomotopy.RationalFamiliesLie.TorsionTransformations
public import TopComb.Mackey.OrdinaryTheoryLie.CohomologyTheories

/-!
# Endomorphisms of equivariant cohomology theories

* `GCohomologyTheory.IsAdditive`: the cohomology of a disjoint union of `G`-spaces is the product of
  the cohomology groups. An additive theory is determined on disjoint unions of pairs in the
  following sense: an element of `h^q(⨿_j (X_j, A_j))` is zero if its restrictions to all summands
  are zero (`GCohomologyTheory.IsAdditive.eq_zero_of_pair`);
* `GCohomologyTheory.Hom`: natural transformations of cohomology theories, and the dual
  transformation `Hom.dual t I` of the homology theories `Hom(h^q(-), I)`;
* `GCohomologyTheory.Hom.VanishesOn t E Y`: the transformation `t` is zero on `h^q(E × Y)` for all
  `q`. Let `t` be an endomorphism with `t² = n t` such that multiplication by `n` is injective on
  the groups `h^q(E × (X, A))`. Then this property is numerably local in `Y`
  (`isNumerablyLocal_vanishesOn`), and it passes to pairs (`VanishesOn.pair`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Function

namespace TopComb

open GTopPair

universe v u

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace GTopPair

open GHomologyTheory (sigmaPair sigmaSub sigmaSpace)

/-- The `G`-homeomorphism from `⨿_j A_j` to the `G`-subspace `⨿_j A_j` of `⨿_j X_j`, as a map of
pairs. -/
def sigmaSubTo {J : Type u} (P : J → GTopPair G) :
    sigmaSpace (G := G) (fun j => (P j).sub) ⟶ ofSpace (sigmaSub P) :=
  ofMap ⟨⟨fun z : Σ j, (P j).sub => (⟨⟨z.1, z.2.1⟩, z.2.2⟩ : sigmaSub P),
    (continuous_sigma fun j => (continuous_sigmaMk (σ := fun j => (P j).carrier) (i := j)).comp
      continuous_subtype_val).subtype_mk _⟩, fun _ _ => rfl⟩

/-- The inverse of `sigmaSubTo`. -/
def sigmaSubFrom {J : Type u} (P : J → GTopPair G) :
    (ofSpace (sigmaSub P) : GTopPair G) ⟶ sigmaSpace fun j => (P j).sub :=
  ofMap ⟨⟨fun z : sigmaSub P => (⟨z.1.1, z.1.2, z.2⟩ : Σ j, (P j).sub), by
    refine continuous_iff_continuousAt.2 fun ⟨⟨j, x⟩, hx⟩ => ?_
    have he : Topology.IsOpenEmbedding fun y : (P j).sub => (⟨⟨j, y.1⟩, y.2⟩ : sigmaSub P) := by
      refine .of_continuous_injective_isOpenMap
        (((continuous_sigmaMk (σ := fun j => (P j).carrier) (i := j)).comp
          continuous_subtype_val).subtype_mk _)
        (fun y y' h => Subtype.ext (eq_of_heq (Sigma.mk.inj (Subtype.mk.inj h)).2)) fun U hU => ?_
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
      refine isOpen_induced_iff.2 ⟨Sigma.mk j '' V,
        isOpenMap_sigmaMk (σ := fun j => (P j).carrier) (i := j) V hV, Set.ext fun ⟨z, hz⟩ => ?_⟩
      constructor
      · rintro ⟨y, hy, hyz⟩
        obtain rfl : (⟨j, y⟩ : Σ j, (P j).carrier) = z := hyz
        exact ⟨⟨y, hz⟩, hy, rfl⟩
      · rintro ⟨y, hy, hyz⟩
        exact ⟨y.1, hy, congrArg Subtype.val hyz⟩
    exact (he.continuousAt_iff (x := ⟨x, hx⟩)).1
      (continuous_sigmaMk (σ := fun j => (P j).sub) (i := j)).continuousAt⟩, fun _ _ => rfl⟩

/-- The `G`-homeomorphism `E × ⨿_j X_j → ⨿_j E × X_j` of pairs. -/
def prodSigmaTo {J : Type u} (E : GTopPair G) (X : J → Type u) [∀ j, TopologicalSpace (X j)]
    [∀ j, MulAction G (X j)] [∀ j, ContinuousSMul G (X j)] :
    prodPair E (sigmaSpace X) ⟶ sigmaPair fun j => prodPair E (ofSpace (X j)) :=
  ⟨⟨⟨fun p : E.carrier × (Σ j, X j) => (⟨p.2.1, p.1, p.2.2⟩ : Σ j, E.carrier × X j), by
    have h1 : Continuous fun p : E.carrier × (Σ j, X j) => Homeomorph.sigmaProdDistrib p.swap :=
      (Homeomorph.continuous _).comp continuous_swap
    have h2 : Continuous fun z : Σ j, X j × E.carrier =>
        (⟨z.1, z.2.swap⟩ : Σ j, E.carrier × X j) := continuous_sigma fun j =>
      (continuous_sigmaMk (σ := fun j => E.carrier × X j) (i := j)).comp continuous_swap
    exact h2.comp h1⟩, fun _ _ => rfl⟩, fun p hp => Or.inl (hp.resolve_right fun h => h)⟩

/-- The inverse of `prodSigmaTo`. -/
def prodSigmaFrom {J : Type u} (E : GTopPair G) (X : J → Type u) [∀ j, TopologicalSpace (X j)]
    [∀ j, MulAction G (X j)] [∀ j, ContinuousSMul G (X j)] :
    (sigmaPair fun j => prodPair E (ofSpace (X j))) ⟶ prodPair E (sigmaSpace X) :=
  ⟨⟨⟨fun z : Σ j, E.carrier × X j => (z.2.1, (⟨z.1, z.2.2⟩ : Σ j, X j)),
    continuous_sigma fun _ => continuous_fst.prodMk
      ((continuous_sigmaMk (σ := X)).comp continuous_snd)⟩, fun _ _ => rfl⟩,
      fun _ hz => Or.inl (hz.resolve_right fun h => h)⟩

end GTopPair

namespace GCohomologyTheory

open GHomologyTheory (sigmaPair sigmaSub sigmaSpace sigmaPairIncl sigmaIncl)

variable (h : GCohomologyTheory.{u, v} G)

/-- Exactness of `h^q(A) → h^{q+1}(X, A) → h^{q+1}(X)`. -/
theorem exact_d_map (q : ℤ) (P : GTopPair G) :
    Exact (h.d q P) (h.map (q + 1) (toPair P)) := h.exact_pair q P

/-- Exactness of `h^q(X, A) → h^q(X) → h^q(A)`. -/
theorem exact_map_map (q : ℤ) (P : GTopPair G) :
    Exact (h.map q (toPair P)) (h.map q (fromSub P)) := h.exact_space q P

/-- Exactness of `h^q(X) → h^q(A) → h^{q+1}(X, A)`. -/
theorem exact_map_d (q : ℤ) (P : GTopPair G) :
    Exact (h.map q (fromSub P)) (h.d q P) := h.exact_sub q P

/-- If `r ∘ i` is `G`-homotopic to the identity, then `h^q(i) h^q(r) = id`. -/
theorem map_map_of_gHomotopic (q : ℤ) {P Q : GTopPair G} {i : P ⟶ Q} {r : Q ⟶ P}
    (hr : GHomotopic (i ≫ r) (𝟙 P)) (x : (h.h q).obj (op P)) :
    h.map q i (h.map q r x) = x := by
  rw [h.map_map]
  exact (ConcreteCategory.congr_hom (h.homotopy q hr) x).trans (h.map_id q P x)

/-- **Additivity** of a cohomology theory: for every family of `G`-spaces `X_j` the restrictions
give an isomorphism `h^q(⨿_j X_j) ≅ ∏_j h^q(X_j)`. -/
def IsAdditive : Prop :=
  ∀ (q : ℤ) (J : Type u) (X : J → Type u) [∀ j, TopologicalSpace (X j)]
    [∀ j, MulAction G (X j)] [∀ j, ContinuousSMul G (X j)],
    Bijective fun (x : (h.h q).obj (op (sigmaSpace X))) j => h.map q (sigmaIncl X j) x

variable {h}

/-- For an additive cohomology theory an element of `h^q(⨿_j (X_j, A_j))` is zero if its
restrictions to all `(X_j, A_j)` are zero. -/
theorem IsAdditive.eq_zero_of_pair (hh : h.IsAdditive) {q : ℤ} {J : Type u} (P : J → GTopPair G)
    {z : (h.h q).obj (op (sigmaPair P))} (hz : ∀ j, h.map q (sigmaPairIncl P j) z = 0) :
    z = 0 := by
  obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
  have h1 : h.map (q + 1) (toPair (sigmaPair P)) z = 0 := by
    refine (hh (q + 1) J fun j => (P j).carrier).1 (funext fun j => ?_)
    change h.map (q + 1) (sigmaIncl (fun j => (P j).carrier) j)
      (h.map (q + 1) (toPair (sigmaPair P)) z) =
        h.map (q + 1) (sigmaIncl (fun j => (P j).carrier) j) 0
    rw [map_zero, h.map_map]
    exact (h.map_map (q + 1) (toPair (P j)) (sigmaPairIncl P j) z).symm.trans
      ((congrArg _ (hz j)).trans (map_zero _))
  obtain ⟨b, rfl⟩ := (h.exact_d_map q (sigmaPair P) z).1 h1
  have h2 : ∀ j, ∃ c, h.map q (fromSub (P j)) c =
      h.map q (ofMap (subMap (sigmaPairIncl P j))) b := fun j =>
    (h.exact_map_d q (P j) _).1 ((h.d_map q (sigmaPairIncl P j) b).trans (hz j))
  choose c hc using h2
  obtain ⟨c', hc'⟩ := (hh q J fun j => (P j).carrier).2 c
  have h3 : h.map q (fromSub (sigmaPair P)) c' = b := by
    have h4 : h.map q (sigmaSubTo P) (h.map q (fromSub (sigmaPair P)) c') =
        h.map q (sigmaSubTo P) b := by
      refine (hh q J fun j => (P j).sub).1 (funext fun j => ?_)
      have h5 : h.map q (sigmaIncl (fun j => (P j).carrier) j) c' = c j := congrFun hc' j
      change h.map q (sigmaIncl (fun j => (P j).sub) j) (h.map q (sigmaSubTo P) _) =
        h.map q (sigmaIncl (fun j => (P j).sub) j) (h.map q (sigmaSubTo P) b)
      rw [h.map_map, h.map_map, h.map_map]
      refine Eq.trans ?_ ((congrArg (h.map q (fromSub (P j))) h5).trans (hc j))
      exact (h.map_map q (fromSub (P j)) (sigmaIncl (fun j => (P j).carrier) j) c').symm
    have h5 : ∀ y, h.map q (sigmaSubFrom P) (h.map q (sigmaSubTo P) y) = y := fun y =>
      (h.map_map q _ _ y).trans (h.map_id q _ y)
    rw [← h5 (h.map q (fromSub (sigmaPair P)) c'), h4, h5]
  rw [← h3]
  exact (h.exact_map_d q (sigmaPair P)).apply_apply_eq_zero c'

/-- For an additive cohomology theory an element of `h^q(E × ⨿_j X_j)` is zero if its restrictions
to all `E × X_j` are zero. -/
theorem IsAdditive.eq_zero_of_prodPair (hh : h.IsAdditive) {q : ℤ} {J : Type u} (E : GTopPair G)
    (X : J → Type u) [∀ j, TopologicalSpace (X j)] [∀ j, MulAction G (X j)]
    [∀ j, ContinuousSMul G (X j)] {z : (h.h q).obj (op (GTopPair.prodPair E (sigmaSpace X)))}
    (hz : ∀ j, h.map q (prodMap (𝟙 E) (sigmaIncl X j)) z = 0) : z = 0 := by
  have h1 : h.map q (prodSigmaFrom E X) z = 0 := hh.eq_zero_of_pair _ fun j => by
    rw [h.map_map]
    exact hz j
  have h2 := congrArg (h.map q (prodSigmaTo E X)) h1
  rw [h.map_map, map_zero] at h2
  exact (h.map_id q _ _).symm.trans h2

/-- A **natural transformation of cohomology theories** `h → k`: natural transformations
`h^q → k^q` which commute with the connecting homomorphisms. -/
structure Hom (h k : GCohomologyTheory.{u, v} G) where
  /-- The natural transformations `h^q → k^q`. -/
  app : ∀ q, h.h q ⟶ k.h q
  comm : ∀ q P (x : (h.h q).obj (op (ofSpace P.sub))),
    (app (q + 1)).app (op P) (h.d q P x) = k.d q P ((app q).app (op (ofSpace P.sub)) x)

namespace Hom

variable {k : GCohomologyTheory.{u, v} G}

/-- The naturality of a transformation of cohomology theories. -/
theorem app_map (t : Hom h k) (q : ℤ) {P Q : GTopPair G} (f : P ⟶ Q) (x : (h.h q).obj (op Q)) :
    (t.app q).app (op P) (h.map q f x) = k.map q f ((t.app q).app (op Q) x) :=
  ConcreteCategory.congr_hom ((t.app q).naturality f.op) x

/-- The dual transformation `Hom(k^q(-), I) → Hom(h^q(-), I)`, `x ↦ x ∘ t`, of homology theories. -/
def dual (t : Hom h k) (I : AddCommGrpCat.{v}) [Injective I] :
    GHomologyTheory.Hom (k.dual I) (h.dual I) where
  app q :=
    { app := fun P => AddCommGrpCat.ofHom (AddMonoidHom.compHom' ((t.app q).app (op P)).hom)
      naturality := fun P Q f => by
        ext x
        exact AddMonoidHom.ext fun y => congrArg (dualHom k I x) (t.app_map q f y).symm }
  comm q P := by
    ext x
    exact AddMonoidHom.ext fun y => congrArg (dualHom k I x) (t.comm q P y)

/-- The dual transformation is the composition with `t`. -/
theorem dual_app (t : Hom h k) (I : AddCommGrpCat.{v}) [Injective I] (q : ℤ) (P : GTopPair G)
    (x : ((k.dual I).h q).obj P) (y : (h.h q).obj (op P)) :
    dualHom h I (((t.dual I).app q).app P x) y = dualHom k I x ((t.app q).app (op P) y) := rfl

/-- The transformation `t` is zero on the groups `h^q(E × P)`. -/
def VanishesOn (t : Hom h k) (E P : GTopPair G) : Prop :=
  ∀ q (x : (h.h q).obj (op (GTopPair.prodPair E P))), (t.app q).app _ x = 0

/-- A transformation which is zero on `h^q(E × P)` induces zero on the dual groups. -/
theorem VanishesOn.dual {t : Hom h k} {E P : GTopPair G} (ht : t.VanishesOn E P)
    (hE : IsGHaloRetract E.sub) (I : AddCommGrpCat.{v}) [Injective I] :
    ((t.dual I).relative E hE).IsTorsionOn ⊥ P := fun q x =>
  ⟨1, Submonoid.mem_bot.2 rfl, (one_smul ℤ _).trans (AddMonoidHom.ext fun y =>
    (congrArg (dualHom k I x) (ht q y)).trans (map_zero _))⟩

variable {t : Hom h h} {E : GTopPair G}

/-- If `t` is zero on `h^*(E × Q)` and `P` is a retract of `Q` up to `G`-homotopy, then `t` is zero
on `h^*(E × P)`. -/
theorem VanishesOn.of_retract {P Q : GTopPair G} (hQ : t.VanishesOn E Q) (i : P ⟶ Q) (r : Q ⟶ P)
    (hr : GHomotopic (i ≫ r) (𝟙 P)) : t.VanishesOn E P := by
  intro q x
  have h1 := h.map_map_of_gHomotopic q (i := prodMap (𝟙 E) i) (r := prodMap (𝟙 E) r)
    (hr.prodMap_right E)
  rw [← h1 x, t.app_map, hQ q, map_zero]

section Idempotent

variable {n : ℤ} (hE : IsGHaloRetract E.sub)
  (ht : ∀ q P (x : (h.h q).obj (op P)), (t.app q).app _ ((t.app q).app _ x) =
    n • (t.app q).app _ x)
  (hn : ∀ q P (x : (h.h q).obj (op (GTopPair.prodPair E P))), n • x = 0 → x = 0)
include hE ht hn

/-- If `t` is zero on `h^*(E × A)` and on `h^*(E × X)`, then on `h^*(E × (X, A))`. -/
theorem VanishesOn.pair {P : GTopPair G} (hA : t.VanishesOn E (ofSpace P.sub))
    (hX : t.VanishesOn E (ofSpace P.carrier)) : t.VanishesOn E P := by
  intro q x
  refine hn q P _ ((ht q _ x).symm.trans (eq_of_forall_injective fun I _ f => ?_))
  obtain ⟨d, hd, h1⟩ := GHomologyTheory.Hom.IsTorsionOn.comp_pair (hA.dual hE I) (hX.dual hE I) q f
  rw [Submonoid.mem_bot.1 hd, one_smul] at h1
  exact (DFunLike.congr_fun (F := (h.h q).obj (op (GTopPair.prodPair E P)) →+ I) h1 x).trans
    (map_zero f).symm

/-- **The property that `t` is zero on `h^*(E × Y)` is numerably local in `Y`**, for an endomorphism
`t` of an additive cohomology theory with `t² = n t` such that multiplication by `n` is injective on
the groups `h^q(E × (X, A))`. -/
theorem isNumerablyLocal_vanishesOn (hh : h.IsAdditive) :
    IsNumerablyLocal fun (Y : Type u) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] =>
      t.VanishesOn E (ofSpace Y) where
  of_retract i r hr hZ := hZ.of_retract (ofMap i) (ofMap r) (by
    rw [show ofMap i ≫ ofMap r = 𝟙 _ from hom_ext hr]
    exact .refl _)
  sigma X _ _ _ hX := fun q x => hh.eq_zero_of_prodPair E X fun j => by
    rw [← t.app_map]
    exact hX j q _
  of_isOpen_union hU hV hUV h₁ h₂ h₃ := fun q x => by
    refine hn q _ _ ((ht q _ x).symm.trans (hn q _ _ ?_))
    rw [← ht]
    refine eq_of_forall_injective fun I _ f => ?_
    obtain ⟨d, hd, h1⟩ := GHomologyTheory.Hom.IsTorsionOn.comp_of_isOpen_union hU hV hUV
      (h₁.dual hE I) (h₂.dual hE I) (h₃.dual hE I) q f
    rw [Submonoid.mem_bot.1 hd, one_smul] at h1
    exact (DFunLike.congr_fun
      (F := (h.h q).obj (op (GTopPair.prodPair E (ofSpace _))) →+ I) h1 x).trans (map_zero f).symm

end Idempotent

end Hom

end GCohomologyTheory

end TopComb
