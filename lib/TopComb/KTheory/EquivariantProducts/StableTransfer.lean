module

public import TopComb.EquivariantHomotopy.StableTheories.Transfer
public import TopComb.KTheory.EquivariantProducts.DisjointTransfer
public import TopComb.KTheory.EquivariantStable.StableTheory

/-!
# The transfer of equivariant K-theory as a stable theory

Let `G` be a finite group, `S` a finite `G`-set and `X` a pointed compact Hausdorff `G`-space.
There are two homomorphisms which are called transfer for the projection `S → pt`:

* equivariant K-theory is a stable equivariant cohomology theory
  (`TopComb.EquivariantStable.stableK`), and the collapse maps
  `S^V ∧ X → S^V ∧ S⁺ ∧ X` of an embedding of `S` in a representation `V` give a homomorphism
  `K̃_G^m(S⁺ ∧ X) → K̃_G^m(X)` (`TopComb.StableExtension.transfer`);
* for a compact `G`-space `P` a bundle `E` on `S × P` has the direct image on `P` with the fibres
  `⨁ₛ E_{(s, p)}`, and this gives `K_G(S × P) → K_G(P)` (`TopComb.BurnsideRing.pushK`).

`pull_transfer_stableK` is the comparison: the two homomorphisms agree after the pullbacks from
`Sⁿ ∧ S⁺ ∧ X` to `S × (Sⁿ × X)` and from `Sⁿ ∧ X` to `Sⁿ × X`, for all degrees `m` and `n = |m|`.
The statement is given for a map `f : S → T` of finite `G`-sets and a fixed point `t` of `T`; the
fibre `f⁻¹(t)` takes the place of `S`. The second of the pullbacks is injective if `T` is the point
(`pull_setPoint_injective`), so that the comparison determines the transfer.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II.(9.16), Exercise 5, p. 168, and
IV.10, p. 291.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set unitInterval
open scoped OnePoint

universe u v

namespace TopComb.EquivariantStable

open BurnsideRing EquivariantThom PointedGSpace

/-! ### The product with a Bott class -/

section Bott

variable {G : Type u} [Group G] [Finite G] (V : ComplexRep G)

/-- For a compact `G`-space `P` the product with the Bott class, `K_G(P) → K_G(P × S^V)`, is
injective. -/
theorem mul_complexBottK_injective {P : Type v} [TopologicalSpace P] [MulAction G P]
    [CompactSpace P] {a a' : ContinuousK G P}
    (h : pullContinuousK (baseFst G P (OnePoint V)) continuous_baseFst a *
        pullContinuousK (baseSnd G P (OnePoint V)) continuous_baseSnd (complexBottK V) =
      pullContinuousK (baseFst G P (OnePoint V)) continuous_baseFst a' *
        pullContinuousK (baseSnd G P (OnePoint V)) continuous_baseSnd (complexBottK V)) :
    a = a' := by
  let W := UnitaryModel V
  let e : OnePoint W →[G] OnePoint V :=
    ⟨OnePoint.map (UnitaryModel.equiv V).symm, fun g x ↦ by cases x <;> rfl⟩
  have he : Continuous e :=
    ((UnitaryModel.equiv V).symm.toContinuousLinearEquiv.toHomeomorph.onePointCongr).continuous
  let k : P × OnePoint W →[G] P × OnePoint V :=
    ⟨fun p ↦ (p.1, e p.2), fun g p ↦ Prod.ext rfl (e.map_smul g p.2)⟩
  have hk : Continuous k := continuous_fst.prodMk (he.comp continuous_snd)
  have key (b : ContinuousK G P) : pullContinuousK k hk
      (pullContinuousK (baseFst G P (OnePoint V)) continuous_baseFst b *
        pullContinuousK (baseSnd G P (OnePoint V)) continuous_baseSnd (complexBottK V)) =
      thomProd G W P b := by
    rw [map_mul, thomProd_apply]
    refine congrArg₂ (· * ·) (pull_pull (fun _ ↦ rfl) b) ?_
    refine (pull_pull (k := e.comp (baseSnd G P (OnePoint W))) (hk := he.comp continuous_snd)
      (fun _ ↦ rfl) (complexBottK V)).trans ?_
    refine pull_pull (fun p ↦ ?_) _
    obtain ⟨p, x⟩ := p
    cases x <;> rfl
  exact thomProd_injective W ((key a).symm.trans ((congrArg _ h).trans (key a')))

/-- The pullback of the Thom isomorphism `K̃_G(Sⁿ ∧ Y) → K̃_G(Sⁿ ∧ S^V ∧ Y)` along a map
`p ↦ u(p) ∧ r(p) ∧ y(p)` is the product of the pullbacks along `p ↦ u(p) ∧ y(p)` and `r`. -/
theorem pull_complexDegreeThom {Y : PointedGSpace.{v} G} (hY : IsCompactT2 Y) (n : ℕ)
    {P : Type*} [TopologicalSpace P] [MulAction G P]
    {k : P →[G] (suspension (TrivialRep G n)).obj Y} (hk : Continuous k) {r : P →[G] OnePoint V}
    (hr : Continuous r) {l : P →[G] (suspension (TrivialRep G n)).obj ((suspension V).obj Y)}
    (hl : Continuous l) (h : ∀ p, ∃ (s : OnePoint (TrivialRep G n)) (y : Y),
      k p = Smash.mk s y ∧ l p = Smash.mk s (Smash.mk (r p) y))
    (z : reducedContinuousK ((suspension (TrivialRep G n)).obj Y)) :
    pullContinuousK l hl (complexDegreeThom V n hY z).1 =
      pullContinuousK k hk z.1 * pullContinuousK r hr (complexBottK V) := by
  let Y' := (suspension (TrivialRep G n)).obj Y
  let m : P →[G] Y' × OnePoint V :=
    ⟨fun p ↦ (k p, r p), fun g p ↦ Prod.ext (k.map_smul g p) (r.map_smul g p)⟩
  have hm : Continuous m := hk.prodMk hr
  have h1 : ∀ p, underlyingHom (repTwist (TrivialRep G n) V Y) (l p) = repQuot V Y' (m p) := by
    intro p
    obtain ⟨s, y, h2, h3⟩ := h p
    rw [h3]
    refine (repTwist_mk (TrivialRep G n) V Y s (r p) y).trans ?_
    exact congrArg (Smash.mk (r p)) h2.symm
  refine (pull_square (f' := m) (hf' := hm) (g' := repQuot V Y') (hg' := continuous_repQuot V Y') h1
    (complexThom V (hY.suspension n) z).1).trans ?_
  refine (congrArg _ (pull_complexThom V (hY.suspension n) z)).trans ((map_mul _ _ _).trans ?_)
  exact congrArg₂ (· * ·) (pull_pull (fun _ ↦ rfl) _) (pull_pull (fun _ ↦ rfl) _)

end Bott

/-! ### The comparison for collapse maps -/

section Collapse

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] {S T : Type u}
  [MulAction G S] [MulAction G T] (n : ℕ) (X : PointedGSpace.{u} G)

/-- The map `Sⁿ × X → Sⁿ ∧ T⁺ ∧ X`, `(u, x) ↦ u ∧ t ∧ x`, for a fixed point `t` of a `G`-set
`T`. -/
def setPoint (t : T) (ht : ∀ g : G, g • t = t) : OnePoint (TrivialRep G n) × X →[G]
    (suspension (TrivialRep G n)).obj (setSmash T X) :=
  ⟨fun p ↦ Smash.mk p.1 (SetSmash.mk X t p.2), fun g p ↦
    congrArg (fun t' ↦ (Smash.mk (g • p.1) (SetSmash.mk X t' (g • p.2)) :
      (suspension (TrivialRep G n)).obj (setSmash T X))) (ht g).symm⟩

theorem continuous_setPoint (t : T) (ht : ∀ g : G, g • t = t) : Continuous (setPoint n X t ht) :=
  Collapse.continuous_mk.comp (continuous_fst.prodMk ((SetSmash.continuous_mk t).comp
    continuous_snd))

variable {S' : Type} [MulAction G S'] (e : S' →[G] S)

/-- The map `S' × (Sⁿ × X) → Sⁿ ∧ S⁺ ∧ X`, `(s, u, x) ↦ u ∧ e(s) ∧ x`, for a map `e : S' → S` of
`G`-sets. -/
def setFamily : S' × (OnePoint (TrivialRep G n) × X) →[G]
    (suspension (TrivialRep G n)).obj (setSmash S X) :=
  ⟨fun p ↦ Smash.mk p.2.1 (SetSmash.mk X (e p.1) p.2.2), fun g p ↦
    congrArg (fun s ↦ (Smash.mk (g • p.2.1) (SetSmash.mk X s (g • p.2.2)) :
      (suspension (TrivialRep G n)).obj (setSmash S X))) (e.map_smul g p.1)⟩

variable [TopologicalSpace S'] [DiscreteTopology S']

theorem continuous_setFamily : Continuous (setFamily n X e) :=
  continuous_prod_of_discrete_left.2 fun s ↦ Collapse.continuous_mk.comp
    (continuous_fst.prodMk ((SetSmash.continuous_mk (e s)).comp continuous_snd))

variable {n X} [Finite G] [Finite S] [Finite S'] (hX : IsCompactT2 X)
  (hS : IsCompactT2 (setSmash S X)) (hT : IsCompactT2 (setSmash T X)) {V : ComplexRep G}
  {f : S →[G] T} {c : CollapseData V f} (hc : c.IsHomotopicId) {t : T} (ht : ∀ g : G, g • t = t)
  (he : Function.Injective e) (het : ∀ s, f s = t ↔ s ∈ Set.range e)

include hX hc he het in
/-- **The collapse maps and the transfer of bundles.** Let `f : S → T` be a map of finite `G`-sets
and `t` a fixed point of `T` with the fibre `S' = f⁻¹(t)`. Let `y` and `z` be classes on
`Sⁿ ∧ T⁺ ∧ X` and `Sⁿ ∧ S⁺ ∧ X` such that the Thom class of `y` is the pullback of the Thom class of
`z` along the transfer map `S^V ∧ T⁺ ∧ X → S^V ∧ S⁺ ∧ X`. Then the restriction of `y` to
`Sⁿ × {t} × X` is the transfer of the restriction of `z` to `S' × (Sⁿ × X)`. -/
theorem pull_eq_pushK_of_transferMap
    (y : reducedContinuousK ((suspension (TrivialRep G n)).obj (setSmash T X)))
    (z : reducedContinuousK ((suspension (TrivialRep G n)).obj (setSmash S X)))
    (h : complexDegreeThom V n hT y = reducedKMap ((suspension (TrivialRep G n)).map
      (c.transferMap X)) (complexDegreeThom V n hS z)) :
    pullContinuousK (setPoint n X t ht) (continuous_setPoint n X t ht) y.1 =
      pushK (OnePoint (TrivialRep G n) × X) S'
        (pullContinuousK (setFamily n X e) (continuous_setFamily n X e) z.1) := by
  have := hX.compactSpace
  have : ContinuousConstSMul G S' := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  let P₀ := OnePoint (TrivialRep G n) × X
  let P := P₀ × OnePoint V
  let N := suspension (G := G) (TrivialRep G n)
  let B := N.obj ((suspension V).obj (setSmash S X))
  have hB : IsCompactT2 B := (isCompactT2_complexSuspension V hS).suspension n
  let θ := complexDegreeThom V n hS z
  let r : P →[G] OnePoint V := baseSnd G P₀ (OnePoint V)
  -- the two maps to the suspension of `S⁺ ∧ X`
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := hc
  let ψ : I → S' × P →[G] B := fun τ ↦
    ⟨fun p ↦ Smash.mk p.2.1.1 (SetSuspension.mk V X (H τ (e p.1) p.2.2) (e p.1) p.2.1.2), by
      rintro g ⟨s, ⟨u, x⟩, v⟩
      refine congrArg (Smash.mk (g • u)) ?_
      change SetSuspension.mk V X (H τ (e (g • s)) (g • v)) (e (g • s)) (g • x) =
        SetSuspension.mk V X (g • H τ (e s) v) (g • e s) (g • x)
      rw [e.map_smul, h3]⟩
  have hψ : Continuous fun p : I × (S' × P) ↦ ψ p.1 p.2 := by
    have h6 : Continuous fun p : S' × (I × P) ↦ ψ p.2.1 (p.1, p.2.2) := by
      refine continuous_prod_of_discrete_left.2 fun s ↦ Collapse.continuous_mk.comp ?_
      refine (continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk ?_
      exact SetSuspension.continuous_mk_comp V ((h1 (e s)).comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd))) (e s)
          (continuous_snd.comp (continuous_fst.comp continuous_snd))
    exact h6.comp (by fun_prop : Continuous fun p : I × (S' × P) ↦ (p.2.1, (p.1, p.2.2)))
  have hψ' : ∀ τ, Continuous (ψ τ) := fun τ ↦ hψ.comp (Continuous.prodMk_right τ)
  let l : P →[G] N.obj ((suspension V).obj (setSmash T X)) :=
    ⟨fun p ↦ Smash.mk p.1.1 (SetSuspension.mk V X p.2 t p.1.2), fun g p ↦ by
      refine congrArg (Smash.mk (g • p.1.1)) ?_
      change SetSuspension.mk V X (g • p.2) t (g • p.1.2) =
        SetSuspension.mk V X (g • p.2) (g • t) (g • p.1.2)
      rw [ht]⟩
  have hl : Continuous l := Collapse.continuous_mk.comp
    ((continuous_fst.comp continuous_fst).prodMk (SetSuspension.continuous_mk_comp V
      continuous_snd t (continuous_snd.comp continuous_fst)))
  let φ : P →[G] B := (underlyingHom (N.map (c.transferMap X))).comp l
  have hφ : Continuous φ := (continuous_underlyingHom _).comp hl
  have hφ' : ∀ u x v, φ ((u, x), v) = Smash.mk u (CollapseData.transferFun f X c.toFun v t x) :=
    fun u x v ↦ congrArg (Smash.mk u) (c.transferMap_mk v t x)
  -- the values of the transfer map
  have hd : ∀ p, (∃ s, φ p = ψ 0 (s, p) ∧ ∀ s', s' ≠ s → ψ 0 (s', p) = B.pt) ∨
      φ p = B.pt ∧ ∀ s, ψ 0 (s, p) = B.pt := by
    rintro ⟨⟨u, x⟩, v⟩
    have hpt : (Smash.mk u ((suspension V).obj (setSmash S X)).pt : B) = B.pt := Smash.mk_right u
    obtain ⟨s, hs, h6⟩ | h6 := CollapseData.exists_or_forall_ne c.disjoint v t
    · obtain ⟨s, rfl⟩ := (het s).1 hs
      refine .inl ⟨s, ?_, fun s' hs' ↦ ?_⟩
      · refine (hφ' u x v).trans (congrArg (Smash.mk u) ?_)
        rw [CollapseData.transferFun_eq hs h6, h4]
      · refine Eq.trans (congrArg (Smash.mk u) ?_) hpt
        change SetSuspension.mk V X (H 0 (e s') v) (e s') x = _
        rw [h4, h6 (e s') ((het _).2 ⟨s', rfl⟩) fun h7 ↦ hs' (he h7), SetSuspension.mk_infty]
    · refine .inr ⟨?_, fun s ↦ (h6 (e s) ((het _).2 ⟨s, rfl⟩)).elim⟩
      refine (hφ' u x v).trans (Eq.trans (congrArg (Smash.mk u) ?_) hpt)
      exact CollapseData.transferFun_of_forall_ne h6 v x
  have h6 : pushK P S' (pullContinuousK (ψ 0) (hψ' 0) θ.1) = pullContinuousK φ hφ θ.1 :=
    pushK_of_disjoint hB (hψ' 0) hφ hd θ
  have h7 : pullContinuousK (ψ 0) (hψ' 0) θ.1 = pullContinuousK (ψ 1) (hψ' 1) θ.1 :=
    DFunLike.congr_fun (pullContinuousK_homotopy ψ hψ 0 1) θ.1
  -- the pullback of the Thom class of `z`
  let k : S' × P →[G] N.obj (setSmash S X) :=
    (setFamily n X e).comp ⟨fun p ↦ (p.1, p.2.1), fun _ _ ↦ rfl⟩
  have hk : Continuous k := (continuous_setFamily n X e).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h8 : pullContinuousK (ψ 1) (hψ' 1) θ.1 = pullContinuousK k hk z.1 *
      sndK S' (pullContinuousK r continuous_baseSnd (complexBottK V)) := by
    refine (pull_complexDegreeThom V hS n hk (r := r.comp (sndMap S' P))
      (continuous_snd.comp continuous_snd) (hψ' 1) (fun p ↦ ?_) z).trans ?_
    · exact ⟨p.2.1.1, SetSmash.mk X (e p.1) p.2.1.2, rfl, congrArg (fun v ↦ (Smash.mk p.2.1.1
        (SetSuspension.mk V X v (e p.1) p.2.1.2) : B)) (h5 (e p.1) p.2.2)⟩
    · exact congrArg _ (pull_pull (fun _ ↦ rfl) _).symm
  refine mul_complexBottK_injective V ?_
  have h9 : pullContinuousK l hl (complexDegreeThom V n hT y).1 =
      pullContinuousK (baseFst G P₀ (OnePoint V)) continuous_baseFst
        (pullContinuousK (setPoint n X t ht) (continuous_setPoint n X t ht) y.1) *
      pullContinuousK r continuous_baseSnd (complexBottK V) := by
    refine (pull_complexDegreeThom V hT n
      (k := (setPoint n X t ht).comp (baseFst G P₀ (OnePoint V)))
      ((continuous_setPoint n X t ht).comp continuous_fst) (r := r) continuous_baseSnd hl
      (fun p ↦ ⟨p.1.1, SetSmash.mk X t p.1.2, rfl, rfl⟩) y).trans ?_
    exact congrArg (· * _) (pull_pull (fun _ ↦ rfl) _).symm
  refine h9.symm.trans ?_
  have h10 : pullContinuousK l hl (complexDegreeThom V n hT y).1 = pullContinuousK φ hφ θ.1 :=
    (congrArg (fun w ↦ pullContinuousK l hl w.1) h).trans (pull_pull (fun _ ↦ rfl) θ.1)
  rw [h10, ← h6, h7, h8, mul_comm, pushK_mul, mul_comm]
  refine congrArg (· * _) (Eq.symm ?_)
  exact pull_pushK (fun _ _ ↦ rfl) z.1

/-- If the `G`-set `T` is a point `t`, then the pullback `K̃_G(Sⁿ ∧ T⁺ ∧ X) → K_G(Sⁿ × X)` is
injective. -/
theorem pull_setPoint_injective [Subsingleton T] (n : ℕ) {X : PointedGSpace.{u} G}
    (hX : IsCompactT2 X) {t : T} (ht : ∀ g : G, g • t = t)
    {y y' : reducedContinuousK ((suspension (TrivialRep G n)).obj (setSmash T X))}
    (h : pullContinuousK (setPoint n X t ht) (continuous_setPoint n X t ht) y.1 =
      pullContinuousK (setPoint n X t ht) (continuous_setPoint n X t ht) y'.1) : y = y' := by
  let i : X ⟶ setSmash T X := ⟨⟨⟨SetSmash.mk X t, SetSmash.continuous_mk t⟩, fun g x ↦
    congrArg (fun t' ↦ SetSmash.mk X t' (g • x)) (ht g).symm⟩, SetSmash.mk_pt t⟩
  let p : setSmash T X ⟶ X := SetSmash.desc (fun _ x ↦ x) (fun _ ↦ continuous_id)
    (fun _ _ _ ↦ rfl) fun _ ↦ rfl
  have hp : p ≫ i = 𝟙 _ := SetSmash.hom_ext fun s x ↦
    congrArg (fun t' ↦ SetSmash.mk X t' x) (Subsingleton.elim t s)
  let N := suspension (G := G) (TrivialRep G n)
  have key (w : reducedContinuousK (N.obj (setSmash T X))) :
      reducedKMap (N.map p) (reducedKMap (N.map i) w) = w := by
    refine (reducedKMap_comp_apply _ _ _).trans ?_
    rw [← N.map_comp, hp, N.map_id]
    exact LinearMap.congr_fun (reducedKMap_id _) w
  suffices h1 : reducedKMap (N.map i) y = reducedKMap (N.map i) y' by rw [← key y, h1, key y']
  refine pull_repQuot_injective hX ?_
  let sw : X × OnePoint (TrivialRep G n) →[G] OnePoint (TrivialRep G n) × X :=
    ⟨Prod.swap, fun _ _ ↦ rfl⟩
  have h2 (w : reducedContinuousK (N.obj (setSmash T X))) :
      pullContinuousK (repQuot (TrivialRep G n) X) (continuous_repQuot _ X)
        (reducedKMap (N.map i) w).1 = pullContinuousK sw continuous_swap
          (pullContinuousK (setPoint n X t ht) (continuous_setPoint n X t ht) w.1) :=
    pull_square (f := repQuot (TrivialRep G n) X) (hf := continuous_repQuot _ X)
      (g := underlyingHom (N.map i)) (hg := continuous_underlyingHom _) (f' := sw)
      (hf' := continuous_swap) (g' := setPoint n X t ht) (hg' := continuous_setPoint n X t ht)
      (fun _ ↦ rfl) w.1
  rw [h2, h2, h]

end Collapse

/-! ### The comparison for the stable theory -/

section Theory

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : ∀ X, C X → IsCompactT2 X)
  (hT : IsTransferStable C) {S T : Type u} [MulAction G S] [MulAction G T] [Finite S] [Finite T]

/-- The transfer `K̃_G^m(S⁺ ∧ X) → K̃_G^m(T⁺ ∧ X)` of equivariant K-theory, as a stable
equivariant cohomology theory, for a map `f : S → T` of finite `G`-sets. It is given in the degrees
`(r, m) ∈ R(G) × ℤ`, and it depends only on `m`. -/
def stableTransferK (a : repRing ℂ G × ℤ) (f : S →[G] T) (X : C.FullSubcategory) :
    reducedContinuousK ((suspension (TrivialRep G a.2.natAbs)).obj (setSmash S X.obj)) →+
      reducedContinuousK ((suspension (TrivialRep G a.2.natAbs)).obj (setSmash T X.obj)) :=
  (((stableK C hC).extension hT.suspension a).transfer hT f X).unop.hom

/-- The Thom class of the transfer of `z` is the pullback of the Thom class of `z` along the
transfer map of the embedding of `S` in the permutation representation. -/
theorem complexDegreeThom_stableTransferK (a : repRing ℂ G × ℤ) (f : S →[G] T)
    (X : C.FullSubcategory)
    (z : reducedContinuousK ((suspension (TrivialRep G a.2.natAbs)).obj (setSmash S X.obj))) :
    complexDegreeThom (CollapseData.permRep G S) a.2.natAbs (hC _ (hT.obj T X).property)
        (stableTransferK hC hT a f X z) =
      reducedKMap ((suspension (TrivialRep G a.2.natAbs)).map
        ((CollapseData.ofPoints (CollapseData.permPoints G S) f).transferMap X.obj))
          (complexDegreeThom (CollapseData.permRep G S) a.2.natAbs
            (hC _ (hT.obj S X).property) z) := by
  let V := CollapseData.permRep G S
  let c := CollapseData.ofPoints (CollapseData.permPoints G S) f
  let A := stableK C hC
  have := A.isIso_σRep V a (hT.obj T X) (hT.suspension.obj V (hT.obj T X)).property
  have h1 : stableTransferK hC hT a f X z =
      inv (A.σRep V a (hT.obj T X) (hT.suspension.obj V (hT.obj T X)).property)
        ((A.h _).map (c.transferHom hT X).op
          (A.σRep V a (hT.obj S X) (hT.suspension.obj V (hT.obj S X)).property z)) := rfl
  have h2 : A.σRep V a (hT.obj T X) (hT.suspension.obj V (hT.obj T X)).property
      (stableTransferK hC hT a f X z) = (A.h _).map (c.transferHom hT X).op
          (A.σRep V a (hT.obj S X) (hT.suspension.obj V (hT.obj S X)).property z) := by
    rw [h1]
    exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (A.σRep V a (hT.obj T X)
      (hT.suspension.obj V (hT.obj T X)).property)) _
  have h3 : ∀ {n n' : ℕ} (e : n = n')
      (w : (suspendedK C n).obj (.op (hT.suspension.obj V (hT.obj T X))))
      (w' : (suspendedK C n).obj (.op (hT.suspension.obj V (hT.obj S X)))),
      (degreeShift C e).app _ w =
        (suspendedK C n').map (c.transferHom hT X).op ((degreeShift C e).app _ w') →
      w = (suspendedK C n).map (c.transferHom hT X).op w' := by
    rintro n _ rfl w w' h
    exact h
  exact h3 _ _ _ h2

/-- **The transfer of the stable theory is the transfer of bundles.** Let `f : S → T` be a map of
finite `G`-sets, `t` a fixed point of `T` and `e : S' → S` an injective `G`-map with the image
`f⁻¹(t)`. For `z ∈ K̃_G^m(S⁺ ∧ X)`, `n = |m|`, the restriction of the transfer of `z` to
`Sⁿ × {t} × X` is the direct image along `S' × (Sⁿ × X) → Sⁿ × X` of the restriction of `z`. For a
point `T` this is the transfer `K̃_G^m(S⁺ ∧ X) → K̃_G^m(X)`. -/
theorem pull_transfer_stableK (a : repRing ℂ G × ℤ) (f : S →[G] T) {X : C.FullSubcategory}
    {S' : Type} [MulAction G S'] [Finite S'] [TopologicalSpace S']
    [DiscreteTopology S'] {e : S' →[G] S} (he : Function.Injective e) {t : T}
    (ht : ∀ g : G, g • t = t) (het : ∀ s, f s = t ↔ s ∈ Set.range e)
    (z : reducedContinuousK ((suspension (TrivialRep G a.2.natAbs)).obj (setSmash S X.obj))) :
    pullContinuousK (setPoint a.2.natAbs X.obj t ht) (continuous_setPoint _ X.obj t ht)
        (stableTransferK hC hT a f X z).1 =
      pushK (OnePoint (TrivialRep G a.2.natAbs) × X.obj) S' (pullContinuousK
        (setFamily a.2.natAbs X.obj e) (continuous_setFamily _ X.obj e) z.1) :=
  pull_eq_pushK_of_transferMap e (hC _ X.property) (hC _ (hT.obj S X).property)
    (hC _ (hT.obj T X).property) (CollapseData.isHomotopicId_ofPoints _ f) ht he het _ z
      (complexDegreeThom_stableTransferK hC hT a f X z)

end Theory

end TopComb.EquivariantStable
