module

public import TopComb.BurnsideRing.FamilyHomology.TorsionDescent
public import TopComb.EquivariantHomotopy.FamilyHomology.FamilyPair

/-!
# Torsion of homology with families over the Burnside ring

Let `h` be an additive stable equivariant homology theory for the finite group `G`, `E = (E₁, E₂)` a
pair of classifying spaces for the families `𝔉₁` and `𝔉₂` of subgroups of `G`, and `D` a
multiplicative subset of the Burnside ring `A(G)`.

* `isBurnsideTorsion_smashObj`: **if for each `K ∈ 𝔉₁ ∖ 𝔉₂` there is `y ∈ D` with `φ_K(y) = 0`, then
  `h_*[𝔉₁, 𝔉₂](X) = h_*(E ∧ X)` is `D`-torsion**, and so are the groups `h_*(S⁺ ∧ E ∧ X)` for the
  finite `G`-sets `S`.
* `isBurnsideTorsion_halfObj`: the case `𝔉₂ = ∅`.

This is the topological part of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
IV.(10.3), p. 286.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TauCeti Topology

universe u

namespace TopComb

open PointedGSpace BurnsideCat MackeyFunctor FinGSet BurnsideRing

namespace StableHomologyTheory

section Maps

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] (E : GTopPair G)
  (F : Type u) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (X : PointedGSpace.{u} G)

/-- For a `G`-map `u` from `F` to a discrete `G`-set `S₀`, the map
`S⁺ ∧ (F⁺ ∧ Y) → (S × S₀)⁺ ∧ (F⁺ ∧ Y)`, `s ∧ z ∧ y ↦ (s, u(z)) ∧ z ∧ y`. -/
def labelMap (S : Type u) [MulAction G S] {S₀ : Type u} [MulAction G S₀]
    (u : EquivariantMap G F (DiscreteSet S₀)) (Y : PointedGSpace.{u} G) :
    setSmash S (relSmash (GTopPair.ofSpace F) Y) ⟶
      setSmash (S × S₀) (relSmash (GTopPair.ofSpace F) Y) :=
  SetSmash.toPair S (GTopPair.ofSpace F) Y ≫
    RelSmash.map (E := setPair S (GTopPair.ofSpace F))
      (E' := setPair (S × S₀) (GTopPair.ofSpace F))
      ⟨⟨⟨fun p ↦ ((p.1, u p.2), p.2), by
        have h : Continuous fun p : DiscreteSet S × F ↦
            ((show DiscreteSet (S × S₀) from (p.1, u p.2)), p.2) :=
          continuous_prod_of_discrete_left.2 fun s ↦
            ((continuous_of_discreteTopology (f := fun t : DiscreteSet S₀ ↦
              (show DiscreteSet (S × S₀) from (s, t)))).comp u.continuous).prodMk continuous_id
        exact h⟩, fun g p ↦ Prod.ext (Prod.ext rfl (u.map_smul g p.2)) rfl⟩, fun _ hp ↦ hp.elim⟩
      (𝟙 Y) ≫ SetSmash.ofPair (S × S₀) (GTopPair.ofSpace F) Y

theorem labelMap_comp_map (S : Type u) [MulAction G S] {S₀ : Type u} [MulAction G S₀]
    (u : EquivariantMap G F (DiscreteSet S₀)) (Y : PointedGSpace.{u} G) :
    labelMap F S u Y ≫ SetSmash.map (MulActionHom.fst G S S₀) _ = 𝟙 _ :=
  SetSmash.hom_ext_pair fun _ _ _ ↦ rfl

/-- The map `E ∧ X → E₁⁺ ∧ (E ∧ X)`, `e ∧ x ↦ e ∧ e ∧ x`. -/
def diagonalMap : relSmash E X ⟶ relSmash (GTopPair.ofSpace E.carrier) (relSmash E X) :=
  RelSmash.desc (fun e x ↦ RelSmash.mk (GTopPair.ofSpace E.carrier) _ e (RelSmash.mk E X e x))
    (continuous_fst.relSmash_mk (E := GTopPair.ofSpace E.carrier)
      (continuous_fst.relSmash_mk continuous_snd)) (fun _ _ _ ↦ rfl)
    (fun e he x ↦ (congrArg (RelSmash.mk (GTopPair.ofSpace E.carrier) _ e)
      (RelSmash.mk_of_mem he x)).trans (RelSmash.mk_pt _))
    fun e ↦ (congrArg (RelSmash.mk (GTopPair.ofSpace E.carrier) _ e)
      (RelSmash.mk_pt e)).trans (RelSmash.mk_pt _)

omit [DiscreteTopology G] in
theorem diagonalMap_comp_proj : diagonalMap E X ≫ RelSmash.proj E.carrier (relSmash E X) = 𝟙 _ :=
  RelSmash.hom_ext fun _ _ ↦ rfl

end Maps

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  {T : StableHomologyTheory.{u, u, u} C A} (hC : IsFamilyStable C)
  {D : Submonoid (BurnsideRing G)}

/-- If `Y` is contractible over the points of `S`, then `h_*(S⁺ ∧ Y) = 0`. -/
theorem eq_zero_of_fiberContractible {Y : C.FullSubcategory} (a : A) (S : Action FintypeCat.{u} G)
    (h : SetSmash.FiberContractible S.V Y.obj)
    (x : (T.mackeyFunctor hC.isTransferStable a Y).obj S) : x = 0 := by
  have h1 := (T.isHalfExact hC.point a).map_const (𝟙 (hC.isTransferStable.obj S.V Y)) h.homotopic
  exact (map_id_apply a _ x).symm.trans (congrArg (fun f ↦ f.hom x) h1)

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
theorem _root_.TopComb.stabilizer_quotient_mem {𝔉 : Set (Subgroup G)}
    (h𝔉 : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉 → L ∈ 𝔉) {K : Subgroup G}
    (hK : K ∈ 𝔉) (x : G ⧸ K) : MulAction.stabilizer G x ∈ 𝔉 := by
  refine h𝔉 ?_ hK
  induction x using QuotientGroup.induction_on with
  | H g =>
    refine (OrbitType.mk_le_mk_iff).2 ⟨g⁻¹, fun k hk ↦ ?_⟩
    rw [mem_conj_smul_iff, MulAction.mem_stabilizer_iff, inv_inv] at hk
    have h1 := QuotientGroup.eq.1 (show ((g * k * g⁻¹ * g : G) : G ⧸ K) = g from hk)
    simpa [mul_assoc] using h1

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}
  (hcof : IsGCofibration G (E.sub : Set E.carrier))

/-- **Homology with families is torsion.** Let `E` be a pair of classifying spaces for the families
`𝔉₁` and `𝔉₂` of subgroups of the finite group `G` and `h` an additive stable homology theory. If
for each `K ∈ 𝔉₁ ∖ 𝔉₂` there is an element `y ∈ D` with `φ_K(y) = 0`, then the groups
`h_*(S⁺ ∧ (E ∧ X))` are `D`-torsion. -/
theorem isBurnsideTorsion_smashObj (hT : T.IsAdditive) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (h𝔉₁ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₁ → L ∈ 𝔉₁)
    (h𝔉₂ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₂ → L ∈ 𝔉₂)
    (hD : ∀ K ∈ 𝔉₁, K ∉ 𝔉₂ → ∃ y ∈ D, mark K y = 0) (X : C.FullSubcategory) :
    T.IsBurnsideTorsion hC D (hC.smashObj E hcof X) := by
  let Y := hC.smashObj E hcof X
  have h1 : T.IsBurnsideTorsion hC D (hC.halfObj E.carrier Y) := by
    refine .of_isFamilyNumerable hC Y hT hE.space.isFamilyNumerable fun Z _ _ _ u a S x ↦ ?_
    let S₀ := Σ H : 𝔉₁, G ⧸ H.1
    let u' : EquivariantMap G Z (DiscreteSet S₀) :=
      ⟨⟨fun z ↦ u z, (continuous_of_discreteTopology (α := S₀) (β := DiscreteSet S₀)
        (f := fun s ↦ s)).comp u.continuous⟩, u.map_smul⟩
    let S' : Action FintypeCat.{u} G := finObj G (S.V × S₀)
    let p : S' ⟶ S := homOf (MulActionHom.fst G S.V S₀)
    let l : hC.isTransferStable.obj S.V (hC.halfObj Z Y) ⟶
        hC.isTransferStable.obj S'.V (hC.halfObj Z Y) :=
      ObjectProperty.homMk (labelMap Z S.V u' Y.obj)
    let M := T.mackeyFunctor hC.isTransferStable a (hC.halfObj Z Y)
    have h2 : M.push p ((T.h a).map l x) = x := by
      refine (map_comp_apply a l (hC.isTransferStable.mapHom (toHom p) (hC.halfObj Z Y))
        x).symm.trans ?_
      rw [show l ≫ hC.isTransferStable.mapHom (toHom p) (hC.halfObj Z Y) = 𝟙 _ from
        ObjectProperty.hom_ext _ (labelMap_comp_map Z S.V u' Y.obj)]
      exact map_id_apply a _ x
    have h3 : M.IsTorsionAt D S' := by
      refine isTorsionAt_of_family h𝔉₁ (fun K hK ↦ ?_) fun s ↦ ?_
      · by_cases hK' : K ∈ 𝔉₂
        · refine .inl fun x ↦ ?_
          have h4 : SetSmash.FiberContractible (G ⧸ K) (hC.halfObj Z Y).obj :=
            (hE.fiberContractible X.obj (stabilizer_quotient_mem h𝔉₂ hK')).relSmash _
          exact eq_zero_of_fiberContractible hC a (quotObj G K) h4 x ▸ Submodule.zero_mem _
        · exact .inr (hD K hK hK')
      · refine h𝔉₁ (mk_le_mk_of_le fun g hg ↦ ?_)
          (stabilizer_quotient_mem h𝔉₁ s.2.1.2 s.2.2)
        have h4 : g • s.2 = s.2 := congrArg Prod.snd (MulAction.mem_stabilizer_iff.1 hg)
        rw [MulAction.mem_stabilizer_iff]
        exact eq_of_heq (Sigma.mk.inj_iff.1 h4).2
    exact h2 ▸ push_mem_torsionPart p (h3 _)
  exact h1.of_retract hC (ObjectProperty.homMk (diagonalMap E X.obj)) (projHom hC E.carrier Y)
    (.of_eq (diagonalMap_comp_proj E X.obj))

/-- **The case `𝔉₂ = ∅`**: the groups `h_*(S⁺ ∧ (F⁺ ∧ X))` for a classifying space `F` of `𝔉` are
`D`-torsion if for each `K ∈ 𝔉` there is `y ∈ D` with `φ_K(y) = 0`. -/
theorem isBurnsideTorsion_halfObj (hT : T.IsAdditive) {𝔉 : Set (Subgroup G)} {F : Type u}
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (hF : IsFamilyClassifying 𝔉 F)
    (h𝔉 : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉 → L ∈ 𝔉)
    (hD : ∀ K ∈ 𝔉, ∃ y ∈ D, mark K y = 0) (X : C.FullSubcategory) :
    T.IsBurnsideTorsion hC D (hC.halfObj F X) :=
  isBurnsideTorsion_smashObj hC _ hT hF.isFamilyPair_ofSpace h𝔉 (fun _ h ↦ h.elim)
    (fun K hK _ ↦ hD K hK) X

end StableHomologyTheory

end TopComb
