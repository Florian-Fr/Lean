module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.ConePair
public import TopComb.EquivariantHomotopy.StableTheories.SetSmash

/-!
# Products of finite `G`-sets with classifying spaces of families

Let `S` be a discrete `G`-set, `E = (E₁, E₂)` a pair of `G`-spaces and `X` a pointed `G`-space.

* `SetSmash.toPair`, `SetSmash.ofPair`: the homeomorphism `S⁺ ∧ (E ∧ X) ≅ (S × E) ∧ X`.
* `SetSmash.homotopic_pairMap`: homotopic maps of pairs `S × E → E'` give homotopic maps
  `S⁺ ∧ (E ∧ X) → S⁺ ∧ (E' ∧ X)`.
* `IsFamilyPair.fiberContractible`, `SetSmash.FiberContractible.homotopic`: if `E` is a pair of
  classifying spaces for the families `𝔉₁` and `𝔉₂` and `S` has isotropy groups in `𝔉₂`, then
  `S⁺ ∧ (E ∧ X)` is contractible, and so is `S⁺ ∧ (E' ∧ (E ∧ X))` for each pair `E'`.
* `SetSmash.exists_inverse_mapRight_proj`: if the isotropy groups of `S` belong to `𝔉`, then the
  projection `S⁺ ∧ (E(𝔉)⁺ ∧ X) → S⁺ ∧ X` is a homotopy equivalence.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.7, p. 150, and IV.10, p. 286.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set unitInterval Topology

universe u

namespace TopComb

open PointedGSpace

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]

omit [DiscreteTopology G] in
/-- A discrete `G`-set whose isotropy groups are subconjugate to elements of `𝔉` is
`𝔉`-numerable. -/
theorem isFamilyNumerable_discreteSet {𝔉 : Set (Subgroup G)} {S : Type u} [MulAction G S]
    (hS : ∀ s : S, MulAction.stabilizer G s ∈ 𝔉) : IsFamilyNumerable 𝔉 (DiscreteSet S) := by
  classical
  have h1 : IsFamilyNumerable 𝔉 (Σ o : MulAction.orbitRel.Quotient G S,
      G ⧸ MulAction.stabilizer G o.out) :=
    isFamilyNumerable_sigma fun o ↦ isFamilyNumerable_quotient (hS _)
  let e := MulAction.selfEquivSigmaOrbitsQuotientStabilizer G S
  refine h1.of_equivariant (φ := fun s : DiscreteSet S ↦ e s) continuous_of_discreteTopology
    fun g s ↦ ?_
  have h2 : ∀ p, e.symm (g • p) = g • e.symm p := by
    rintro ⟨o, x⟩
    induction x using QuotientGroup.induction_on with
    | H a => exact mul_smul g a _
  refine e.symm.injective (Eq.trans ?_ (h2 (e s)).symm)
  exact (e.symm_apply_apply (g • s : S)).trans (congrArg (g • ·) (e.symm_apply_apply s)).symm

/-- The product `S × (E₁, E₂)` of a discrete `G`-set and a pair. -/
abbrev setPair (S : Type u) [MulAction G S] (E : GTopPair G) : GTopPair G where
  carrier := DiscreteSet S × E.carrier
  sub := ⟨{p | p.2 ∈ E.sub}, fun g _ hp ↦ E.sub.smul_mem g hp⟩

omit [DiscreteTopology G] in
theorem isGHaloRetract_setPair [DiscreteTopology G] {S : Type u} [MulAction G S] {E : GTopPair G}
    (hE : IsGHaloRetract E.sub) : IsGHaloRetract (setPair S E).sub := by
  obtain ⟨u, R, hu, hu0, hRG, hR0, hRA, hR1⟩ := hE
  exact ⟨⟨fun p ↦ u p.2, u.continuous.comp continuous_snd⟩,
    ⟨fun p ↦ (p.2.1, R (p.1, p.2.2)), (continuous_fst.comp continuous_snd).prodMk
      (R.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩,
    fun g x ↦ hu g x.2, fun x hx ↦ hu0 _ hx, fun t g x ↦ Prod.ext rfl (hRG t g x.2),
    fun x ↦ Prod.ext rfl (hR0 x.2), fun t x hx ↦ hRA t _ hx, fun x hx ↦ hR1 _ hx⟩

namespace SetSmash

variable (S : Type u) [MulAction G S] (E : GTopPair G) (X : PointedGSpace.{u} G)

/-- The map `(S × E) ∧ X → S⁺ ∧ (E ∧ X)`, `(s, e) ∧ x ↦ s ∧ e ∧ x`. -/
def ofPair : relSmash (setPair S E) X ⟶ setSmash S (relSmash E X) :=
  RelSmash.desc (E := setPair S E) (fun p x ↦ mk (relSmash E X) p.1 (RelSmash.mk E X p.2 x))
    ((continuous_fst.comp continuous_fst).relSmash_mk (E := GTopPair.ofSpace (DiscreteSet S))
      ((continuous_snd.comp continuous_fst).relSmash_mk continuous_snd))
    (fun _ _ _ ↦ rfl)
    (fun p hp x ↦ (congrArg (mk (relSmash E X) p.1)
      (RelSmash.mk_of_mem (E := E) (X := X) hp x)).trans (mk_pt _))
    fun p ↦ (congrArg (mk (relSmash E X) p.1) (RelSmash.mk_pt _)).trans (mk_pt _)

theorem ofPair_mk (s : S) (e : E.carrier) (x : X) :
    (PointedGSpace.map (ofPair S E X)).1 (RelSmash.mk (setPair S E) X (s, e) x) =
      mk (relSmash E X) s (RelSmash.mk E X e x) := rfl

/-- For `s ∈ S` the map `E ∧ X → (S × E) ∧ X`, `e ∧ x ↦ (s, e) ∧ x`. -/
def toPairFun (s : S) : C(relSmash E X, relSmash (setPair S E) X) :=
  AdjunctionSpace.desc ⟨fun p ↦ RelSmash.mk (setPair S E) X (s, p.1) p.2,
    Continuous.relSmash_mk (E := setPair S E) (continuous_const.prodMk continuous_fst)
      continuous_snd⟩ (ContinuousMap.const _ (relSmash (setPair S E) X).pt) fun a ↦
        Collapse.mk_of_mem (E := relSmashSub (setPair S E) X) (x := ((s, a.1.1), a.1.2)) a.2

theorem toPairFun_mk (s : S) (e : E.carrier) (x : X) :
    toPairFun S E X s (RelSmash.mk E X e x) = RelSmash.mk (setPair S E) X (s, e) x := rfl

theorem toPairFun_pt (s : S) : toPairFun S E X s (relSmash E X).pt =
    (relSmash (setPair S E) X).pt := rfl

theorem toPairFun_smul (g : G) (s : S) (z : relSmash E X) :
    toPairFun S E X (g • s) (g • z) = g • toPairFun S E X s z := by
  induction z using RelSmash.induction with
  | h e x => rfl
  | hpt =>
    exact (congrArg (toPairFun S E X (g • s)) ((relSmash E X).smul_pt g)).trans
      ((relSmash (setPair S E) X).smul_pt g).symm

/-- The map `S⁺ ∧ (E ∧ X) → (S × E) ∧ X`, `s ∧ e ∧ x ↦ (s, e) ∧ x`. -/
def toPair : setSmash S (relSmash E X) ⟶ relSmash (setPair S E) X :=
  desc (X := relSmash E X) (B := relSmash (setPair S E) X) (fun s z ↦ toPairFun S E X s z)
    (fun s ↦ (toPairFun S E X s).continuous) (toPairFun_smul S E X) fun _ ↦ rfl

variable {S E X} in
/-- Two maps on `S⁺ ∧ (E ∧ X)` which agree on the points `s ∧ e ∧ x` are equal. -/
theorem hom_ext_pair {B : PointedGSpace.{u} G} {f₀ f₁ : setSmash S (relSmash E X) ⟶ B}
    (h : ∀ s e x, (PointedGSpace.map f₀).1 (mk (relSmash E X) s (RelSmash.mk E X e x)) =
      (PointedGSpace.map f₁).1 (mk (relSmash E X) s (RelSmash.mk E X e x))) : f₀ = f₁ :=
  hom_ext fun s z ↦ by
    induction z using RelSmash.induction with
    | h e x => exact h s e x
    | hpt =>
      rw [mk_pt]
      exact f₀.2.trans f₁.2.symm

theorem toPair_comp_ofPair : toPair S E X ≫ ofPair S E X = 𝟙 _ := hom_ext_pair fun _ _ _ ↦ rfl

theorem ofPair_comp_toPair : ofPair S E X ≫ toPair S E X = 𝟙 _ := RelSmash.hom_ext fun _ _ ↦ rfl

variable {S E} {E' : GTopPair G}

/-- The map `S⁺ ∧ (E ∧ X) → S⁺ ∧ (E' ∧ X)`, `s ∧ e ∧ x ↦ s ∧ φ(s, e) ∧ x`. -/
def pairMap (φ : setPair S E ⟶ E') : setSmash S (relSmash E X) ⟶ setSmash S (relSmash E' X) :=
  toPair S E X ≫ RelSmash.map (E' := setPair S E')
    ⟨⟨⟨fun p ↦ (p.1, φ.toMap p), continuous_fst.prodMk φ.toMap.continuous⟩,
      fun g p ↦ Prod.ext rfl (φ.toMap.map_smul g p)⟩, fun p hp ↦ φ.mapsTo p hp⟩ (𝟙 X) ≫
    ofPair S E' X

theorem pairMap_mk (φ : setPair S E ⟶ E') (s : S) (e : E.carrier) (x : X) :
    (PointedGSpace.map (pairMap X φ)).1 (mk (relSmash E X) s (RelSmash.mk E X e x)) =
      mk (relSmash E' X) s (RelSmash.mk E' X (φ.toMap (s, e)) x) := rfl

theorem homotopic_pairMap {φ ψ : setPair S E ⟶ E'} (h : GTopPair.GHomotopic φ ψ) :
    Homotopic (pairMap X φ) (pairMap X ψ) := by
  obtain ⟨F, h0, h1, hG, hs⟩ := h
  let K : C(I × (setPair S E).carrier, (setPair S E').carrier) :=
    ⟨fun p ↦ (p.2.1, F p), (continuous_fst.comp continuous_snd).prodMk F.continuous⟩
  refine .comp .rfl' (.comp (RelSmash.homotopic_map_left ⟨K, fun p ↦ Prod.ext rfl (h0 p),
      fun p ↦ Prod.ext rfl (h1 p), fun t g p ↦ Prod.ext rfl (hG t g p),
      fun t p hp ↦ hs t p hp⟩ X) .rfl')

variable (S E) in
/-- The projection `S × E → E`. -/
abbrev sndPair : setPair S E ⟶ E :=
  ⟨⟨⟨fun p ↦ p.2, continuous_snd⟩, fun _ _ ↦ rfl⟩, fun _ hp ↦ hp⟩

theorem pairMap_sndPair : pairMap X (sndPair S E) = 𝟙 (setSmash S (relSmash E X)) :=
  hom_ext_pair fun _ _ _ ↦ rfl

variable (S) in
/-- The pointed `G`-space `Y` is contractible over the points of the `G`-set `S`: there are pointed
contractions `K_s` of `Y`, `s ∈ S`, with `K_{gs}(t, g y) = g K_s(t, y)`. -/
def FiberContractible (Y : PointedGSpace.{u} G) : Prop :=
  ∃ K : S → C(I × Y, Y), (∀ s y, K s (0, y) = y) ∧ (∀ s y, K s (1, y) = Y.pt) ∧
    (∀ s t, K s (t, Y.pt) = Y.pt) ∧ ∀ (g : G) s t y, K (g • s) (t, g • y) = g • K s (t, y)

/-- If `Y` is contractible over the points of `S`, then `S⁺ ∧ Y` is contractible. -/
theorem FiberContractible.homotopic {Y : PointedGSpace.{u} G} (h : FiberContractible S Y) :
    Homotopic (𝟙 (setSmash S Y)) (constHom _ _) := by
  obtain ⟨K, h0, h1, hpt, hG⟩ := h
  exact homotopic_of (fun t s y ↦ mk Y s (K s (t, y))) (fun s ↦ (continuous_mk s).comp
    (K s).continuous) (fun g t s y ↦ (congrArg (mk Y (g • s)) (hG g s t y)).trans rfl)
    (fun t s ↦ (congrArg (mk Y s) (hpt s t)).trans (mk_pt s))
    (fun s y ↦ congrArg (mk Y s) (h0 s y))
    fun s y ↦ (congrArg (mk Y s) (h1 s y)).trans (mk_pt s)

omit [DiscreteTopology G] in
/-- If `Y` is contractible over the points of `S`, then so is `E ∧ Y` for each pair `E`. -/
theorem FiberContractible.relSmash {Y : PointedGSpace.{u} G} (h : FiberContractible S Y)
    (E : GTopPair G) : FiberContractible S (relSmash E Y) := by
  obtain ⟨K, h0, h1, hpt, hG⟩ := h
  let L (s : S) (t : I) : C(PointedGSpace.relSmash E Y, PointedGSpace.relSmash E Y) :=
    AdjunctionSpace.desc ⟨fun p ↦ RelSmash.mk E Y p.1 (K s (t, p.2)), continuous_fst.relSmash_mk
      ((K s).continuous.comp (continuous_const.prodMk continuous_snd))⟩
      (ContinuousMap.const _ (PointedGSpace.relSmash E Y).pt) fun a ↦ a.2.elim
        (fun h ↦ RelSmash.mk_of_mem h _) fun h ↦ (congrArg (RelSmash.mk E Y a.1.1)
          ((congrArg (fun y ↦ K s (t, y)) h).trans (hpt s t))).trans (RelSmash.mk_pt _)
  refine ⟨fun s ↦ ⟨fun p ↦ L s p.1 p.2, RelSmash.continuous_prod_iff.2
    ⟨(continuous_fst.comp continuous_snd).relSmash_mk ((K s).continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))), continuous_const⟩⟩,
    fun s y ↦ ?_, fun s y ↦ ?_, fun _ _ ↦ rfl, fun g s t y ↦ ?_⟩
  · induction y using RelSmash.induction with
    | h e x => exact congrArg (RelSmash.mk E Y e) (h0 s x)
    | hpt => rfl
  · induction y using RelSmash.induction with
    | h e x => exact (congrArg (RelSmash.mk E Y e) (h1 s x)).trans (RelSmash.mk_pt e)
    | hpt => rfl
  · induction y using RelSmash.induction with
    | h e x => exact congrArg (RelSmash.mk E Y (g • e)) (hG g s t x)
    | hpt =>
      exact (congrArg (L (g • s) t) ((PointedGSpace.relSmash E Y).smul_pt g)).trans
        ((PointedGSpace.relSmash E Y).smul_pt g).symm

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)}

/-- **Contractibility.** If the isotropy groups of `S` belong to `𝔉₂`, then `E ∧ X` is contractible
over the points of `S` for each pair `E` of classifying spaces for `𝔉₁` and `𝔉₂`. -/
theorem _root_.TopComb.IsFamilyPair.fiberContractible (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (hS : ∀ s : S, MulAction.stabilizer G s ∈ 𝔉₂) :
    FiberContractible S (PointedGSpace.relSmash E X) := by
  obtain ⟨c⟩ := hE.sub.nonempty_map (isFamilyNumerable_discreteSet hS)
  let ψ : setPair S E ⟶ E := ⟨⟨⟨fun p ↦ (c p.1 : E.carrier),
    continuous_subtype_val.comp (c.continuous.comp continuous_fst)⟩,
      fun g p ↦ congrArg Subtype.val (c.map_smul g p.1)⟩, fun p _ ↦ (c p.1).2⟩
  obtain ⟨F, h0, h1, hG, hs⟩ := hE.gHomotopic (isGHaloRetract_setPair hE.halo) (sndPair S E) ψ
  let L (s : S) (t : I) : C(PointedGSpace.relSmash E X, PointedGSpace.relSmash E X) :=
    AdjunctionSpace.desc ⟨fun p ↦ RelSmash.mk E X (F (t, (s, p.1))) p.2, (F.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_fst))).relSmash_mk
        continuous_snd⟩
      (ContinuousMap.const _ (PointedGSpace.relSmash E X).pt) fun a ↦ a.2.elim
        (fun h ↦ RelSmash.mk_of_mem (hs t (s, a.1.1) h) _) fun h ↦
          (congrArg (RelSmash.mk E X _) h).trans (RelSmash.mk_pt _)
  refine ⟨fun s ↦ ⟨fun p ↦ L s p.1 p.2, RelSmash.continuous_prod_iff.2
    ⟨(F.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk
      (continuous_fst.comp continuous_snd)))).relSmash_mk (continuous_snd.comp continuous_snd),
        continuous_const⟩⟩,
    fun s y ↦ ?_, fun s y ↦ ?_, fun _ _ ↦ rfl, fun g s t y ↦ ?_⟩
  · induction y using RelSmash.induction with
    | h e x => exact congrArg (RelSmash.mk E X · x) (h0 (s, e))
    | hpt => rfl
  · induction y using RelSmash.induction with
    | h e x =>
      exact (congrArg (RelSmash.mk E X · x) (h1 (s, e))).trans (RelSmash.mk_of_mem (c s).2 x)
    | hpt => rfl
  · induction y using RelSmash.induction with
    | h e x => exact congrArg (RelSmash.mk E X · (g • x)) (hG t g (s, e))
    | hpt =>
      exact (congrArg (L (g • s) t) ((PointedGSpace.relSmash E X).smul_pt g)).trans
        ((PointedGSpace.relSmash E X).smul_pt g).symm

/-- **Restriction to orbits of the family.** If the isotropy groups of `S` belong to `𝔉₁`, then the
projection `S⁺ ∧ (E₁⁺ ∧ X) → S⁺ ∧ X` has the homotopy inverse `s ∧ x ↦ s ∧ c(s) ∧ x`, where
`c : S → E₁` is a `G`-map to the classifying space `E₁` of `𝔉₁`. -/
theorem exists_inverse_mapRight_proj {F : Type u} [TopologicalSpace F] [MulAction G F]
    [ContinuousSMul G F] (hF : IsFamilyClassifying 𝔉₁ F)
    (hS : ∀ s : S, MulAction.stabilizer G s ∈ 𝔉₁) :
    ∃ j : setSmash S X ⟶ setSmash S (relSmash (GTopPair.ofSpace F) X),
      j ≫ mapRight S (RelSmash.proj F X) = 𝟙 _ ∧
      Homotopic (mapRight S (RelSmash.proj F X) ≫ j) (𝟙 _) := by
  obtain ⟨c⟩ := hF.nonempty_map (isFamilyNumerable_discreteSet hS)
  let j : setSmash S X ⟶ setSmash S (relSmash (GTopPair.ofSpace F) X) :=
    desc (fun s x ↦ mk _ s (RelSmash.mk (GTopPair.ofSpace F) X (c s) x))
      (fun s ↦ (continuous_mk s).comp (continuous_const.relSmash_mk (E := GTopPair.ofSpace F)
        continuous_id))
      (fun g s x ↦ congrArg (fun e ↦ mk _ (g • s) (RelSmash.mk (GTopPair.ofSpace F) X e (g • x)))
        (c.map_smul g s))
      fun s ↦ (congrArg (mk _ s) (RelSmash.mk_pt _)).trans (mk_pt s)
  let ψ : setPair S (GTopPair.ofSpace F) ⟶ GTopPair.ofSpace F :=
    ⟨c.comp ⟨⟨fun p ↦ p.1, continuous_fst⟩, fun _ _ ↦ rfl⟩, fun _ hp ↦ hp.elim⟩
  obtain ⟨K⟩ := hF.equivariantHomotopic (sndPair S (GTopPair.ofSpace F)).toMap ψ.toMap
  have h1 : GTopPair.GHomotopic (sndPair S (GTopPair.ofSpace F)) ψ :=
    ⟨K.toContinuousMap, K.apply_zero, K.apply_one, fun t g x ↦ K.map_smul t g x,
      fun _ _ hx ↦ hx.elim⟩
  refine ⟨j, hom_ext fun _ _ ↦ rfl, .trans (.of_eq ?_) ((homotopic_pairMap X h1).symm.trans
    (.of_eq (pairMap_sndPair X)))⟩
  exact hom_ext_pair fun _ _ _ ↦ rfl

end SetSmash

end TopComb
