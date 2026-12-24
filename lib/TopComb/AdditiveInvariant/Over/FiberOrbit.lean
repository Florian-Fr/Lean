module

public import TopComb.AdditiveInvariant.Over.Component
public import TopComb.AdditiveInvariant.Over.DoubleCylinder
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

/-!
# The spaces `Z(f, α)/Aut(α)`

Let `f : Z → X` be a `G`-map and `α : G/H → X` an object of the component category `π₀(G, X)`.
T. tom Dieck, *Transformation Groups*, p. 232, considers the space `Z(f, α) = Z^H ∩ f⁻¹(X^H_α)` with
the action of `Aut(α) = N_α H / H`.

* `TopComb.OrbitComponent.fiber α f = Z(f, α)`, a set with an action of `N_α H`
  (`OrbitComponent.stabilizer α`), and `TopComb.FiberOrbit α f = Z(f, α)/N_α H`, which is
  `Z(f, α)/Aut(α)` since `H` acts trivially.
* `FiberOrbit.exists_homotopy`, `FiberOrbit.nonempty_homotopyEquiv`: these spaces are functorial for
  `G`-maps over `X`, and a `G`-homotopy equivalence `σ : Z₀ → Z₁` with `f₁ σ ≃_G f₀` induces a
  homotopy equivalence.
* `FiberOrbit.exists_isOpenEmbedding`: for an open embedding `Z₀ → Z₁` over `X` the induced map is
  an open embedding.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction

namespace TopComb

universe u

local notation "I" => unitInterval

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : GSpaceCat.{u} G}

/-- The subspace `Z(f, α) = Z^H ∩ f⁻¹(X^H_α)` for a `G`-map `f : Z → X` and an object
`α : G/H → X` of the component category (tom Dieck, p. 232), with its action of `N_α H`. -/
def OrbitComponent.fiber (α : OrbitComponent G X) {Z : GSpaceCat.{u} G} (f : Z ⟶ X) :
    SubMulAction α.stabilizer Z where
  carrier := {z | z ∈ fixedSet α.sub Z ∧ f.toFun z ∈ α.component}
  smul_mem' n z hz := by
    refine ⟨smul_mem_fixedSet_of_mem_normalizer n.2.1 hz.1, ?_⟩
    change f.toFun ((n : G) • z) ∈ _
    rw [f.map_smul]
    exact n.2.2 _ hz.2

theorem OrbitComponent.mem_fiber {α : OrbitComponent G X} {Z : GSpaceCat.{u} G} {f : Z ⟶ X}
    {z : Z} : z ∈ α.fiber f ↔ z ∈ fixedSet α.sub Z ∧ f.toFun z ∈ α.component := Iff.rfl

/-- The orbit space `Z(f, α)/Aut(α) = Z(f, α)/N_α H` (tom Dieck, p. 232). -/
abbrev FiberOrbit (α : OrbitComponent G X) {Z : GSpaceCat.{u} G} (f : Z ⟶ X) : Type u :=
  orbitRel.Quotient α.stabilizer (α.fiber f)

namespace FiberOrbit

variable {α : OrbitComponent G X} {Z W : GSpaceCat.{u} G} {f : Z ⟶ X} {g : W ⟶ X}

/-- The orbit of a point of `Z(f, α)`. -/
def mk (z : α.fiber f) : FiberOrbit α f := Quotient.mk _ z

theorem continuous_mk : Continuous (mk : α.fiber f → FiberOrbit α f) := continuous_quotient_mk'

theorem mk_surjective : Function.Surjective (mk : α.fiber f → FiberOrbit α f) :=
  Quotient.mk_surjective

theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk : α.fiber f → FiberOrbit α f) :=
  MulAction.isOpenQuotientMap_quotientMk

/-- Two points of `Z(f, α)` lie in one orbit as soon as they do so for the normalizer `NH`. -/
theorem mk_eq_mk_iff {z w : α.fiber f} : mk z = mk w ↔
    ∃ n ∈ Subgroup.normalizer (α.sub : Set G), n • (w : Z) = z := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ : ∃ n : α.stabilizer, n • w = z := Quotient.exact h
    exact ⟨n, n.2.1, congrArg Subtype.val hn⟩
  · rintro ⟨n, hn, h⟩
    refine Quotient.sound (s := orbitRel _ _) ⟨⟨n, ?_⟩, Subtype.ext h⟩
    refine OrbitComponent.mem_stabilizer_of_mem hn w.2.2 ?_
    rw [← f.map_smul, h]
    exact z.2.2

/-- A `G`-homotopy which maps `Z(f, α)` into `W(g, α)` at all times induces a homotopy. -/
theorem exists_homotopy (h : C(I × Z, W)) (hG : ∀ t (a : G) z, h (t, a • z) = a • h (t, z))
    (hmem : ∀ t, ∀ z ∈ α.fiber f, h (t, z) ∈ α.fiber g) :
    ∃ h' : C(I × FiberOrbit α f, FiberOrbit α g), ∀ t (z : α.fiber f),
      h' (t, mk z) = mk ⟨h (t, z), hmem t z z.2⟩ := by
  let F : I × FiberOrbit α f → FiberOrbit α g := fun p ↦
    Quotient.lift (s := orbitRel α.stabilizer (α.fiber f))
      (fun z : α.fiber f ↦ mk ⟨h (p.1, z), hmem p.1 z z.2⟩) (by
      rintro _ b ⟨n, rfl⟩
      exact Quotient.sound (s := orbitRel _ _) ⟨n, Subtype.ext (hG p.1 n b).symm⟩) p.2
  have hq : IsQuotientMap (Prod.map id mk : I × α.fiber f → I × FiberOrbit α f) :=
    (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk).isQuotientMap
  have hF : Continuous F := by
    rw [hq.continuous_iff]
    exact continuous_mk.comp ((h.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
  exact ⟨⟨F, hF⟩, fun _ _ ↦ rfl⟩

/-- A `G`-map which maps `Z(f, α)` into `W(g, α)` induces a map of orbit spaces. -/
theorem exists_map (σ : Z ⟶ W) (hmem : ∀ z ∈ α.fiber f, σ.toFun z ∈ α.fiber g) :
    ∃ σ' : C(FiberOrbit α f, FiberOrbit α g), ∀ z : α.fiber f,
      σ' (mk z) = mk ⟨σ.toFun z, hmem z z.2⟩ := by
  obtain ⟨h, hh⟩ := exists_homotopy (f := f) (g := g) (σ.toFun.comp ContinuousMap.snd)
    (fun _ a z ↦ σ.map_smul a z) fun _ z hz ↦ hmem z hz
  exact ⟨h.comp ((ContinuousMap.const _ 0).prodMk (.id _)), fun x ↦ hh 0 x⟩

/-- The path components of the images of a point under homotopic `G`-maps agree. -/
theorem mem_component_of_gHomotopic {f₀ f₁ : Z ⟶ X} (h : GSpaceCat.GHomotopic f₀ f₁) {z : Z}
    (hz : z ∈ fixedSet α.sub Z) : f₀.toFun z ∈ α.component ↔ f₁.toFun z ∈ α.component := by
  obtain ⟨F, hF⟩ := h
  have hj : JoinedIn (fixedSet α.sub X) (f₀.toFun z) (f₁.toFun z) := by
    refine ⟨⟨⟨fun t ↦ F (t, z), by fun_prop⟩, by simp, by simp⟩, fun t k hk ↦ ?_⟩
    change k • F (t, z) = F (t, z)
    rw [← hF, hz k hk]
  constructor <;> intro h1
  · exact (OrbitComponent.mem_component_iff_joinedIn h1).2 hj
  · exact (OrbitComponent.mem_component_iff_joinedIn h1).2 hj.symm

theorem map_mem_fiber (σ : Z ⟶ W) (h : GSpaceCat.GHomotopic (σ ≫ g) f) {z : Z}
    (hz : z ∈ α.fiber f) : σ.toFun z ∈ α.fiber g := by
  refine ⟨fun k hk ↦ by rw [← σ.map_smul, hz.1 k hk], ?_⟩
  exact (mem_component_of_gHomotopic h hz.1).2 hz.2

/-- **Homotopy invariance** (used for tom Dieck IV(1.15)(i)): a `G`-homotopy equivalence
`σ : Z → W` with `g σ ≃_G f` induces a homotopy equivalence `Z(f, α)/Aut(α) ≃ W(g, α)/Aut(α)`. -/
theorem nonempty_homotopyEquiv (α : OrbitComponent G X) {σ : Z ⟶ W}
    (hσ : GSpaceCat.IsGHomotopyEquiv σ) (h : GSpaceCat.GHomotopic (σ ≫ g) f) :
    Nonempty (ContinuousMap.HomotopyEquiv (FiberOrbit α f) (FiberOrbit α g)) := by
  obtain ⟨τ, h₁, h₂⟩ := hσ
  have hτ : GSpaceCat.GHomotopic (τ ≫ f) g := by
    have h3 := (h.symm.comp_left τ).trans
      (by simpa [Category.assoc] using h₂.comp_right g : GSpaceCat.GHomotopic (τ ≫ σ ≫ g) g)
    exact h3
  obtain ⟨σ', hσ'⟩ := exists_map (α := α) (f := f) (g := g) σ fun z hz ↦ map_mem_fiber σ h hz
  obtain ⟨τ', hτ'⟩ := exists_map (α := α) (f := g) (g := f) τ fun z hz ↦ map_mem_fiber τ hτ hz
  have key : ∀ {Z W : GSpaceCat.{u} G} {f : Z ⟶ X} {g : W ⟶ X} (σ : Z ⟶ W) (τ : W ⟶ Z)
      (h₁ : GSpaceCat.GHomotopic (σ ≫ g) f) (h₂ : GSpaceCat.GHomotopic (τ ≫ f) g)
      (σ' : C(FiberOrbit α f, FiberOrbit α g)) (τ' : C(FiberOrbit α g, FiberOrbit α f)),
      GSpaceCat.GHomotopic (σ ≫ τ) (𝟙 Z) →
      (∀ z : α.fiber f, σ' (mk z) = mk ⟨σ.toFun z, map_mem_fiber σ h₁ z.2⟩) →
      (∀ z : α.fiber g, τ' (mk z) = mk ⟨τ.toFun z, map_mem_fiber τ h₂ z.2⟩) →
      (τ'.comp σ').Homotopic (.id _) := by
    intro Z W f g σ τ h₁ h₂ σ' τ' ⟨F, hF⟩ hσ' hτ'
    have hmem : ∀ t, ∀ z ∈ α.fiber f, F (t, z) ∈ α.fiber f := by
      intro t z hz
      have hfix : ∀ s, F (s, z) ∈ fixedSet α.sub Z := fun s k hk ↦ by
        rw [← hF, hz.1 k hk]
      refine ⟨hfix t, (OrbitComponent.mem_component_iff_joinedIn hz.2).2 ?_⟩
      let γ : Path (F (1, z)) (F (t, z)) :=
        ⟨⟨fun s ↦ F (max (unitInterval.symm s) t, z), by fun_prop⟩, by
          change F (max (unitInterval.symm 0) t, z) = _
          rw [unitInterval.symm_zero, max_eq_left unitInterval.le_one'], by simp⟩
      have h3 : F (1, z) = z := F.apply_one z
      have h4 : JoinedIn (fixedSet α.sub X) (f.toFun (F (1, z))) (f.toFun (F (t, z))) :=
        ⟨γ.map f.toFun.continuous, fun s k hk ↦ by
          change k • f.toFun (F _) = f.toFun (F _)
          rw [← f.map_smul, hfix _ k hk]⟩
      rwa [h3] at h4
    obtain ⟨F', hF'⟩ := exists_homotopy (f := f) (g := f) F.toContinuousMap hF hmem
    refine ⟨⟨F', fun z ↦ ?_, fun z ↦ ?_⟩⟩
    · obtain ⟨z, rfl⟩ := mk_surjective z
      rw [ContinuousMap.comp_apply, hσ', hτ']
      exact (hF' 0 z).trans (congrArg mk (Subtype.ext (F.apply_zero _)))
    · obtain ⟨z, rfl⟩ := mk_surjective z
      exact (hF' 1 z).trans (congrArg mk (Subtype.ext (F.apply_one _)))
  exact ⟨⟨σ', τ', key σ τ h hτ σ' τ' h₁ hσ' hτ', key τ σ hτ h τ' σ' h₂ hτ' hσ'⟩⟩

/-- An open embedding of `G`-spaces over `X` induces an open embedding of the orbit spaces
`Z(f, α)/Aut(α)`. -/
theorem exists_isOpenEmbedding (α : OrbitComponent G X) {σ : Z ⟶ W} (hσ : IsOpenEmbedding σ.toFun)
    (h : σ ≫ g = f) : ∃ σ' : FiberOrbit α f → FiberOrbit α g, IsOpenEmbedding σ' ∧
      range σ' = {q | ∃ w : α.fiber g, (w : W) ∈ range σ.toFun ∧ mk w = q} := by
  subst h
  have hmem : ∀ z, z ∈ α.fiber (σ ≫ g) ↔ σ.toFun z ∈ α.fiber g := by
    intro z
    refine and_congr_left fun _ ↦ forall₂_congr fun k _ ↦ ?_
    rw [← σ.map_smul]
    exact hσ.injective.eq_iff.symm
  obtain ⟨σ', hσ'⟩ := exists_map (α := α) (f := σ ≫ g) (g := g) σ fun z hz ↦ (hmem z).1 hz
  refine ⟨σ', .of_continuous_injective_isOpenMap σ'.continuous ?_ ?_, ?_⟩
  · intro p q hpq
    obtain ⟨z, rfl⟩ := mk_surjective p
    obtain ⟨w, rfl⟩ := mk_surjective q
    rw [hσ', hσ'] at hpq
    obtain ⟨n, hn, hnz⟩ := mk_eq_mk_iff.1 hpq
    refine mk_eq_mk_iff.2 ⟨n, hn, hσ.injective ?_⟩
    rw [σ.map_smul]
    exact hnz
  · intro U hU
    obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 (hU.preimage continuous_mk)
    have h1 : σ' '' U = mk '' ((↑) ⁻¹' (σ.toFun '' V) : Set (α.fiber g)) := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨z, rfl⟩ := mk_surjective p
        have hz : z ∈ (↑) ⁻¹' V := hVU.symm.subset hp
        exact ⟨_, ⟨z, hz, rfl⟩, (hσ' z).symm⟩
      · rintro ⟨⟨w, hw⟩, ⟨z, hz, rfl⟩, rfl⟩
        have hz' : (⟨z, (hmem z).2 hw⟩ : α.fiber (σ ≫ g)) ∈ mk ⁻¹' U := hVU.subset hz
        exact ⟨_, hz', hσ' _⟩
    rw [h1]
    exact isOpenQuotientMap_mk.isOpenMap _
      ((hσ.isOpenMap V hV).preimage continuous_subtype_val)
  · ext q
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨z, rfl⟩ := mk_surjective p
      exact ⟨_, ⟨z, rfl⟩, (hσ' z).symm⟩
    · rintro ⟨⟨w, hw⟩, ⟨z, rfl⟩, rfl⟩
      exact ⟨mk ⟨z, (hmem z).2 hw⟩, hσ' _⟩

end FiberOrbit

end TopComb
