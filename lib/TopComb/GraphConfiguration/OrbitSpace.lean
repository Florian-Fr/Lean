module

public import TopComb.GraphConfiguration.StratifyingPoset
public import TopComb.TransformationGroups.OrbitTypeSets

/-!
# Gluing over a finite poset with a free group action

Let a finite group `G` act on a metrizable space `Y`, and on a finite poset `P` by monotone maps.
Let `U p`, `p ∈ P`, be open subsets of `Y` as in `TopComb.GraphConfiguration.StratifyingPoset`, with
`g U p = U (g p)`, such that the translates of every `U p` by different elements of `G` are
disjoint. Then the images of the sets `U p` in the orbit space are indexed by the orbits of `P`, and
the image of `U p` is homeomorphic to `U p`. Hence the gluing theorems hold for the orbit spaces.

## Main results

* `TopComb.StratifyingPoset.orbitPartialOrder`: the partial order on the orbits of a finite group of
  automorphisms of a poset.
* `TopComb.StratifyingPoset.exists_homotopyEquiv_orbitSpace`: a `G`-map that is a homotopy
  equivalence over every `U p` induces a homotopy equivalence of the orbit spaces.
* `TopComb.StratifyingPoset.nonempty_homotopyEquiv_orbitSpace_orderComplex`: if all `U p` are
  contractible, the orbit space is homotopy equivalent to the order complex of the poset of orbits.
-/

@[expose] public section

noncomputable section

open Set TopologicalSpace MulAction TauCeti TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.StratifyingPoset

universe u v w

/-! ### The poset of orbits -/

section Poset

variable {G : Type*} [Group G] [Finite G] {P : Type w} [PartialOrder P] [MulAction G P]

/-- **The poset of orbits.** For a finite group `G` that acts on a poset by monotone maps, the orbit
of `p` is below the orbit of `q` if `p ≤ g q` for some `g`. -/
@[instance_reducible]
def orbitPartialOrder (h : ∀ (g : G) (p q : P), p ≤ q → g • p ≤ g • q) :
    PartialOrder (orbitRel.Quotient G P) where
  le a b := ∃ p q : P, Quotient.mk _ p = a ∧ Quotient.mk _ q = b ∧ p ≤ q
  le_refl a := by
    induction a using Quotient.inductionOn with
    | h p => exact ⟨p, p, rfl, rfl, le_rfl⟩
  le_trans := by
    rintro a b c ⟨p, q, rfl, rfl, hpq⟩ ⟨q', r, hq, rfl, hqr⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hq
    exact ⟨g • p, r, Quotient.sound ⟨g, rfl⟩, rfl, (h g _ _ hpq).trans hqr⟩
  le_antisymm := by
    rintro a b ⟨p, q, rfl, rfl, hpq⟩ ⟨q', r, hq, hr, hqr⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hq
    obtain ⟨k, rfl⟩ := Quotient.exact hr
    change g • q ≤ k • p at hqr
    have h1 : p ≤ (g⁻¹ * k) • p := by
      rw [mul_smul]
      exact hpq.trans (by simpa using h g⁻¹ _ _ hqr)
    have h2 : ∀ n : ℕ, (g⁻¹ * k) • p ≤ (g⁻¹ * k) ^ (n + 1) • p := fun n => by
      induction n with
      | zero => rw [zero_add, pow_one]
      | succ n ih =>
        refine ih.trans ?_
        rw [pow_succ (g⁻¹ * k) (n + 1), mul_smul]
        exact h _ _ _ h1
    obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (g⁻¹ * k))
    have h3 := h2 (n - 1)
    rw [Nat.sub_add_cancel hn, hn', one_smul] at h3
    have h4 : (g⁻¹ * k) • p = p := le_antisymm h3 h1
    have h5 : g⁻¹ • k • p = p := by rwa [← mul_smul]
    have h6 : q ≤ p := by simpa [h5] using h g⁻¹ _ _ hqr
    rw [le_antisymm hpq h6]

theorem mk_le_mk_iff (h : ∀ (g : G) (p q : P), p ≤ q → g • p ≤ g • q) {p q : P} :
    (letI := orbitPartialOrder h
     (Quotient.mk (orbitRel G P) p : orbitRel.Quotient G P) ≤ Quotient.mk (orbitRel G P) q) ↔
      ∃ g : G, p ≤ g • q := by
  constructor
  · rintro ⟨p', q', hp, hq, hpq⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hp
    obtain ⟨k, rfl⟩ := Quotient.exact hq
    refine ⟨g⁻¹ * k, ?_⟩
    rw [mul_smul]
    simpa using h g⁻¹ _ _ hpq
  · rintro ⟨g, hg⟩
    exact ⟨p, g • q, rfl, Quotient.sound ⟨g, rfl⟩, hg⟩

end Poset

/-! ### Open sets with disjoint translates -/

section Image

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- An open set whose translates are disjoint is homeomorphic to its image in the orbit space. -/
def imageHomeomorph {S : Set X} (hS : IsOpen S) (h : ∀ (g : G), ∀ x ∈ S, g • x ∈ S → g = 1) :
    S ≃ₜ (Quotient.mk (orbitRel G X) '' S : Set (orbitRel.Quotient G X)) := by
  have hc : Continuous fun x : S => (Quotient.mk (orbitRel G X) x : orbitRel.Quotient G X) :=
    continuous_quotient_mk'.comp continuous_subtype_val
  have ho : IsOpenMap fun x : S => (Quotient.mk (orbitRel G X) x : orbitRel.Quotient G X) :=
    (isOpenMap_quotient_mk'_mul (Γ := G) (T := X)).comp hS.isOpenMap_subtype_val
  have hi : Function.Injective
      fun x : S => (Quotient.mk (orbitRel G X) x : orbitRel.Quotient G X) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain ⟨g, hg⟩ := Quotient.exact hxy
    change g • y = x at hg
    have h1 := h g y hy (hg ▸ hx)
    rw [h1, one_smul] at hg
    exact Subtype.ext hg.symm
  exact (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi ho).toIsEmbedding
    |>.toHomeomorph.trans (Homeomorph.setCongr (by
      rw [image_eq_range]))

theorem coe_imageHomeomorph {S : Set X} (hS : IsOpen S)
    (h : ∀ (g : G), ∀ x ∈ S, g • x ∈ S → g = 1) (x : S) :
    (imageHomeomorph hS h x : orbitRel.Quotient G X) = Quotient.mk (orbitRel G X) x := rfl

end Image

/-! ### The gluing theorems -/

section Gluing

variable {G : Type*} [Group G] [Finite G] {P : Type w} [PartialOrder P] [Finite P] [MulAction G P]
  {X : Type u} [TopologicalSpace X] [MetrizableSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {Y : Type v} [TopologicalSpace Y] [MetrizableSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

variable (G X) in
omit [Finite P] [PartialOrder P] [MulAction G P] in
/-- The orbit space of a finite group on a metrizable space is metrizable. -/
theorem metrizableSpace_orbitSpace : MetrizableSpace (orbitRel.Quotient G X) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  exact metrizableSpace_orbitRel_quotient_of_metrizableSpace

/-- The images of the members of an equivariant family, indexed by the orbits. -/
def orbitFamily (U : P → Set Y) (hU : ∀ (g : G) p, ∀ y ∈ U p, g • y ∈ U (g • p)) :
    orbitRel.Quotient G P → Set (orbitRel.Quotient G Y) :=
  Quotient.lift (fun p => Quotient.mk (orbitRel G Y) '' U p) (by
    have key : ∀ (g : G) p, (Quotient.mk (orbitRel G Y) '' U p : Set (orbitRel.Quotient G Y)) ⊆
        Quotient.mk (orbitRel G Y) '' U (g • p) := by
      rintro g p _ ⟨y, hy, rfl⟩
      exact ⟨g • y, hU g p y hy, Quotient.sound ⟨g, rfl⟩⟩
    rintro p q ⟨g, rfl⟩
    refine Subset.antisymm ?_ (key g q)
    simpa using key g⁻¹ (g • q))

variable {U : P → Set Y} (hmono : ∀ (g : G) (p q : P), p ≤ q → g • p ≤ g • q)
  (hU : ∀ p, IsOpen (U p)) (hanti : Antitone U)
  (hbase : ∀ p q, ∀ y ∈ U p, y ∈ U q → ∃ r, p ≤ r ∧ q ≤ r ∧ y ∈ U r)
  (hcover : ⋃ p, U p = univ) (hsmul : ∀ (g : G) p, ∀ y ∈ U p, g • y ∈ U (g • p))
  (hfree : ∀ (g : G) p, ∀ y ∈ U p, g • y ∈ U p → g = 1)

omit [Finite P] [Finite G] [PartialOrder P] [MetrizableSpace Y] in
include hU in
theorem isOpen_orbitFamily (a : orbitRel.Quotient G P) : IsOpen (orbitFamily U hsmul a) := by
  induction a using Quotient.inductionOn with
  | h p => exact isOpenMap_quotient_mk'_mul (Γ := G) (T := Y) _ (hU p)

omit [Finite P] [TopologicalSpace Y] [MetrizableSpace Y] [ContinuousConstSMul G Y] in
include hanti in
theorem antitone_orbitFamily :
    letI := orbitPartialOrder hmono
    Antitone (orbitFamily U hsmul) := by
  rintro _ _ ⟨p, q, rfl, rfl, hpq⟩
  exact image_mono (hanti hpq)

omit [Finite P] [TopologicalSpace Y] [MetrizableSpace Y] [ContinuousConstSMul G Y] in
include hbase in
theorem exists_mem_orbitFamily (a b : orbitRel.Quotient G P) (y : orbitRel.Quotient G Y)
    (ha : y ∈ orbitFamily U hsmul a) (hb : y ∈ orbitFamily U hsmul b) :
    letI := orbitPartialOrder hmono
    ∃ c, a ≤ c ∧ b ≤ c ∧ y ∈ orbitFamily U hsmul c := by
  induction a using Quotient.inductionOn with
  | h p =>
    induction b using Quotient.inductionOn with
    | h q =>
      obtain ⟨y, hy, rfl⟩ := ha
      obtain ⟨z, hz, hzy⟩ := hb
      obtain ⟨g, rfl⟩ := Quotient.exact hzy
      obtain ⟨r, hr, hr', hyr⟩ := hbase p (g⁻¹ • q) y hy
        (by simpa using hsmul g⁻¹ q _ hz)
      exact ⟨Quotient.mk _ r, ⟨p, r, rfl, rfl, hr⟩,
        ⟨g⁻¹ • q, r, Quotient.sound ⟨g⁻¹, rfl⟩, rfl, hr'⟩, ⟨y, hyr, rfl⟩⟩

omit [Finite P] [Finite G] [PartialOrder P] [TopologicalSpace Y] [MetrizableSpace Y]
  [ContinuousConstSMul G Y] in
include hcover in
theorem iUnion_orbitFamily : ⋃ a, orbitFamily U hsmul a = univ := by
  refine eq_univ_of_forall fun y => ?_
  induction y using Quotient.inductionOn with
  | h y =>
    obtain ⟨p, hp⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ y : y ∈ ⋃ p, U p)
    exact mem_iUnion.2 ⟨Quotient.mk _ p, ⟨y, hp, rfl⟩⟩

include hU hanti hbase hcover hsmul hfree in
/-- **The order complex of the poset of orbits.** If all the sets `U p` are contractible and their
translates are disjoint, then the orbit space is homotopy equivalent to the order complex of the
poset of orbits. -/
theorem nonempty_homotopyEquiv_orbitSpace_orderComplex (hc : ∀ p, ContractibleSpace (U p)) :
    letI := orbitPartialOrder hmono
    Nonempty (orbitRel.Quotient G Y ≃ₕ
      (orderComplex (orbitRel.Quotient G P)).Realization) := by
  let _ := orbitPartialOrder hmono
  have : Finite (orbitRel.Quotient G P) := Quotient.finite _
  have := metrizableSpace_orbitSpace G Y
  refine nonempty_homotopyEquiv_orderComplex (isOpen_orbitFamily hU hsmul)
    (antitone_orbitFamily hmono hanti hsmul) (exists_mem_orbitFamily hmono hbase hsmul)
    (iUnion_orbitFamily hcover hsmul) fun a => ?_
  induction a using Quotient.inductionOn with
  | h p =>
    have := hc p
    exact (imageHomeomorph (hU p) (hfree · p)).symm.contractibleSpace

/-- The map of orbit spaces of an equivariant map. -/
def orbitSpaceContinuousMap (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    C(orbitRel.Quotient G X, orbitRel.Quotient G Y) where
  toFun := Quotient.map f (by
    rintro x y ⟨g, rfl⟩
    exact ⟨g, (hf g y).symm⟩)
  continuous_toFun := f.continuous.quotient_map' _

include hmono hU hanti hbase hcover hsmul hfree in
/-- **Gluing of homotopy equivalences for orbit spaces.** Let `f : X → Y` be a `G`-map such that all
restrictions `f⁻¹(U p) → U p` are homotopy equivalences. If the translates of every `U p` are
disjoint, then the induced map `X / G → Y / G` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_orbitSpace (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hf' : ∀ p, IsHomotopyEquivOn f (f ⁻¹' U p) (U p)) :
    ∃ e : orbitRel.Quotient G X ≃ₕ orbitRel.Quotient G Y,
      e.toFun = orbitSpaceContinuousMap f hf := by
  let _ := orbitPartialOrder hmono
  have : Finite (orbitRel.Quotient G P) := Quotient.finite _
  have := metrizableSpace_orbitSpace G Y
  have := metrizableSpace_orbitSpace G X
  refine exists_homotopyEquiv _ (isOpen_orbitFamily hU hsmul)
    (antitone_orbitFamily hmono hanti hsmul) (exists_mem_orbitFamily hmono hbase hsmul)
    (iUnion_orbitFamily hcover hsmul) fun a => ?_
  induction a using Quotient.inductionOn with
  | h p =>
    obtain ⟨e, he⟩ := hf' p
    have hpre : (orbitSpaceContinuousMap f hf) ⁻¹' (orbitFamily U hsmul (Quotient.mk _ p)) =
        Quotient.mk (orbitRel G X) '' (f ⁻¹' U p) := by
      ext a
      constructor
      · induction a using Quotient.inductionOn with
        | h x =>
          rintro ⟨y, hy, hxy⟩
          obtain ⟨g, rfl⟩ := Quotient.exact hxy
          refine ⟨g • x, ?_, Quotient.sound ⟨g, rfl⟩⟩
          rw [mem_preimage, hf]
          exact hy
      · rintro ⟨x, hx, rfl⟩
        exact ⟨f x, hx, rfl⟩
    have h1 : ∀ (g : G), ∀ x ∈ f ⁻¹' U p, g • x ∈ f ⁻¹' U p → g = 1 := fun g x hx hgx =>
      hfree g p (f x) hx (by rwa [← hf])
    let e₁ := imageHomeomorph ((hU p).preimage f.continuous) h1
    let e₂ := imageHomeomorph (hU p) (hfree · p)
    refine ⟨((Homeomorph.setCongr hpre).trans e₁.symm).toHomotopyEquiv.trans
      (e.trans e₂.toHomotopyEquiv), fun a => ?_⟩
    obtain ⟨x, hx⟩ := e₁.surjective (Homeomorph.setCongr hpre a)
    have h2 : (a : orbitRel.Quotient G X) = Quotient.mk _ (x : X) :=
      (congrArg Subtype.val hx).symm
    change ((e₂ (e (e₁.symm (Homeomorph.setCongr hpre a))) : _) : orbitRel.Quotient G Y) = _
    rw [← hx, Homeomorph.symm_apply_apply, coe_imageHomeomorph, he, h2]
    rfl

end Gluing

end TopComb.StratifyingPoset
