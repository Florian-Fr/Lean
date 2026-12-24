module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Maps.OpenQuotient

/-!
# Models of orbit spaces, fundamental domains, and commuting actions

* `TopComb.orbitSpaceHomeomorph`: a quotient map `f : X → Y` whose fibres are the orbits of `G`
  identifies the orbit space `X/G` with `Y`.
* `TopComb.IsOrbitFundamentalDomain G F`: the set `F ⊆ X` maps bijectively onto `X/G`, the notion
  of T. tom Dieck, *Transformation Groups*, p. 3.
* `TopComb.commutingQuotientMulAction`: an action of `K` on `X` which commutes with the action of
  `G` induces an action of `K` on `X/G`; it is continuous, and `(X/G)/K` is homeomorphic to
  `(X/K)/G` (`TopComb.commutingQuotientHomeomorph`).
-/

@[expose] public section

open Set Topology MulAction

namespace TopComb

section Models

variable {G X Y : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace Y]

/-- A quotient map `f : X → Y` whose fibres are the orbits of `G` induces a homeomorphism of the
orbit space `X/G` with `Y`. -/
noncomputable def orbitSpaceHomeomorph (f : X → Y) (hf : IsQuotientMap f)
    (h : ∀ x y, f x = f y ↔ x ∈ orbit G y) : orbitRel.Quotient G X ≃ₜ Y where
  toFun := Quotient.lift f fun x y hxy => (h x y).2 (orbitRel_apply.1 hxy)
  invFun y := Quotient.mk _ (Function.surjInv hf.surjective y)
  left_inv q := Quotient.inductionOn q fun x =>
    Quotient.sound (orbitRel_apply.2 ((h _ x).1 (Function.surjInv_eq hf.surjective (f x))))
  right_inv y := Function.surjInv_eq hf.surjective y
  continuous_toFun := hf.continuous.quotient_lift _
  continuous_invFun := hf.continuous_iff.2 ((continuous_quotient_mk' (s := orbitRel G X)).congr
    fun x => Quotient.sound (orbitRel_apply.2
      ((h x _).1 (Function.surjInv_eq hf.surjective (f x)).symm)))

@[simp]
theorem orbitSpaceHomeomorph_mk (f : X → Y) (hf : IsQuotientMap f)
    (h : ∀ x y, f x = f y ↔ x ∈ orbit G y) (x : X) :
    orbitSpaceHomeomorph f hf h (Quotient.mk _ x) = f x :=
  rfl

end Models

section FundamentalDomain

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- A subset `F` of a `G`-space `X` is a fundamental domain if `F ⊆ X → X/G` is bijective
(T. tom Dieck, *Transformation Groups*, p. 3). -/
def IsOrbitFundamentalDomain (F : Set X) : Prop :=
  Function.Bijective fun x : F => (Quotient.mk (orbitRel G X) x : orbitRel.Quotient G X)

variable {G}

/-- A fundamental domain contains exactly one point from each orbit. -/
theorem isOrbitFundamentalDomain_iff {F : Set X} :
    IsOrbitFundamentalDomain G F ↔ ∀ x : X, ∃! c, c ∈ F ∧ c ∈ orbit G x := by
  constructor
  · rintro ⟨hi, hs⟩ x
    obtain ⟨c, hc⟩ := hs (Quotient.mk _ x)
    refine ⟨c, ⟨c.2, orbitRel_apply.1 (Quotient.exact hc)⟩, fun d hd => ?_⟩
    exact congrArg Subtype.val (hi (a₁ := ⟨d, hd.1⟩) (a₂ := c)
      ((Quotient.sound (orbitRel_apply.2 hd.2)).trans hc.symm))
  · refine fun h => ⟨fun c d hcd => ?_, fun q => ?_⟩
    · obtain ⟨e, -, he⟩ := h d
      exact Subtype.ext ((he c ⟨c.2, orbitRel_apply.1 (Quotient.exact hcd)⟩).trans
        (he d ⟨d.2, mem_orbit_self _⟩).symm)
    · induction q using Quotient.inductionOn with | h x =>
      obtain ⟨c, ⟨hc, hcx⟩, -⟩ := h x
      exact ⟨⟨c, hc⟩, Quotient.sound (orbitRel_apply.2 hcx)⟩

end FundamentalDomain

section Commuting

variable (G X K : Type*) [Group G] [Group K] [MulAction G X] [MulAction K X] [SMulCommClass G K X]

/-- If an action of `K` on `X` commutes with the action of `G`, then `k (G x) = G (k x)` is an
action of `K` on the orbit space `X/G`. -/
abbrev commutingQuotientMulAction : MulAction K (orbitRel.Quotient G X) where
  smul k := Quotient.map' (k • ·) fun _ y ⟨g, hg⟩ =>
    ⟨g, by simp only [← hg]; exact smul_comm g k y⟩
  one_smul q := Quotient.inductionOn q fun x => congrArg (Quotient.mk _) (one_smul K x)
  mul_smul k k' q := Quotient.inductionOn q fun x => congrArg (Quotient.mk _) (mul_smul k k' x)

variable {G X K}

theorem commutingQuotient_smul_mk (k : K) (x : X) :
    letI := commutingQuotientMulAction G X K
    k • (Quotient.mk (orbitRel G X) x) = Quotient.mk (orbitRel G X) (k • x) :=
  rfl

variable [TopologicalSpace X]

/-- The induced action of `K` on `X/G` is continuous if the action of `K` on `X` is, and `G` acts
by homeomorphisms. -/
theorem continuousSMul_commutingQuotient [TopologicalSpace K] [ContinuousSMul K X]
    [ContinuousConstSMul G X] :
    letI := commutingQuotientMulAction G X K
    ContinuousSMul K (orbitRel.Quotient G X) := by
  let := commutingQuotientMulAction G X K
  refine ⟨?_⟩
  have h := (IsOpenQuotientMap.id (X := K)).prodMap
    (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := X))
  exact h.isQuotientMap.continuous_iff.2
    ((continuous_quotient_mk' (s := orbitRel G X)).comp continuous_smul)

theorem continuousConstSMul_commutingQuotient [ContinuousConstSMul K X] :
    letI := commutingQuotientMulAction G X K
    ContinuousConstSMul K (orbitRel.Quotient G X) := by
  let := commutingQuotientMulAction G X K
  exact ⟨fun k => (continuous_const_smul k).quotient_map' _⟩

omit [TopologicalSpace X] in
variable (G X K) in
/-- The map `(X/G)/K → (X/K)/G` which sends the class of `x` to the class of `x`. -/
def commutingQuotientSwap [SMulCommClass K G X] :
    letI := commutingQuotientMulAction G X K
    letI := commutingQuotientMulAction K X G
    orbitRel.Quotient K (orbitRel.Quotient G X) → orbitRel.Quotient G (orbitRel.Quotient K X) :=
  letI := commutingQuotientMulAction G X K
  letI := commutingQuotientMulAction K X G
  Quotient.lift (Quotient.lift (fun x => Quotient.mk _ (Quotient.mk _ x))
      fun x y (hxy : orbitRel G X x y) => by
        obtain ⟨g, rfl⟩ := hxy
        exact Quotient.sound ⟨g, rfl⟩) fun p q hpq => by
    obtain ⟨k, rfl⟩ := hpq
    induction q using Quotient.inductionOn with | h x =>
    exact congrArg (Quotient.mk _) (Quotient.sound ⟨k, rfl⟩)

theorem continuous_commutingQuotientSwap [SMulCommClass K G X] :
    Continuous (commutingQuotientSwap G X K) :=
  Continuous.quotient_lift (Continuous.quotient_lift
    (continuous_quotient_mk'.comp continuous_quotient_mk') _) _

variable (G X K) in
/-- For commuting actions of `G` and `K` on `X`, the orbit spaces `(X/G)/K` and `(X/K)/G` are
homeomorphic; the class of `x` corresponds to the class of `x`. -/
def commutingQuotientHomeomorph [SMulCommClass K G X] :
    letI := commutingQuotientMulAction G X K
    letI := commutingQuotientMulAction K X G
    orbitRel.Quotient K (orbitRel.Quotient G X) ≃ₜ orbitRel.Quotient G (orbitRel.Quotient K X) :=
  letI := commutingQuotientMulAction G X K
  letI := commutingQuotientMulAction K X G
  { toFun := commutingQuotientSwap G X K
    invFun := commutingQuotientSwap K X G
    left_inv := fun q => Quotient.inductionOn q fun p => Quotient.inductionOn p fun _ => rfl
    right_inv := fun q => Quotient.inductionOn q fun p => Quotient.inductionOn p fun _ => rfl
    continuous_toFun := continuous_commutingQuotientSwap
    continuous_invFun := continuous_commutingQuotientSwap }

end Commuting

end TopComb
