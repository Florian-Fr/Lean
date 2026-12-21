module

public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite `G`-sets: equivariant bijections, fixed points and the orbit decomposition

Elementary facts about sets with an action of a group `G` used for the Burnside ring
(T. tom Dieck, *Transformation Groups*, de Gruyter 1987, I(2.18) and Chapter IV).

* `GSetEquiv G S T`: `G`-equivariant bijections, with `refl`, `symm`, `trans`, sums and products.
* Fixed point sets `X^H = MulAction.fixedPointsSet H X` (vendored PaperLib): their cardinality is
  invariant under `G`-bijections (`GSetEquiv.card_fixedPointsSet`) and under conjugation of `H`
  (`card_fixedPointsSet_conj`); fixed points of sums, products and sigma types
  (`card_fixedPointsSet_sum`, `card_fixedPointsSet_prod`, `card_fixedPointsSet_sigma`).
* `orbitDecomposition`: every `G`-set is `G`-isomorphic to the disjoint union of the homogeneous
  spaces `G/G_x` over a choice of one point `x` in each orbit.
* Homogeneous spaces: `quotientConjEquiv`, the `G`-bijection `G/K ≅ G/gKg⁻¹`; `(G/K)^H` is
  nonempty if and only if `H` is subconjugate to `K` (`nonempty_fixedPointsSet_quotient_iff`); for
  finite `G`, `(G/H)^H` is in bijection with the Weyl group `WH = NH/H`
  (`card_fixedPointsSet_quotient_self`).
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace TopComb

/-- A `G`-equivariant bijection between two `G`-sets. -/
structure GSetEquiv (G S T : Type*) [SMul G S] [SMul G T] extends S ≃ T where
  map_smul' : ∀ (g : G) (s : S), toFun (g • s) = g • toFun s

namespace GSetEquiv

variable {G S T U : Type*}

section SMul

variable [SMul G S] [SMul G T] [SMul G U]

instance : CoeFun (GSetEquiv G S T) fun _ => S → T := ⟨fun e => e.toFun⟩

@[simp] lemma coe_toEquiv (e : GSetEquiv G S T) : (e.toEquiv : S → T) = e := rfl

lemma map_smul (e : GSetEquiv G S T) (g : G) (s : S) : e (g • s) = g • e s :=
  e.map_smul' g s

/-- The identity `G`-bijection. -/
def refl (G S : Type*) [SMul G S] : GSetEquiv G S S :=
  { Equiv.refl S with map_smul' := fun _ _ => rfl }

/-- The inverse of a `G`-bijection. -/
def symm (e : GSetEquiv G S T) : GSetEquiv G T S :=
  { e.toEquiv.symm with
    map_smul' := fun g t => by
      apply e.toEquiv.injective
      change e.toEquiv (e.toEquiv.symm (g • t)) = e.toEquiv (g • e.toEquiv.symm t)
      rw [Equiv.apply_symm_apply, coe_toEquiv, e.map_smul, ← coe_toEquiv,
        Equiv.apply_symm_apply] }

/-- The composition of two `G`-bijections. -/
def trans (e : GSetEquiv G S T) (f : GSetEquiv G T U) : GSetEquiv G S U :=
  { e.toEquiv.trans f.toEquiv with
    map_smul' := fun g s => by
      change f (e (g • s)) = g • f (e s)
      rw [e.map_smul, f.map_smul] }

@[simp] lemma symm_apply_apply (e : GSetEquiv G S T) (s : S) : e.symm (e s) = s :=
  e.toEquiv.symm_apply_apply s

@[simp] lemma apply_symm_apply (e : GSetEquiv G S T) (t : T) : e (e.symm t) = t :=
  e.toEquiv.apply_symm_apply t

end SMul

section Group

variable [Group G] [MulAction G S] [MulAction G T]

/-- A `G`-bijection preserves the cardinality of fixed point sets. -/
theorem card_fixedPointsSet (e : GSetEquiv G S T) (H : Subgroup G) :
    Nat.card (fixedPointsSet H S) = Nat.card (fixedPointsSet H T) := by
  refine Nat.card_congr (e.toEquiv.subtypeEquiv fun s => ?_)
  simp only [mem_fixedPointsSet_iff, coe_toEquiv]
  refine ⟨fun h g hg => by rw [← e.map_smul, h g hg], fun h g hg => ?_⟩
  apply e.toEquiv.injective
  simp only [coe_toEquiv]
  rw [e.map_smul, h g hg]

/-- `G`-bijections of the summands give a `G`-bijection of the disjoint unions. -/
def sumCongr {S' T' : Type*} [MulAction G S'] [MulAction G T'] (e : GSetEquiv G S T)
    (f : GSetEquiv G S' T') : GSetEquiv G (S ⊕ S') (T ⊕ T') :=
  { Equiv.sumCongr e.toEquiv f.toEquiv with
    map_smul' := fun g x => by
      cases x with
      | inl s => exact congrArg Sum.inl (e.map_smul g s)
      | inr s => exact congrArg Sum.inr (f.map_smul g s) }

/-- `G`-bijections of the factors give a `G`-bijection of the products. -/
def prodCongr {S' T' : Type*} [MulAction G S'] [MulAction G T'] (e : GSetEquiv G S T)
    (f : GSetEquiv G S' T') : GSetEquiv G (S × S') (T × T') :=
  { Equiv.prodCongr e.toEquiv f.toEquiv with
    map_smul' := fun g x => Prod.ext (e.map_smul g x.1) (f.map_smul g x.2) }

/-- `G`-bijections of the summands give a `G`-bijection of the sigma types. -/
def sigmaCongrRight {ι : Type*} {X Y : ι → Type*} [∀ i, MulAction G (X i)]
    [∀ i, MulAction G (Y i)] (e : ∀ i, GSetEquiv G (X i) (Y i)) :
    GSetEquiv G (Σ i, X i) (Σ i, Y i) :=
  { Equiv.sigmaCongrRight fun i => (e i).toEquiv with
    map_smul' := fun g x => by
      obtain ⟨i, x⟩ := x
      exact Sigma.ext rfl (heq_of_eq ((e i).map_smul g x)) }

/-- Reindexing a sigma type along a bijection of the index set. -/
def sigmaCongrLeft {α β : Type*} {X : β → Type*} [∀ b, MulAction G (X b)] (e : α ≃ β) :
    GSetEquiv G (Σ a, X (e a)) (Σ b, X b) :=
  { Equiv.sigmaCongrLeft e with
    map_smul' := fun g x => by
      obtain ⟨a, x⟩ := x
      rfl }

end Group

end GSetEquiv

section FixedPoints

variable {G : Type*} [Group G]

/-- Membership in a conjugate subgroup: `x ∈ gHg⁻¹ ↔ g⁻¹xg ∈ H`. -/
lemma mem_conj_smul_iff {g x : G} {H : Subgroup G} :
    x ∈ MulAut.conj g • H ↔ g⁻¹ * x * g ∈ H := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]

/-- Fixed points of a conjugate subgroup: `X^{gHg⁻¹} = g X^H`. -/
theorem card_fixedPointsSet_conj (X : Type*) [MulAction G X] (g : G) (H : Subgroup G) :
    Nat.card (fixedPointsSet (MulAut.conj g • H) X) = Nat.card (fixedPointsSet H X) := by
  refine (Nat.card_congr ((MulAction.toPerm g : Equiv.Perm X).subtypeEquiv fun x => ?_)).symm
  simp only [mem_fixedPointsSet_iff, MulAction.toPerm_apply]
  constructor
  · intro h k hk
    have := h _ (mem_conj_smul_iff.mp hk)
    calc k • g • x = g • (g⁻¹ * k * g) • x := by simp [mul_smul]
      _ = g • x := by rw [this]
  · intro h k hk
    have hk' : g * k * g⁻¹ ∈ MulAut.conj g • H :=
      mem_conj_smul_iff.mpr (by simpa [mul_assoc] using hk)
    have := h _ hk'
    calc k • x = g⁻¹ • (g * k * g⁻¹) • g • x := by simp [mul_smul]
      _ = x := by rw [this, inv_smul_smul]

/-- The fixed point cardinality depends only on the orbit type `(H)`. -/
theorem card_fixedPointsSet_eq_of_isConjugate (X : Type*) [MulAction G X] {H K : Subgroup G}
    (h : Subgroup.IsConjugate H K) :
    Nat.card (fixedPointsSet H X) = Nat.card (fixedPointsSet K X) := by
  obtain ⟨g, rfl⟩ := h
  exact (card_fixedPointsSet_conj X g H).symm

/-- Fixed points of a disjoint union. -/
theorem card_fixedPointsSet_sum (H : Subgroup G) (S T : Type*) [MulAction G S] [MulAction G T]
    [Finite S] [Finite T] :
    Nat.card (fixedPointsSet H (S ⊕ T)) =
      Nat.card (fixedPointsSet H S) + Nat.card (fixedPointsSet H T) := by
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun x => match x with
        | ⟨Sum.inl s, hs⟩ => Sum.inl ⟨s, fun g hg => Sum.inl_injective (hs g hg)⟩
        | ⟨Sum.inr t, ht⟩ => Sum.inr ⟨t, fun g hg => Sum.inr_injective (ht g hg)⟩
      invFun := fun x => match x with
        | Sum.inl s => ⟨Sum.inl s.1, fun g hg => congrArg Sum.inl (s.2 g hg)⟩
        | Sum.inr t => ⟨Sum.inr t.1, fun g hg => congrArg Sum.inr (t.2 g hg)⟩
      left_inv := fun x => by rcases x with ⟨s | t, _⟩ <;> rfl
      right_inv := fun x => by rcases x with s | t <;> rfl }

/-- Fixed points of a product. -/
theorem card_fixedPointsSet_prod (H : Subgroup G) (S T : Type*) [MulAction G S] [MulAction G T] :
    Nat.card (fixedPointsSet H (S × T)) =
      Nat.card (fixedPointsSet H S) * Nat.card (fixedPointsSet H T) := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x => (⟨x.1.1, fun g hg => congrArg Prod.fst (x.2 g hg)⟩,
        ⟨x.1.2, fun g hg => congrArg Prod.snd (x.2 g hg)⟩)
      invFun := fun x => ⟨(x.1.1, x.2.1), fun g hg => Prod.ext (x.1.2 g hg) (x.2.2 g hg)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Fixed points of a sigma type over a finite index set. -/
theorem card_fixedPointsSet_sigma (H : Subgroup G) {ι : Type*} [Fintype ι] (X : ι → Type*)
    [∀ i, MulAction G (X i)] [∀ i, Finite (X i)] :
    Nat.card (fixedPointsSet H (Σ i, X i)) = ∑ i, Nat.card (fixedPointsSet H (X i)) := by
  rw [← Nat.card_sigma]
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.1.2, fun g hg => by
          have h := x.2 g hg
          exact eq_of_heq (Sigma.ext_iff.mp h).2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, fun g hg => Sigma.ext rfl (heq_of_eq (x.2.2 g hg))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A one-point `G`-set has exactly one fixed point. -/
theorem card_fixedPointsSet_unique (H : Subgroup G) (X : Type*) [MulAction G X] [Unique X] :
    Nat.card (fixedPointsSet H X) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩,
    ⟨⟨default, fun _ _ => Subsingleton.elim _ _⟩⟩⟩

end FixedPoints

section OrbitDecomposition

variable (G : Type*) [Group G] (S : Type*) [MulAction G S]

/-- The `G`-map `Σ_ω G/G_{x_ω} → S`, where `x_ω` is the chosen point of the orbit `ω`. -/
noncomputable def orbitDecompositionFun :
    (Σ ω : orbitRel.Quotient G S, G ⧸ stabilizer G ω.out) → S :=
  fun x => ofQuotientStabilizer G x.1.out x.2

lemma orbitDecompositionFun_bijective : Function.Bijective (orbitDecompositionFun G S) := by
  have key : ∀ (ω : orbitRel.Quotient G S) (g : G),
      (Quotient.mk (orbitRel G S) (g • ω.out) : orbitRel.Quotient G S) = ω := fun ω g =>
    (Quotient.sound (orbitRel_apply.mpr (mem_orbit _ g))).trans (Quotient.out_eq ω)
  constructor
  · rintro ⟨ω, q⟩ ⟨ω', q'⟩ h
    have hω : ω = ω' := by
      induction q using QuotientGroup.induction_on with | H g => ?_
      induction q' using QuotientGroup.induction_on with | H g' => ?_
      have h' : g • ω.out = g' • ω'.out := h
      rw [← key ω g, ← key ω' g', h']
    subst hω
    exact Sigma.ext rfl (heq_of_eq (injective_ofQuotientStabilizer G ω.out h))
  · intro s
    have hs : s ∈ orbit G (Quotient.mk (orbitRel G S) s).out :=
      mem_orbit_symm.mp (orbitRel_apply.mp (Quotient.mk_out (s := orbitRel G S) s))
    obtain ⟨g, hg⟩ := hs
    exact ⟨⟨Quotient.mk (orbitRel G S) s, (g : G ⧸ stabilizer G _)⟩, hg⟩

/-- **Orbit decomposition**: a `G`-set is `G`-isomorphic to the disjoint union, over its orbits
`ω`, of the homogeneous spaces `G/G_{x_ω}` (`x_ω` the chosen point of `ω`). -/
noncomputable def orbitDecomposition :
    GSetEquiv G (Σ ω : orbitRel.Quotient G S, G ⧸ stabilizer G ω.out) S :=
  { Equiv.ofBijective _ (orbitDecompositionFun_bijective G S) with
    map_smul' := fun g x => by
      obtain ⟨ω, q⟩ := x
      exact ofQuotientStabilizer_smul G ω.out g q }

end OrbitDecomposition

section Homogeneous

variable {G : Type*} [Group G]

/-- The `G`-bijection `G/K → G/gKg⁻¹`, `aK ↦ ag⁻¹(gKg⁻¹)`. -/
noncomputable def quotientConjEquiv (K : Subgroup G) (g : G) :
    GSetEquiv G (G ⧸ K) (G ⧸ (MulAut.conj g • K)) where
  toFun := Quotient.map' (fun a => a * g⁻¹) fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    rw [mem_conj_smul_iff]
    simpa [mul_assoc] using hab
  invFun := Quotient.map' (fun a => a * g) fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    rw [mem_conj_smul_iff] at hab
    simpa [mul_assoc] using hab
  left_inv := fun x => by
    induction x using QuotientGroup.induction_on with | H a => ?_
    change ((a * g⁻¹ * g : G) : G ⧸ K) = (a : G ⧸ K)
    rw [inv_mul_cancel_right]
  right_inv := fun x => by
    induction x using QuotientGroup.induction_on with | H a => ?_
    change ((a * g * g⁻¹ : G) : G ⧸ (MulAut.conj g • K)) = (a : G ⧸ (MulAut.conj g • K))
    rw [mul_inv_cancel_right]
  map_smul' := fun h x => by
    induction x using QuotientGroup.induction_on with | H a => ?_
    change ((h * a * g⁻¹ : G) : G ⧸ (MulAut.conj g • K)) =
      h • ((a * g⁻¹ : G) : G ⧸ (MulAut.conj g • K))
    rw [mul_assoc]
    rfl

/-- `G/K` and `G/K'` are `G`-isomorphic when `K` and `K'` are conjugate. -/
noncomputable def quotientEquivOfIsConjugate {K K' : Subgroup G} (h : Subgroup.IsConjugate K K') :
    GSetEquiv G (G ⧸ K) (G ⧸ K') :=
  (quotientConjEquiv K h.choose).trans
    (cast (by rw [h.choose_spec]) (GSetEquiv.refl G (G ⧸ (MulAut.conj h.choose • K))))

/-- The coset `gK` is fixed by `H` if and only if `g⁻¹Hg ≤ K`. -/
lemma mk_mem_fixedPointsSet_quotient_iff {H K : Subgroup G} {g : G} :
    ((g : G) : G ⧸ K) ∈ fixedPointsSet H (G ⧸ K) ↔ MulAut.conj g⁻¹ • H ≤ K := by
  have step : ∀ x : G, x • ((g : G) : G ⧸ K) = (g : G ⧸ K) ↔ g⁻¹ * x * g ∈ K := by
    intro x
    change ((x * g : G) : G ⧸ K) = (g : G ⧸ K) ↔ _
    rw [QuotientGroup.eq]
    constructor <;> intro h <;> simpa [mul_assoc] using K.inv_mem h
  rw [mem_fixedPointsSet_iff]
  constructor
  · intro h y hy
    rw [mem_conj_smul_iff, inv_inv] at hy
    simpa [mul_assoc] using (step _).mp (h _ hy)
  · intro h x hx
    refine (step x).mpr (h ?_)
    rw [mem_conj_smul_iff, inv_inv]
    simpa [mul_assoc] using hx

/-- `(G/K)^H` is nonempty if and only if `H` is subconjugate to `K`. -/
theorem nonempty_fixedPointsSet_quotient_iff {H K : Subgroup G} :
    Nonempty (fixedPointsSet H (G ⧸ K)) ↔ OrbitType.mk H ≤ OrbitType.mk K := by
  rw [OrbitType.mk_le_mk_iff]
  constructor
  · rintro ⟨⟨x, hx⟩⟩
    induction x using QuotientGroup.induction_on with | H g => ?_
    exact ⟨g⁻¹, mk_mem_fixedPointsSet_quotient_iff.mp hx⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨((g⁻¹ : G) : G ⧸ K), mk_mem_fixedPointsSet_quotient_iff.mpr (by simpa using hg)⟩⟩

/-- For finite `G`, the `H`-fixed cosets in `G/H` are exactly the cosets of isotropy `H`. -/
lemma fixedPointsSet_quotient_self_eq [Finite G] (H : Subgroup G) :
    fixedPointsSet H (G ⧸ H) = exactIsotropySet H (G ⧸ H) := by
  ext x
  induction x using QuotientGroup.induction_on with | H g => ?_
  rw [mk_mem_fixedPointsSet_quotient_iff, mem_exactIsotropySet_iff, stabilizer_quotient_mk]
  constructor
  · intro h
    have hcard : Nat.card H ≤ Nat.card (MulAut.conj g⁻¹ • H : Subgroup G) :=
      (Subgroup.IsConjugate.card_eq ⟨g⁻¹, rfl⟩).le
    have heq := Subgroup.eq_of_le_of_card_ge h hcard
    calc MulAut.conj g • H = MulAut.conj g • (MulAut.conj g⁻¹ • H) := by rw [heq]
      _ = H := by rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · intro h
    refine le_of_eq ?_
    calc MulAut.conj g⁻¹ • H = MulAut.conj g⁻¹ • (MulAut.conj g • H) := by rw [h]
      _ = H := by rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]

/-- For finite `G`, `|(G/H)^H| = |WH|`, the order of the Weyl group `NH/H`. -/
theorem card_fixedPointsSet_quotient_self [Finite G] (H : Subgroup G) :
    Nat.card (fixedPointsSet H (G ⧸ H)) = Nat.card H.WeylGroup := by
  rw [fixedPointsSet_quotient_self_eq]
  exact (Nat.card_congr (weylGroupEquivExactIsotropyQuotient H)).symm

end Homogeneous

end TopComb
