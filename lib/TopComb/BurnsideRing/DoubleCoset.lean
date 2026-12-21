module

public import TopComb.BurnsideRing.GSet
public import Mathlib.GroupTheory.DoubleCoset

/-!
# Orbits of `G/H × G/K` and double cosets

For subgroups `H`, `K` of a group `G` there are canonical bijections between the `G`-orbits of
`G/H × G/K`, the `H`-orbits of `G/K` and the double cosets `HgK` (T. tom Dieck, *Transformation
Groups*, de Gruyter 1987, I(2.18), Proposition 1): the orbit through `(eH, gK)` corresponds to the
orbit through `gK` and to the double coset `HgK`.

* `orbitsProdQuotientEquiv H K`: `G`-orbits of `G/H × G/K` ≃ `H`-orbits of `G/K`;
* `orbitsQuotientEquivDoubleCoset H K`: `H`-orbits of `G/K` ≃ double cosets `H\G/K`.
-/

@[expose] public section

noncomputable section

open MulAction

namespace TopComb

variable {G : Type*} [Group G] (H K : Subgroup G)

/-- The `H`-orbit of `a⁻¹bK` attached to a pair `(aH, bK)`, `a` the chosen representative. -/
def prodQuotientToOrbit (p : (G ⧸ H) × (G ⧸ K)) : orbitRel.Quotient H (G ⧸ K) :=
  Quotient.mk _ ((p.1.out)⁻¹ • p.2)

lemma prodQuotientToOrbit_smul (g : G) (p : (G ⧸ H) × (G ⧸ K)) :
    prodQuotientToOrbit H K (g • p) = prodQuotientToOrbit H K p := by
  obtain ⟨p₁, p₂⟩ := p
  induction p₁ using QuotientGroup.induction_on with | H a => ?_
  obtain ⟨h₁, hh₁⟩ := QuotientGroup.mk_out_eq_mul H a
  obtain ⟨h₂, hh₂⟩ := QuotientGroup.mk_out_eq_mul H (g * a)
  refine Quotient.sound (orbitRel_apply.mpr ⟨h₂⁻¹ * h₁, ?_⟩)
  change ((h₂⁻¹ * h₁ : H) : G) • ((((a : G ⧸ H)).out)⁻¹ • p₂) =
    (((g • (a : G ⧸ H)) : G ⧸ H).out)⁻¹ • g • p₂
  have hg : (g • (a : G ⧸ H) : G ⧸ H) = ((g * a : G) : G ⧸ H) := rfl
  rw [hg, hh₁, hh₂, smul_smul, smul_smul]
  congr 1
  simp [mul_assoc]

/-- **I(2.18) Prop. 1**, (i) ↔ (ii): the `G`-orbits of `G/H × G/K` correspond to the `H`-orbits
of `G/K`; the orbit through `(eH, gK)` goes to the orbit through `gK`. -/
def orbitsProdQuotientEquiv :
    orbitRel.Quotient G ((G ⧸ H) × (G ⧸ K)) ≃ orbitRel.Quotient H (G ⧸ K) where
  toFun := Quotient.lift (prodQuotientToOrbit H K) fun p q hpq => by
    obtain ⟨g, rfl⟩ := orbitRel_apply.mp hpq
    exact prodQuotientToOrbit_smul H K g q
  invFun := Quotient.lift (fun c => Quotient.mk _ (((1 : G) : G ⧸ H), c)) fun c d hcd => by
    obtain ⟨h, rfl⟩ := orbitRel_apply.mp hcd
    refine Quotient.sound (orbitRel_apply.mpr ⟨(h : G), ?_⟩)
    change ((h : G) • ((1 : G) : G ⧸ H), (h : G) • d) = (((1 : G) : G ⧸ H), (h : G) • d)
    congr 1
    change (((h : G) * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    rw [QuotientGroup.eq]
    simp
  left_inv := Quotient.ind fun p => by
    obtain ⟨p₁, p₂⟩ := p
    induction p₁ using QuotientGroup.induction_on with | H a => ?_
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H a
    refine Quotient.sound (orbitRel_apply.mpr ⟨(a * h)⁻¹, Prod.ext ?_ ?_⟩)
    · change (((a * h)⁻¹ * a : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
      rw [QuotientGroup.eq]
      simp [mul_assoc]
    · change (a * h)⁻¹ • p₂ = (((a : G ⧸ H)).out)⁻¹ • p₂
      rw [hh]
  right_inv := Quotient.ind fun c => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H (1 : G)
    refine Quotient.sound (orbitRel_apply.mpr ⟨h⁻¹, ?_⟩)
    change ((h⁻¹ : H) : G) • c = ((((1 : G) : G ⧸ H)).out)⁻¹ • c
    rw [hh, one_mul]
    rfl

/-- **I(2.18) Prop. 1**, (ii) ↔ (iii): the `H`-orbits of `G/K` correspond to the double cosets
`HgK`; the orbit through `gK` goes to `HgK`. -/
def orbitsQuotientEquivDoubleCoset :
    orbitRel.Quotient H (G ⧸ K) ≃ DoubleCoset.Quotient (H : Set G) K where
  toFun := Quotient.lift (fun c : G ⧸ K => DoubleCoset.mk H K c.out) fun c d hcd => by
    obtain ⟨h, rfl⟩ := orbitRel_apply.mp hcd
    induction d using QuotientGroup.induction_on with | H b => ?_
    obtain ⟨k₁, hk₁⟩ := QuotientGroup.mk_out_eq_mul K b
    obtain ⟨k₂, hk₂⟩ := QuotientGroup.mk_out_eq_mul K ((h : G) * b)
    change DoubleCoset.mk H K ((((h : G) * b : G) : G ⧸ K)).out =
      DoubleCoset.mk H K ((b : G ⧸ K)).out
    rw [hk₁, hk₂, DoubleCoset.eq]
    exact ⟨(h : G)⁻¹, H.inv_mem h.2, (k₂ : G)⁻¹ * k₁, K.mul_mem (K.inv_mem k₂.2) k₁.2,
      by simp [mul_assoc]⟩
  invFun := Quotient.lift (fun g : G => Quotient.mk _ ((g : G ⧸ K))) fun a b hab => by
    obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hab
    refine Quotient.sound (orbitRel_apply.mpr ⟨⟨h, hh⟩⁻¹, ?_⟩)
    change (h⁻¹ * (h * a * k) : G) = (a : G ⧸ K)
    rw [QuotientGroup.eq]
    simpa [mul_assoc] using K.inv_mem hk
  left_inv := Quotient.ind fun c => by
    change Quotient.mk _ ((c.out : G) : G ⧸ K) = Quotient.mk _ c
    rw [QuotientGroup.out_eq']
  right_inv := Quotient.ind fun g => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
    change DoubleCoset.mk H K ((g : G ⧸ K)).out = DoubleCoset.mk H K g
    rw [hk, DoubleCoset.eq]
    exact ⟨1, H.one_mem, (k : G)⁻¹, K.inv_mem k.2, by simp⟩

/-- The orbit through `(eH, gK)` corresponds to the orbit through `gK`. -/
@[simp] lemma orbitsProdQuotientEquiv_mk (g : G) :
    orbitsProdQuotientEquiv H K (Quotient.mk _ (((1 : G) : G ⧸ H), (g : G ⧸ K))) =
      Quotient.mk _ (g : G ⧸ K) :=
  (orbitsProdQuotientEquiv H K).apply_symm_apply (Quotient.mk _ (g : G ⧸ K))

/-- The orbit through `gK` corresponds to the double coset `HgK`. -/
@[simp] lemma orbitsQuotientEquivDoubleCoset_mk (g : G) :
    orbitsQuotientEquivDoubleCoset H K (Quotient.mk _ (g : G ⧸ K)) = DoubleCoset.mk H K g :=
  (orbitsQuotientEquivDoubleCoset H K).apply_symm_apply (DoubleCoset.mk H K g)

end TopComb

end
