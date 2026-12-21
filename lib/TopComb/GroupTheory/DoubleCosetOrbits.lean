module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group

/-!
# Orbits on products of coset spaces and double cosets

For subgroups `H`, `K` of a group `G` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
Section I.2, (2.18) Proposition 1, stated there for finite `G`):

* `orbitQuotientEquivDoubleCoset`: the `H`-orbits on `G ⧸ K` correspond to the double cosets
  `H g K`, `H (g K) ↦ H g K`;
* `orbitProdQuotientEquiv`: the `G`-orbits on `G ⧸ H × G ⧸ K` (diagonal action) correspond to the
  `H`-orbits on `G ⧸ K`, `G (a H, b K) ↦ H (a⁻¹ b K)`.
-/

@[expose] public section

open MulAction

namespace TopComb

variable {G : Type*} [Group G] (H K : Subgroup G)

/-- The `H`-orbits on `G ⧸ K` correspond to the double cosets `H g K`. -/
def orbitQuotientEquivDoubleCoset :
    orbitRel.Quotient H (G ⧸ K) ≃ DoubleCoset.Quotient (H : Set G) (K : Set G) where
  toFun := Quotient.lift
    (fun q : G ⧸ K => Quotient.liftOn' q (DoubleCoset.mk H K) fun a b hab => by
      refine DoubleCoset.eq.2 ⟨1, H.one_mem, a⁻¹ * b, QuotientGroup.leftRel_apply.1 hab, ?_⟩
      group)
    fun q q' hqq' => by
      obtain ⟨h, rfl⟩ := hqq'
      induction q' using QuotientGroup.induction_on with
      | H b =>
        change DoubleCoset.mk H K ((h : G) * b) = DoubleCoset.mk H K b
        refine DoubleCoset.eq.2 ⟨(h : G)⁻¹, H.inv_mem h.2, 1, K.one_mem, ?_⟩
        group
  invFun := Quotient.lift (fun g : G => (Quotient.mk _ (g : G ⧸ K) : orbitRel.Quotient H _))
    fun a b hab => by
      obtain ⟨h, hh, k, hk, hb⟩ := DoubleCoset.eq.1 (Quotient.sound hab)
      refine (Quotient.sound (?_ : orbitRel H (G ⧸ K) (b : G ⧸ K) (a : G ⧸ K))).symm
      refine ⟨⟨h, hh⟩, ?_⟩
      change ((h * a : G) : G ⧸ K) = (b : G ⧸ K)
      rw [hb, QuotientGroup.eq]
      simpa [mul_assoc] using K.inv_mem hk
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h q =>
      induction q using QuotientGroup.induction_on with
      | H g => rfl
  right_inv d := by
    induction d using Quotient.inductionOn with
    | h g => rfl

@[simp]
theorem orbitQuotientEquivDoubleCoset_mk (g : G) :
    orbitQuotientEquivDoubleCoset H K (Quotient.mk _ (g : G ⧸ K)) = DoubleCoset.mk H K g :=
  rfl

/-- The `G`-orbits on `G ⧸ H × G ⧸ K` correspond to the `H`-orbits on `G ⧸ K`:
`G (a H, b K) ↦ H (a⁻¹ b K)`, with inverse `H (b K) ↦ G (H, b K)`. -/
def orbitProdQuotientEquiv :
    orbitRel.Quotient G ((G ⧸ H) × (G ⧸ K)) ≃ orbitRel.Quotient H (G ⧸ K) where
  toFun := Quotient.lift
    (fun p : (G ⧸ H) × (G ⧸ K) => Quotient.liftOn₂' p.1 p.2
      (fun a b => (Quotient.mk _ ((a⁻¹ * b : G) : G ⧸ K) : orbitRel.Quotient H (G ⧸ K)))
      fun a b a' b' ha hb => by
        have ha' : a⁻¹ * a' ∈ H := QuotientGroup.leftRel_apply.1 ha
        have hb' : b⁻¹ * b' ∈ K := QuotientGroup.leftRel_apply.1 hb
        refine Quotient.sound ⟨⟨a⁻¹ * a', ha'⟩, ?_⟩
        change (((a⁻¹ * a') * (a'⁻¹ * b') : G) : G ⧸ K) = ((a⁻¹ * b : G) : G ⧸ K)
        rw [QuotientGroup.eq]
        convert K.inv_mem hb' using 1
        group)
    fun p p' hpp' => by
      obtain ⟨g, rfl⟩ := hpp'
      obtain ⟨q, r⟩ := p'
      induction q using QuotientGroup.induction_on with
      | H a =>
        induction r using QuotientGroup.induction_on with
        | H b =>
          change (Quotient.mk _ (((g * a)⁻¹ * (g * b) : G) : G ⧸ K) :
            orbitRel.Quotient H (G ⧸ K)) = Quotient.mk _ ((a⁻¹ * b : G) : G ⧸ K)
          congr 2
          group
  invFun := Quotient.lift
    (fun r : G ⧸ K => (Quotient.mk _ (((1 : G) : G ⧸ H), r) :
      orbitRel.Quotient G ((G ⧸ H) × (G ⧸ K))))
    fun r r' hrr' => by
      obtain ⟨h, rfl⟩ := hrr'
      refine Quotient.sound ⟨(h : G), ?_⟩
      change ((h : G) • ((1 : G) : G ⧸ H), (h : G) • r') = (((1 : G) : G ⧸ H), (h : G) • r')
      congr 1
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq]
      simp
  left_inv p := by
    induction p using Quotient.inductionOn with
    | h p =>
      obtain ⟨q, r⟩ := p
      induction q using QuotientGroup.induction_on with
      | H a =>
        induction r using QuotientGroup.induction_on with
        | H b =>
          refine Quotient.sound ⟨a⁻¹, ?_⟩
          change (((a⁻¹ * a : G) : G ⧸ H), ((a⁻¹ * b : G) : G ⧸ K)) =
            (((1 : G) : G ⧸ H), ((a⁻¹ * b : G) : G ⧸ K))
          rw [inv_mul_cancel]
  right_inv r := by
    induction r using Quotient.inductionOn with
    | h r =>
      induction r using QuotientGroup.induction_on with
      | H b =>
        change (Quotient.mk _ ((((1 : G))⁻¹ * b : G) : G ⧸ K) : orbitRel.Quotient H (G ⧸ K)) =
          Quotient.mk _ (b : G ⧸ K)
        rw [inv_one, one_mul]

@[simp]
theorem orbitProdQuotientEquiv_mk (a b : G) :
    orbitProdQuotientEquiv H K (Quotient.mk _ ((a : G ⧸ H), (b : G ⧸ K))) =
      Quotient.mk _ ((a⁻¹ * b : G) : G ⧸ K) :=
  rfl

end TopComb
