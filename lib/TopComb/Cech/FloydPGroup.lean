module

public import TopComb.Cech.Spheres
public import TopComb.Cech.ZeroConnected

/-!
# Floyd's congruence for `p`-groups and for extensions of `p`-groups

Bredon, *Introduction to Compact Transformation Groups*, Theorem III.7.10 (p. 145), iterated over
a composition series of a finite `p`-group as Theorem III.7.11 is (the proof of Theorem III.5.1,
p. 129), and the use of it in the proof of Lemma IV.7.1 (p. 201).

* `Cech.floyd_pGroup`: for a finite `p`-group `G` acting on a paracompact Hausdorff finitistic
  space `X` and a closed invariant `A ⊆ X`, if `rk Ȟ*(X, A; 𝔽_p) < ∞`, then
  `rk Ȟ*(X^G, A^G; 𝔽_p) < ∞` and `χ(X^G, A^G) ≡ χ(X, A) (mod p)`. The induction is on `|G|`: a
  normal subgroup `H` of order `p` gives `X^H`, on which `G/H` acts with `(X^H)^{G/H} = X^G`.
* `Cech.floyd_extension`, `Cech.fixed_isModCohomologyDisk_extension`: for a group `Q` with a
  normal subgroup `K` such that `Q/K` is a finite `p`-group, the same statements for
  `X^Q = (X^K)^{Q/K}` relative to `X^K` (Floyd's congruence and Theorem III.7.11 for mod `p`
  acyclic spaces). This covers the compact groups `Q` whose identity component is a torus `K`
  with `Q/K` a `p`-group.
* `Cech.gradedEulerChar_of_isModCohomologyDisk_zero`, `Cech.nonempty_of_modEq_one`: a mod `p`
  acyclic space has Euler characteristic `1`, and a space with `χ ≡ 1 (mod p)` is nonempty.
-/

@[expose] public section

noncomputable section

open Set MulAction CategoryTheory
open scoped Pointwise

namespace TopComb.Cech

universe u v

section Homeomorph

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {p : ℕ} [Fact p.Prime]
  (M : ModuleCat.{u} (ZMod p))

/-- **Total ranks are invariant under homeomorphisms of pairs.** -/
theorem tsum_rankENat_cohomology_homeomorph (e : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (hAB : e ⁻¹' B = A) :
    ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} Y B M j) =
      ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} X A M j) :=
  tsum_congr fun j => congrArg Cardinal.toENat
    (cohomologyIsoOfHomeomorph .rel M j e hAB).toLinearEquiv.rank_eq

/-- **Euler characteristics are invariant under homeomorphisms of pairs.** -/
theorem gradedEulerChar_cohomology_homeomorph (e : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (hAB : e ⁻¹' B = A) :
    gradedEulerChar (ZMod p) (fun j => (cohomology PUnit.{1} Y B M j : Type u)) =
      gradedEulerChar (ZMod p) (fun j => (cohomology PUnit.{1} X A M j : Type u)) :=
  by
  unfold gradedEulerChar
  congr 1
  funext j
  rw [(cohomologyIsoOfHomeomorph .rel M j e hAB).toLinearEquiv.finrank_eq]

end Homeomorph

section PGroup

variable {p : ℕ} [Fact p.Prime]

/-- **Floyd's congruence for `p`-groups, by induction on `|G|`**: the statement of
`Cech.floyd_pGroup` for all `p`-groups of order `m`. -/
theorem floyd_pGroup_of_card (m : ℕ) :
    ∀ {G : Type v} [Group G] [Finite G], Nat.card G = m → IsPGroup p G →
    ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
      [ContinuousConstSMul G X] (M : ModuleCat.{u} (ZMod p)), Finitistic X → ∀ {A : Set X},
      IsClosed A → (∀ g : G, g • A ⊆ A) →
      ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} X A M j) < ⊤ →
      ∑' j, rankENat (ZMod p) (fixedPointsCohomology G X p M A j) < ⊤ ∧
        gradedEulerChar (ZMod p) (fun j => (fixedPointsCohomology G X p M A j : Type u)) ≡
          gradedEulerChar (ZMod p) (fun j => (cohomology PUnit.{1} X A M j : Type u)) [ZMOD p] := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G _ _ hm hG X _ _ _ _ _ M hX A hAc hA hfin
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · let e := fixedPointsHomeomorphOfSubsingleton G X
    exact ⟨(tsum_rankENat_cohomology_homeomorph M e rfl).symm.trans_lt hfin,
      congrArg (· % (p : ℤ)) (gradedEulerChar_cohomology_homeomorph M e rfl).symm⟩
  · obtain ⟨H, hHn, hHp⟩ := Smith.exists_normal_subgroup_card_eq_prime hG
    obtain ⟨h₀, hh₀⟩ := (isCyclic_of_prime_card hHp).exists_generator
    have hAH : ∀ h : H, h • A ⊆ A := fun h => hA h
    have h1fin := (floyd_euler hAH M hAc hHp hh₀ hX hfin).1
    have h1 := floyd_euler_modEq hAH M hAc hHp hh₀ hX hfin
    have hA₁ : ∀ q : G ⧸ H, q • (Subtype.val ⁻¹' A : Set (fixedPoints H X)) ⊆
        Subtype.val ⁻¹' A := fun q => by
      induction q using QuotientGroup.induction_on with | H g => ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hA g ⟨x.1, hx, rfl⟩
    obtain ⟨h2fin, h2⟩ := ih _ (hm ▸ card_quotient_lt_of_card_eq_prime H hHp) rfl
      (hG.to_quotient H) M hX.fixedPoints (hAc.preimage continuous_subtype_val) hA₁ h1fin
    let e := fixedPointsQuotientHomeomorph X H
    refine ⟨(tsum_rankENat_cohomology_homeomorph M e rfl).trans_lt h2fin, ?_⟩
    have h3 := gradedEulerChar_cohomology_homeomorph M e (A := Subtype.val ⁻¹'
      (Subtype.val ⁻¹' A)) (B := Subtype.val ⁻¹' A) rfl
    exact (congrArg (· % (p : ℤ)) h3 : _).trans (h2.trans h1)

/-- **Floyd's congruence for `p`-groups** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem III.7.10 (p. 145), iterated as in the proof of Theorem III.5.1 (p. 129)). Let a
finite `p`-group `G` act on a paracompact Hausdorff finitistic space `X`, let `A ⊆ X` be closed
and invariant, and let `M` be a coefficient module over `𝔽_p`. If `rk Ȟ*(X, A; M) < ∞`, then
`rk Ȟ*(X^G, A^G; M) < ∞` and `χ(X^G, A^G) ≡ χ(X, A) (mod p)`. -/
theorem floyd_pGroup {G : Type v} [Group G] [Finite G] (hG : IsPGroup p G) {X : Type u}
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (M : ModuleCat.{u} (ZMod p)) (hX : Finitistic X) {A : Set X}
    (hAc : IsClosed A) (hA : ∀ g : G, g • A ⊆ A)
    (hfin : ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} X A M j) < ⊤) :
    ∑' j, rankENat (ZMod p) (fixedPointsCohomology G X p M A j) < ⊤ ∧
      gradedEulerChar (ZMod p) (fun j => (fixedPointsCohomology G X p M A j : Type u)) ≡
        gradedEulerChar (ZMod p) (fun j => (cohomology PUnit.{1} X A M j : Type u)) [ZMOD p] :=
  floyd_pGroup_of_card _ rfl hG M hX hAc hA hfin

end PGroup

section Extension

variable {p : ℕ} [Fact p.Prime] {Q : Type v} [Group Q] (K : Subgroup Q) [K.Normal]
  [Finite (Q ⧸ K)] (hQK : IsPGroup p (Q ⧸ K)) {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction Q X] [ContinuousConstSMul Q X]
include hQK

/-- **Floyd's congruence for an extension of a `p`-group** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem III.7.10 (p. 145), for the action of `Q/K` on `X^K`). Let `K` be
a normal subgroup of `Q` with `Q/K` a finite `p`-group, acting on a paracompact Hausdorff space
`X` with `X^K` finitistic. If `rk Ȟ*(X^K; M) < ∞`, then `rk Ȟ*(X^Q; M) < ∞` and
`χ(X^Q) ≡ χ(X^K) (mod p)`. -/
theorem floyd_extension (M : ModuleCat.{u} (ZMod p)) (hX : Finitistic (fixedPoints K X))
    (hfin : ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} (fixedPoints K X) ∅ M j) < ⊤) :
    ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} (fixedPoints Q X) ∅ M j) < ⊤ ∧
      gradedEulerChar (ZMod p) (fun j => (cohomology PUnit.{1} (fixedPoints Q X) ∅ M j :
          Type u)) ≡
        gradedEulerChar (ZMod p) (fun j => (cohomology PUnit.{1} (fixedPoints K X) ∅ M j :
          Type u)) [ZMOD p] := by
  obtain ⟨h1fin, h1⟩ := floyd_pGroup hQK M hX isClosed_empty (fun _ => by simp) hfin
  let e := fixedPointsQuotientHomeomorph X K
  have hpre : e ⁻¹' (∅ : Set (fixedPoints Q X)) =
      (Subtype.val ⁻¹' (∅ : Set (fixedPoints K X)) : Set (fixedPoints (Q ⧸ K) _)) := by simp
  refine ⟨(tsum_rankENat_cohomology_homeomorph M e hpre).trans_lt h1fin, ?_⟩
  exact (congrArg (· % (p : ℤ)) (gradedEulerChar_cohomology_homeomorph M e hpre) : _).trans h1

/-- **Theorem III.7.11 for an extension of a `p`-group** (Bredon, *Introduction to Compact
Transformation Groups*, p. 145, for the action of `Q/K` on `X^K`). Let `K` be a normal subgroup
of `Q` with `Q/K` a finite `p`-group, acting on a paracompact Hausdorff space `X`. If `X^K` is
finitistic and mod `p` acyclic, so is `X^Q = (X^K)^{Q/K}`. -/
theorem fixed_isModCohomologyDisk_extension (hX : Finitistic (fixedPoints K X))
    (h : IsModCohomologyDisk p (fixedPoints K X) ∅ 0) :
    IsModCohomologyDisk p (fixedPoints Q X) ∅ 0 := by
  obtain ⟨r, hr, hD, -⟩ := fixed_isModCohomologyDisk hQK hX isClosed_empty (fun _ => by simp) h
  obtain rfl : r = 0 := Nat.le_zero.1 hr
  exact hD.of_homeomorph (fixedPointsQuotientHomeomorph X K) (by simp)

end Extension

section Euler

variable {p : ℕ} [Fact p.Prime] {X : Type u} [TopologicalSpace X]

/-- **A mod `p` acyclic space has finite total rank.** -/
theorem tsum_rankENat_lt_top_of_isModCohomologyDisk_zero (h : IsModCohomologyDisk p X ∅ 0) :
    ∑' j, rankENat (ZMod p)
      (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j) < ⊤ := by
  rw [tsum_eq_single 0 fun j hj => by simp [h j, hj], h 0]
  exact ENat.natCast_lt_top _

/-- **The Euler characteristic of a mod `p` acyclic space is `1`.** -/
theorem gradedEulerChar_of_isModCohomologyDisk_zero (h : IsModCohomologyDisk p X ∅ 0) :
    gradedEulerChar (ZMod p)
      (fun j => (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) = 1 := by
  have hfr : ∀ j, Module.finrank (ZMod p)
      (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j) = if j = 0 then 1 else 0 :=
    fun j => by
      have hj := h j
      have : FiniteDimensional (ZMod p)
          (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j) :=
        finiteDimensional_of_rankENat_lt_top (by rw [hj]; exact ENat.natCast_lt_top _)
      rw [rankENat_eq_finrank] at hj
      exact_mod_cast hj
  rw [gradedEulerChar_eq_sum 1 fun j hj => rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp
    (by rw [← rankENat, h j]; simp [show j ≠ 0 by omega]))]
  simp [hfr]

/-- **The Euler characteristic of the empty space is `0`.** -/
theorem gradedEulerChar_of_isEmpty [IsEmpty X] :
    gradedEulerChar (ZMod p)
      (fun j => (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) = 0 := by
  rw [gradedEulerChar_eq_sum 0 fun j _ => rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp
    (rankENat_cohomology_of_isEmpty p ∅ j))]
  simp

/-- **A space with Euler characteristic `≡ 1 (mod p)` is nonempty.** -/
theorem nonempty_of_modEq_one
    (h : gradedEulerChar (ZMod p)
      (fun j => (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) ≡ 1
        [ZMOD p]) : Nonempty X := by
  by_contra hne
  have : IsEmpty X := not_nonempty_iff.mp hne
  rw [gradedEulerChar_of_isEmpty] at h
  have hd : ((p : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) := by simpa using h.dvd
  exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd))

end Euler

end TopComb.Cech
