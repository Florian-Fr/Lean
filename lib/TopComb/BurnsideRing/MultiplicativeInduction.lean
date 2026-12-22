module

public import TopComb.BurnsideRing.Congruences
public import Mathlib.Data.ZMod.Basic

/-!
# Multiplicative induction `A(K) → A(G)`

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (2.16), for a finite group `G` and a
subgroup `K`: `X ↦ Hom_K(G, X)` (I (4.10)) induces a map `m^G_K : A(K) → A(G)` which preserves
products.

* `card_mulActionHom`: `|Hom_Γ(Y, X)| = Π_{ω ∈ Y/Γ} |X^{Γ_y}|`, `y ∈ ω` (for a finite `Γ`-set
  `Y`, through the orbit decomposition and `Hom_Γ(Γ/S, X) = X^S`).
* `MulInd K X`: `Hom_K(G, X)`, the maps `f : G → X` with `f(k a) = k f(a)`, a `G`-set by
  `(g f)(a) = f(a g)`; its `H`-fixed points are `Hom_K(G/H, X)`, so
  `|Hom_K(G, X)^H| = Π_{KgH} |X^{K ∩ gHg⁻¹}|` (`card_fixedPointsSet_mulInd`).
* `BurnsideRing.mulInd K : A(K) → A(G)`, defined through the marks
  `φ_H(m x) = Π_{KgH} φ_{K ∩ gHg⁻¹}(x)`: these satisfy Dress's congruences for every `x` (they do
  for `K`-sets, and the congruences modulo `|WH|` only depend on `x` modulo `|WH|`). Then
  `m[X] = [Hom_K(G, X)]` (`mulInd_classOf`), `m(xy) = m(x) m(y)` and `m(1) = 1`.
-/

@[expose] public section

noncomputable section

open MulAction
open scoped Pointwise

namespace TopComb

/-! ### Equivariant maps out of a finite `Γ`-set -/

section Equivariant

variable {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]

/-- `Γ`-maps `Γ/S → X` are the points of `X^S`. -/
def quotientHomEquiv (S : Subgroup Γ) : (Γ ⧸ S →[Γ] X) ≃ fixedPointsSet S X where
  toFun φ := ⟨φ ((1 : Γ) : Γ ⧸ S), fun s hs => by
    rw [← map_smul]
    congr 1
    change ((s * 1 : Γ) : Γ ⧸ S) = ((1 : Γ) : Γ ⧸ S)
    rw [mul_one]
    exact QuotientGroup.eq.mpr (by simpa using S.inv_mem hs)⟩
  invFun x := ⟨Quotient.lift (fun g : Γ => g • (x : X)) (fun a b hab => by
      have h : a⁻¹ * b ∈ S := QuotientGroup.leftRel_apply.mp hab
      calc a • (x : X) = a • (a⁻¹ * b) • (x : X) := by rw [x.2 _ h]
        _ = b • (x : X) := by rw [smul_smul, mul_inv_cancel_left]),
    fun g q => by
      induction q using QuotientGroup.induction_on with | H a => ?_
      exact mul_smul g a (x : X)⟩
  left_inv φ := MulActionHom.ext fun q => by
    induction q using QuotientGroup.induction_on with | H a => ?_
    change a • φ ((1 : Γ) : Γ ⧸ S) = φ (a : Γ ⧸ S)
    rw [← map_smul]
    change φ ((a * 1 : Γ) : Γ ⧸ S) = _
    rw [mul_one]
  right_inv x := Subtype.ext (one_smul Γ (x : X))

/-- `Γ`-maps out of a disjoint union. -/
def sigmaHomEquiv {ι : Type*} (Y : ι → Type*) [∀ i, MulAction Γ (Y i)] :
    ((Σ i, Y i) →[Γ] X) ≃ ∀ i, (Y i →[Γ] X) where
  toFun φ i := ⟨fun y => φ ⟨i, y⟩, fun g y => map_smul φ g ⟨i, y⟩⟩
  invFun ψ := ⟨fun p => ψ p.1 p.2, fun g p => map_smul (ψ p.1) g p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Precomposition with a `Γ`-bijection. -/
def homEquivOfGSetEquiv {Y Y' : Type*} [MulAction Γ Y] [MulAction Γ Y'] (e : GSetEquiv Γ Y' Y) :
    (Y →[Γ] X) ≃ (Y' →[Γ] X) where
  toFun φ := ⟨fun y => φ (e y), fun g y => by rw [e.map_smul, map_smul]; rfl⟩
  invFun ψ := ⟨fun y => ψ (e.symm y), fun g y => by rw [e.symm.map_smul, map_smul]; rfl⟩
  left_inv φ := MulActionHom.ext fun y => congrArg φ (e.toEquiv.apply_symm_apply y)
  right_inv ψ := MulActionHom.ext fun y => congrArg ψ (e.toEquiv.symm_apply_apply y)

/-- **Equivariant maps out of a `Γ`-set**: `|Hom_Γ(Y, X)| = Π_{ω ∈ Y/Γ} |X^{Γ_y}|`, `y` the
chosen point of `ω`. -/
theorem card_mulActionHom (Y : Type*) [MulAction Γ Y] [Fintype (orbitRel.Quotient Γ Y)] :
    Nat.card (Y →[Γ] X) =
      ∏ ω : orbitRel.Quotient Γ Y, Nat.card (fixedPointsSet (stabilizer Γ ω.out) X) := by
  rw [Nat.card_congr ((homEquivOfGSetEquiv (orbitDecomposition Γ Y)).trans
    ((sigmaHomEquiv _).trans (Equiv.piCongrRight fun ω => quotientHomEquiv _))), Nat.card_pi]

end Equivariant

/-! ### `Hom_K(G, X)` -/

variable {G : Type*} [Group G] (K : Subgroup G)

/-- **Multiplicative induction** of a `K`-set `X` (tom Dieck I (4.10)): `Hom_K(G, X)`, the maps
`f : G → X` with `f(k a) = k f(a)`, a `G`-set by `(g f)(a) = f(a g)`. -/
abbrev MulInd (X : Type*) [MulAction K X] : Type _ :=
  {f : G → X // ∀ (k : K) (a : G), f (k * a) = k • f a}

namespace MulInd

variable {K} {X : Type*} [MulAction K X]

instance : MulAction G (MulInd K X) where
  smul g f := ⟨fun a => f.1 (a * g), fun k a => by
    show f.1 ((k : G) * a * g) = k • f.1 (a * g)
    rw [mul_assoc]
    exact f.2 k (a * g)⟩
  one_smul f := Subtype.ext (funext fun a => congrArg f.1 (mul_one a))
  mul_smul g h f := Subtype.ext (funext fun a => by
    change f.1 (a * (g * h)) = f.1 (a * g * h)
    rw [mul_assoc])

lemma smul_apply (g : G) (f : MulInd K X) (a : G) : (g • f).1 a = f.1 (a * g) := rfl

instance [Finite G] [Finite X] : Finite (MulInd K X) := Subtype.finite

/-- The `H`-fixed points of `Hom_K(G, X)` are the `K`-maps `G/H → X`. -/
def fixedPointsEquiv (H : Subgroup G) : fixedPointsSet H (MulInd K X) ≃ (G ⧸ H →[K] X) where
  toFun f := ⟨Quotient.lift f.1.1 (fun a b hab => by
      have h : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
      have := congrArg (fun f : MulInd K X => f.1 a) (f.2 _ h)
      simp only [smul_apply, mul_inv_cancel_left] at this
      exact this.symm),
    fun k q => by
      induction q using QuotientGroup.induction_on with | H a => ?_
      exact f.1.2 k a⟩
  invFun φ := ⟨⟨fun a => φ (a : G ⧸ H), fun k a => map_smul φ k (a : G ⧸ H)⟩, fun h hh =>
    Subtype.ext (funext fun a => by
      change φ ((a * h : G) : G ⧸ H) = φ (a : G ⧸ H)
      exact congrArg φ (QuotientGroup.eq.mpr (by simpa using H.inv_mem hh)))⟩
  left_inv _ := rfl
  right_inv φ := MulActionHom.ext fun q => by
    induction q using QuotientGroup.induction_on with | H a => ?_
    rfl

/-- **The fixed points of `Hom_K(G, X)`** (tom Dieck p. 244): `|Hom_K(G, X)^H|` is the product,
over the `K`-orbits `KgH` of `G/H`, of `|X^{K ∩ gHg⁻¹}|` (the stabilizer of `gH` in `K`). -/
theorem card_fixedPointsSet (H : Subgroup G) [Fintype (orbitRel.Quotient K (G ⧸ H))] :
    Nat.card (fixedPointsSet H (MulInd K X)) =
      ∏ ω : orbitRel.Quotient K (G ⧸ H), Nat.card (fixedPointsSet (stabilizer K ω.out) X) := by
  rw [Nat.card_congr (fixedPointsEquiv H), card_mulActionHom]

end MulInd

namespace BurnsideRing

/-! ### Products of marks over orbits -/

section Orbits

variable {Γ : Type*} [Group Γ] [Finite Γ]

/-- `Γ_{ky} = k Γ_y k⁻¹`, so the mark at `Γ_y` depends only on the orbit of `y`. -/
lemma mark_stabilizer_smul {Y : Type*} [MulAction Γ Y] (k : Γ) (y : Y) (x : BurnsideRing Γ) :
    mark (stabilizer Γ (k • y)) x = mark (stabilizer Γ y) x := by
  have h : MulAut.conj k • stabilizer Γ y = stabilizer Γ (k • y) := by
    ext z
    rw [mem_conj_smul_iff, mem_stabilizer_iff, mem_stabilizer_iff]
    constructor
    · intro hz
      calc z • k • y = k • (k⁻¹ * z * k) • y := by
            rw [smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
        _ = k • y := by rw [hz]
    · intro hz
      rw [mul_smul, mul_smul, hz, ← mul_smul, inv_mul_cancel, one_smul]
  rw [← h, mark_eq_of_isConjugate (Subgroup.isConjugate_symm ⟨k, rfl⟩)]

/-- `Γ`-isomorphic finite `Γ`-sets have the same product `Π_{ω} φ_{Γ_y}(x)` over their orbits. -/
lemma prod_mark_stabilizer_congr {Y Y' : Type*} [MulAction Γ Y] [MulAction Γ Y']
    [Fintype (orbitRel.Quotient Γ Y)] [Fintype (orbitRel.Quotient Γ Y')] (e : GSetEquiv Γ Y Y')
    (x : BurnsideRing Γ) :
    ∏ ω : orbitRel.Quotient Γ Y, mark (stabilizer Γ ω.out) x =
      ∏ ω : orbitRel.Quotient Γ Y', mark (stabilizer Γ ω.out) x := by
  let E : orbitRel.Quotient Γ Y ≃ orbitRel.Quotient Γ Y' := Quotient.congr e.toEquiv fun a b => by
    change a ∈ orbit Γ b ↔ e a ∈ orbit Γ (e b)
    rw [mem_orbit_iff, mem_orbit_iff]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, (e.map_smul k b).symm⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, e.toEquiv.injective ?_⟩
      change e (k • b) = e a
      rw [e.map_smul, hk]
  refine Fintype.prod_equiv E _ _ fun ω => ?_
  have hE : (Quotient.mk _ (e ω.out) : orbitRel.Quotient Γ Y') = E ω := by
    conv_rhs => rw [← Quotient.out_eq ω]
    rfl
  obtain ⟨k, hk⟩ : ∃ k : Γ, k • e ω.out = (E ω).out := mem_orbit_iff.mp
    (orbitRel_apply.mp (Quotient.exact ((Quotient.out_eq (E ω)).trans hE.symm)))
  have hstab : stabilizer Γ (e ω.out) = stabilizer Γ ω.out := by
    ext k
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← e.map_smul]
    exact e.toEquiv.injective.eq_iff
  rw [← hk, mark_stabilizer_smul, hstab]

/-- A `G`-bijection restricted to a subgroup. -/
def _root_.TopComb.GSetEquiv.restrict {Y Y' : Type*} [MulAction G Y] [MulAction G Y']
    (e : GSetEquiv G Y Y') (K : Subgroup G) : GSetEquiv K Y Y' :=
  { e.toEquiv with map_smul' := fun k y => e.map_smul (k : G) y }

end Orbits

variable [Finite G]

/-- The marks of the multiplicative induction: `Π_{KgH} φ_{K ∩ gHg⁻¹}(x)`, the product over the
`K`-orbits of `G/H` of the marks at the stabilizers in `K`. -/
def mulIndMark (H : Subgroup G) (x : BurnsideRing K) : ℤ :=
  haveI := Fintype.ofFinite (orbitRel.Quotient K (G ⧸ H))
  ∏ ω : orbitRel.Quotient K (G ⧸ H), mark (stabilizer K ω.out) x

variable {K}

lemma mulIndMark_classOf (H : Subgroup G) (X : Type*) [MulAction K X] [Finite X] :
    mulIndMark K H (classOf X) = Nat.card (fixedPointsSet H (MulInd K X)) := by
  let _ := Fintype.ofFinite (orbitRel.Quotient K (G ⧸ H))
  rw [MulInd.card_fixedPointsSet, Nat.cast_prod, mulIndMark]
  exact Finset.prod_congr rfl fun ω _ => mark_classOf _ X

/-- `Π_{KgH} φ_{K ∩ gHg⁻¹}(x)` depends only on the conjugacy class of `H`. -/
lemma mulIndMark_conj (g : G) (H : Subgroup G) (x : BurnsideRing K) :
    mulIndMark K (MulAut.conj g • H) x = mulIndMark K H x := by
  let _ := Fintype.ofFinite (orbitRel.Quotient K (G ⧸ H))
  let _ := Fintype.ofFinite (orbitRel.Quotient K (G ⧸ (MulAut.conj g • H)))
  exact (prod_mark_stabilizer_congr ((quotientConjEquiv H g).restrict K) x).symm

lemma mulIndMark_mul (H : Subgroup G) (x y : BurnsideRing K) :
    mulIndMark K H (x * y) = mulIndMark K H x * mulIndMark K H y := by
  simp only [mulIndMark, map_mul, Finset.prod_mul_distrib]

lemma mulIndMark_one (H : Subgroup G) : mulIndMark K H 1 = 1 := by
  simp only [mulIndMark, map_one, Finset.prod_const_one]

variable (K) in
/-- **The marks of the multiplicative induction satisfy Dress's congruences**, for every
`x ∈ A(K)`: modulo `|WH|`, `x` is congruent to the class of a `K`-set, for which the marks are
those of `Hom_K(G, X)`. -/
theorem exists_ghostHom_eq_mulIndMark (x : BurnsideRing K) :
    ∃ y : BurnsideRing G, ghostHom y = fun o => mulIndMark K o.out x := by
  rw [← Set.mem_range, mem_range_ghostHom_iff]
  intro H
  set N := Nat.card H.WeylGroup
  have hN : 0 < N := Nat.card_pos
  have : NeZero N := ⟨hN.ne'⟩
  let _ := Fintype.ofFinite (OrbitType K)
  -- a `K`-set congruent to `x` modulo `N`
  let f : OrbitType K → ℕ := fun o => (coeff x o % (N : ℤ)).toNat
  have hf : ∀ o, ((f o : ℕ) : ℤ) = coeff x o + (N : ℤ) * (-(coeff x o / N)) := fun o => by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hN.ne')), Int.emod_def]
    ring
  have hx' : classOf (realization f) = x + (N : ℤ) • ∑ o, (-(coeff x o / N)) • orbitClass o := by
    rw [classOf_realization, Finset.smul_sum]
    simp only [hf, add_smul, mul_smul, Finset.sum_add_distrib, sum_coeff_smul_orbitClass]
  let c := Int.castRingHom (ZMod N)
  have hm : ∀ L : Subgroup K, c (mark L (classOf (realization f))) = c (mark L x) := fun L => by
    rw [hx', map_add, map_zsmul, smul_eq_mul, map_add, map_mul]
    simp [c]
  have hz : ∀ o : OrbitType G,
      c (mulIndMark K o.out (classOf (realization f))) = c (mulIndMark K o.out x) := fun o => by
    simp only [mulIndMark, map_prod, hm]
  have hdress := dressCongruences_ghostHom (classOf (MulInd K (realization f))) H
  simp only [ghostHom_apply, mark_classOf, ← mulIndMark_classOf] at hdress
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdress ⊢
  change c _ = 0 at hdress
  change c _ = 0
  rw [map_finsum c (Set.toFinite _)] at hdress ⊢
  rw [← hdress]
  exact finsum_congr fun w => (hz _).symm

variable (K) in
/-- **Multiplicative induction** `m^G_K : A(K) → A(G)` (tom Dieck IV (2.16)), the element with
marks `φ_H(m x) = Π_{KgH} φ_{K ∩ gHg⁻¹}(x)`. -/
def mulInd (x : BurnsideRing K) : BurnsideRing G :=
  (exists_ghostHom_eq_mulIndMark K x).choose

theorem ghostHom_mulInd (x : BurnsideRing K) (o : OrbitType G) :
    ghostHom (mulInd K x) o = mulIndMark K o.out x :=
  congrFun (exists_ghostHom_eq_mulIndMark K x).choose_spec o

/-- The marks of `m x`: `φ_H(m x) = Π_{KgH} φ_{K ∩ gHg⁻¹}(x)`. -/
theorem mark_mulInd (H : Subgroup G) (x : BurnsideRing K) :
    mark H (mulInd K x) = mulIndMark K H x := by
  obtain ⟨g, hg⟩ := OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk H)).symm
  rw [mark_eq_of_isConjugate ⟨g, hg⟩, ← ghostHom_apply, ghostHom_mulInd, ← hg, mulIndMark_conj]

/-- `m[X] = [Hom_K(G, X)]`. -/
theorem mulInd_classOf (X : Type*) [MulAction K X] [Finite X] :
    mulInd K (classOf X) = (classOf (MulInd K X) : BurnsideRing G) :=
  ghostHom_injective (funext fun o => by
    rw [ghostHom_mulInd, ghostHom_apply, mark_classOf, mulIndMark_classOf])

/-- `m(xy) = m(x) m(y)`. -/
theorem mulInd_mul (x y : BurnsideRing K) : mulInd K (x * y) = mulInd K x * mulInd K y :=
  ghostHom_injective (funext fun o => by
    rw [map_mul, Pi.mul_apply, ghostHom_mulInd, ghostHom_mulInd, ghostHom_mulInd, mulIndMark_mul])

/-- `m(1) = 1`. -/
theorem mulInd_one : mulInd K (1 : BurnsideRing K) = (1 : BurnsideRing G) :=
  ghostHom_injective (funext fun o => by
    rw [map_one, Pi.one_apply, ghostHom_mulInd, mulIndMark_one])

end BurnsideRing

end TopComb
