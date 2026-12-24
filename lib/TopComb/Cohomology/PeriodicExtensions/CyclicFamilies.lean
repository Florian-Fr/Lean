module

public import TopComb.Cohomology.PeriodicExtensions.BorelPairLocalization

/-!
# Restriction to the points with non-invertible isotropy groups in high degrees

Let `G = ℤ/m` and let `M` be a module over a commutative ring `K`. The family `𝔉` consists of the
subgroups `H` of `G` such that the multiplication by `|H|` is bijective on `M`, that is
`H̃^*(BH; M) = 0`; we assume that then `|H|` is a unit of `K`. This can always be arranged: for an
abelian group `M` take the centre of its endomorphism ring. Let `F ⊆ X` be the set of the points
whose isotropy group is not in `𝔉`. Under the hypotheses of the localization theorem and if
`Hⁱ(X, A; M) = 0` for `i > n`, the restriction `Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is injective for
`r > n`, and it is surjective for `r > n - 1` if the class `t` acts injectively on
`H_G^*(F, F ∩ A; M)` in the degrees from `r` on. See T. tom Dieck, *Transformation Groups*
(de Gruyter 1987), III.(4.9) and the conventions of III.4, pp. 197–199.

* `TopComb.PeriodicExtensions.nsmul_cyclicClass_eq_zero`: `|H| t = 0` over the orbit `G/H`;
* `TopComb.PeriodicExtensions.IsFiniteInvertibleType`: finite type for the family `𝔉`;
* `TopComb.PeriodicExtensions.singularIsotropy`: the set `F`;
* `TopComb.PeriodicExtensions.cyclic_restriction`: the restriction in high degrees;
* `TopComb.PeriodicExtensions.isUnit_natCast_center`: the choice of `K` for an abelian group.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti
open TopComb.PairLocalization (H R pull rel)
open TopComb.RelativeDouble (pair)
open TopComb.Volovikov.Periodicity (Cg)

namespace TopComb.PeriodicExtensions

variable (m : ℕ) [NeZero m] {X : Type} [TopologicalSpace X] [MulAction (Cg m) X]

/-! ### Torsion of the class `t` -/

section Torsion

variable (K : Type) [CommRing K]

/-- The class `t` is natural for equivariant maps. -/
theorem cohomologyMap_borelOf {Y : Type} [TopologicalSpace Y] [MulAction (Cg m) Y] (f : C(Y, X))
    (hf : ∀ (g : Cg m) y, f (g • y) = g • f y) :
    cohomologyMap (TopCat.ofHom (borelOf f hf)) 2 (cyclicClass m K X) = cyclicClass m K Y := by
  rw [cyclicClass, cyclicClass, classMap_classMap]
  exact congrArg (fun q ↦ cohomologyMap q 2 (cyclicGenerator m K))
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- The class `t` restricts to the class `t` of an invariant subset. -/
theorem cohomologyMap_borelInclusion (A : SubMulAction (Cg m) X) :
    cohomologyMap (TopCat.ofHom (borelInclusion A)) 2 (cyclicClass m K X) = cyclicClass m K A :=
  cohomologyMap_borelOf m K _ _

/-- The character `gH ↦ g^{|H|}` of the orbit `G/H` with values in the circle. -/
def orbitCharacter (H : Subgroup (Cg m)) : C(Cg m ⧸ H, Circle) where
  toFun := Quotient.lift (fun g : Cg m ↦ rotHom m g ^ Nat.card H) fun a b h ↦ by
    have hab : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.1 h
    have h' : (a⁻¹ * b) ^ Nat.card H = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := (⟨a⁻¹ * b, hab⟩ : H)))
    have h₁ := congrArg (rotHom m) h'
    rw [map_pow, map_mul, map_inv, map_one, mul_pow, inv_pow, inv_mul_eq_one] at h₁
    exact h₁
  continuous_toFun := (continuous_of_discreteTopology).quotient_lift _

/-- The character of an orbit is equivariant along the power map. -/
theorem orbitCharacter_smul (H : Subgroup (Cg m)) (g : Cg m) (z : Cg m ⧸ H) :
    orbitCharacter m H (g • z) = rotHom m g ^ Nat.card H * orbitCharacter m H z :=
  Quotient.inductionOn z fun z ↦ (congrArg (· ^ Nat.card H) (map_mul (rotHom m) g z)).trans
    (mul_pow _ _ _)

variable [ContinuousConstSMul (Cg m) X]

/-- **Torsion over an orbit**: if there is an equivariant map `X → G/H`, then `|H| t = 0` in
`H²(X_G; K)`. -/
theorem nsmul_cyclicClass_eq_zero {H : Subgroup (Cg m)}
    (f : EquivariantMap (Cg m) X (Cg m ⧸ H)) : Nat.card H • cyclicClass m K X = 0 := by
  let h := Nat.card H
  let φ : C(X, Circle) := (orbitCharacter m H).comp ⟨f, f.continuous_toFun⟩
  have hφ (g : Cg m) (x : X) : φ (g • x) = rotHom m g ^ h * φ x :=
    (congrArg (orbitCharacter m H) (f.map_smul' g x)).trans (orbitCharacter_smul m H g (f x))
  let ψ : C(RotationCircle.Orbit m X, Circle) :=
    { toFun := Quotient.lift (fun w : X × RotationCircle m ↦
        φ w.1 * ((show Circle from w.2) ^ h)⁻¹) (by
        rintro _ w ⟨g, rfl⟩
        change φ (g • w.1) * ((rotHom m g * (show Circle from w.2)) ^ h)⁻¹ = _
        rw [hφ, mul_pow, mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul])
      continuous_toFun := by
        refine Continuous.quotient_lift ?_ _
        exact (φ.continuous.comp continuous_fst).mul
          (((continuous_snd : Continuous fun w : X × Circle ↦ w.2).pow h).inv) }
  have hψ (c : Circle) (y : RotationCircle.Orbit m X) : ψ (c • y) = c ^ h * ψ y := by
    obtain ⟨x, z, rfl⟩ := orbitMk_surjective y
    change φ x * ((c⁻¹ * z) ^ h)⁻¹ = c ^ h * (φ x * (z ^ h)⁻¹)
    rw [mul_pow, inv_pow, mul_inv, inv_inv, mul_left_comm]
  have h₀ := CircleBorel.nsmul_baseChern_eq_zero K h ψ hψ
  have h₁ := congrArg (cohomologyMap (TopCat.ofHom (inductionMap m X)) 2) h₀
  rw [map_nsmul, map_zero, cohomologyMap_inductionMap] at h₁
  exact h₁

end Torsion

/-! ### The family of a coefficient module -/

section Family

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K)

/-- The multiplication by the order of `H` is bijective on `M`. For a cyclic group this means
`H̃^*(BH; M) = 0`. -/
def IsInvertibleOn (H : Subgroup (Cg m)) : Prop :=
  Function.Bijective fun x : M ↦ Nat.card H • x

/-- **Finite type for the family** `𝔉` (T. tom Dieck, *Transformation Groups*, III.(3.2)): the
space is covered by finitely many open invariant sets with equivariant maps to orbits `G/H`, where
the order of `H` is invertible on `M`. -/
def IsFiniteInvertibleType (Y : Type) [TopologicalSpace Y] [MulAction (Cg m) Y] : Prop :=
  ∃ (r : ℕ) (U : Fin r → SubMulAction (Cg m) Y) (H : Fin r → Subgroup (Cg m)),
    (∀ j, IsOpen (U j : Set Y)) ∧ (∀ y : Y, ∃ j, y ∈ U j) ∧ (∀ j, IsInvertibleOn m M (H j)) ∧
      ∀ j, Nonempty (EquivariantMap (Cg m) (U j) (Cg m ⧸ H j))

variable (X) in
/-- **The set** `F` of the points whose isotropy group has an order that is not invertible on `M`
(the complement of the part `X(𝔉)` for the family `𝔉` of III.4, p. 197). -/
def singularIsotropy : SubMulAction (Cg m) X where
  carrier := {x | ¬ IsInvertibleOn m M (stabilizer (Cg m) x)}
  smul_mem' g x hx := by
    change ¬ IsInvertibleOn m M (stabilizer (Cg m) (g • x))
    have h : stabilizer (Cg m) (g • x) = stabilizer (Cg m) x := by
      ext a
      rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_smul, mul_comm, ← smul_smul,
        smul_left_cancel_iff]
    rw [h]
    exact hx

omit [NeZero m] [TopologicalSpace X] in
/-- If the order of `H` is invertible on `M`, so are the orders of the subgroups of `H`. -/
theorem IsInvertibleOn.mono {H H' : Subgroup (Cg m)} (h : IsInvertibleOn m M H') (hH : H ≤ H') :
    IsInvertibleOn m M H := by
  obtain ⟨c, hc⟩ := Subgroup.card_dvd_of_le hH
  have he : (fun x : M ↦ Nat.card H' • x) = fun x ↦ Nat.card H • c • x :=
    funext fun x ↦ by rw [hc, mul_smul]
  have he' : (fun x : M ↦ Nat.card H' • x) = fun x ↦ c • Nat.card H • x :=
    funext fun x ↦ by rw [hc, mul_comm, mul_smul]
  rw [IsInvertibleOn] at h
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · rw [he'] at h
    exact h.1 (congrArg (c • ·) hxy)
  · rw [he] at h
    obtain ⟨x, hx⟩ := h.2 y
    exact ⟨c • x, hx⟩

/-- The set `F` is closed in a Hausdorff space. -/
theorem isClosed_singularIsotropy [T2Space X] [ContinuousConstSMul (Cg m) X] :
    IsClosed (singularIsotropy m X M : Set X) := by
  have h : (singularIsotropy m X M : Set X) =
      ⋃ H : {H : Subgroup (Cg m) // ¬ IsInvertibleOn m M H}, ⋂ g : H.1, {x : X | g.1 • x = x} := by
    ext x
    simp only [mem_iUnion, mem_iInter]
    refine ⟨fun hx ↦ ⟨⟨_, hx⟩, fun g ↦ g.2⟩, fun ⟨H, hH⟩ hx ↦ H.2 (hx.mono m M fun g hg ↦ ?_)⟩
    exact hH ⟨g, hg⟩
  rw [h]
  exact isClosed_iUnion_of_finite fun H ↦ isClosed_iInter fun g ↦
    isClosed_eq (continuous_const_smul g.1) continuous_id

variable [ContinuousConstSMul (Cg m) X]
  (hK : ∀ H : Subgroup (Cg m), IsInvertibleOn m M H → IsUnit (Nat.card H : K))

include hK

/-- On a space of finite type for the family `𝔉` a power of the class `t` vanishes. -/
theorem exists_classPower_eq_zero (hX : IsFiniteInvertibleType m M X) :
    ∃ r, classPower (TopCat.of (BorelQuotient (Cg m) X)) (cyclicClass m K X) r = 0 := by
  obtain ⟨r, U, H, hU, hcov, hH, hf⟩ := hX
  refine ⟨r, Volovikov.cupProd_eq_zero_of_iUnion_eq_univ _ (fun j ↦ range (borelInclusion (U j)))
    (fun j ↦ (isOpenEmbedding_borelInclusion _ (hU j)).isOpen_range)
    (eq_univ_of_forall fun z ↦ ?_) fun j ↦ ?_⟩
  · induction z using Quotient.inductionOn with | _ z
    obtain ⟨j, hj⟩ := hcov z.2
    exact mem_iUnion.2 ⟨j, Quotient.mk _ (z.1, ⟨z.2, hj⟩), rfl⟩
  · refine singularCohomologyMap_subtypeVal_range_eq_zero (ModuleCat.of K K)
      (isOpenEmbedding_borelInclusion _ (hU j)) _ ?_
    refine (cohomologyMap_borelInclusion m K (U j)).trans ?_
    have h := nsmul_cyclicClass_eq_zero m K (hf j).some
    rw [← Nat.cast_smul_eq_nsmul K] at h
    exact (hK _ (hH j)).smul_eq_zero.1 h

variable {M} (A : SubMulAction (Cg m) X) {n : ℕ}
  (hX : ∀ i, n < i → Subsingleton (R M (pair (A : Set X)) i))
  {F : SubMulAction (Cg m) X} (hF : IsClosed (F : Set X)) (htaut : IsBorelTautSubset M F)
  (htaut' : IsBorelTautSubset M (restrictPart A F))
  (hfin : IsFiniteInvertibleType m M (subMulActionCompl F))

include hX hF htaut htaut' hfin

/-- **Restriction in high degrees** (T. tom Dieck, *Transformation Groups*, III.(4.9)), for `G =
ℤ/m`, a pair `(X, A)` and coefficients in `M`. Let `F` be closed and taut in `X`, let `F ∩ A` be
taut in `A`, let `X ∖ F` be of finite type for the family `𝔉`, and let `Hⁱ(X, A; M) = 0` for
`i > n`. Then `Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is injective for `r > n`, and it is surjective for
`r > n - 1` if `t` acts injectively on `H_G^k(F, F ∩ A; M)` for `k ≥ r`. -/
theorem cyclic_restriction (r : ℕ) :
    (n < r → Function.Injective (pairRestrict M F A r)) ∧
      (n < r + 1 → (∀ k, r ≤ k → Function.Injective (cyclicMul m M (restrictPart F A) k)) →
        Function.Surjective (pairRestrict M F A r)) := by
  obtain ⟨s, hs⟩ := exists_classPower_eq_zero m M hK hfin
  rw [← cohomologyMap_borelInclusion] at hs
  have h := pairLocalIso (A := A) hF htaut htaut' hs
  rw [cohomologyMap_borelInclusion] at h
  have hc (k : ℕ) (x : R M (pair (borelPart A)) k) :
      pairRestrict M F A (k + 2) (cyclicMul m M A k x) =
        cyclicMul m M (restrictPart F A) k (pairRestrict M F A k x) := by
    have h' := rel_relCup M (borelInclusion F) (mapsTo_borelInclusion F A) (cyclicClass m K X) k
      (k + 2) (add_comm 2 k) x
    rw [cohomologyMap_borelInclusion] at h'
    exact h'
  have h' := localIso_high_degree (f := fun k ↦ pairRestrict M F A k) hc h r
  exact ⟨fun hr ↦ h'.1 fun k hk ↦ ((cyclic_high_degree m M A hX k).1 (by omega)).1,
    fun hr hF' ↦ h'.2 (fun k hk ↦ (cyclic_high_degree m M A hX k).2 (by omega)) hF'⟩

/-- **Restriction in high degrees** with the bound for `F`: if in addition
`Hⁱ(F, F ∩ A; M) = 0` for `i > n`, then `Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is bijective for
`r > n`. -/
theorem cyclic_restriction_of_vanishing
    (hF' : ∀ i, n < i → Subsingleton (R M (pair (restrictPart F A : Set F)) i)) (r : ℕ)
    (hr : n < r) : Function.Bijective (pairRestrict M F A r) :=
  have h := cyclic_restriction m hK A hX hF htaut htaut' hfin r
  ⟨h.1 hr, h.2 (by omega) fun k hk ↦
    ((cyclic_high_degree m M (restrictPart F A) hF' k).1 (by omega)).1⟩

end Family

/-- **The choice of the ring** for an abelian group `M`: if the multiplication by `n` is bijective
on `M`, then `n` is a unit in the centre of the endomorphism ring of `M`. -/
theorem isUnit_natCast_center (M : Type) [AddCommGroup M] (n : ℕ)
    (h : Function.Bijective fun x : M ↦ n • x) :
    IsUnit (n : Subring.center (AddMonoid.End M)) := by
  let e : M ≃+ M := AddEquiv.ofBijective (nsmulAddMonoidHom n) h
  let g : AddMonoid.End M := e.symm.toAddMonoidHom
  have hg (x : M) : n • g x = x := e.apply_symm_apply x
  have hc : g ∈ Subring.center (AddMonoid.End M) := Subring.mem_center_iff.2 fun f ↦
    AddMonoidHom.ext fun x ↦ h.1 (by
      change n • f (g x) = n • g (f x)
      rw [← map_nsmul, hg, hg])
  refine IsUnit.of_mul_eq_one ⟨g, hc⟩ (Subtype.ext (AddMonoidHom.ext fun x ↦ ?_))
  change ((n : Subring.center (AddMonoid.End M)) : AddMonoid.End M) (g x) = x
  rw [Subring.coe_natCast, AddMonoid.End.natCast_apply, hg]

end TopComb.PeriodicExtensions
