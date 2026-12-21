module

public import TopComb.Cech.TorusCircleQuotient
public import TopComb.Cech.CircleSphereOrbit
public import TopComb.Cech.FiniteDisjointUnion
public import TopComb.Cech.FloydTorus

/-!
# Borel's formula

Bredon, *Introduction to Compact Transformation Groups*, Theorem III.10.12 (pp. 164–165): let
`Tᵏ` act on a `Tᵏ`-finitistic rational Čech cohomology `n`-sphere `Z` with finitely many orbit
types and no stationary points, and for each subtorus `H` of dimension `k − 1` let `Z^H` be a
rational cohomology `r(H)`-sphere (`r(H) = −1` for `Z^H = ∅`). Then `n + 1 = ∑_H (r(H) + 1)`.

Here `Tᵏ = Fin k → Circle`, and the subtori of dimension `k − 1` are the kernels of the characters
`torusChar a` with primitive weights `a` (`TopComb.Cech.codimOneSubtori`). The proof follows the
book: a circle subgroup `S` without stationary points
(`TopComb.Cech.exists_torusCircle_fixedPoints_eq_empty`), the ranks of `Ȟ(Z/S; ℚ)` and
`Ȟ(Z^H/S; ℚ)` from the Smith–Gysin sequence (`TopComb.Cech.odd_and_rankENat_orbit_of_sphere_range`),
the decomposition of `(Z/S)^{Tᵏ}` into the disjoint closed sets `Z^H/S`
(`TopComb.Cech.fixedPoints_torus_quotient_eq_iUnion`), and Corollary III.10.11 for `Tᵏ` acting on
`Z/S` (`TopComb.Cech.torus_fixed_odd`).

* `TopComb.Cech.exists_sum_mul_eq_gcd`: Bézout's identity for finitely many integers.
* `TopComb.Cech.range_torusRetraction`: for a primitive `a`, the kernel of `torusChar a` is the
  image of a continuous endomorphism of `Tᵏ`, `t ↦ t · (χ_a t)^{-x}` with `a · x = 1`.
* `TopComb.Cech.fixed_range_isRatCohomologySphere`,
  `TopComb.Cech.fixedPoints_codimOneSubtori_isRatCohomologySphere`: Corollary III.10.10 for the
  image of a torus, hence for the subtori `H` of dimension `k − 1`: `Z^H` is empty with `n` odd,
  or a rational cohomology `r`-sphere with `r ≤ n` and `n − r` even.
* `TopComb.Cech.stabilizer_orbitMk`, `TopComb.Cech.quotientSupHomeomorph`,
  `TopComb.Cech.torusFinitistic_quotient`: `Tᵏ` acting on `Z/S` has finitely many isotropy groups
  `G_z S`, and `Z/S` is `Tᵏ`-finitistic, `(Z/S)/K ≅ Z/(S K)`.
* `TopComb.Cech.borel_formula`: Theorem III.10.12, with `r(H)` odd for every `H` with
  `Z^H ≠ ∅`.
-/

@[expose] public section

noncomputable section

open Set MulAction Topology CategoryTheory

universe u

namespace TopComb.Cech

open scoped QuotientAction

variable {k : ℕ}

section Bezout

/-- **Bézout's identity for finitely many integers**: `gcd_{j ∈ s} a_j = ∑_{j ∈ s} a_j x_j` for
some integers `x_j`. -/
theorem exists_sum_mul_eq_gcd {ι : Type*} [DecidableEq ι] (a : ι → ℤ) (s : Finset ι) :
    ∃ x : ι → ℤ, ∑ j ∈ s, a j * x j = s.gcd a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨A, B, hAB⟩ : ∃ A B : ℤ, GCDMonoid.gcd (a i) (s.gcd a) = a i * A + s.gcd a * B :=
      ⟨_, _, by rw [← Int.coe_gcd, Int.gcd_eq_gcd_ab]⟩
    refine ⟨fun j => if j = i then A else x j * B, ?_⟩
    rw [Finset.sum_insert hi, Finset.gcd_insert, hAB, ← hx, Finset.sum_mul]
    simp only [↓reduceIte]
    refine congrArg (a i * A + ·) (Finset.sum_congr rfl fun j hj => ?_)
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp only [hji, ↓reduceIte, mul_assoc]

/-- **The retraction of `Tᵏ` onto the kernel of a character**: `t ↦ t · (χ_a t)^{-x}`, where `x`
is a weight with `∑ x_j a_j = 1`. -/
def torusRetraction (a x : Fin k → ℤ) : (Fin k → Circle) →* (Fin k → Circle) :=
  MonoidHom.id _ * ((torusCircle x).comp (torusChar a))⁻¹

/-- `torusRetraction a x t = t · (χ_a t)^{-x}`. -/
theorem torusRetraction_apply (a x : Fin k → ℤ) (t : Fin k → Circle) :
    torusRetraction a x t = t * (torusCircle x (torusChar a t))⁻¹ :=
  rfl

/-- The retraction `torusRetraction a x` is continuous. -/
theorem continuous_torusRetraction (a x : Fin k → ℤ) : Continuous (torusRetraction a x) :=
  continuous_id.mul ((continuous_torusCircle x).comp (continuous_torusChar a)).inv

/-- **The kernel of a character with primitive weights is the image of a torus**: for
`∑ x_j a_j = 1`, the image of `torusRetraction a x` is the kernel of `torusChar a`. -/
theorem range_torusRetraction {a x : Fin k → ℤ} (h : ∑ j, x j * a j = 1) :
    (torusRetraction a x).range = (torusChar a).ker := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    rw [MonoidHom.mem_ker, torusRetraction_apply, map_mul, map_inv, torusChar_torusCircle, h,
      zpow_one, mul_inv_cancel]
  · intro ht
    refine MonoidHom.mem_range.2 ⟨t, ?_⟩
    rw [torusRetraction_apply, MonoidHom.mem_ker.1 ht, map_one, inv_one, mul_one]

end Bezout

section Image

variable {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [iT : MulAction (Fin k → Circle) Y]
  (ρ : (Fin k → Circle) →* G) (hρ : ∀ (t : Fin k → Circle) (y : Y), ρ t • y = t • y)

omit [TopologicalSpace G] [T2Space G] [TopologicalSpace Y] in
include hρ in
/-- For actions related by `ρ : Tᵏ → G` (`ρ t • y = t • y`), the orbits of a subgroup `S` of `Tᵏ`
are those of `ρ(S)`. -/
theorem orbitRel_map_iff (S : Subgroup (Fin k → Circle)) (x y : Y) :
    orbitRel S Y x y ↔ orbitRel (S.map ρ) Y x y := by
  rw [orbitRel_apply, orbitRel_apply, mem_orbit_iff, mem_orbit_iff]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨⟨ρ s, Subgroup.mem_map_of_mem ρ s.2⟩, hρ s y⟩
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.1 hg
    exact ⟨⟨s, hs⟩, (hρ s y).symm⟩

/-- **Orbit spaces along `ρ : Tᵏ → G`**: for actions related by `ρ` (`ρ t • y = t • y`), the orbit
space of a subgroup `S` of `Tᵏ` is homeomorphic to that of `ρ(S)`; both are quotients of `Y` by the
same relation. -/
def orbitRelQuotientHomeomorphMap (S : Subgroup (Fin k → Circle)) :
    orbitRel.Quotient S Y ≃ₜ orbitRel.Quotient (S.map ρ) Y where
  toEquiv := Quotient.congr (Equiv.refl Y) (orbitRel_map_iff ρ hρ S)
  continuous_toFun := continuous_coinduced_dom.2 continuous_quotient_mk'
  continuous_invFun := continuous_coinduced_dom.2 continuous_quotient_mk'

variable [T2Space Y] [ParacompactSpace Y] [ContinuousSMul G Y]

include hρ in
/-- **Corollary III.10.10 for the image of a torus** (Bredon, *Introduction to Compact
Transformation Groups*, Corollary III.10.10, p. 164): let `G` act continuously with finitely many
isotropy groups on a paracompact Hausdorff rational Čech cohomology `n`-sphere `Y` whose orbit
spaces under the closed connected subgroups of `G` are finitistic, and let `ρ : Tᵏ → G` be a
continuous homomorphism. Then the fixed set of `ρ(Tᵏ)` is either empty with `n` odd, or a rational
Čech cohomology `r`-sphere with `r ≤ n` and `n − r` even. -/
theorem fixed_range_isRatCohomologySphere (hρc : Continuous ρ)
    (hX : ∀ S : Subgroup G, IsClosed (S : Set G) → IsConnected (S : Set G) →
      Finitistic (orbitRel.Quotient S Y))
    (hfin : (range fun y : Y => stabilizer G y).Finite) {n : ℕ}
    (hS : IsRatCohomologySphere Y n) :
    (IsEmpty (fixedPoints ρ.range Y) ∧ Odd n) ∨
      ∃ r ≤ n, IsRatCohomologySphere (fixedPoints ρ.range Y) r ∧ Even (n - r) := by
  have : ContinuousSMul (Fin k → Circle) Y := ⟨by
    have h : (fun p : (Fin k → Circle) × Y => p.1 • p.2) = fun p => ρ p.1 • p.2 :=
      funext fun p => (hρ p.1 p.2).symm
    rw [h]
    exact continuous_smul.comp ((hρc.comp continuous_fst).prodMk continuous_snd)⟩
  have hT : TorusFinitistic k Y := fun S hSc hSconn => by
    have hcpt : IsCompact (S.map ρ : Set G) := by
      rw [Subgroup.coe_map]
      exact hSc.isCompact.image hρc
    have hconn : IsConnected (S.map ρ : Set G) := by
      rw [Subgroup.coe_map]
      exact hSconn.image _ hρc.continuousOn
    exact (hX _ hcpt.isClosed hconn).of_homeomorph (orbitRelQuotientHomeomorphMap ρ hρ S).symm
  have hfin' : (range fun y : Y => stabilizer (Fin k → Circle) y).Finite := by
    refine (hfin.image (Subgroup.comap ρ)).subset ?_
    rintro _ ⟨y, rfl⟩
    refine ⟨stabilizer G y, ⟨y, rfl⟩, Subgroup.ext fun t => ?_⟩
    rw [Subgroup.mem_comap, mem_stabilizer_iff, mem_stabilizer_iff, hρ]
  have hfix : fixedPoints (Fin k → Circle) Y = fixedPoints ρ.range Y := by
    ext y
    constructor
    · intro h g
      obtain ⟨t, ht⟩ := MonoidHom.mem_range.1 g.2
      change (g : G) • y = y
      rw [← ht, hρ]
      exact h t
    · intro h t
      rw [← hρ]
      exact h ⟨ρ t, MonoidHom.mem_range.2 ⟨t, rfl⟩⟩
  let e := Homeomorph.setCongr hfix
  rcases torus_fixed_isRatCohomologySphere hT hfin' hS with ⟨he, hn⟩ | ⟨r, hr, hS', hn⟩
  · exact Or.inl ⟨e.symm.toEquiv.isEmpty, hn⟩
  · exact Or.inr ⟨r, hr, hS'.of_homeomorph e, hn⟩

end Image

section Codimension

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z]
  [MulAction (Fin k → Circle) Z] [ContinuousSMul (Fin k → Circle) Z]

/-- **The fixed sets of the subtori of dimension `k − 1` are rational spheres** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem III.10.12, p. 164, by Corollary
III.10.10): let `Tᵏ` act on a `Tᵏ`-finitistic rational Čech cohomology `n`-sphere `Z` with
finitely many orbit types. For a subtorus `H` of dimension `k − 1` (the kernel of a character with
primitive weights), `Z^H` is either empty with `n` odd, or a rational Čech cohomology `r`-sphere
with `r ≤ n` and `n − r` even. -/
theorem fixedPoints_codimOneSubtori_isRatCohomologySphere (hX : TorusFinitistic k Z)
    (hfin : (range fun z : Z => stabilizer (Fin k → Circle) z).Finite) {n : ℕ}
    (hS : IsRatCohomologySphere Z n) {H : Subgroup (Fin k → Circle)}
    (hH : H ∈ codimOneSubtori k) :
    (IsEmpty (fixedPoints H Z) ∧ Odd n) ∨
      ∃ r ≤ n, IsRatCohomologySphere (fixedPoints H Z) r ∧ Even (n - r) := by
  classical
  obtain ⟨a, ha, rfl⟩ := hH
  obtain ⟨x, hx⟩ := exists_sum_mul_eq_gcd a Finset.univ
  rw [ha] at hx
  have hrange := range_torusRetraction (a := a) (x := x) (by
    rw [← hx]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _)
  rw [← hrange]
  exact fixed_range_isRatCohomologySphere (iT := MulAction.compHom Z (torusRetraction a x))
    (torusRetraction a x) (fun _ _ => rfl) (continuous_torusRetraction a x) hX hfin hS

end Codimension

section Quotient

variable {G : Type*} [CommGroup G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- **The isotropy groups of `G` on `X/H`**: `G_{Hx} = G_x H`. -/
theorem stabilizer_orbitMk (H : Subgroup G) (x : X) :
    stabilizer G (orbitMk H X x) = stabilizer G x ⊔ H := by
  ext g
  rw [mem_stabilizer_iff, smul_orbitMk_eq, orbitMk_eq_orbitMk_iff, Subgroup.mem_sup]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨(h : G)⁻¹ * g, ?_, h, h.2, by rw [mul_comm, mul_inv_cancel_left]⟩
    rw [mem_stabilizer_iff, mul_smul, ← hh, Subgroup.smul_def, inv_smul_smul]
  · rintro ⟨y, hy, z, hz, rfl⟩
    refine ⟨⟨z, hz⟩, ?_⟩
    rw [Subgroup.mk_smul, mul_comm, mul_smul, mem_stabilizer_iff.1 hy]

/-- **Finitely many isotropy groups on `X/H`** if there are finitely many on `X`. -/
theorem finite_range_stabilizer_quotient (H : Subgroup G)
    (hfin : (range fun x : X => stabilizer G x).Finite) :
    (range fun ξ : orbitRel.Quotient H X => stabilizer G ξ).Finite := by
  refine (hfin.image (· ⊔ H)).subset ?_
  rintro _ ⟨ξ, rfl⟩
  obtain ⟨x, rfl⟩ : ∃ x, orbitMk H X x = ξ := ⟨ξ.out, Quotient.out_eq ξ⟩
  exact ⟨_, ⟨x, rfl⟩, (stabilizer_orbitMk H x).symm⟩

/-- The map `X/H → X/(H K)`. -/
def orbitSupMap (H K : Subgroup G) : orbitRel.Quotient H X → orbitRel.Quotient ↥(H ⊔ K) X :=
  Quotient.lift (orbitMk ↥(H ⊔ K) X) fun x y h => by
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
    rw [← hg]
    exact orbitMk_smul (⟨g, (le_sup_left : H ≤ H ⊔ K) g.2⟩ : ↥(H ⊔ K)) y

/-- `X/H → X/(H K)` is invariant under `K`. -/
theorem orbitSupMap_smul (H K : Subgroup G) (g : K) (ξ : orbitRel.Quotient H X) :
    orbitSupMap H K ((g : G) • ξ) = orbitSupMap H K ξ := by
  obtain ⟨x, rfl⟩ : ∃ x, orbitMk H X x = ξ := ⟨ξ.out, Quotient.out_eq ξ⟩
  exact orbitMk_smul (⟨g, (le_sup_right : K ≤ H ⊔ K) g.2⟩ : ↥(H ⊔ K)) x

/-- **`(X/H)/K ≅ X/(H K)`** for subgroups `H`, `K` of a commutative group `G`. -/
def quotientSupHomeomorph (H K : Subgroup G) :
    orbitRel.Quotient K (orbitRel.Quotient H X) ≃ₜ orbitRel.Quotient ↥(H ⊔ K) X where
  toFun := Quotient.lift (orbitSupMap H K) fun ξ η h => by
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
    rw [← hg]
    exact orbitSupMap_smul H K g η
  invFun := Quotient.lift (fun x => orbitMk K (orbitRel.Quotient H X) (orbitMk H X x))
    fun x y h => by
      obtain ⟨⟨g, hg⟩, hgy⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
      obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.1 hg
      have hx : x = b • a • y := by
        rw [smul_smul, mul_comm]
        exact hgy.symm
      rw [hx, ← smul_orbitMk_eq,
        show orbitMk H X (a • y) = orbitMk H X y from orbitMk_smul (⟨a, ha⟩ : H) y]
      exact orbitMk_smul (⟨b, hb⟩ : K) (orbitMk H X y)
  left_inv ξ := by
    induction ξ using Quotient.inductionOn' with | h η => ?_
    induction η using Quotient.inductionOn' with | h x => rfl
  right_inv ξ := by
    induction ξ using Quotient.inductionOn' with | h x => rfl
  continuous_toFun := ((orbitMk ↥(H ⊔ K) X).continuous.quotient_lift _).quotient_lift _
  continuous_invFun := ((orbitMk K (orbitRel.Quotient H X)).continuous.comp
    (orbitMk H X).continuous).quotient_lift _

end Quotient

section Counting

/-- `#{j < N : j even, j < r} = ⌊(min N r + 1)/2⌋`. -/
theorem sum_range_ite_even_lt (r N : ℕ) :
    ∑ j ∈ Finset.range N, (if Even j ∧ j < r then 1 else 0) = (min N r + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h
    · obtain ⟨⟨m, hm⟩, hNr⟩ := h
      omega
    · by_cases hNr : N < r
      · have hodd : Odd N := Nat.not_even_iff_odd.1 fun he => h ⟨he, hNr⟩
        obtain ⟨m, hm⟩ := hodd
        omega
      · omega

/-- A sum in `ℕ∞` of natural numbers vanishing from `N` on is the finite sum up to `N`. -/
theorem tsum_natCast_eq_sum_range {f : ℕ → ℕ} {N : ℕ} (hf : ∀ j, N ≤ j → f j = 0) :
    ∑' j, (f j : ℕ∞) = ((∑ j ∈ Finset.range N, f j : ℕ) : ℕ∞) := by
  rw [Nat.cast_sum]
  exact tsum_eq_sum fun j hj => by
    rw [hf j (not_lt.1 fun h => hj (Finset.mem_range.2 h)), Nat.cast_zero]

end Counting

section Formula

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] [MulAction (Fin k → Circle) Z]
  [ContinuousSMul (Fin k → Circle) Z] (c : Fin k → ℤ)

/-- **Circle subgroups are connected.** -/
theorem isConnected_range_torusCircle :
    IsConnected ((torusCircle c).range : Set (Fin k → Circle)) := by
  rw [MonoidHom.coe_range]
  exact isConnected_range (continuous_torusCircle c)

/-- **`S K` is a subtorus** for the circle subgroup `S = torusCircle c` and a subtorus `K`: it is
closed and connected, the image of `S × K` under the multiplication. -/
theorem isClosed_isConnected_sup_torusCircle {K : Subgroup (Fin k → Circle)}
    (hK : IsClosed (K : Set (Fin k → Circle))) (hKc : IsConnected (K : Set (Fin k → Circle))) :
    IsClosed (((torusCircle c).range ⊔ K : Subgroup (Fin k → Circle)) : Set (Fin k → Circle)) ∧
      IsConnected
        (((torusCircle c).range ⊔ K : Subgroup (Fin k → Circle)) : Set (Fin k → Circle)) := by
  rw [Subgroup.mul_normal]
  refine ⟨((isCompact_range_torusCircle c).mul hK.isCompact).isClosed, ?_⟩
  rw [← Set.image2_mul, ← Set.image_prod]
  exact ((isConnected_range_torusCircle c).prod hKc).image _ continuous_mul.continuousOn

omit [T2Space Z] [ContinuousSMul (Fin k → Circle) Z] in
/-- **`Z/S` is `Tᵏ`-finitistic** if `Z` is, for the circle subgroup `S = torusCircle c`:
`(Z/S)/K ≅ Z/(S K)` and `S K` is a subtorus. -/
theorem torusFinitistic_quotient (hX : TorusFinitistic k Z) :
    TorusFinitistic k (orbitRel.Quotient (torusCircle c).range Z) := fun K hK hKc => by
  obtain ⟨h₁, h₂⟩ := isClosed_isConnected_sup_torusCircle c hK hKc
  exact (hX _ h₁ h₂).of_homeomorph (quotientSupHomeomorph _ K).symm

variable [ParacompactSpace Z]

/-- **The orbit space `Z^H/S`** (Bredon, *Introduction to Compact Transformation Groups*, proof of
Theorem III.10.12, p. 165): let `Tᵏ` act on `Z` with finitely many isotropy groups, let the circle
subgroup `S = torusCircle c` have no fixed points and finitistic orbit space `Z/S`, and let `Z^H` be
a rational Čech cohomology `r`-sphere. Then `r` is odd and `rk Ȟⁱ(Z^H/S; ℚ)` is `1` for
`i = 0, 2, …, r − 1` and `0` otherwise. -/
theorem odd_and_rankENat_orbit_fixedPoints (hc : fixedPoints (torusCircle c).range Z = ∅)
    (hfin : (range fun z : Z => stabilizer (Fin k → Circle) z).Finite)
    (hB : Finitistic (orbitRel.Quotient (torusCircle c).range Z)) (H : Subgroup (Fin k → Circle))
    {r : ℕ} (hS : IsRatCohomologySphere (fixedPoints H Z) r) :
    Odd r ∧ ∀ i, rankENat ℚ (cohomology PUnit.{1}
      (orbitRel.Quotient (torusCircle c).range (fixedPoints H Z)) ∅
        (Smith.fieldCoeff.{0, u} ℚ) i) = ((if Even i ∧ i < r then 1 else 0 : ℕ) : ℕ∞) := by
  have : ParacompactSpace (fixedPoints H Z) :=
    (isClosed_fixedPoints_subgroup H).isClosedEmbedding_subtypeVal.paracompactSpace
  refine odd_and_rankENat_orbit_of_sphere_range (G := Fin k → Circle) (torusCircle c)
    (continuous_torusCircle c) ?_ ?_ ?_ hS
  · refine hfin.subset ?_
    rintro _ ⟨y, rfl⟩
    refine ⟨y.1, Subgroup.ext fun t => ?_⟩
    rw [mem_stabilizer_iff, mem_stabilizer_iff, Subtype.ext_iff]
    rfl
  · exact (hB.subtype_of_isClosed (isClosed_image_fixedPoints c H)).of_homeomorph
      (fixedPointsOrbitHomeomorph c H).symm
  · refine eq_empty_of_forall_notMem fun y hy => ?_
    have h : y.1 ∈ fixedPoints (torusCircle c).range Z := fun s => congrArg Subtype.val (hy s)
    rw [hc] at h
    exact h

/-- **The ranks of `(Z/S)^{Tᵏ}`** (Bredon, *Introduction to Compact Transformation Groups*, proof
of Theorem III.10.12, p. 165): if the circle subgroup `S = torusCircle c` has no fixed points and
the finite set `𝓗` consists of the subtori `H` of dimension `k − 1` with `Z^H ≠ ∅`, then
`rk Ȟʲ((Z/S)^{Tᵏ}; ℚ) = ∑_{H ∈ 𝓗} rk Ȟʲ(Z^H/S; ℚ)`. -/
theorem rankENat_fixedPoints_torus_quotient (hc : fixedPoints (torusCircle c).range Z = ∅)
    (𝓗 : Finset (Subgroup (Fin k → Circle)))
    (h𝓗 : ∀ H, H ∈ 𝓗 ↔ H ∈ codimOneSubtori k ∧ (fixedPoints H Z).Nonempty) (j : ℕ) :
    rankENat ℚ (cohomology PUnit.{1}
      (fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z))
        (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, u} ℚ) j) =
      ∑ H ∈ 𝓗, rankENat ℚ (cohomology PUnit.{1}
        (orbitRel.Quotient (torusCircle c).range (fixedPoints H Z)) ∅
          (Smith.fieldCoeff.{0, u} ℚ) j) := by
  have hU : fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z) =
      ⋃ H ∈ 𝓗, orbitMk (torusCircle c).range Z '' fixedPoints H Z := by
    rw [fixedPoints_torus_quotient_eq_iUnion c hc]
    ext ξ
    simp only [mem_iUnion₂]
    constructor
    · rintro ⟨H, hH, hξ⟩
      exact ⟨H, (h𝓗 H).2 ⟨hH, (Set.Nonempty.of_image ⟨ξ, hξ⟩)⟩, hξ⟩
    · rintro ⟨H, hH, hξ⟩
      exact ⟨H, ((h𝓗 H).1 hH).1, hξ⟩
  have : T2Space (orbitRel.Quotient (torusCircle c).range Z) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient (torusCircle c).range Z) :=
    paracompactSpace_orbitRel_quotient
  have hYc : IsClosed (fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z)) :=
    hU ▸ isClosed_biUnion_finset fun H _ => isClosed_image_fixedPoints c H
  have : ParacompactSpace
      (fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z)) :=
    hYc.isClosedEmbedding_subtypeVal.paracompactSpace
  rw [rankENat_cohomology_eq_sum 𝓗 (Smith.fieldCoeff.{0, u} ℚ)
    (fun H => Subtype.val ⁻¹' (orbitMk (torusCircle c).range Z '' fixedPoints H Z))
    (isClosed_empty.preimage continuous_subtype_val)
    (fun H _ => (isClosed_image_fixedPoints c H).preimage continuous_subtype_val) ?_ ?_ j]
  · refine Finset.sum_congr rfl fun H hH => ?_
    have hsub : orbitMk (torusCircle c).range Z '' fixedPoints H Z ⊆
        fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z) := by
      rw [hU]
      exact fun ξ hξ => mem_iUnion₂.2 ⟨H, hH, hξ⟩
    let e := (preimageValHomeomorphOfSubset hsub).trans (fixedPointsOrbitHomeomorph c H).symm
    exact rankENat_congr (cohomologyIsoOfHomeomorph .rel (Smith.fieldCoeff.{0, u} ℚ) j e
      (by simp only [preimage_empty])).toLinearEquiv.symm
  · intro H hH H' hH' hne
    exact (pairwiseDisjoint_image_fixedPoints c hc ((h𝓗 H).1 hH).1 ((h𝓗 H').1 hH').1
      hne).preimage _
  · rw [← preimage_iUnion₂, ← hU, Subtype.coe_preimage_self]

/-- **Borel's formula** (Bredon, *Introduction to Compact Transformation Groups*, Theorem III.10.12,
pp. 164–165): let `Tᵏ` act on a paracompact Hausdorff `Tᵏ`-finitistic space `Z` which is a
rational Čech cohomology `n`-sphere, with only finitely many orbit types and no stationary points.
For a subtorus `H` of dimension `k − 1` let `r(H)` be the integer, between `−1` and `n`, for which
`Z^H` is a rational Čech cohomology `r(H)`-sphere. Then `n + 1 = ∑_H (r(H) + 1)`. Here the
subtori of dimension `k − 1` are the kernels of the characters with primitive weights
(`TopComb.Cech.codimOneSubtori`); only the finitely many `H` with `Z^H ≠ ∅` (those in `𝓗`)
contribute, the others having `r(H) = −1`. As in the proof of the book, `r(H)` is odd for
`H ∈ 𝓗` (`TopComb.Cech.odd_and_rankENat_orbit_fixedPoints`). -/
theorem borel_formula (hX : TorusFinitistic k Z)
    (hfin : (range fun z : Z => stabilizer (Fin k → Circle) z).Finite)
    (hfree : fixedPoints (Fin k → Circle) Z = ∅) {n : ℕ} (hS : IsRatCohomologySphere Z n) :
    ∃ (𝓗 : Finset (Subgroup (Fin k → Circle))) (r : Subgroup (Fin k → Circle) → ℕ),
      (∀ H, H ∈ 𝓗 ↔ H ∈ codimOneSubtori k ∧ (fixedPoints H Z).Nonempty) ∧
      (∀ H ∈ 𝓗, r H ≤ n ∧ IsRatCohomologySphere (fixedPoints H Z) (r H) ∧ Odd (r H)) ∧
      n + 1 = ∑ H ∈ 𝓗, (r H + 1) := by
  classical
  obtain ⟨c, hc⟩ := exists_torusCircle_fixedPoints_eq_empty hfin hfree
  have hf := finite_codimOneSubtori_nonempty c hc hfin
  have hsph : ∀ H, H ∈ codimOneSubtori k ∧ (fixedPoints H Z).Nonempty →
      ∃ r ≤ n, IsRatCohomologySphere (fixedPoints H Z) r := by
    rintro H ⟨hH, hne⟩
    rcases fixedPoints_codimOneSubtori_isRatCohomologySphere hX hfin hS hH with
      ⟨he, -⟩ | ⟨r, hr, hS', -⟩
    · exact absurd he (not_isEmpty_iff.2 hne.to_subtype)
    · exact ⟨r, hr, hS'⟩
  choose! r hr hrS using hsph
  have h𝓗 : ∀ H, H ∈ hf.toFinset ↔ H ∈ codimOneSubtori k ∧ (fixedPoints H Z).Nonempty :=
    fun H => hf.mem_toFinset
  have hB : Finitistic (orbitRel.Quotient (torusCircle c).range Z) :=
    hX _ (isCompact_range_torusCircle c).isClosed (isConnected_range_torusCircle c)
  obtain ⟨hn, hZS⟩ := odd_and_rankENat_orbit_of_sphere_range (torusCircle c)
    (continuous_torusCircle c) hfin hB hc hS
  have hHS := fun H (hH : H ∈ hf.toFinset) =>
    odd_and_rankENat_orbit_fixedPoints c hc hfin hB H (hrS H ((h𝓗 H).1 hH))
  refine ⟨hf.toFinset, r, h𝓗,
    fun H hH => ⟨hr H ((h𝓗 H).1 hH), hrS H ((h𝓗 H).1 hH), (hHS H hH).1⟩, ?_⟩
  have : T2Space (orbitRel.Quotient (torusCircle c).range Z) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient (torusCircle c).range Z) :=
    paracompactSpace_orbitRel_quotient
  have hodd : ∀ j, Odd j → Subsingleton (cohomology PUnit.{1}
      (orbitRel.Quotient (torusCircle c).range Z) ∅ (Smith.fieldCoeff.{0, u} ℚ) j) :=
    fun j hj => by
      refine Smith.subsingleton_of_rankENat_eq_zero (k := ℚ) ?_
      rw [hZS j]
      have h : ¬(Even j ∧ j < n) := fun h => Nat.not_even_iff_odd.2 hj h.1
      simp [h]
  obtain ⟨-, htot⟩ := torus_fixed_odd (torusFinitistic_quotient c hX)
    (finite_range_stabilizer_quotient _ hfin) (Smith.fieldCoeff.{0, u} ℚ) isClosed_empty
    (fun g => by simp) hodd
  have hdeg : ∀ j, rankENat ℚ (cohomology PUnit.{1}
      (fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z))
        (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, u} ℚ) j) =
      ((∑ H ∈ hf.toFinset, if Even j ∧ j < r H then 1 else 0 : ℕ) : ℕ∞) := fun j => by
    rw [rankENat_fixedPoints_torus_quotient c hc _ h𝓗 j, Nat.cast_sum]
    exact Finset.sum_congr rfl fun H hH => (hHS H hH).2 j
  rw [tsum_congr hdeg, tsum_congr hZS, tsum_natCast_eq_sum_range (N := n),
    tsum_natCast_eq_sum_range (N := n)] at htot
  · have h := Nat.cast_injective htot
    rw [Finset.sum_comm] at h
    simp only [sum_range_ite_even_lt, min_self] at h
    have h2 : ∀ m, Odd m → 2 * ((m + 1) / 2) = m + 1 := fun m ⟨t, ht⟩ => by omega
    calc n + 1 = 2 * ((n + 1) / 2) := (h2 n hn).symm
      _ = 2 * ∑ H ∈ hf.toFinset, (min n (r H) + 1) / 2 := by rw [h]
      _ = ∑ H ∈ hf.toFinset, (r H + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun H hH => ?_
        rw [min_eq_right (hr H ((h𝓗 H).1 hH))]
        exact h2 _ (hHS H hH).1
  · intro j hj
    have h : ¬(Even j ∧ j < n) := fun h => absurd h.2 (by omega)
    simp [h]
  · intro j hj
    refine Finset.sum_eq_zero fun H hH => ?_
    have h : ¬(Even j ∧ j < r H) := fun h => absurd h.2 (by have := hr H ((h𝓗 H).1 hH); omega)
    simp [h]

end Formula

end TopComb.Cech
