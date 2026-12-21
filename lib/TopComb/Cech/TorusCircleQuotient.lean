module

public import TopComb.Cech.TorusCharacters
public import TopComb.Cech.SemifreeQuotient

/-!
# The fixed set of `Tᵏ` on the orbit space of a circle subgroup

Bredon, *Introduction to Compact Transformation Groups*, proof of Theorem III.10.12 (p. 165):
"a point `x` in `Σ` is fixed by a subtorus of codimension `1` iff its orbit has dimension `1`
(and hence coincides with `S(x)`). This holds iff the image of `x` in `Σ/S` is fixed by the action
of `Tᵏ/S`. Also, the fixed sets `Σ^H` are mutually disjoint. Thus `(Σ/S)^{Tᵏ/S}` consists of
disjoint sets, each of the form `Σ^H/S`."

Here `Tᵏ = Fin k → Circle` acts continuously on a Hausdorff space `Z`, `S` is the circle subgroup
`TopComb.Cech.torusCircle c` (its range) and has no fixed points, and the subtori of dimension
`k − 1` are the kernels `H` of the characters with primitive weights
(`TopComb.Cech.codimOneSubtori`). The torus `Tᵏ` acts on `Z/S` through `Tᵏ → Tᵏ/S`
(`TopComb.Cech.quotientGroupMulAction`), and on `Z^H` by restriction
(`TopComb.Cech.fixedPointsMulAction`); both are scoped instances, available after
`open scoped TopComb.Cech.QuotientAction`.

* `TopComb.Cech.exists_stabilizer_eq_ker_torusChar`: if `S z` is fixed by `Tᵏ`, the isotropy group
  of `z` is the kernel of a character `torusChar b` with `b ≠ 0`: `t ↦ w^m`, where `t z = w z`
  with `w ∈ S` and `S ∩ G_z = μ_m`, is a continuous character.
* `TopComb.Cech.orbitMk_mem_fixedPoints_iff_exists_codimOneSubtori`: `S z` is fixed by `Tᵏ` iff
  `z ∈ Z^H` for a subtorus `H` of dimension `k − 1`.
* `TopComb.Cech.eq_of_mem_fixedPoints_codimOneSubtori`: the sets `Z^H` are mutually disjoint.
* `TopComb.Cech.finite_codimOneSubtori_nonempty`: with finitely many isotropy groups, only
  finitely many `Z^H` are nonempty.
* `TopComb.Cech.fixedPoints_torus_quotient_eq_iUnion`,
  `TopComb.Cech.pairwiseDisjoint_image_fixedPoints`, `TopComb.Cech.isClosed_image_fixedPoints`:
  `(Z/S)^{Tᵏ}` is the union of the disjoint closed sets `π(Z^H)`.
* `TopComb.Cech.fixedPointsOrbitHomeomorph`: `π(Z^H) ≅ Z^H/S`.
-/

@[expose] public section

noncomputable section

open Set MulAction Topology

universe u

namespace TopComb.Cech

namespace QuotientAction

variable {G : Type*} [CommGroup G] {X : Type u} [MulAction G X]

/-- **`G` acts on `X/H`** through `G → G/H`, for a subgroup `H` of a commutative group `G`
(Bredon, p. 165, the action of `Tᵏ/S` on `Σ/S`). Scoped instance, available after
`open scoped TopComb.Cech.QuotientAction`. -/
scoped instance _root_.TopComb.Cech.quotientGroupMulAction (H : Subgroup G) :
    MulAction G (orbitRel.Quotient H X) :=
  MulAction.compHom _ (QuotientGroup.mk' H)

/-- **`G` acts on `X^K`** for a subgroup `K` of a commutative group `G`. Scoped instance,
available after `open scoped TopComb.Cech.QuotientAction`. -/
scoped instance _root_.TopComb.Cech.fixedPointsMulAction (K : Subgroup G) :
    MulAction G (fixedPoints K X) where
  smul g x := ⟨g • x.1, fun k => by
    change (k : G) • g • x.1 = g • x.1
    rw [smul_smul, mul_comm, ← smul_smul]
    exact congrArg (g • ·) (x.2 k)⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g g' x := Subtype.ext (mul_smul g g' x.1)

variable [TopologicalSpace X] [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X]

/-- The action of `G` on `X/H` is continuous. -/
scoped instance _root_.TopComb.Cech.continuousSMul_quotientGroup (H : Subgroup G) :
    ContinuousSMul G (orbitRel.Quotient H X) :=
  ⟨(continuous_smul : Continuous fun p : (G ⧸ H) × orbitRel.Quotient H X => p.1 • p.2).comp
    (QuotientGroup.continuous_mk.prodMap continuous_id)⟩

/-- The action of `G` on `X^K` is continuous. -/
scoped instance _root_.TopComb.Cech.continuousSMul_fixedPoints (K : Subgroup G) :
    ContinuousSMul G (fixedPoints K X) :=
  ⟨(continuous_smul.comp (continuous_fst.prodMk (continuous_subtype_val.comp
    continuous_snd))).subtype_mk _⟩

end QuotientAction

open scoped QuotientAction

section Action

variable {G : Type*} [CommGroup G] {X : Type u} [MulAction G X]

/-- The action on `X^K` is the restriction of the action on `X`. -/
theorem coe_smul_fixedPoints (K : Subgroup G) (g : G) (x : fixedPoints K X) :
    ((g • x : fixedPoints K X) : X) = g • (x : X) :=
  rfl

/-- **The fixed points of `G` and of `G/H` on `X/H` agree.** -/
theorem fixedPoints_quotientGroup_eq (H : Subgroup G) :
    fixedPoints G (orbitRel.Quotient H X) = fixedPoints (G ⧸ H) (orbitRel.Quotient H X) :=
  Set.ext fun _ => ⟨fun h a => QuotientGroup.induction_on a fun g => h g, fun h g => h g⟩

variable [TopologicalSpace X]

/-- `g (H x) = H (g x)`. -/
theorem smul_orbitMk_eq (H : Subgroup G) (g : G) (x : X) :
    g • orbitMk H X x = orbitMk H X (g • x) :=
  rfl

/-- **Points with the same image in `X/H`**: `H x = H y` iff `x = h y` for some `h ∈ H`. -/
theorem orbitMk_eq_orbitMk_iff (H : Subgroup G) {x y : X} :
    orbitMk H X x = orbitMk H X y ↔ ∃ h : H, h • y = x :=
  ⟨fun h => mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h)),
    fun ⟨h, hh⟩ => hh ▸ orbitMk_smul h y⟩

/-- **The fixed points of `G` on `X/H`**: `Hx` is fixed iff `gx ∈ Hx` for every `g`. -/
theorem orbitMk_mem_fixedPoints_iff_forall (H : Subgroup G) {x : X} :
    orbitMk H X x ∈ fixedPoints G (orbitRel.Quotient H X) ↔ ∀ g : G, ∃ h : H, h • x = g • x :=
  forall_congr' fun g => by
    change orbitMk H X (g • x) = orbitMk H X x ↔ _
    exact orbitMk_eq_orbitMk_iff H

end Action

variable {k : ℕ}

section Kernel

/-- **Inclusions of kernels of characters**: if `ker χ_a ⊆ ker χ_b` with `a ≠ 0`, then `b = d a`:
`χ_b` factors through the quotient map `χ_a` as a continuous endomorphism `w ↦ w^d` of the
circle. -/
theorem exists_smul_eq_of_ker_le {a b : Fin k → ℤ} (ha : a ≠ 0)
    (hle : (torusChar a).ker ≤ (torusChar b).ker) : ∃ d : ℤ, b = d • a := by
  have hsurj := torusChar_surjective ha
  set σ := Function.surjInv hsurj
  have hkey : ∀ t, torusChar b (σ (torusChar a t)) = torusChar b t := by
    intro t
    have hmem : (σ (torusChar a t))⁻¹ * t ∈ (torusChar a).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, Function.surjInv_eq hsurj, inv_mul_cancel]
    have := hle hmem
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
    exact this
  let f : Circle →* Circle :=
    { toFun := fun w => torusChar b (σ w)
      map_one' := by simpa only [map_one] using hkey 1
      map_mul' := fun v w => by
        obtain ⟨s, rfl⟩ := hsurj v
        obtain ⟨t, rfl⟩ := hsurj w
        rw [← map_mul, hkey, hkey, hkey, map_mul] }
  have hf : ∀ t, f (torusChar a t) = torusChar b t := hkey
  have hq := IsQuotientMap.of_surjective_continuous hsurj (continuous_torusChar a)
  have hfc : Continuous f :=
    hq.continuous_iff.2 (by
      have : (f ∘ torusChar a) = torusChar b := funext hf
      rw [this]
      exact continuous_torusChar b)
  obtain ⟨d, hd, -⟩ := (⟨f, hfc⟩ : Circle →ₜ* Circle).existsUnique_circle_eq_zpow
  refine ⟨d, torusChar_injective fun t => ?_⟩
  rw [torusChar_smul, ← hf]
  exact hd _

end Kernel

variable {Z : Type u} [TopologicalSpace Z] [MulAction (Fin k → Circle) Z]

section Fixed

variable (c : Fin k → ℤ)

/-- **Fixed points of `Tᵏ` on `Z/S` from codimension one subtori** (Bredon, p. 165): if the kernel
of a character `χ_a` fixes `z` and `S` does not fix `z`, then `Tᵏ z = S z`: `χ_a` is nontrivial
on `S`, hence `χ_a(S) = Circle` and `Tᵏ = S · ker χ_a`. -/
theorem orbitMk_mem_fixedPoints_of_ker_le {a : Fin k → ℤ} {z : Z}
    (hle : (torusChar a).ker ≤ stabilizer (Fin k → Circle) z)
    (hz : z ∉ fixedPoints (torusCircle c).range Z) :
    orbitMk (torusCircle c).range Z z ∈
      fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z) := by
  have hn : ∑ j, c j * a j ≠ 0 := by
    intro h0
    refine hz fun s => ?_
    obtain ⟨w, hw⟩ := MonoidHom.mem_range.1 s.2
    have : torusCircle c w ∈ (torusChar a).ker := by
      rw [MonoidHom.mem_ker, torusChar_torusCircle, h0, zpow_zero]
    have h := hle this
    rw [mem_stabilizer_iff, hw] at h
    exact h
  rw [orbitMk_mem_fixedPoints_iff_forall]
  intro t
  obtain ⟨w, hw⟩ := zpow_surjective_circle hn (torusChar a t)
  have hw : w ^ ∑ j, c j * a j = torusChar a t := hw
  have hu : (torusCircle c w)⁻¹ * t ∈ (torusChar a).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, torusChar_torusCircle]
    change (w ^ ∑ j, c j * a j)⁻¹ * _ = 1
    rw [hw, inv_mul_cancel]
  have h := hle hu
  rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at h
  exact ⟨⟨torusCircle c w, MonoidHom.mem_range.2 ⟨w, rfl⟩⟩, h.symm⟩

/-- At most `m` elements of the circle satisfy `wᵐ = 1`. -/
theorem ncard_setOf_pow_eq_one_circle_le {m : ℕ} (hm : 0 < m) :
    {w : Circle | w ^ m = 1}.ncard ≤ m := by
  classical
  calc {w : Circle | w ^ m = 1}.ncard
      ≤ ((Polynomial.nthRoots m (1 : ℂ)).toFinset : Set ℂ).ncard := by
        refine ncard_le_ncard_of_injOn (fun w : Circle => (w : ℂ)) (fun w hw => ?_)
          Subtype.val_injective.injOn (Finset.finite_toSet _)
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hm]
        have := congrArg (fun v : Circle => (v : ℂ)) (show w ^ m = 1 from hw)
        simpa using this
    _ = (Polynomial.nthRoots m (1 : ℂ)).toFinset.card := ncard_coe_finset _
    _ ≤ Multiset.card (Polynomial.nthRoots m (1 : ℂ)) := Multiset.toFinset_card_le _
    _ ≤ m := Polynomial.card_nthRoots m 1

/-- **Closed subgroups of the circle other than the circle are groups of roots of unity**: such a
subgroup `K` is `{w | wᵐ = 1}` with `m = |K| > 0`. -/
theorem exists_eq_setOf_pow_eq_one_of_isClosed_circle {K : Subgroup Circle}
    (hK : IsClosed (K : Set Circle)) (hne : K ≠ ⊤) :
    ∃ m : ℕ, 0 < m ∧ ∀ w : Circle, w ∈ K ↔ w ^ m = 1 := by
  obtain ⟨m₀, hm₀, h₀⟩ := exists_pow_eq_one_of_isClosed_circle hK hne
  have hfin : (K : Set Circle).Finite :=
    (finite_setOf_pow_eq_one_circle hm₀).subset fun w hw => h₀ w hw
  have : Finite K := hfin.to_subtype
  have hpos : 0 < Nat.card K := Nat.card_pos
  refine ⟨Nat.card K, hpos, ?_⟩
  have hsub : (K : Set Circle) ⊆ {w | w ^ Nat.card K = 1} := fun w hw => by
    have := pow_card_eq_one' (G := K) (x := ⟨w, hw⟩)
    exact congrArg Subtype.val this
  have heq := eq_of_subset_of_ncard_le hsub (by
      rw [← Nat.card_coe_set_eq]
      exact ncard_setOf_pow_eq_one_circle_le hpos)
    (finite_setOf_pow_eq_one_circle hpos)
  intro w
  exact Set.ext_iff.1 heq w

variable [T2Space Z] [ContinuousSMul (Fin k → Circle) Z]

/-- **Isotropy groups of points with `Tᵏ z = S z`** (Bredon, p. 165, "its orbit has dimension
`1`"): if `S z` is fixed by `Tᵏ` and `S` does not fix `z`, the isotropy group of `z` is the kernel
of a character `torusChar b` with `b ≠ 0`. With `S ∩ G_z = μ_m` (as a subgroup of the circle),
`ψ(t) = w^m` for `t z = w z`, `w ∈ S`, is a continuous character with kernel `G_z`: it is
continuous on `S × G_z`, which maps onto `Tᵏ` as a quotient map. -/
theorem exists_stabilizer_eq_ker_torusChar {z : Z}
    (hfix : orbitMk (torusCircle c).range Z z ∈
      fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z))
    (hz : z ∉ fixedPoints (torusCircle c).range Z) :
    ∃ b : Fin k → ℤ, b ≠ 0 ∧ stabilizer (Fin k → Circle) z = (torusChar b).ker := by
  set φ := torusCircle c
  set Gz := stabilizer (Fin k → Circle) z
  have hGc : IsClosed (Gz : Set (Fin k → Circle)) := isClosed_stabilizer z
  set K : Subgroup Circle := Gz.comap φ
  have hKc : IsClosed (K : Set Circle) := hGc.preimage (continuous_torusCircle c)
  have hK : ∀ w, w ∈ K ↔ φ w • z = z := fun w => Iff.rfl
  have hKne : K ≠ ⊤ := by
    intro htop
    refine hz fun s => ?_
    obtain ⟨w, hw⟩ := MonoidHom.mem_range.1 s.2
    have := (hK w).1 (htop ▸ Subgroup.mem_top w)
    change (s : Fin k → Circle) • z = z
    rw [← hw]
    exact this
  obtain ⟨m, hm, hKm⟩ := exists_eq_setOf_pow_eq_one_of_isClosed_circle hKc hKne
  have hex : ∀ t : Fin k → Circle, ∃ w : Circle, φ w • z = t • z := by
    intro t
    obtain ⟨s, hs⟩ := (orbitMk_mem_fixedPoints_iff_forall _).1 hfix t
    obtain ⟨w, hw⟩ := MonoidHom.mem_range.1 s.2
    exact ⟨w, by rw [hw]; exact hs⟩
  choose ω hω using hex
  have hwd : ∀ v w : Circle, φ v • z = φ w • z → v ^ m = w ^ m := by
    intro v w h
    have : v⁻¹ * w ∈ K := by
      rw [hK, map_mul, map_inv, mul_smul, ← h, inv_smul_smul]
    rw [hKm, mul_pow, inv_pow, inv_mul_eq_one] at this
    exact this
  have hψ : ∀ t w, φ w • z = t • z → ω t ^ m = w ^ m := fun t w h =>
    hwd _ _ ((hω t).trans h.symm)
  let ψ : (Fin k → Circle) →* Circle :=
    { toFun := fun t => ω t ^ m
      map_one' := by rw [hψ 1 1 (by rw [map_one]), one_pow]
      map_mul' := fun s t => by
        refine (hψ (s * t) (ω s * ω t) ?_).trans (mul_pow _ _ _)
        rw [map_mul, mul_smul, hω t, smul_comm, hω s, smul_smul, mul_comm] }
  have hψapp : ∀ t w, φ w • z = t • z → ψ t = w ^ m := hψ
  have hker : Gz = ψ.ker := by
    ext t
    rw [MonoidHom.mem_ker, hψapp t (ω t) (hω t), ← hKm, hK, hω t]
    rfl
  -- continuity of `ψ` through the quotient map `S × G_z → Tᵏ`
  have : CompactSpace Gz := isCompact_iff_compactSpace.1 hGc.isCompact
  let μ : Circle × Gz → (Fin k → Circle) := fun p => φ p.1 * p.2
  have hμc : Continuous μ :=
    ((continuous_torusCircle c).comp continuous_fst).mul (continuous_subtype_val.comp
      continuous_snd)
  have hμs : Function.Surjective μ := by
    intro t
    refine ⟨⟨ω t, ⟨(φ (ω t))⁻¹ * t, ?_⟩⟩, mul_inv_cancel_left _ _⟩
    change ((φ (ω t))⁻¹ * t) • z = z
    rw [mul_smul, ← hω t, inv_smul_smul]
  have hψμ : ∀ p, ψ (μ p) = p.1 ^ m := by
    rintro ⟨w, g⟩
    refine hψapp _ w ?_
    change φ w • z = (φ w * g) • z
    rw [mul_smul, show (g : Fin k → Circle) • z = z from g.2]
  have hψc : Continuous ψ := (IsQuotientMap.of_surjective_continuous hμs hμc).continuous_iff.2
    (by
      have : (ψ ∘ μ) = fun p : Circle × Gz => p.1 ^ m := funext hψμ
      rw [this]
      exact continuous_fst.pow m)
  obtain ⟨b, hb⟩ := exists_eq_torusChar ψ hψc
  refine ⟨b, fun hb0 => hKne ?_, ?_⟩
  · refine eq_top_iff.2 fun w _ => ?_
    have h1 : φ w ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, hb, hb0]
      simp [torusChar_apply]
    rw [← hker] at h1
    exact h1
  · rw [hker]
    ext t
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hb]

end Fixed

section Decomposition

variable [T2Space Z] [ContinuousSMul (Fin k → Circle) Z] (c : Fin k → ℤ)

/-- **`Tᵏ z = S z` iff `z` lies in the fixed set of a codimension one subtorus** (Bredon,
*Introduction to Compact Transformation Groups*, proof of Theorem III.10.12, p. 165): if the circle
subgroup `S = torusCircle c` has no fixed points, then `S z` is fixed by `Tᵏ` on `Z/S` iff
`z ∈ Z^H` for a subtorus `H` of dimension `k − 1`. -/
theorem orbitMk_mem_fixedPoints_iff_exists_codimOneSubtori
    (hS : fixedPoints (torusCircle c).range Z = ∅) {z : Z} :
    orbitMk (torusCircle c).range Z z ∈
        fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z) ↔
      ∃ H ∈ codimOneSubtori k, z ∈ fixedPoints H Z := by
  have hz : z ∉ fixedPoints (torusCircle c).range Z := by
    rw [hS]
    exact notMem_empty z
  constructor
  · intro hfix
    obtain ⟨b, hb, hGz⟩ := exists_stabilizer_eq_ker_torusChar c hfix hz
    obtain ⟨d, a, -, ha, rfl⟩ := exists_primitive_smul hb
    refine ⟨(torusChar a).ker, ⟨a, ha, rfl⟩, mem_fixedPoints_subgroup_iff.2 ?_⟩
    rw [hGz]
    intro t ht
    rw [MonoidHom.mem_ker] at ht ⊢
    rw [torusChar_smul, ht, one_zpow]
  · rintro ⟨H, ⟨a, -, rfl⟩, hzH⟩
    exact orbitMk_mem_fixedPoints_of_ker_le c (mem_fixedPoints_subgroup_iff.1 hzH) hz

/-- **The fixed sets of the codimension one subtori are mutually disjoint** (Bredon, p. 165), when
the circle subgroup `torusCircle c` has no fixed points: the isotropy group of a point of
`Z^H ∩ Z^{H'}` is the kernel of a character `χ_b`, `b ≠ 0`, and `b` is a multiple of the
primitive weights of both `H` and `H'`. -/
theorem eq_of_mem_fixedPoints_codimOneSubtori (hS : fixedPoints (torusCircle c).range Z = ∅)
    {H H' : Subgroup (Fin k → Circle)} (hH : H ∈ codimOneSubtori k) (hH' : H' ∈ codimOneSubtori k)
    {z : Z} (hz : z ∈ fixedPoints H Z) (hz' : z ∈ fixedPoints H' Z) : H = H' := by
  have hzS : z ∉ fixedPoints (torusCircle c).range Z := by
    rw [hS]
    exact notMem_empty z
  obtain ⟨a, ha, rfl⟩ := hH
  obtain ⟨a', ha', rfl⟩ := hH'
  have hle := mem_fixedPoints_subgroup_iff.1 hz
  have hle' := mem_fixedPoints_subgroup_iff.1 hz'
  obtain ⟨b, hb, hGz⟩ := exists_stabilizer_eq_ker_torusChar c
    (orbitMk_mem_fixedPoints_of_ker_le c hle hzS) hzS
  obtain ⟨d, hd⟩ := exists_smul_eq_of_ker_le (ne_zero_of_gcd_eq_one ha) (hle.trans hGz.le)
  obtain ⟨d', hd'⟩ := exists_smul_eq_of_ker_le (ne_zero_of_gcd_eq_one ha') (hle'.trans hGz.le)
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hb (by rw [hd, zero_smul])
  rcases eq_or_eq_neg_of_smul_eq hd0 ha ha' (hd.symm.trans hd') with h | h
  · rw [h]
  · rw [h, ker_torusChar_neg]

/-- **Only finitely many codimension one subtori have fixed points** when there are finitely many
isotropy groups and the circle subgroup `torusCircle c` has no fixed points: `H ↦ G_z` for a
point `z ∈ Z^H` is injective by `TopComb.Cech.eq_of_mem_fixedPoints_codimOneSubtori`. -/
theorem finite_codimOneSubtori_nonempty (hS : fixedPoints (torusCircle c).range Z = ∅)
    (hfin : (range fun z : Z => stabilizer (Fin k → Circle) z).Finite) :
    {H | H ∈ codimOneSubtori k ∧ (fixedPoints H Z).Nonempty}.Finite := by
  classical
  let f : Subgroup (Fin k → Circle) → Subgroup (Fin k → Circle) := fun H =>
    if h : (fixedPoints H Z).Nonempty then stabilizer _ h.some else ⊥
  refine Set.Finite.of_finite_image (f := f) (hfin.subset ?_) ?_
  · rintro _ ⟨H, ⟨-, hne⟩, rfl⟩
    exact ⟨hne.some, by simp only [f, dite_eq_left hne]⟩
  · rintro H ⟨hH, hne⟩ H' ⟨hH', hne'⟩ heq
    simp only [f, dite_eq_left hne, dite_eq_left hne'] at heq
    have h1 : hne'.some ∈ fixedPoints H Z := mem_fixedPoints_subgroup_iff.2
      ((mem_fixedPoints_subgroup_iff.1 hne.some_mem).trans heq.le)
    exact eq_of_mem_fixedPoints_codimOneSubtori c hS hH hH' h1 hne'.some_mem

/-- **`(Z/S)^{Tᵏ}` is the union of the images of the `Z^H`** (Bredon, p. 165), over the subtori
`H` of dimension `k − 1`, when the circle subgroup `S = torusCircle c` has no fixed points. -/
theorem fixedPoints_torus_quotient_eq_iUnion (hS : fixedPoints (torusCircle c).range Z = ∅) :
    fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range Z) =
      ⋃ H ∈ codimOneSubtori k, orbitMk (torusCircle c).range Z '' fixedPoints H Z := by
  ext ξ
  obtain ⟨z, rfl⟩ : ∃ z, orbitMk (torusCircle c).range Z z = ξ := ⟨ξ.out, Quotient.out_eq ξ⟩
  rw [orbitMk_mem_fixedPoints_iff_exists_codimOneSubtori c hS, mem_iUnion₂]
  constructor
  · rintro ⟨H, hH, hz⟩
    exact ⟨H, hH, z, hz, rfl⟩
  · rintro ⟨H, hH, z', hz', heq⟩
    obtain ⟨s, hs⟩ := (orbitMk_eq_orbitMk_iff _).1 heq
    refine ⟨H, hH, ?_⟩
    have hzz : z = (s⁻¹ : (torusCircle c).range) • z' := by rw [← hs, inv_smul_smul]
    rw [hzz]
    exact (((s⁻¹ : (torusCircle c).range) : Fin k → Circle) • (⟨z', hz'⟩ : fixedPoints H Z)).2

/-- **The images of the fixed sets `Z^H` in `Z/S` are mutually disjoint** (Bredon, p. 165). -/
theorem pairwiseDisjoint_image_fixedPoints (hS : fixedPoints (torusCircle c).range Z = ∅) :
    (codimOneSubtori k).PairwiseDisjoint
      fun H => orbitMk (torusCircle c).range Z '' fixedPoints H Z := by
  intro H hH H' hH' hne
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', heq⟩
  obtain ⟨s, hs⟩ := (orbitMk_eq_orbitMk_iff _).1 heq
  have hmem : z' ∈ fixedPoints H Z := by
    rw [← hs]
    exact (((s : Fin k → Circle)) • (⟨z, hz⟩ : fixedPoints H Z)).2
  exact hne (eq_of_mem_fixedPoints_codimOneSubtori c hS hH hH' hmem hz')

/-- **Circle subgroups are compact.** -/
theorem isCompact_range_torusCircle :
    IsCompact ((torusCircle c).range : Set (Fin k → Circle)) := by
  rw [MonoidHom.coe_range]
  exact isCompact_range (continuous_torusCircle c)

/-- **Circle subgroups are compact.** -/
instance compactSpace_range_torusCircle : CompactSpace (torusCircle c).range :=
  isCompact_iff_compactSpace.1 (isCompact_range_torusCircle c)

/-- **The images of the fixed sets `Z^H` in `Z/S` are closed**: `Z^H` is closed and the orbit map
of the compact group `S` is closed. -/
theorem isClosed_image_fixedPoints (H : Subgroup (Fin k → Circle)) :
    IsClosed (orbitMk (torusCircle c).range Z '' fixedPoints H Z) :=
  isClosedMap_orbitRel_mk _ (isClosed_fixedPoints_subgroup H)

omit [T2Space Z] [ContinuousSMul (Fin k → Circle) Z] in
/-- The map `Z^H/S → Z/S` induced by the inclusion. -/
def fixedPointsOrbitMap (H : Subgroup (Fin k → Circle)) :
    orbitRel.Quotient (torusCircle c).range (fixedPoints H Z) →
      orbitRel.Quotient (torusCircle c).range Z :=
  Quotient.lift (fun y : fixedPoints H Z => orbitMk (torusCircle c).range Z y.1) fun x y h => by
    obtain ⟨s, hs⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
    exact (orbitMk_eq_orbitMk_iff _).2 ⟨s, congrArg Subtype.val hs⟩

omit [T2Space Z] [ContinuousSMul (Fin k → Circle) Z] in
/-- `Z^H/S → Z/S` sends `S z` to `S z`. -/
theorem fixedPointsOrbitMap_orbitMk (H : Subgroup (Fin k → Circle)) (y : fixedPoints H Z) :
    fixedPointsOrbitMap (Z := Z) c H (orbitMk (torusCircle c).range (fixedPoints H Z) y) =
      orbitMk (torusCircle c).range Z y.1 :=
  rfl

/-- **`Z^H/S → Z/S` is a closed embedding**: it is injective, and closed since `Z^H` is closed
and the orbit map of the compact group `S` is closed. -/
theorem isClosedEmbedding_fixedPointsOrbitMap (H : Subgroup (Fin k → Circle)) :
    IsClosedEmbedding (fixedPointsOrbitMap (Z := Z) c H) := by
  set q := orbitMk (torusCircle c).range (fixedPoints H Z)
  have hcont : Continuous (fixedPointsOrbitMap c H) :=
    ((orbitMk (torusCircle c).range Z).continuous.comp continuous_subtype_val).quotient_lift _
  refine .of_continuous_injective_isClosedMap hcont ?_ ?_
  · intro ξ η h
    obtain ⟨y, rfl⟩ : ∃ y, q y = ξ := ⟨ξ.out, Quotient.out_eq ξ⟩
    obtain ⟨y', rfl⟩ : ∃ y, q y = η := ⟨η.out, Quotient.out_eq η⟩
    obtain ⟨s, hs⟩ := (orbitMk_eq_orbitMk_iff _).1 h
    exact (orbitMk_eq_orbitMk_iff _).2 ⟨s, Subtype.ext hs⟩
  · intro C hC
    have hsurj : Function.Surjective q := fun ξ => ⟨ξ.out, Quotient.out_eq ξ⟩
    have heq : fixedPointsOrbitMap c H '' C =
        orbitMk (torusCircle c).range Z '' (Subtype.val '' (q ⁻¹' C)) := by
      rw [← hsurj.image_preimage C, image_image, image_image, hsurj.image_preimage C]
      rfl
    rw [heq]
    exact isClosedMap_orbitRel_mk _ ((isClosed_fixedPoints_subgroup H).isClosedEmbedding_subtypeVal
      |>.isClosedMap _ (hC.preimage q.continuous))

omit [T2Space Z] [ContinuousSMul (Fin k → Circle) Z] in
/-- **The image of `Z^H/S → Z/S` is `π(Z^H)`.** -/
theorem range_fixedPointsOrbitMap (H : Subgroup (Fin k → Circle)) :
    range (fixedPointsOrbitMap (Z := Z) c H) =
      orbitMk (torusCircle c).range Z '' fixedPoints H Z := by
  ext ξ
  constructor
  · rintro ⟨η, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y, orbitMk (torusCircle c).range (fixedPoints H Z) y = η :=
      ⟨η.out, Quotient.out_eq η⟩
    exact ⟨y.1, y.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨orbitMk (torusCircle c).range (fixedPoints H Z) ⟨z, hz⟩, rfl⟩

/-- **`π(Z^H) ≅ Z^H/S`** (Bredon, p. 165, "each of the form `Σ^H/S`"): the image of `Z^H` in `Z/S`
is homeomorphic to the orbit space of `S` acting on `Z^H`. -/
def fixedPointsOrbitHomeomorph (H : Subgroup (Fin k → Circle)) :
    orbitRel.Quotient (torusCircle c).range (fixedPoints H Z) ≃ₜ
      ↥(orbitMk (torusCircle c).range Z '' fixedPoints H Z) :=
  (isClosedEmbedding_fixedPointsOrbitMap c H).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_fixedPointsOrbitMap c H))

/-- `π(Z^H) ≅ Z^H/S` is induced by the inclusion. -/
theorem coe_fixedPointsOrbitHomeomorph (H : Subgroup (Fin k → Circle))
    (ξ : orbitRel.Quotient (torusCircle c).range (fixedPoints H Z)) :
    (fixedPointsOrbitHomeomorph c H ξ : orbitRel.Quotient (torusCircle c).range Z) =
      fixedPointsOrbitMap (Z := Z) c H ξ :=
  rfl

end Decomposition

end TopComb.Cech
