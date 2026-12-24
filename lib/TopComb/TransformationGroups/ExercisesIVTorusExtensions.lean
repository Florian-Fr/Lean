module

public import TopComb.TransformationGroups.NonprincipalConnected
public import TopComb.TransformationGroups.OrbitTypeFiniteness

/-!
# Finite `p`-subgroups of extensions of `p`-groups by tori

For the proof of Exercise IV.6 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 222.

* `TopComb.exists_finite_sup_eq_top_of_divisible`: let `A` be a normal commutative subgroup of
  finite index `N` of a group `Γ`, in which every element has an `N`-th root. Then some subgroup
  `P` with `A P = Γ` has exponent dividing `N²`, and is finite when `A` has finitely many elements
  of order dividing `N`. With a section `σ` of `Γ → Γ/A`, the cocycle
  `c(a, b) = σ(a) σ(b) σ(ab)⁻¹` satisfies `c(a, b)ᴺ = σ(a) φ(b) σ(a)⁻¹ φ(a) φ(ab)⁻¹` for
  `φ(a) = ∏_b c(a, b)`; correcting `σ(a)` by an `N`-th root of `φ(a)⁻¹` gives a cocycle with
  values of order dividing `N`, and `P` is the set of the `t σ(a)` with `tᴺ = 1`.
-/

@[expose] public section

noncomputable section

open Set MulAction TauCeti.Lie

open scoped Pointwise

namespace TopComb

/-! ### Finite complements of divisible commutative normal subgroups -/

section Complement

open scoped IsMulCommutative

variable {Γ : Type*} [Group Γ] (A : Subgroup Γ) [hA : A.Normal] [IsMulCommutative A]
  [Fintype (Γ ⧸ A)]

omit hA [Fintype (Γ ⧸ A)] in
/-- Elements of a commutative subgroup commute. -/
theorem commute_of_mem_of_isMulCommutative {t u : Γ} (ht : t ∈ A) (hu : u ∈ A) :
    Commute t u :=
  congrArg Subtype.val (mul_comm (⟨t, ht⟩ : A) ⟨u, hu⟩)

/-- **Finite complements up to a divisible commutative normal subgroup.** Let `A` be a normal
commutative subgroup of finite index `N` of `Γ` in which every element has an `N`-th root. Then
some subgroup `P` with `A ⊔ P = ⊤` satisfies `x ^ (N * N) = 1` for all `x ∈ P`, and `P` is finite
when the elements `t ∈ A` with `tᴺ = 1` are finitely many. -/
theorem exists_finite_sup_eq_top_of_divisible
    (hdiv : ∀ a ∈ A, ∃ b ∈ A, b ^ Fintype.card (Γ ⧸ A) = a) :
    ∃ P : Subgroup Γ, A ⊔ P = ⊤ ∧
      (∀ x ∈ P, x ^ (Fintype.card (Γ ⧸ A) * Fintype.card (Γ ⧸ A)) = 1) ∧
      ({t | t ∈ A ∧ t ^ Fintype.card (Γ ⧸ A) = 1}.Finite → (P : Set Γ).Finite) := by
  set N := Fintype.card (Γ ⧸ A) with hN
  have hN0 : 0 < N := Fintype.card_pos
  let σ : Γ ⧸ A → Γ := fun a => a.out
  have hσ : ∀ a, ((σ a : Γ) : Γ ⧸ A) = a := QuotientGroup.out_eq'
  have hmem : ∀ x y : Γ, (x : Γ ⧸ A) = y → x * y⁻¹ ∈ A := fun x y h => by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h,
      mul_inv_cancel]
  have hconj : ∀ (g : Γ) {t : Γ}, t ∈ A → g * t * g⁻¹ ∈ A := fun g t ht => hA.conj_mem t ht g
  -- conjugation as an endomorphism of `A`
  let α : Γ → A →* A := fun g =>
    { toFun := fun t => ⟨g * t * g⁻¹, hconj g t.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun t u => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  have hαv : ∀ g (t : A), (α g t : Γ) = g * t * g⁻¹ := fun _ _ => rfl
  -- the cocycle
  let c : Γ ⧸ A → Γ ⧸ A → A := fun a b =>
    ⟨σ a * σ b * (σ (a * b))⁻¹, hmem _ _ (by rw [QuotientGroup.mk_mul, hσ, hσ, hσ])⟩
  have hcv : ∀ a b, (c a b : Γ) = σ a * σ b * (σ (a * b))⁻¹ := fun _ _ => rfl
  have hcoc : ∀ a b d, c a b * c (a * b) d = α (σ a) (c b d) * c a (b * d) := fun a b d =>
    Subtype.ext (by simp only [Subgroup.coe_mul, hcv, hαv, mul_assoc]; group)
  let φ : Γ ⧸ A → A := fun a => ∏ d, c a d
  have hφ : ∀ a b, c a b ^ N * φ (a * b) = α (σ a) (φ b) * φ a := fun a b => by
    have h := Finset.prod_congr rfl fun d (_ : d ∈ Finset.univ) => hcoc a b d
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_mul_distrib,
      ← map_prod] at h
    rw [h]
    congr 1
    exact Fintype.prod_equiv (Equiv.mulLeft b) _ _ fun d => rfl
  -- the corrected section
  choose s hsA hs using fun a => hdiv _ (φ a)⁻¹.2
  let σ' : Γ ⧸ A → Γ := fun a => s a * σ a
  have hσ' : ∀ a, ((σ' a : Γ) : Γ ⧸ A) = a := fun a => by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (hsA a), one_mul, hσ]
  have hc'A : ∀ a b, σ' a * σ' b * (σ' (a * b))⁻¹ ∈ A := fun a b =>
    hmem _ _ (by rw [QuotientGroup.mk_mul, hσ', hσ', hσ'])
  have hc'N : ∀ a b, (σ' a * σ' b * (σ' (a * b))⁻¹) ^ N = 1 := fun a b => by
    -- `σ'(a) σ'(b) σ'(ab)⁻¹ = s(a) · σ(a) s(b) σ(a)⁻¹ · c(a, b) · s(ab)⁻¹` in `A`
    let w : A := ⟨s a, hsA a⟩ * α (σ a) ⟨s b, hsA b⟩ * c a b * (⟨s (a * b), hsA _⟩ : A)⁻¹
    have hw : (w : Γ) = σ' a * σ' b * (σ' (a * b))⁻¹ := by
      simp only [w, σ', Subgroup.coe_mul, Subgroup.coe_inv, hαv, hcv]
      group
    have hs' : ∀ a, (⟨s a, hsA a⟩ : A) ^ N = (φ a)⁻¹ := fun a => Subtype.ext (hs a)
    have hcN : c a b ^ N = α (σ a) (φ b) * φ a * (φ (a * b))⁻¹ :=
      eq_mul_inv_of_mul_eq (hφ a b)
    have hwN : w ^ N = 1 := by
      simp only [w, mul_pow, inv_pow, ← map_pow, hs', hcN, map_inv]
      group
    rw [← hw, ← Subgroup.coe_pow, hwN, Subgroup.coe_one]
  let c' : Γ ⧸ A → Γ ⧸ A → A := fun a b => ⟨_, hc'A a b⟩
  have hc'v : ∀ a b, (c' a b : Γ) = σ' a * σ' b * (σ' (a * b))⁻¹ := fun _ _ => rfl
  have hc'N' : ∀ a b, c' a b ^ N = 1 := fun a b => Subtype.ext (by
    rw [Subgroup.coe_pow, hc'v, hc'N, Subgroup.coe_one])
  let τ : Γ → A := fun x => ⟨x * (σ' (x : Γ ⧸ A))⁻¹, hmem _ _ (hσ' _).symm⟩
  have hτv : ∀ x, (τ x : Γ) = x * (σ' (x : Γ ⧸ A))⁻¹ := fun _ => rfl
  have hτmul : ∀ x y, τ (x * y) = τ x * α (σ' (x : Γ ⧸ A)) (τ y) * c' (x : Γ ⧸ A) y :=
    fun x y => Subtype.ext (by
      simp only [Subgroup.coe_mul, hτv, hαv, hc'v, QuotientGroup.mk_mul]
      group)
  have hτ1 : τ 1 = (c' 1 1)⁻¹ := Subtype.ext (by
    simp only [hτv, hc'v, Subgroup.coe_inv, QuotientGroup.mk_one, mul_one, one_mul,
      mul_inv_cancel_right])
  have hτ1N : τ 1 ^ N = 1 := by rw [hτ1, inv_pow, hc'N', inv_one]
  let P : Subgroup Γ :=
    { carrier := {x | τ x ^ N = 1}
      mul_mem' := fun {x y} hx hy => by
        simp only [mem_ofPred_eq] at hx hy ⊢
        rw [hτmul, mul_pow, mul_pow, ← map_pow, hx, hy, map_one, hc'N', one_mul, one_mul]
      one_mem' := hτ1N
      inv_mem' := fun {x} hx => by
        simp only [mem_ofPred_eq] at hx ⊢
        have h := hτmul x⁻¹ x
        rw [inv_mul_cancel] at h
        rw [eq_mul_inv_of_mul_eq (by rw [h, mul_assoc] : τ x⁻¹ * (α (σ' ((x⁻¹ : Γ) : Γ ⧸ A))
          (τ x) * c' (x⁻¹ : Γ) x) = τ 1), mul_pow, inv_pow, mul_pow, ← map_pow, hx, map_one,
          hc'N', hτ1N, one_mul, one_mul, inv_one] }
  have hdecomp : ∀ x, x = (τ x : Γ) * σ' (x : Γ ⧸ A) := fun x => by
    rw [hτv, inv_mul_cancel_right]
  have hσ'P : ∀ a, σ' a ∈ P := fun a => by
    show τ (σ' a) ^ N = 1
    have : τ (σ' a) = 1 := Subtype.ext (by rw [hτv, hσ', mul_inv_cancel, Subgroup.coe_one])
    rw [this, one_pow]
  refine ⟨P, eq_top_iff.2 fun x _ => ?_, fun x hx => ?_, fun hfin => ?_⟩
  · rw [hdecomp x]
    exact Subgroup.mul_mem_sup (τ x).2 (hσ'P _)
  · have hxN : x ^ N ∈ P := P.pow_mem hx N
    have hq : ((x ^ N : Γ) : Γ ⧸ A) = 1 := by
      rw [QuotientGroup.mk_pow, hN, pow_card_eq_one]
    have hτN : τ (x ^ N) ^ N = 1 := hxN
    have hσ1 : σ' 1 = (c' 1 1 : Γ) := by
      rw [hc'v, mul_one, mul_inv_cancel_right]
    rw [pow_mul, hdecomp (x ^ N), hq, hσ1,
      (commute_of_mem_of_isMulCommutative A (τ _).2 (c' 1 1).2).mul_pow, ← Subgroup.coe_pow,
      ← Subgroup.coe_pow, hτN, hc'N', Subgroup.coe_one, one_mul]
  · refine ((hfin.prod (Set.finite_univ (α := Γ ⧸ A))).image
      fun p : Γ × (Γ ⧸ A) => p.1 * σ' p.2).subset fun x hx => ?_
    refine ⟨((τ x : Γ), (x : Γ ⧸ A)), ⟨⟨(τ x).2, ?_⟩, trivial⟩, (hdecomp x).symm⟩
    simpa using congrArg Subtype.val (show τ x ^ N = 1 from hx)

end Complement

/-! ### Torsion of tori -/

section Torus

variable {G : Type*} [Group G]

/-- The elements `t` of a commutative subgroup `T` with `tⁿ = 1`. -/
def torusTorsion (T : Subgroup G) [IsMulCommutative T] (n : ℕ) : Subgroup G where
  carrier := {g | g ∈ T ∧ g ^ n = 1}
  mul_mem' ha hb := ⟨T.mul_mem ha.1 hb.1, by
    rw [(commute_of_mem_of_isMulCommutative T ha.1 hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
  one_mem' := ⟨T.one_mem, one_pow n⟩
  inv_mem' ha := ⟨T.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩

variable {T : Subgroup G} [IsMulCommutative T]

theorem mem_torusTorsion {n : ℕ} {g : G} : g ∈ torusTorsion T n ↔ g ∈ T ∧ g ^ n = 1 :=
  Iff.rfl

theorem torusTorsion_le (n : ℕ) : torusTorsion T n ≤ T := fun _ h => h.1

theorem torusTorsion_mono {n n' : ℕ} (h : n ∣ n') : torusTorsion T n ≤ torusTorsion T n' :=
  fun g hg => by
    obtain ⟨c, rfl⟩ := h
    exact ⟨hg.1, by rw [pow_mul, hg.2, one_pow]⟩

/-- Elements normalizing `T` normalize `torusTorsion T n`. -/
theorem le_normalizer_torusTorsion {Q : Subgroup G} (hQ : Q ≤ Subgroup.normalizer (T : Set G))
    (n : ℕ) : Q ≤ Subgroup.normalizer (torusTorsion T n : Set G) := fun g hg => by
  rw [Subgroup.mem_normalizer_iff]
  intro t
  rw [mem_torusTorsion, mem_torusTorsion, ← Subgroup.mem_normalizer_iff.1 (hQ hg) t, conj_pow,
    conj_eq_one_iff]

/-- `torusTorsion T (pᵐ)` is a `p`-group. -/
theorem isPGroup_torusTorsion (p m : ℕ) : IsPGroup p (torusTorsion T (p ^ m)) := fun g =>
  ⟨m, Subtype.ext (by rw [Subgroup.coe_pow, g.2.2, Subgroup.coe_one])⟩

variable [TopologicalSpace G] [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
include hG

/-- A torus of a compact Lie group is isomorphic to `Tᵈ`. -/
theorem exists_mulEquiv_pi_circle_of_isTorus (hT : IsTorus T) :
    ∃ d : ℕ, Nonempty (T ≃* (Fin d → Circle)) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isConnected
  obtain ⟨d, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hT.isClosed)
  exact ⟨d, ⟨e.toMulEquiv⟩⟩

/-- The elements `t` of a torus with `tⁿ = 1`, `n > 0`, are finitely many. -/
theorem finite_torusTorsion (hT : IsTorus T) {n : ℕ} (hn : 0 < n) :
    (torusTorsion T n : Set G).Finite := by
  obtain ⟨d, ⟨e⟩⟩ := exists_mulEquiv_pi_circle_of_isTorus hG hT
  refine (((finite_setOf_pow_eq_one_pi_circle (d := d) hn).preimage
    e.injective.injOn).image Subtype.val).subset fun g hg => ?_
  refine ⟨⟨g, hg.1⟩, ?_, rfl⟩
  change e _ ^ n = 1
  rw [← map_pow, show (⟨g, hg.1⟩ : T) ^ n = 1 from Subtype.ext hg.2, map_one]

/-- Every element of a torus has an `n`-th root, `n > 0`. -/
theorem exists_pow_eq_of_isTorus (hT : IsTorus T) {n : ℕ} (hn : 0 < n) {t : G} (ht : t ∈ T) :
    ∃ s ∈ T, s ^ n = t := by
  obtain ⟨d, ⟨e⟩⟩ := exists_mulEquiv_pi_circle_of_isTorus hG hT
  choose w hw using fun j => exists_pow_eq_circle hn (e ⟨t, ht⟩ j)
  refine ⟨(e.symm w : G), (e.symm w).2, ?_⟩
  rw [← Subgroup.coe_pow, ← map_pow, show w ^ n = e ⟨t, ht⟩ from funext hw,
    e.symm_apply_apply]

/-- **The elements of prime power order are dense in a torus**: a closed subgroup `L` containing
the elements `t` of `T` with `t ^ (qᵐ) = 1`, for all `m`, contains `T`. -/
theorem le_of_forall_torusTorsion_le (hT : IsTorus T) {q : ℕ} (hq : q.Prime)
    {L : Subgroup G} (hLc : IsClosed (L : Set G)) (h : ∀ m, torusTorsion T (q ^ m) ≤ L) :
    T ≤ L := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isConnected
  obtain ⟨d, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hT.isClosed)
  intro r hr
  let C : Set T := Subtype.val ⁻¹' (L : Set G)
  have hC : IsClosed C := hLc.preimage continuous_subtype_val
  have hD : Dense (e.symm '' {z : Fin d → Circle | ∃ m : ℕ, orderOf z = q ^ m}) :=
    e.symm.surjective.denseRange.dense_image e.symm.continuous
      (Cech.dense_torus_orderOf_eq_prime_pow d hq)
  have hDC : e.symm '' {z : Fin d → Circle | ∃ m : ℕ, orderOf z = q ^ m} ⊆ C := by
    rintro _ ⟨z, ⟨m, hm⟩, rfl⟩
    refine h m ⟨(e.symm z).2, ?_⟩
    have h1 : orderOf (e.symm z) = q ^ m :=
      (MulEquiv.orderOf_eq e.toMulEquiv.symm z).trans hm
    have h2 := pow_orderOf_eq_one (e.symm z)
    rw [h1] at h2
    exact congrArg Subtype.val h2
  have := closure_minimal hDC hC
  rw [hD.closure_eq] at this
  exact this (mem_univ ⟨r, hr⟩)

end Torus

/-! ### Finite `p`-subgroups of extensions of `p`-groups by tori -/

section PGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
include hG

/-- **Extensions of `p`-groups by tori are generated by the torus and a finite `p`-group.** If
`Q ⊇ T` is an extension of a `p`-group by the torus `T`, then `Q = T ⊔ P` for a finite `p`-group
`P ⊆ Q`. -/
theorem IsTorusByPGroup.exists_finite_isPGroup {p : ℕ} (hp : p.Prime) {Q T : Subgroup G}
    (hQ : IsTorusByPGroup p Q T) :
    ∃ P : Subgroup G, P ≤ Q ∧ T ⊔ P = Q ∧ Finite P ∧ IsPGroup p P := by
  obtain ⟨hT, hTQ, -, k, hk⟩ := id hQ
  have := hT.isMulCommutative
  set A := T.subgroupOf Q
  have : A.Normal := hQ.normal
  have : Finite (Q ⧸ A) := hQ.finite hp
  let _ : Fintype (Q ⧸ A) := Fintype.ofFinite _
  have hN : Fintype.card (Q ⧸ A) = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact hk
  have hN0 : 0 < p ^ k := pow_pos hp.pos k
  obtain ⟨P', hsup, hexp, hfin⟩ := exists_finite_sup_eq_top_of_divisible A fun a ha => by
    obtain ⟨s, hs, hsa⟩ := exists_pow_eq_of_isTorus hG hT (hN ▸ hN0) (Subgroup.mem_subgroupOf.1 ha)
    exact ⟨⟨s, hTQ hs⟩, hs, Subtype.ext (by rw [Subgroup.coe_pow, hsa])⟩
  rw [hN] at hexp hfin
  have hfin' : (P' : Set Q).Finite := hfin (((finite_torusTorsion hG hT hN0).preimage
    Subtype.val_injective.injOn).subset fun t ht => ⟨ht.1, by
      rw [← Subgroup.coe_pow, ht.2, Subgroup.coe_one]⟩)
  refine ⟨P'.map Q.subtype, Subgroup.map_subtype_le P', ?_, ?_, fun g => ⟨2 * k, ?_⟩⟩
  · have h := congrArg (Subgroup.map Q.subtype) hsup
    rwa [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hTQ, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype] at h
  · exact Set.Finite.to_subtype (by rw [Subgroup.coe_map]; exact hfin'.image _)
  · obtain ⟨x, hx, hxg⟩ := Subgroup.mem_map.1 g.2
    have h2 : p ^ (2 * k) = p ^ k * p ^ k := by ring
    refine Subtype.ext ?_
    rw [Subgroup.coe_pow, ← hxg, Subgroup.coe_one, h2]
    simpa using congrArg Subtype.val (hexp x hx)

end PGroup

/-! ### Fixed sets of extensions of `p`-groups by tori -/

section Good

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {n : ℕ}

/-- **Components of fixed sets of extensions of `p`-groups by tori meet `K`** (Bredon,
*Introduction to Compact Transformation Groups*, proof of Theorem IV.10.5, p. 221, for the
extensions of `p`-groups by tori of the proof of Theorem IV.7.2, p. 202). Let a compact Lie group
`G` act locally smoothly on an orientable manifold `M` of finite type, and let `K ⊆ M` meet every
component of the fixed set of every finite `p`-group in `G`. If `Q` is an extension of a
`p`-group by a torus `T`, every component of `M^Q` meets `K`. Indeed `Q = T ⊔ P` for a finite
`p`-group `P`; the torus `T` has finitely many isotropy groups (Theorem IV.10.5), so that
`M^Q = M^{T_m ⊔ P}` for the finite `p`-group `T_m ⊔ P`, `T_m` the elements `t ∈ T` with
`t ^ (pᵐ) = 1`, once `m` is large. -/
theorem IsTorusByPGroup.inter_connectedComponentIn_fixedPoints_nonempty
    (hMe : Cech.IsLocallyEuclidean n M) (ho : Cech.IsOrientable ℤ n M)
    (hft : Cech.IsFiniteType M) {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [MulAction G M] [ContinuousSMul G M]
    (hM : IsLocallySmooth G M) {K : Set M}
    (hP : ∀ (p : ℕ) [Fact p.Prime] (P : Subgroup G) [Finite P], IsPGroup p P →
      ∀ x ∈ fixedPoints P M, (K ∩ connectedComponentIn (fixedPoints P M) x).Nonempty)
    {p : ℕ} (hp : p.Prime) {Q T : Subgroup G} (hQ : IsTorusByPGroup p Q T) :
    ∀ x ∈ fixedPoints Q M, (K ∩ connectedComponentIn (fixedPoints Q M) x).Nonempty := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := Fact.mk hp
  obtain ⟨hT, hTQ, hQN, hk⟩ := hQ
  have hTc := hT.isClosed
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  have : IsMulCommutative T := hT.isMulCommutative
  let _ : CommGroup T := { (inferInstance : Group T) with mul_comm := fun a b => mul_comm' a b }
  -- the torus has finitely many isotropy groups
  have hTL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hTc
  have hTM := hM.subgroup hG T hTc
  obtain ⟨KT, hKT, hKTP⟩ := exists_isCompact_inter_connectedComponentIn_fixedPoints_nonempty
    hMe ho hft hTL hTM
  have hfinT := finite_range_stabilizer_of_inter_connectedComponentIn_nonempty hTL hTM hKT hKTP
  -- the fixed sets of the `T_m` are finitely many
  let S : ℕ → Subgroup G := fun m => torusTorsion T (p ^ m)
  let F : ℕ → Set M := fun m => fixedPoints (S m) M
  have hF : ∀ m, F m = (fun 𝒜 : Set (Subgroup T) => {x : M | stabilizer T x ∈ 𝒜})
      {L | L ∈ range (fun x : M => stabilizer T x) ∧ (S m).subgroupOf T ≤ L} := fun m => by
    ext x
    simp only [F, mem_fixedPoints_subgroup_iff, mem_ofPred_eq]
    refine ⟨fun h => ⟨⟨x, rfl⟩, fun t ht => h ht⟩, fun h g hg => ?_⟩
    exact h.2 (show (⟨g, torusTorsion_le _ hg⟩ : T) ∈ (S m).subgroupOf T from hg)
  have hFfin : (range F).Finite := (hfinT.finite_subsets.image
      (fun 𝒜 : Set (Subgroup T) => {x : M | stabilizer T x ∈ 𝒜})).subset (by
    rintro _ ⟨m, rfl⟩
    exact ⟨{L | L ∈ range (fun x : M => stabilizer T x) ∧ (S m).subgroupOf T ≤ L},
      fun L hL => hL.1, (hF m).symm⟩)
  obtain ⟨N, -, hN⟩ := Set.Finite.exists_minimalFor' F univ (hFfin.subset (image_subset_range _ _))
    univ_nonempty
  have hFanti : ∀ {m m'}, m ≤ m' → F m' ⊆ F m := fun h =>
    fixedPoints_subgroup_antitone (torusTorsion_mono (pow_dvd_pow p h))
  have hFT : F N ⊆ fixedPoints T M := fun x hx => by
    rw [mem_fixedPoints_subgroup_iff]
    refine le_of_forall_torusTorsion_le hG hT hp
      (isClosed_stabilizer_of_continuousSMul (G := G) x) fun m => ?_
    rw [← mem_fixedPoints_subgroup_iff]
    rcases le_total m N with h | h
    · exact hFanti h hx
    · exact hN (mem_univ m) (hFanti h) hx
  -- `Q = T ⊔ P` and `M^Q = M^{T_N ⊔ P}`
  obtain ⟨P, hPQ, hTP, hPfin, hPp⟩ := IsTorusByPGroup.exists_finite_isPGroup hG hp
    ⟨hT, hTQ, hQN, hk⟩
  have hQeq : fixedPoints Q M = fixedPoints ↥(S N ⊔ P) M := by
    ext x
    rw [mem_fixedPoints_subgroup_iff, mem_fixedPoints_subgroup_iff]
    refine ⟨fun h => sup_le ((torusTorsion_le _).trans (hTQ.trans h)) (hPQ.trans h), fun h => ?_⟩
    rw [← hTP]
    exact sup_le (mem_fixedPoints_subgroup_iff.1
      (hFT (mem_fixedPoints_subgroup_iff.2 (le_sup_left.trans h)))) (le_sup_right.trans h)
  have hPN : P ≤ Subgroup.normalizer (S N : Set G) :=
    le_normalizer_torusTorsion (hPQ.trans hQN) _
  have : Finite ↥(S N ⊔ P) := by
    rw [sup_comm]
    refine Set.Finite.to_subtype ?_
    rw [Subgroup.coe_mul_of_left_le_normalizer_right P (S N) hPN]
    exact (Set.toFinite (P : Set G)).mul (finite_torusTorsion hG hT (pow_pos hp.pos N))
  rw [hQeq]
  exact hP p (S N ⊔ P) (IsPGroup.to_sup_of_normal_left' (isPGroup_torusTorsion p N) hPp hPN)

end Good

end TopComb
