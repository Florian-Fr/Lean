module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.Solvable
public import TopComb.CohenMacaulay.GeometricLatticeProperPart
public import TopComb.CohenMacaulay.Poset
public import TopComb.Nerve.Connectivity
public import TopComb.SubgroupComplexes.ConnectedComplexes
public import TopComb.SubgroupComplexes.PSubgroups
public import TopComb.SubgroupComplexes.Products

/-!
# Quillen's theorem on elementary abelian subgroups of solvable groups

Let `G` be a finite solvable group with a normal subgroup `N` such that the prime `p` does not divide
`|N|` and `G/N` is an elementary abelian `p`-group of order `p ^ (r + 1)`. For instance, `G` can be
a semidirect product `N ⋊ A` with an elementary abelian `p`-group `A` of rank `r + 1`.

* `TopComb.SubgroupComplexes.isConnBelow_elementaryAbove`: for an elementary abelian `p`-subgroup `E`
  of order `p ^ e` with `e ≤ r` the poset of the elementary abelian `p`-subgroups `F` with `E < F`
  is `(r - e - 1)`-connected.
* `TopComb.SubgroupComplexes.isHomotopyCohenMacaulay_elementaryPSubgroupPoset`: **the poset `A_p(G)`
  is homotopy Cohen–Macaulay.** Its dimension is `r`.
* `TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_elementaryPSubgroupPoset`:
  **`A_p(G)` is homotopy equivalent to a wedge of spheres of dimension `r`.** The number of the
  spheres is the absolute value of the reduced Euler characteristic.
* `TopComb.SubgroupComplexes.isHomotopyCohenMacaulay_elementaryPSubgroupPoset_semidirectProduct`:
  the case of a semidirect product `V ⋊ A`.
* `TopComb.SubgroupComplexes.isHomotopyCohenMacaulay_properPart_subgroup`: the poset of the proper
  nontrivial subgroups of an elementary abelian `p`-group is homotopy Cohen–Macaulay.

The hypotheses are stated for elements of `G`: `g h g⁻¹ h⁻¹ ∈ N` and `g ^ p ∈ N`.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial `p`-subgroups of a group*, Adv. Math.
  28 (1978), 101–128.
-/

@[expose] public section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike TopologicalSpace
open scoped ContinuousMap Pointwise

namespace TopComb.SubgroupComplexes

variable {p : ℕ}

/-! ### Abelian groups of operators -/

section Operators

variable {G : Type*} [Group G]

/-- Let `N` be an abelian minimal normal subgroup of a finite group `G = N S`, where `S` is an
elementary abelian `p`-group. If `E` is a subgroup of `S` whose index in `S` is greater than `p`,
then the centre of `G` contains an element of `S` that is not in `E`.

The endomorphisms of `N` that are given by conjugation with elements of `S` generate a commutative
ring without zero divisors, since kernels of its elements are normal in `G`. This ring has at most
`p` elements `x` with `x ^ p = 1`. -/
theorem exists_mem_center_notMem [Finite G] [Fact p.Prime] {N S E : Subgroup G} [N.Normal]
    (hN : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) (hNbot : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M ≠ ⊥ → M = N)
    (hS : IsElementaryAbelianSubgroup p S) (hNS : N ⊔ S = ⊤)
    (hE : Nat.card E * p < Nat.card S) :
    ∃ z ∈ S, z ∉ E ∧ ∀ g : G, z * g = g * z := by
  classical
  by_contra hcon
  push Not at hcon
  let _ : CommGroup N := { (inferInstance : Group N) with
    mul_comm := fun x y => Subtype.ext (hN x x.2 y y.2) }
  let ρ : S → AddMonoid.End (Additive N) := fun s =>
    { toFun := fun x => Additive.ofMul ⟨s.1 * (x.toMul).1 * s.1⁻¹,
        Subgroup.Normal.conj_mem x.toMul.1 x.toMul.2 s.1⟩
      map_zero' := by
        refine congrArg Additive.ofMul (Subtype.ext ?_)
        change s.1 * 1 * s.1⁻¹ = 1
        group
      map_add' := fun x y => by
        refine congrArg Additive.ofMul (Subtype.ext ?_)
        change s.1 * ((x.toMul).1 * (y.toMul).1) * s.1⁻¹ =
          (s.1 * (x.toMul).1 * s.1⁻¹) * (s.1 * (y.toMul).1 * s.1⁻¹)
        group }
  have hρ (s : S) (x : Additive N) : ((ρ s x).toMul).1 = s.1 * (x.toMul).1 * s.1⁻¹ := rfl
  have hρmul (s t : S) : ρ (s * t) = ρ s * ρ t := by
    ext x
    change (s.1 * t.1) * (x.toMul).1 * (s.1 * t.1)⁻¹ =
      s.1 * (t.1 * (x.toMul).1 * t.1⁻¹) * s.1⁻¹
    group
  have hρone : ρ 1 = 1 := by
    ext x
    change (1 : G) * (x.toMul).1 * (1 : G)⁻¹ = (x.toMul).1
    group
  have hcomm : ∀ a ∈ Set.range ρ, ∀ b ∈ Set.range ρ, a * b = b * a := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    rw [← hρmul, ← hρmul]
    exact congrArg ρ (Subtype.ext (hS.1 s s.2 t t.2))
  let R := Subring.closure (Set.range ρ)
  have hRc : IsMulCommutative R := Subring.isMulCommutative_closure fun a ha b hb _ =>
    hcomm a ha b hb
  let _ : CommRing R := { (inferInstance : Ring R) with mul_comm := hRc.is_comm.comm }
  let φ₀ : S → R := fun s => ⟨ρ s, Subring.subset_closure ⟨s, rfl⟩⟩
  have hR (a : R) (s : S) (x : Additive N) : a.1 (ρ s x) = ρ s (a.1 x) := by
    have := congrArg (fun b : R => b.1 x) (mul_comm a (φ₀ s))
    exact this
  -- the elements of `R` different from zero are injective
  have hinj (a : R) (ha : a ≠ 0) (x : Additive N) (hx : a.1 x = 0) : x = 0 := by
    let K : Subgroup G :=
      { carrier := {g | ∃ h : g ∈ N, a.1 (Additive.ofMul ⟨g, h⟩) = 0}
        mul_mem' := by
          rintro g g' ⟨h, hg⟩ ⟨h', hg'⟩
          refine ⟨N.mul_mem h h', ?_⟩
          have := map_add a.1 (Additive.ofMul (⟨g, h⟩ : N)) (Additive.ofMul ⟨g', h'⟩)
          rw [hg, hg', add_zero] at this
          exact this
        one_mem' := ⟨N.one_mem, map_zero a.1⟩
        inv_mem' := by
          rintro g ⟨h, hg⟩
          refine ⟨N.inv_mem h, ?_⟩
          have := map_neg a.1 (Additive.ofMul (⟨g, h⟩ : N))
          rw [hg, neg_zero] at this
          exact this }
    have hKN : K ≤ N := fun g h => h.1
    have hKn : K.Normal := by
      rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hNS]
      refine sup_le (fun n hn => ?_) fun s hs => ?_
      · refine Subgroup.mem_normalizer_iff.2 fun g => ?_
        have h (g : G) (hg : g ∈ N) : n * g * n⁻¹ = g := by
          rw [hN n hn g hg, mul_inv_cancel_right]
        constructor
        · intro hg
          rwa [h g (hKN hg)]
        · intro hg
          have hgN : g ∈ N := by
            have := N.mul_mem (N.mul_mem (N.inv_mem hn) (hKN hg)) hn
            simpa [mul_assoc] using this
          rwa [h g hgN] at hg
      · refine conj_smul_eq_self_iff.1 (Subgroup.eq_of_le_of_card_ge ?_
          (natCard_conj_smul s K).ge)
        rintro _ ⟨g, ⟨hg, hg'⟩, rfl⟩
        refine ⟨Subgroup.Normal.conj_mem g hg s, ?_⟩
        have := hR a ⟨s, hs⟩ (Additive.ofMul ⟨g, hg⟩)
        rw [hg', map_zero] at this
        exact this
    by_contra hx₀
    have hK : K ≠ ⊥ := fun h => hx₀ (by
      have : (x.toMul).1 ∈ K := ⟨x.toMul.2, hx⟩
      rw [h, Subgroup.mem_bot] at this
      exact congrArg Additive.ofMul (Subtype.ext this : x.toMul = 1))
    have hKe := hmin K hKn hKN hK
    refine ha (Subtype.ext (AddMonoidHom.ext fun y => ?_))
    have : (y.toMul).1 ∈ K := by
      rw [hKe]
      exact y.toMul.2
    exact this.2
  have hzero (a b : R) (hab : a * b = 0) : a = 0 ∨ b = 0 := by
    by_contra h
    push Not at h
    refine h.2 (Subtype.ext (AddMonoidHom.ext fun x => hinj a h.1 _ ?_))
    have := congrArg (fun c : R => c.1 x) hab
    exact this
  have : NoZeroDivisors R := ⟨hzero _ _⟩
  have : Nontrivial R := by
    obtain ⟨n, hn₁⟩ := N.ne_bot_iff_exists_ne_one.1 hNbot
    refine ⟨1, 0, fun h => hn₁ ?_⟩
    have := congrArg (fun c : R => (c.1 (Additive.ofMul n)).toMul) h
    exact this
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  -- the kernel of the action is contained in `E`
  let φ : S →* Rˣ := MonoidHom.toHomUnits
    { toFun := φ₀
      map_one' := Subtype.ext hρone
      map_mul' := fun s t => Subtype.ext (hρmul s t) }
  have hφ (s : S) : ((φ s : Rˣ) : R) = φ₀ s := rfl
  have hker : φ.ker.map S.subtype ≤ E := by
    rintro _ ⟨s, hs, rfl⟩
    by_contra hsE
    obtain ⟨g, hg⟩ := hcon s.1 s.2 hsE
    refine hg ?_
    have hc : N ⊔ S ≤ Subgroup.centralizer {s.1} := by
      refine sup_le (fun n hn => ?_) fun t ht => ?_
      · rw [Subgroup.mem_centralizer_singleton_iff]
        have h₁ : ρ s = 1 := by
          have := congrArg (fun u : Rˣ => (u : R).1) (MonoidHom.mem_ker.1 hs)
          exact this
        have h₂ := congrArg (fun f : AddMonoid.End (Additive N) =>
          ((f (Additive.ofMul ⟨n, hn⟩)).toMul).1) h₁
        change s.1 * n * s.1⁻¹ = n at h₂
        exact (mul_inv_eq_iff_eq_mul.1 h₂).symm
      · rw [Subgroup.mem_centralizer_singleton_iff]
        exact hS.1 t ht s s.2
    rw [hNS] at hc
    exact (Subgroup.mem_centralizer_singleton_iff.1 (hc (Subgroup.mem_top g))).symm
  have hrange : Nat.card φ.range ≤ p := by
    have hp : p.Prime := Fact.out
    have hmem (u : φ.range) : (u.1 : R) ∈ (Polynomial.nthRoots p (1 : R)).toFinset := by
      obtain ⟨_, s, rfl⟩ := u
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hp.pos]
      have h : s ^ p = 1 := Subtype.ext (hS.2 s.1 s.2)
      rw [← Units.val_pow_eq_pow_val, ← Units.val_one]
      refine congrArg Units.val ?_
      change φ s ^ p = 1
      rw [← map_pow, h, map_one]
    refine (Nat.card_le_card_of_injective (fun u : φ.range =>
      (⟨u.1, hmem u⟩ : (Polynomial.nthRoots p (1 : R)).toFinset))
      fun u v h => Subtype.ext (Units.ext (congrArg Subtype.val h))).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots p 1)
  have h₁ : Nat.card φ.ker ≤ Nat.card E := by
    rw [← Subgroup.card_map_of_injective S.subtype_injective]
    exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hker)
  have h₂ := φ.ker.card_mul_index
  rw [Subgroup.index_ker] at h₂
  have := Nat.mul_le_mul h₁ hrange
  omega

end Operators

/-! ### Elementary abelian subgroups that contain a given one -/

section Above

variable {G : Type*} [Group G]

theorem _root_.TopComb.IsElementaryAbelianSubgroup.isPGroup {E : Subgroup G}
    (hE : IsElementaryAbelianSubgroup p E) : IsPGroup p E :=
  fun x => ⟨1, Subtype.ext (by rw [pow_one]; exact hE.2 x x.2)⟩

theorem _root_.TopComb.IsElementaryAbelianSubgroup.mono {E F : Subgroup G} (hF : IsElementaryAbelianSubgroup p F)
    (h : E ≤ F) : IsElementaryAbelianSubgroup p E :=
  ⟨fun x hx y hy => hF.1 x (h hx) y (h hy), fun x hx => hF.2 x (h hx)⟩

/-- The product of an elementary abelian subgroup and the subgroup generated by an element `z` of
the centre with `z ^ p = 1` is elementary abelian. -/
theorem _root_.TopComb.IsElementaryAbelianSubgroup.sup_zpowers {E : Subgroup G}
    (hE : IsElementaryAbelianSubgroup p E) {z : G} (hz : ∀ g : G, z * g = g * z)
    (hzp : z ^ p = 1) : IsElementaryAbelianSubgroup p (E ⊔ Subgroup.zpowers z) := by
  have hc (n : ℤ) (g : G) : Commute (z ^ n) g := (show Commute z g from hz g).zpow_left n
  have : (Subgroup.zpowers z).Normal := ⟨by
    rintro _ ⟨n, rfl⟩ g
    exact ⟨n, by change z ^ n = g * z ^ n * g⁻¹; rw [← (hc n g).eq, mul_inv_cancel_right]⟩⟩
  constructor
  · intro x hx y hy
    obtain ⟨a, ha, _, ⟨m, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hx
    obtain ⟨b, hb, _, ⟨n, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hy
    exact ((show Commute a b from hE.1 a ha b hb).mul_right (hc n a).symm).mul_left
      (hc m _)
  · intro x hx
    obtain ⟨a, ha, _, ⟨m, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hx
    change (a * z ^ m) ^ p = 1
    rw [(hc m a).symm.mul_pow, hE.2 a ha, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, hzp, one_zpow, one_mul]

variable (p) in
/-- The poset of the elementary abelian `p`-subgroups `F` of `G` with `E < F`. -/
abbrev ElementaryAbove (E : Subgroup G) : Type _ :=
  {F : Subgroup G // E < F ∧ IsElementaryAbelianSubgroup p F}

theorem _root_.TopComb.IsElementaryAbelianSubgroup.subgroupOf {E : Subgroup G}
    (hE : IsElementaryAbelianSubgroup p E) (H : Subgroup G) :
    IsElementaryAbelianSubgroup p (E.subgroupOf H) :=
  ⟨fun x hx y hy => Subtype.ext (hE.1 x.1 hx y.1 hy), fun x hx => Subtype.ext (hE.2 x.1 hx)⟩

/-- The elementary abelian subgroups `F` of `G` with `E < F ≤ H` are the elementary abelian
subgroups of `H` that are greater than `E`. -/
def elementaryAboveSubgroupOfOrderIso {E H : Subgroup G} (hEH : E ≤ H) :
    ElementaryAbove p (E.subgroupOf H) ≃o {F : ElementaryAbove p E // F.1 ≤ H} where
  toFun F := ⟨⟨F.1.map H.subtype, by
      refine lt_of_le_of_ne ?_ fun h => F.2.1.ne ?_
      · exact (Subgroup.map_subgroupOf_eq_of_le hEH).symm.trans_le (Subgroup.map_mono F.2.1.le)
      · exact (congrArg (Subgroup.subgroupOf · H) h).trans
          (Subgroup.comap_map_eq_self_of_injective H.subtype_injective F.1), F.2.2.map _⟩,
    Subgroup.map_subtype_le F.1⟩
  invFun F := ⟨F.1.1.subgroupOf H, by
      refine lt_of_le_of_ne (Subgroup.comap_mono F.1.2.1.le) fun h => F.1.2.1.ne ?_
      exact (Subgroup.map_subgroupOf_eq_of_le hEH).symm.trans
        ((congrArg (Subgroup.map H.subtype) h).trans (Subgroup.map_subgroupOf_eq_of_le F.2)),
    F.1.2.2.subgroupOf H⟩
  left_inv F := Subtype.ext (Subgroup.comap_map_eq_self_of_injective H.subtype_injective F.1)
  right_inv F := Subtype.ext (Subtype.ext (Subgroup.map_subgroupOf_eq_of_le F.2))
  map_rel_iff' := Subgroup.map_le_map_iff_of_injective H.subtype_injective

/-- If `z` is an element of the centre of `G` with `z ^ p = 1` that is not in `E`, then the poset of
the elementary abelian `p`-subgroups greater than `E` is contractible, through
`F ≤ F ⟨z⟩ ≥ E ⟨z⟩`. -/
theorem contractibleSpace_elementaryAbove {E : Subgroup G} (hE : IsElementaryAbelianSubgroup p E)
    {z : G} (hz : ∀ g : G, z * g = g * z) (hzp : z ^ p = 1) (hzE : z ∉ E) :
    ContractibleSpace (orderComplex (ElementaryAbove p E)).Realization := by
  classical
  let f : ElementaryAbove p E →o ElementaryAbove p E :=
    { toFun := fun F => ⟨F.1 ⊔ Subgroup.zpowers z, F.2.1.trans_le le_sup_left,
        F.2.2.sup_zpowers hz hzp⟩
      monotone' := fun F F' h => sup_le_sup_right (show F.1 ≤ F'.1 from h) _ }
  let F₀ : ElementaryAbove p E := ⟨E ⊔ Subgroup.zpowers z, lt_of_le_of_ne le_sup_left fun h =>
    hzE (h ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers z)), hE.sup_zpowers hz hzp⟩
  exact Nerve.contractibleSpace_realization_orderComplex_of_zigzag' f (OrderHom.const _ F₀) F₀
    (fun F => show F.1 ≤ F.1 ⊔ Subgroup.zpowers z from le_sup_left)
    (fun F => sup_le_sup_right F.2.1.le _) fun _ => le_rfl

/-- An elementary abelian `p`-subgroup and a normal subgroup whose order is prime to `p`
intersect trivially. -/
theorem inf_eq_bot_of_not_dvd [Finite G] [Fact p.Prime] {E M : Subgroup G}
    (hE : IsElementaryAbelianSubgroup p E) (hM : ¬ p ∣ Nat.card M) : M ⊓ E = ⊥ := by
  obtain ⟨n, hn⟩ := (natCard_eq_pow_iff_isPGroup p).2 hE.isPGroup
  refine disjoint_iff.1 (Subgroup.disjoint_of_coprime_natCard ?_)
  rw [hn]
  exact (((Fact.out : p.Prime).coprime_iff_not_dvd.2 hM).pow_left n).symm

/-- The order of an elementary abelian `p`-subgroup divides the index of a normal subgroup whose
order is prime to `p`. -/
theorem natCard_dvd_index [Finite G] [Fact p.Prime] {E M : Subgroup G} [M.Normal]
    (hE : IsElementaryAbelianSubgroup p E) (hM : ¬ p ∣ Nat.card M) : Nat.card E ∣ M.index := by
  rw [← Subgroup.relIndex_bot_left, ← inf_eq_bot_of_not_dvd hE hM, Subgroup.inf_relIndex_right]
  exact Subgroup.relIndex_dvd_index_of_normal M E

/-- The projection to the quotient by a normal subgroup whose order is prime to `p` preserves the
order of an elementary abelian `p`-subgroup. -/
theorem natCard_map_mk' [Finite G] [Fact p.Prime] {E M : Subgroup G} [M.Normal]
    (hE : IsElementaryAbelianSubgroup p E) (hM : ¬ p ∣ Nat.card M) :
    Nat.card (E.map (QuotientGroup.mk' M)) = Nat.card E := by
  rw [← Subgroup.relIndex_bot_left, ← Subgroup.relIndex_comap, MonoidHom.comap_bot,
    QuotientGroup.ker_mk', ← Subgroup.inf_relIndex_right, inf_eq_bot_of_not_dvd hE hM,
    Subgroup.relIndex_bot_left]

end Above

/-! ### Connectivity -/

section Connectivity

variable [Fact p.Prime]

/-- The base of the induction: `N` is trivial or a minimal normal subgroup. -/
theorem isConnBelow_elementaryAbove_of_minimal {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    {N : Subgroup G} [N.Normal] (hN : ¬ p ∣ Nat.card N)
    (hcomm : ∀ g h : G, g * h * g⁻¹ * h⁻¹ ∈ N) (hpow : ∀ g : G, g ^ p ∈ N)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M ≠ ⊥ → M = N) {r e : ℕ}
    (hr : N.index = p ^ (r + 1)) {E : Subgroup G} (hE : IsElementaryAbelianSubgroup p E)
    (he : Nat.card E = p ^ e) (her : e ≤ r) :
    IsConnBelow (r - e) (orderComplex (ElementaryAbove p E)).Realization := by
  classical
  have hp : p.Prime := Fact.out
  have hG : Nat.card N * p ^ (r + 1) = Nat.card G := by rw [← hr, Subgroup.card_mul_index]
  obtain ⟨S, hES⟩ := hE.isPGroup.exists_le_sylow
  have hSc : Nat.card S = p ^ (r + 1) := by
    rw [S.card_eq_multiplicity, ← hG, Nat.factorization_mul (Nat.card_pos).ne'
      (pow_pos hp.pos _).ne', Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hN,
      hp.factorization_pow, Finsupp.single_eq_same, zero_add]
  have hSN : N ⊓ S = ⊥ := disjoint_iff.1 (Subgroup.disjoint_of_coprime_natCard <| by
    rw [hSc]
    exact ((hp.coprime_iff_not_dvd.2 hN).pow_left _).symm)
  have hS : IsElementaryAbelianSubgroup p S.1 := by
    refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
    · have h : x * y * x⁻¹ * y⁻¹ ∈ N ⊓ S := ⟨hcomm x y,
        S.1.mul_mem (S.1.mul_mem (S.1.mul_mem hx hy) (S.1.inv_mem hx)) (S.1.inv_mem hy)⟩
      rw [hSN, Subgroup.mem_bot] at h
      exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h)
    · have h : x ^ p ∈ N ⊓ S := ⟨hpow x, S.1.pow_mem hx p⟩
      rwa [hSN, Subgroup.mem_bot] at h
  have hNS : N ⊔ S = ⊤ := by
    refine Subgroup.eq_top_of_card_eq _ (le_antisymm (Subgroup.card_le_card_group _) ?_)
    rw [← hG, ← hSc]
    have h₁ : Nat.card N ∣ Nat.card (N ⊔ S : Subgroup G) := Subgroup.card_dvd_of_le le_sup_left
    have h₂ : Nat.card S ∣ Nat.card (N ⊔ S : Subgroup G) := Subgroup.card_dvd_of_le le_sup_right
    refine Nat.le_of_dvd Nat.card_pos (Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ h₁ h₂)
    rw [hSc]
    exact ((hp.coprime_iff_not_dvd.2 hN).pow_left _).symm
  obtain rfl | her := her.eq_or_lt
  · rw [Nat.sub_self]
    refine (isConnBelow_zero _).2 ⟨AbstractSimplicialComplex.vertex (orderComplex (ElementaryAbove p E))
      ⟨S.1, lt_of_le_of_ne hES fun h => ?_, hS⟩⟩
    have := he.symm.trans ((congrArg (fun H : Subgroup G => Nat.card H) h).trans hSc)
    exact absurd (Nat.pow_right_injective hp.two_le this) (by omega)
  · suffices h : ∃ z ∈ S.1, z ∉ E ∧ ∀ g : G, z * g = g * z by
      obtain ⟨z, hzS, hzE, hz⟩ := h
      have := contractibleSpace_elementaryAbove hE hz (hS.2 z hzS) hzE
      exact IsConnBelow.of_contractibleSpace _
    by_cases hNbot : N = ⊥
    · have hSt : S.1 = ⊤ := by rwa [hNbot, bot_sup_eq] at hNS
      have hlt : E < S.1 := lt_of_le_of_ne hES fun h => by
        have := he.symm.trans ((congrArg (fun H : Subgroup G => Nat.card H) h).trans hSc)
        have := Nat.pow_right_injective hp.two_le this
        omega
      obtain ⟨z, hzS, hzE⟩ := (IsConcreteLE.lt_iff_le_and_exists.1 hlt).2
      exact ⟨z, hzS, hzE, fun g => hS.1 z hzS g (hSt ▸ Subgroup.mem_top g)⟩
    · refine exists_mem_center_notMem (N := N) ?_ hNbot hmin hS hNS ?_
      · have hlt := Group.IsSolvable.commutator_lt_of_ne_bot hNbot
        have h : ⁅N, N⁆ = ⊥ := by
          by_contra h
          exact hlt.ne (hmin _ inferInstance hlt.le h)
        intro x hx y hy
        have hxy := Subgroup.commutator_mem_commutator hx hy
        rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hxy
        exact hxy
      · rw [he, hSc, ← pow_succ]
        exact Nat.pow_lt_pow_right hp.one_lt (by omega)

/-- **Quillen's theorem on the connectivity of `A_p(G)` for solvable groups**, in a form for all
upper intervals. Let `G` be a finite solvable group with a normal subgroup `N` such that `p` does not
divide `|N|` and `G/N` is an elementary abelian `p`-group of order `p ^ (r + 1)`. Then for every
elementary abelian subgroup `E` of order `p ^ e`, where `e ≤ r`, the poset of the elementary abelian
`p`-subgroups `F` with `E < F` is `(r - e - 1)`-connected.

The proof is by induction on `|G|`. If `M` is a normal subgroup of `G` with `1 ≠ M < N`, the
statement holds for `G/M`, and for the subgroups `H` of `G` with `M ≤ H` such that `H/M` is
elementary abelian. Therefore the fiber lemma applies to the map `F ↦ F M / M`. -/
theorem isConnBelow_elementaryAbove {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    {N : Subgroup G} [N.Normal] (hN : ¬ p ∣ Nat.card N)
    (hcomm : ∀ g h : G, g * h * g⁻¹ * h⁻¹ ∈ N) (hpow : ∀ g : G, g ^ p ∈ N) {r e : ℕ}
    (hr : N.index = p ^ (r + 1)) {E : Subgroup G} (hE : IsElementaryAbelianSubgroup p E)
    (he : Nat.card E = p ^ e) (her : e ≤ r) :
    IsConnBelow (r - e) (orderComplex (ElementaryAbove p E)).Realization := by
  classical
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G N r e E with
  | _ n ih =>
  subst hn
  have hp : p.Prime := Fact.out
  by_cases hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M ≠ ⊥ → M = N
  · exact isConnBelow_elementaryAbove_of_minimal hN hcomm hpow hmin hr hE he her
  push Not at hmin
  obtain ⟨M, hM, hMN, hMbot, hMne⟩ := hmin
  have hMp : ¬ p ∣ Nat.card M := fun h => hN (h.trans (Subgroup.card_dvd_of_le hMN))
  let π := QuotientGroup.mk' M
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective M
  have hker : π.ker = M := QuotientGroup.ker_mk' M
  -- the quotient group satisfies the assumptions
  have hN' : ¬ p ∣ Nat.card (N.map π) := fun h => hN (h.trans (N.card_map_dvd π))
  have hNn : (N.map π).Normal := ‹N.Normal›.map π hπ
  have hcomm' : ∀ g h : G ⧸ M, g * h * g⁻¹ * h⁻¹ ∈ N.map π := fun g h => by
    obtain ⟨g, rfl⟩ := hπ g
    obtain ⟨h, rfl⟩ := hπ h
    exact ⟨_, hcomm g h, by simp⟩
  have hpow' : ∀ g : G ⧸ M, g ^ p ∈ N.map π := fun g => by
    obtain ⟨g, rfl⟩ := hπ g
    exact ⟨_, hpow g, map_pow π g p⟩
  have hr' : (N.map π).index = p ^ (r + 1) := by
    rw [N.index_map_eq hπ (hker.trans_le hMN), hr]
  have hlt : Nat.card (G ⧸ M) < Nat.card G := by
    rw [← Subgroup.index_eq_card, ← Subgroup.card_mul_index M]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      ((Subgroup.one_lt_card_iff_ne_bot M).2 hMbot)
  have hcard {F : Subgroup G} (hF : IsElementaryAbelianSubgroup p F) :
      Nat.card (F.map π) = Nat.card F := natCard_map_mk' hF hMp
  have hE' := hE.map π
  -- the projection
  let f : ElementaryAbove p E →o ElementaryAbove p (E.map π) :=
    { toFun := fun F => ⟨F.1.map π, lt_of_le_of_ne (Subgroup.map_mono F.2.1.le) fun h => by
          have h₁ := (hcard hE).symm.trans ((congrArg (fun H : Subgroup _ => Nat.card H) h).trans
            (hcard F.2.2))
          exact F.2.1.ne (Subgroup.eq_of_le_of_card_ge F.2.1.le h₁.ge), F.2.2.map π⟩
      monotone' := fun F F' h => Subgroup.map_mono (show F.1 ≤ F'.1 from h) }
  refine Nerve.isConnBelow_orderComplex_of_fibers f
    (ih _ hlt hN' hcomm' hpow' hr' hE' ((hcard hE).trans he) her rfl) fun Y => ?_
  -- the order of `Y`
  obtain ⟨y, hy⟩ := (natCard_eq_pow_iff_isPGroup p).2 Y.2.2.isPGroup
  have hyr : y ≤ r + 1 := by
    have := natCard_dvd_index Y.2.2 hN'
    rw [hy, hr'] at this
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 this
  have hey : e < y := by
    have := Set.ncard_lt_ncard (show (E.map π : Set (G ⧸ M)) ⊂ Y.1 from Y.2.1) (Set.toFinite _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at this
    change Nat.card (E.map π) < Nat.card Y.1 at this
    rw [hcard hE, he, hy] at this
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).1 this
  obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  -- the fiber over `Y`
  let H := Y.1.comap π
  have hMH : M ≤ H := hker.symm.trans_le (Y.1.ker_le_comap π)
  have hEH : E ≤ H := Subgroup.map_le_iff_le_comap.1 Y.2.1.le
  have hH : Nat.card H < Nat.card G := by
    refine lt_of_le_of_ne H.card_le_card_group fun h => hMne (le_antisymm hMN ?_)
    have hY : Y.1 = ⊤ := by
      rw [← Subgroup.map_comap_eq_self_of_surjective hπ Y.1, show Y.1.comap π = ⊤ from
        Subgroup.eq_top_of_card_eq _ h, Subgroup.map_top_of_surjective π hπ]
    have := inf_eq_bot_of_not_dvd Y.2.2 hN'
    rw [hY, inf_top_eq, Subgroup.map_eq_bot_iff, hker] at this
    exact this
  have hfib : IsConnBelow (y - e)
      (orderComplex {F : ElementaryAbove p E // f F ≤ Y}).Realization := by
    have hrel : (M.subgroupOf H).index = p ^ (y + 1) := by
      change M.relIndex H = _
      rw [← hker, ← MonoidHom.comap_bot, Subgroup.relIndex_comap,
        Subgroup.map_comap_eq_self_of_surjective hπ, Subgroup.relIndex_bot_left, hy]
    have key := ih _ hH (N := M.subgroupOf H) (E := E.subgroupOf H) (r := y) (e := e) (fun h => hMp
      (h.trans (by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hMH).toEquiv])))
      (fun g h => ?_) (fun g => ?_) hrel (hE.subgroupOf H)
      ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe hEH).toEquiv).trans he) (by omega) rfl
    · exact (IsConnBelow.homeomorph_iff (Nerve.orderComplexHomeomorphOfOrderIso
        ((elementaryAboveSubgroupOfOrderIso hEH).trans
          (Set.orderIsoOfEq {F : ElementaryAbove p E | F.1 ≤ H} {F | f F ≤ Y}
            (Set.ext fun F => (Subgroup.map_le_iff_le_comap (f := π) (H := Y.1)
              (K := F.1)).symm)))) _).1 key
    · rw [Subgroup.mem_subgroupOf, ← hker, MonoidHom.mem_ker]
      have h₁ := Y.2.2.1 (π g.1) g.2 (π h.1) h.2
      change π (g.1 * h.1 * g.1⁻¹ * h.1⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, h₁, mul_inv_cancel_right, mul_inv_cancel]
    · rw [Subgroup.mem_subgroupOf, ← hker, MonoidHom.mem_ker, Subgroup.coe_pow, map_pow]
      exact Y.2.2.2 (π g.1) g.2
  by_cases hyr' : y = r
  · refine .inl ⟨⟨fun z => ?_⟩, by rwa [← hyr']⟩
    have h₁ := Set.ncard_lt_ncard (show (Y.1 : Set (G ⧸ M)) ⊂ z.1.1 from z.2) (Set.toFinite _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h₁
    change Nat.card Y.1 < Nat.card z.1.1 at h₁
    have h₂ := Nat.le_of_dvd (pow_pos hp.pos _) (hr' ▸ natCard_dvd_index z.1.2.2 hN')
    rw [hy, hyr'] at h₁
    exact h₁.not_ge h₂
  · refine .inr ⟨y - e, r - (y + 1), by omega, hfib, ?_⟩
    have key := ih _ hlt hN' hcomm' hpow' hr' Y.2.2 hy (by omega) rfl
    refine (IsConnBelow.homeomorph_iff (Nerve.orderComplexHomeomorphOfOrderIso ?_) _).1 key
    exact
      { toFun := fun Z => ⟨⟨Z.1, Y.2.1.trans Z.2.1, Z.2.2⟩, Z.2.1⟩
        invFun := fun Z => ⟨Z.1.1, Z.2, Z.1.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }

end Connectivity

/-! ### Proper subgroups of elementary abelian groups -/

section Proper

/-- **The proper part of the subgroup lattice of an elementary abelian group.** Let `A` be a finite
abelian group with `x ^ p = 1` for all `x`. The poset of the subgroups different from `1` and `A` is
homotopy Cohen–Macaulay. It is isomorphic to the poset of the proper subspaces of a vector space over
the field with `p` elements. -/
theorem isHomotopyCohenMacaulay_properPart_subgroup [Fact p.Prime] {A : Type*} [CommGroup A]
    [Finite A] [DecidableEq (Subgroup A)] (hA : ∀ x : A, x ^ p = 1) :
    IsHomotopyCohenMacaulay
      (orderComplex {W : Subgroup A // W ≠ ⊥ ∧ W ≠ ⊤}).toPreAbstractSimplicialComplex := by
  classical
  let _ : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule (n := p)
    fun x => (congrArg Additive.ofMul (hA x.toMul) :)
  have : Finite (Additive A) := ‹Finite A›
  have : FiniteDimensional (ZMod p) (Additive A) := Module.Finite.of_finite
  let o : Subgroup A ≃o Submodule (ZMod p) (Additive A) :=
    (Subgroup.toAddSubgroup (G := A)).trans (AddSubgroup.toZModSubmodule (M := Additive A) p)
  let o' : {W : Subgroup A // W ≠ ⊥ ∧ W ≠ ⊤} ≃o
      {W : Submodule (ZMod p) (Additive A) // W ≠ ⊥ ∧ W ≠ ⊤} :=
    { toFun := fun W => ⟨o W.1, fun h => W.2.1 (o.injective (h.trans o.map_bot.symm)),
        fun h => W.2.2 (o.injective (h.trans o.map_top.symm))⟩
      invFun := fun W => ⟨o.symm W.1, fun h => W.2.1 (o.symm.injective (h.trans o.symm.map_bot.symm)),
        fun h => W.2.2 (o.symm.injective (h.trans o.symm.map_top.symm))⟩
      left_inv := fun W => Subtype.ext (o.symm_apply_apply W.1)
      right_inv := fun W => Subtype.ext (o.apply_symm_apply W.1)
      map_rel_iff' := o.le_iff_le }
  rw [isHomotopyCohenMacaulay_orderComplex_congr o']
  exact isHomotopyCohenMacaulay_orderComplex_submodule (ZMod p) (Additive A)

/-- For a finite elementary abelian `p`-subgroup `Y` of a group `G` the poset of the subgroups
`F ≠ 1` with `F < Y` is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_properSubgroups [Fact p.Prime] {G : Type*} [Group G]
    [DecidableEq (Subgroup G)] {Y : Subgroup G} [Finite Y] (hY : IsElementaryAbelianSubgroup p Y) :
    IsHomotopyCohenMacaulay
      (orderComplex {F : Subgroup G // F ≠ ⊥ ∧ F < Y}).toPreAbstractSimplicialComplex := by
  classical
  let _ : CommGroup Y := { (inferInstance : Group Y) with
    mul_comm := fun x y => Subtype.ext (hY.1 x x.2 y y.2) }
  let o : {F : Subgroup G // F ≠ ⊥ ∧ F < Y} ≃o {W : Subgroup Y // W ≠ ⊥ ∧ W ≠ ⊤} :=
    { toFun := fun F => ⟨F.1.subgroupOf Y, fun h => F.2.1 (by
          have h₂ := Subgroup.map_subgroupOf_eq_of_le F.2.2.le
          rw [h, Subgroup.map_bot] at h₂
          exact h₂.symm), fun h => F.2.2.not_ge (Subgroup.subgroupOf_eq_top.1 h)⟩
      invFun := fun W => ⟨W.1.map Y.subtype, fun h => W.2.1
          ((Subgroup.map_eq_bot_iff_of_injective _ Y.subtype_injective).1 h),
        lt_of_le_of_ne (Subgroup.map_subtype_le _) fun h => W.2.2
          ((Subgroup.comap_map_eq_self_of_injective Y.subtype_injective W.1).symm.trans
            ((congrArg (Subgroup.subgroupOf · Y) h).trans (Subgroup.subgroupOf_self Y)))⟩
      left_inv := fun F => Subtype.ext (Subgroup.map_subgroupOf_eq_of_le F.2.2.le)
      right_inv := fun W => Subtype.ext
        (Subgroup.comap_map_eq_self_of_injective Y.subtype_injective _)
      map_rel_iff' := fun {F F'} => ⟨fun h => by
          have := Subgroup.map_mono (f := Y.subtype) h
          exact (Subgroup.map_subgroupOf_eq_of_le F.2.2.le).symm.trans_le
            (this.trans_eq (Subgroup.map_subgroupOf_eq_of_le F'.2.2.le)),
        fun h => Subgroup.comap_mono h⟩ }
  rw [isHomotopyCohenMacaulay_orderComplex_congr o]
  exact isHomotopyCohenMacaulay_properPart_subgroup fun x => Subtype.ext (hY.2 x.1 x.2)

end Proper

/-! ### The Cohen–Macaulay property -/

section CohenMacaulay

variable [Fact p.Prime] {G : Type} [Group G] [Finite G]

/-- The chains of elementary abelian `p`-subgroups that are greater than `E` have at most
`r + 1 - e` elements. -/
theorem card_le_of_mem_orderComplex_elementaryAbove {N : Subgroup G} [N.Normal]
    (hN : ¬ p ∣ Nat.card N) {r e : ℕ} (hr : N.index = p ^ (r + 1)) {E : Subgroup G}
    (he : Nat.card E = p ^ e) {τ : Finset (ElementaryAbove p E)}
    (hτ : τ ∈ orderComplex (ElementaryAbove p E)) : τ.card ≤ r + 1 - e := by
  classical
  have hp : p.Prime := Fact.out
  have hF (F : ElementaryAbove p E) : ∃ k, Nat.card F.1 = p ^ k ∧ e < k ∧ k ≤ r + 1 := by
    obtain ⟨k, hk⟩ := (natCard_eq_pow_iff_isPGroup p).2 F.2.2.isPGroup
    refine ⟨k, hk, ?_, ?_⟩
    · by_contra h
      refine F.2.1.ne (Subgroup.eq_of_le_of_card_ge F.2.1.le ?_)
      rw [hk, he]
      exact Nat.pow_le_pow_right hp.pos (not_lt.1 h)
    · have := natCard_dvd_index F.2.2 hN
      rw [hk, hr] at this
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 this
  choose k hk hek hkr using hF
  rw [mem_orderComplex_iff] at hτ
  have hinj : Set.InjOn k (τ : Set (ElementaryAbove p E)) := by
    intro F hF F' hF' h
    have hc : Nat.card F.1 = Nat.card F'.1 := by rw [hk, hk, h]
    rcases hτ.2.total hF hF' with h | h
    · exact Subtype.ext (Subgroup.eq_of_le_of_card_ge h hc.ge)
    · exact (Subtype.ext (Subgroup.eq_of_le_of_card_ge h hc.le)).symm
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card (t := Finset.Ioc e (r + 1)) fun j hj => ?_).trans
    (Nat.card_Ioc e (r + 1)).le
  obtain ⟨F, -, rfl⟩ := Finset.mem_image.1 hj
  exact Finset.mem_Ioc.2 ⟨hek F, hkr F⟩

variable [Group.IsSolvable G] {N : Subgroup G} [N.Normal] (hN : ¬ p ∣ Nat.card N)
  (hcomm : ∀ g h : G, g * h * g⁻¹ * h⁻¹ ∈ N) (hpow : ∀ g : G, g ^ p ∈ N) {r : ℕ}
  (hr : N.index = p ^ (r + 1))

include hN hcomm hpow hr

theorem isConnBelowDim_elementaryAbove {E : Subgroup G} (hE : IsElementaryAbelianSubgroup p E) :
    IsConnBelowDim (orderComplex (ElementaryAbove p E)).toPreAbstractSimplicialComplex := by
  classical
  obtain ⟨e, he⟩ := (natCard_eq_pow_iff_isPGroup p).2 hE.isPGroup
  intro τ hτ
  have h₁ := card_le_of_mem_orderComplex_elementaryAbove hN hr he hτ
  have h₂ : 0 < τ.card := Finset.card_pos.2 (mem_orderComplex_iff.1 hτ).1
  have h := isConnBelow_elementaryAbove hN hcomm hpow hr hE he (by omega)
  exact (IsConnBelow.homeomorph_iff (Nerve.realizationHomeomorph _) _).1 (h.mono (by omega))

/-- **Quillen's theorem on `A_p(G)` for solvable groups** (D. Quillen, *Homotopy properties of the
poset of nontrivial `p`-subgroups of a group*, 1978). Let `G` be a finite solvable group
with a normal subgroup `N` such that `p` does not divide `|N|` and `G/N` is an elementary abelian
`p`-group. Then the poset `A_p(G)` of the nontrivial elementary abelian `p`-subgroups is homotopy
Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_elementaryPSubgroupPoset
    [DecidableEq (ElementaryPSubgroupPoset p G)] :
    IsHomotopyCohenMacaulay
      (orderComplex (ElementaryPSubgroupPoset p G)).toPreAbstractSimplicialComplex := by
  classical
  have hcard {F : Subgroup G} (hF : IsElementaryAbelianSubgroup p F) :=
    (natCard_eq_pow_iff_isPGroup p).2 hF.isPGroup
  have hbot : IsElementaryAbelianSubgroup p (⊥ : Subgroup G) := by
    simp [IsElementaryAbelianSubgroup]
  refine isHomotopyCohenMacaulay_orderComplex_of_intervals ?_ (fun Y => ?_) (fun X => ?_)
    fun X Y hXY => ?_
  · refine (isConnBelowDim_orderComplex_congr ?_).1
      (isConnBelowDim_elementaryAbove hN hcomm hpow hr hbot)
    exact
      { toFun := fun F => ⟨F.1, F.2.1.ne', hcard F.2.2, F.2.2⟩
        invFun := fun F => ⟨F.1, bot_lt_iff_ne_bot.2 F.2.1, F.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  · refine (isConnBelowDim_orderComplex_congr ?_).1
      (isHomotopyCohenMacaulay_properSubgroups Y.2.2.2).isConnBelowDim
    exact
      { toFun := fun F => ⟨⟨F.1, F.2.1, hcard (Y.2.2.2.mono F.2.2.le), Y.2.2.2.mono F.2.2.le⟩,
          F.2.2⟩
        invFun := fun F => ⟨F.1.1, F.1.2.1, F.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  · refine (isConnBelowDim_orderComplex_congr ?_).1
      (isConnBelowDim_elementaryAbove hN hcomm hpow hr X.2.2.2)
    exact
      { toFun := fun F => ⟨⟨F.1, (bot_le.trans_lt F.2.1).ne', hcard F.2.2, F.2.2⟩, F.2.1⟩
        invFun := fun F => ⟨F.1.1, F.2, F.1.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  · have hfin : ∀ τ ∈ orderComplex {F : Subgroup G // F ≠ ⊥ ∧ F < Y.1},
        τ.card ≤ Nat.card {F : Subgroup G // F ≠ ⊥ ∧ F < Y.1} := fun τ _ => by
      have := Fintype.ofFinite {F : Subgroup G // F ≠ ⊥ ∧ F < Y.1}
      rw [Nat.card_eq_fintype_card]
      exact τ.card_le_univ
    refine (isConnBelowDim_orderComplex_congr ?_).1 (isHomotopyCohenMacaulay_orderComplex_Ioi hfin
      (isHomotopyCohenMacaulay_properSubgroups Y.2.2.2) ⟨X.1, X.2.1, hXY⟩).isConnBelowDim
    exact
      { toFun := fun F => ⟨⟨F.1.1, F.1.2.1, hcard (Y.2.2.2.mono F.1.2.2.le),
          Y.2.2.2.mono F.1.2.2.le⟩, F.2, F.1.2.2⟩
        invFun := fun F => ⟨⟨F.1.1, F.1.2.1, F.2.2⟩, F.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }

/-- **The homotopy type of `A_p(G)` for solvable groups** (D. Quillen, 1978). Let `G` be a finite
solvable group with a normal subgroup `N` such that `p` does not divide `|N|` and `G/N` is an
elementary abelian `p`-group of order `p ^ (r + 1)`. Then `A_p(G)` is homotopy equivalent to a wedge
of spheres of dimension `r`, whose number is the absolute value of the reduced Euler
characteristic. -/
theorem nonempty_homotopyEquiv_sphereBouquet_elementaryPSubgroupPoset :
    Nonempty ((orderComplex (ElementaryPSubgroupPoset p G)).Realization ≃ₕ TopCat.sphereBouquet
      (orderComplex (ElementaryPSubgroupPoset p G)).reducedEulerChar.natAbs r) := by
  classical
  have hbot : IsElementaryAbelianSubgroup p (⊥ : Subgroup G) := by
    simp [IsElementaryAbelianSubgroup]
  let o : ElementaryAbove p (⊥ : Subgroup G) ≃o ElementaryPSubgroupPoset p G :=
    { toFun := fun F => ⟨F.1, F.2.1.ne', (natCard_eq_pow_iff_isPGroup p).2 F.2.2.isPGroup, F.2.2⟩
      invFun := fun F => ⟨F.1, bot_lt_iff_ne_bot.2 F.2.1, F.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have he : Nat.card (⊥ : Subgroup G) = p ^ 0 := by simp
  have hfin : Finite (Face (orderComplex (ElementaryPSubgroupPoset p G))) :=
    Finite.of_injective (fun σ => σ.1) Subtype.val_injective
  refine (nonempty_homotopyEquiv_sphereBouquet_of_isConnBelow _ (fun σ hσ => ?_)
    ((IsConnBelow.homeomorph_iff (Nerve.orderComplexHomeomorphOfOrderIso o) _).1
      (isConnBelow_elementaryAbove hN hcomm hpow hr hbot he (Nat.zero_le r)))).2
  have h : σ.map o.symm.toEquiv.toEmbedding ∈ orderComplex (ElementaryAbove p (⊥ : Subgroup G)) := by
    rw [mem_orderComplex_iff] at hσ ⊢
    refine ⟨hσ.1.map, ?_⟩
    rw [Finset.coe_map]
    exact hσ.2.image_of_map_rel _ _ _ fun _ _ h => o.symm.monotone h
  have := card_le_of_mem_orderComplex_elementaryAbove hN hr he h
  rwa [Finset.card_map] at this

end CohenMacaulay

/-! ### Semidirect products -/

section SemidirectProduct

variable [Fact p.Prime] {V A : Type} [Group V] [CommGroup A] [Finite V] [Finite A]
  [Group.IsSolvable V] (φ : A →* MulAut V)

omit [Fact p.Prime] in
/-- The image of `V` in the semidirect product `V ⋊ A` satisfies the hypotheses of the theorems
above. -/
theorem exists_normal_of_semidirectProduct (hV : ¬ p ∣ Nat.card V) (hA : ∀ a : A, a ^ p = 1) :
    Finite (V ⋊[φ] A) ∧ Group.IsSolvable (V ⋊[φ] A) ∧ ∃ N : Subgroup (V ⋊[φ] A), N.Normal ∧
      ¬ p ∣ Nat.card N ∧ (∀ g h : V ⋊[φ] A, g * h * g⁻¹ * h⁻¹ ∈ N) ∧
        (∀ g : V ⋊[φ] A, g ^ p ∈ N) ∧ N.index = Nat.card A := by
  have hr := SemidirectProduct.range_inl_eq_ker_rightHom (φ := φ)
  refine ⟨.of_equiv _ SemidirectProduct.equivProd.symm, Group.isSolvable_of_ker_le_range
    SemidirectProduct.inl SemidirectProduct.rightHom hr.ge, SemidirectProduct.inl.range,
    hr ▸ inferInstance, ?_, fun g h => ?_, fun g => ?_, ?_⟩
  · rwa [← Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inl_injective).toEquiv]
  · rw [hr, MonoidHom.mem_ker]
    simp only [map_mul, map_inv]
    rw [mul_right_comm, mul_inv_cancel_right, mul_inv_cancel]
  · rw [hr, MonoidHom.mem_ker, map_pow, hA]
  · rw [hr, Subgroup.index_ker, MonoidHom.range_eq_top.2 SemidirectProduct.rightHom_surjective,
      Subgroup.card_top]

/-- **Quillen's theorem for semidirect products** `V ⋊ A` (D. Quillen, 1978) of a finite solvable
group `V` of order prime to `p` and a finite elementary abelian `p`-group `A ≠ 1`: the poset
`A_p(V ⋊ A)` is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_elementaryPSubgroupPoset_semidirectProduct [Nontrivial A]
    [DecidableEq (ElementaryPSubgroupPoset p (V ⋊[φ] A))] (hV : ¬ p ∣ Nat.card V)
    (hA : ∀ a : A, a ^ p = 1) : IsHomotopyCohenMacaulay
      (orderComplex (ElementaryPSubgroupPoset p (V ⋊[φ] A))).toPreAbstractSimplicialComplex := by
  obtain ⟨_, _, N, _, h₁, h₂, h₃, h₄⟩ := exists_normal_of_semidirectProduct φ hV hA
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p)).1 fun a : A => ⟨1, by rw [pow_one, hA]⟩
  obtain _ | r := k
  · exact absurd hk (by rw [pow_zero]; exact Finite.one_lt_card.ne')
  · exact isHomotopyCohenMacaulay_elementaryPSubgroupPoset h₁ h₂ h₃ (h₄.trans hk)

/-- The poset `A_p(V ⋊ A)` for a finite solvable group `V` of order prime to `p` and an elementary
abelian `p`-group `A` of order `p ^ (r + 1)` is homotopy equivalent to a wedge of spheres of
dimension `r`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_elementaryPSubgroupPoset_semidirectProduct
    (hV : ¬ p ∣ Nat.card V) (hA : ∀ a : A, a ^ p = 1) {r : ℕ} (hr : Nat.card A = p ^ (r + 1)) :
    Nonempty ((orderComplex (ElementaryPSubgroupPoset p (V ⋊[φ] A))).Realization ≃ₕ
      TopCat.sphereBouquet
        (orderComplex (ElementaryPSubgroupPoset p (V ⋊[φ] A))).reducedEulerChar.natAbs r) := by
  obtain ⟨_, _, N, _, h₁, h₂, h₃, h₄⟩ := exists_normal_of_semidirectProduct φ hV hA
  exact nonempty_homotopyEquiv_sphereBouquet_elementaryPSubgroupPoset h₁ h₂ h₃ (h₄.trans hr)

end SemidirectProduct

end TopComb.SubgroupComplexes
