module

public import TopComb.BurnsideRingLie.TorusExtensions
public import Mathlib.GroupTheory.Sylow

/-!
# Equal prime ideals over a prime `p`

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Proposition IV.(4.7) (p. 253). Let `G` be
a compact Lie group and `p` a prime number.

* `le_normalizer_of_not_dvd_index`: let `K ⊴ P` be closed subgroups such that `P/K` is a finite
  `p`-group and `p` does not divide the order of `K/K₀`; then `NP ⊆ NK`;
* `LieBurnsideRing.exists_extension_of_primeIdeal_eq` ((4.7)): if `q(H, p) = q(K, p)`, where `NH/H`
  and `NK/K` are finite, `p ∤ |NH/H|` and `p ∤ |K/K₀|`, then, up to conjugation, `K ⊴ H` and
  `H/K` is a finite `p`-group.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise

namespace TopComb

section Group

variable {G : Type*} [Group G] {p k : ℕ} {K P C : Subgroup G}

/-- Let `K ⊴ P` with `P/K` a finite `p`-group, and let `x` normalize `P`. If `xKx⁻¹` contains a
subgroup `C` whose index in `K` is prime to `p`, then `K ⊆ xKx⁻¹`: the index of
`K ∩ xKx⁻¹` in `K` is a power of `p` and divides the index of `C`. -/
theorem le_map_conj_of_not_dvd_relIndex (hp : p.Prime) (hKP : K ≤ P)
    (hPK : P ≤ Subgroup.normalizer (K : Set G)) (hk : K.relIndex P = p ^ k)
    (hC : ¬ p ∣ C.relIndex K) {x : G} (hx : x ∈ Subgroup.normalizer (P : Set G))
    (hCx : C ≤ K.map (MulAut.conj x).toMonoidHom) : K ≤ K.map (MulAut.conj x).toMonoidHom := by
  set K' := K.map (MulAut.conj x).toMonoidHom with hK'
  have hP : P.map (MulAut.conj x).toMonoidHom = P := map_conj_eq_of_mem_normalizer hx
  have hK'P : K' ≤ P := hP ▸ Subgroup.map_mono hKP
  have hK'k : K'.relIndex P = p ^ k := by
    conv_lhs => rw [← hP, hK', Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj x).injective]
    exact hk
  have hK'n : (K'.subgroupOf P).Normal := by
    refine (Subgroup.normal_subgroupOf_iff_le_normalizer hK'P).2 ?_
    conv_lhs => rw [← hP]
    exact (Subgroup.map_mono hPK).trans (Subgroup.le_normalizer_map _)
  have h₁ : K'.relIndex K ∣ p ^ k := by
    rw [← hK'k, ← Subgroup.relIndex_subgroupOf hKP]
    exact Subgroup.relIndex_dvd_index_of_normal _ _
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 h₁
  have h₂ : K'.relIndex K ∣ C.relIndex K := Subgroup.relIndex_dvd_of_le_left K hCx
  rcases j with _ | j
  · exact Subgroup.relIndex_eq_one.1 (hj.trans (pow_zero p))
  · exact absurd ((dvd_pow_self p (Nat.succ_ne_zero j)).trans (hj ▸ h₂)) hC

/-- **Preimages of Sylow groups**: if `NK/K` is finite, there is a subgroup `K ⊆ P ⊆ NK` such that
`P/K` is a `p`-group and the index of `P` in `NK` is prime to `p`. -/
theorem exists_sylow_preimage (hp : p.Prime)
    (hfin : K.relIndex (Subgroup.normalizer (K : Set G)) ≠ 0) :
    ∃ P : Subgroup G, K ≤ P ∧ P ≤ Subgroup.normalizer (K : Set G) ∧
      (∃ k, K.relIndex P = p ^ k) ∧ ¬ p ∣ P.relIndex (Subgroup.normalizer (K : Set G)) := by
  have : Fact p.Prime := ⟨hp⟩
  set N := Subgroup.normalizer (K : Set G)
  have : Finite (N ⧸ K.subgroupOf N) := Nat.finite_of_card_ne_zero hfin
  let S : Sylow p (N ⧸ K.subgroupOf N) := default
  let f := QuotientGroup.mk' (K.subgroupOf N)
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  let S' : Subgroup N := (S : Subgroup (N ⧸ K.subgroupOf N)).comap f
  have hPN : S'.map N.subtype ≤ N := Subgroup.map_subtype_le S'
  have hsub : (S'.map N.subtype).subgroupOf N = S' := subgroupOf_map_subtype_self N S'
  have hKS : K.subgroupOf N ≤ S' := fun x hx => by
    change f x ∈ (S : Subgroup (N ⧸ K.subgroupOf N))
    rw [show f x = 1 from (QuotientGroup.eq_one_iff _).2 hx]
    exact one_mem _
  have hKP : K ≤ S'.map N.subtype := fun x hx =>
    ⟨⟨x, Subgroup.le_normalizer hx⟩, hKS (Subgroup.mem_subgroupOf.2 hx), rfl⟩
  refine ⟨S'.map N.subtype, hKP, hPN, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 S.isPGroup
    refine ⟨k, ?_⟩
    rw [← Subgroup.relIndex_subgroupOf hPN, hsub]
    have : K.subgroupOf N = (⊥ : Subgroup (N ⧸ K.subgroupOf N)).comap f := by
      rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
    conv_lhs => rw [this]
    rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective hf,
      Subgroup.relIndex_bot_left]
    exact hk
  · rw [Subgroup.relIndex, hsub, Subgroup.index_comap_of_surjective _ hf]
    exact S.not_dvd_index

end Group

section Topological

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p k : ℕ}
  {K P : Subgroup G}

/-- Let `K ⊆ P` be closed of finite index and let `x` normalize `P`. Then `xK₀x⁻¹ ⊆ K` for the
identity component `K₀` of `K`: the identity components of `K` and of `P` agree. -/
theorem map_conj_connectedComponent_le (hK : IsClosed (K : Set G)) (hKP : K ≤ P)
    (hfin : K.relIndex P ≠ 0) {x : G} (hx : x ∈ Subgroup.normalizer (P : Set G)) :
    ((Subgroup.connectedComponentOfOne K).map K.subtype).map (MulAut.conj x).toMonoidHom ≤ K := by
  have hcl : IsClosed (K.subgroupOf P : Set P) := hK.preimage continuous_subtype_val
  have : (K.subgroupOf P).FiniteIndex := ⟨hfin⟩
  have hop : IsOpen (K.subgroupOf P : Set P) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl
  let f : K → P := fun y => ⟨x * y * x⁻¹, (Subgroup.mem_normalizer_iff.1 hx _).1 (hKP y.2)⟩
  have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have hpre : IsPreconnected (f '' connectedComponent (1 : K)) :=
    isPreconnected_connectedComponent.image f hf.continuousOn
  have hsub := hpre.subset_isClopen ⟨hcl, hop⟩
    ⟨f 1, ⟨1, mem_connectedComponent, rfl⟩, by
      change x * ((1 : K) : G) * x⁻¹ ∈ K
      simp⟩
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact hsub ⟨y, hy, rfl⟩

/-- Let `K ⊴ P` be closed subgroups such that `P/K` is a finite `p`-group, and suppose that `p` does
not divide the order of `K/K₀`. Then `NP ⊆ NK` (tom Dieck, *Transformation Groups*, proof of
IV.(4.7) (p. 253)). -/
theorem le_normalizer_of_not_dvd_index (hp : p.Prime) (hK : IsClosed (K : Set G)) (hKP : K ≤ P)
    (hPK : P ≤ Subgroup.normalizer (K : Set G)) (hk : K.relIndex P = p ^ k)
    (hK₀ : ¬ p ∣ (Subgroup.connectedComponentOfOne K).index) :
    Subgroup.normalizer (P : Set G) ≤ Subgroup.normalizer (K : Set G) := by
  set C := (Subgroup.connectedComponentOfOne K).map K.subtype
  have hC : ¬ p ∣ C.relIndex K := by
    rwa [Subgroup.relIndex, subgroupOf_map_subtype_self]
  have key : ∀ x ∈ Subgroup.normalizer (P : Set G), K ≤ K.map (MulAut.conj x).toMonoidHom :=
    fun x hx => by
      refine le_map_conj_of_not_dvd_relIndex hp hKP hPK hk hC hx ?_
      have h := map_conj_connectedComponent_le hK hKP (hk ▸ pow_ne_zero _ hp.ne_zero)
        (inv_mem hx)
      have h' := Subgroup.map_mono (f := (MulAut.conj x).toMonoidHom) h
      rwa [map_conj_map_conj, mul_inv_cancel, map_conj_one] at h'
  intro x hx
  refine mem_normalizer_of_map_conj_eq (le_antisymm ?_ (key x hx))
  have h := Subgroup.map_mono (f := (MulAut.conj x).toMonoidHom) (key x⁻¹ (inv_mem hx))
  rwa [map_conj_map_conj, mul_inv_cancel, map_conj_one] at h

end Topological

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

attribute [local instance] finiteFixedOrbits_of_fact

namespace LieBurnsideRing

/-- **Equal prime ideals over `p`** (tom Dieck, *Transformation Groups*, Proposition IV.(4.7)
(p. 253)): let `q(H, p) = q(K, p)` for a prime number `p` and `(H), (K) ∈ φ(G)`, where `p` divides
neither `|NH/H|` nor the order of `K/K₀`, the group of components of `K`. Then there is a conjugate
`H'` of `H` such that `K ⊴ H'` and `H'/K` is a finite `p`-group. -/
theorem exists_extension_of_primeIdeal_eq {p : ℕ} (hp : p.Prime) {H K : SubgroupSpace G}
    [Finite (NormalizerQuotient H.toSubgroup)] [Finite (NormalizerQuotient K.toSubgroup)]
    (h : primeIdeal H p = primeIdeal K p) (hH : ¬ p ∣ Nat.card (NormalizerQuotient H.toSubgroup))
    (hK : ¬ p ∣ (Subgroup.connectedComponentOfOne K.toSubgroup).index) :
    ∃ g : G, K ≤ g • H ∧
      (g • H).toSubgroup ≤ Subgroup.normalizer (K.toSubgroup : Set G) ∧
        ∃ k, K.toSubgroup.relIndex (g • H).toSubgroup = p ^ k := by
  have hfin : K.toSubgroup.relIndex (Subgroup.normalizer (K.toSubgroup : Set G)) ≠ 0 :=
    Nat.card_pos.ne'
  obtain ⟨P, hKP, hPN, ⟨k, hk⟩, hPp⟩ := exists_sylow_preimage hp hfin
  have hPc : IsClosed (P : Set G) :=
    isClosed_of_relIndex_ne_zero K.isClosed hKP (hk ▸ pow_ne_zero _ hp.ne_zero)
  have hNP := le_normalizer_of_not_dvd_index hp K.isClosed hKP hPN hk hK
  have hdvd : P.relIndex (Subgroup.normalizer (P : Set G)) ∣
      P.relIndex (Subgroup.normalizer (K.toSubgroup : Set G)) :=
    ⟨_, (Subgroup.relIndex_mul_relIndex _ _ _ Subgroup.le_normalizer hNP).symm⟩
  have hWP : ¬ p ∣ P.relIndex (Subgroup.normalizer (P : Set G)) := fun h' => hPp (h'.trans hdvd)
  have : Finite (NormalizerQuotient (SubgroupSpace.mk P hPc).toSubgroup) :=
    Nat.finite_of_card_ne_zero fun h0 => hWP (by
      rw [show P.relIndex (Subgroup.normalizer (P : Set G)) = 0 from h0]
      exact dvd_zero p)
  have hq : primeIdeal K p = primeIdeal (.mk P hPc) p := by
    ext x
    rw [mem_primeIdeal, mem_primeIdeal]
    exact (modEq_of_relIndex_eq_pow x hp k (L := K) (K := .mk P hPc) hKP hPN hk).dvd_iff
  obtain ⟨g, hg⟩ := SubgroupClassSpace.mk_eq_mk_iff.1 (mk_eq_mk_of_primeIdeal_eq
    (H := .mk P hPc) (K := H) (h.trans hq).symm
      (by rw [mark_orbit_self, Int.natCast_dvd_natCast]; exact hWP)
      (by rwa [mark_orbit_self, Int.natCast_dvd_natCast]))
  exact ⟨g, hg ▸ hKP, hg ▸ hPN, k, hg ▸ hk⟩

end LieBurnsideRing

end TopComb
