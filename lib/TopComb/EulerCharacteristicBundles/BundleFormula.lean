module

public import TopComb.EulerCharacteristicBundles.WeylAcyclic
public import TopComb.EulerCharacteristicBundles.TorusTrick
public import TopComb.EulerCharacteristic.OrbitStratum

@[expose] public section

/-!
# The product formula for bundles with compact structure group

Let `W` be a compact Lie group acting on the compact Hausdorff spaces `V` and `F`, freely off the
closed invariant set `V₀ ⊆ V`. The orbit space `(V × F)/W` maps to `V/W`, and over the complement of
`V₀/W` this map is the bundle with fibre `F` associated with the principal bundle `V ∖ V₀`. The main
result is

`χ((V × F)/W, (V₀ × F)/W) = χ(V/W, V₀/W) · χ(F)`  (`eulerChar_orbit_prod`)

under the hypothesis that the orbit spaces that occur are Euclidean neighbourhood retracts (or of
finite type) and that closed commutative subgroups of `W` have finitely many isotropy groups on `V`
and `F`. This holds when `V` and `F` are `W`-ENRs.

For the proof let `T` be a maximal torus of `W` with normalizer `N`. The fibres of
`(V × F)/N → (V × F)/W` over the points off `(V₀ × F)/W` are copies of `W/N`, which has the
cohomology of a point modulo almost all primes; so the Euler characteristics of source and target
agree (`eulerChar_orbit_eq_of_isAcyclicFor`), and that of `(V × F)/T` is `|N/T|` times as large
(`eulerChar_orbit_torus`). For `T` the formula is `eulerChar_orbit_prod_of_torus`.
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped Pointwise

universe u v

namespace TopComb

open Cech

variable {W : Type v} [Group W] [TopologicalSpace W]

section Change

variable {M : Type u} [TopologicalSpace M] [MulAction W M]

/-- **The map `N\M → W\M`** of orbit spaces, for a subgroup `N` of `W`. -/
def orbitSpaceOfSubgroupMap (N : Subgroup W) (M : Type u) [TopologicalSpace M] [MulAction W M] :
    C(orbitRel.Quotient N M, orbitRel.Quotient W M) where
  toFun := Quotient.lift (fun m : M => Quotient.mk (orbitRel W M) m) fun a b hab => by
    obtain ⟨n, rfl⟩ := hab
    exact Quotient.sound ⟨(n : W), rfl⟩
  continuous_toFun := continuous_quotient_mk'.quotient_lift _

/-- **Orbit spaces of a subgroup of a subgroup**: for `T ≤ N ≤ W`, the orbit space of a `W`-space
under `T`, considered as a subgroup of `N`, is its orbit space under `T`. -/
def orbitSubgroupOfHomeomorph' {N T : Subgroup W} (hTN : T ≤ N) (M : Type u) [TopologicalSpace M]
    [MulAction W M] : orbitRel.Quotient (T.subgroupOf N) M ≃ₜ orbitRel.Quotient T M where
  toFun := Quotient.lift (fun m : M => Quotient.mk (orbitRel T M) m) fun a b hab => by
    obtain ⟨t, rfl⟩ := hab
    exact Quotient.sound ⟨⟨((t : N) : W), t.2⟩, rfl⟩
  invFun := Quotient.lift (fun m : M => Quotient.mk (orbitRel (T.subgroupOf N) M) m)
    fun a b hab => by
      obtain ⟨t, rfl⟩ := hab
      exact Quotient.sound ⟨⟨⟨(t : W), hTN t.2⟩, t.2⟩, rfl⟩
  left_inv q := by induction q using Quotient.inductionOn with | h m => rfl
  right_inv q := by induction q using Quotient.inductionOn with | h m => rfl
  continuous_toFun := continuous_quotient_mk'.quotient_lift _
  continuous_invFun := continuous_quotient_mk'.quotient_lift _

/-- The orbit space under the whole group, considered as a subgroup, is the orbit space. If the
orbit spaces of a pair under all closed subgroups are of finite type, so is the orbit space. -/
theorem cohomologyFG_orbit_of_forall_isClosed {M₀ : Set M}
    (h : ∀ L : Subgroup W, IsClosed (L : Set W) →
      CohomologyFG (orbitRel.Quotient L M) (Quotient.mk (orbitRel L M) '' M₀) intCoeff.{u}) :
    CohomologyFG (orbitRel.Quotient W M) (Quotient.mk (orbitRel W M) '' M₀) intCoeff.{u} := by
  let e : orbitRel.Quotient (⊤ : Subgroup W) M ≃ₜ orbitRel.Quotient W M :=
    { toFun := orbitSpaceOfSubgroupMap ⊤ M
      invFun := Quotient.lift (fun m : M => Quotient.mk (orbitRel (⊤ : Subgroup W) M) m)
        fun a b hab => by
          obtain ⟨w, rfl⟩ := hab
          exact Quotient.sound ⟨⟨w, trivial⟩, rfl⟩
      left_inv := fun q => by induction q using Quotient.inductionOn with | h m => rfl
      right_inv := fun q => by induction q using Quotient.inductionOn with | h m => rfl
      continuous_toFun := (orbitSpaceOfSubgroupMap ⊤ M).continuous
      continuous_invFun := continuous_quotient_mk'.quotient_lift _ }
  refine (cohomologyFG_iff_of_homeomorph e ?_).1 (h ⊤ isClosed_univ)
  ext q
  constructor
  · rintro ⟨m, hm, hq⟩
    exact ⟨m, hm, e.injective hq⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, rfl⟩

variable [IsTopologicalGroup W] [CompactSpace W] [CompactSpace M] [T2Space M] [ContinuousSMul W M]

omit [IsTopologicalGroup W] [CompactSpace M] in
/-- **The fibres of `N\M → W\M` over free orbits**: the fibre over the orbit of a point `m` with
trivial isotropy group is homeomorphic to `N\W`. -/
theorem nonempty_fibre_homeomorph {N : Subgroup W} (hN : IsClosed (N : Set W)) {m : M}
    (hm : ∀ w : W, w • m = m → w = 1) :
    Nonempty (↥(orbitSpaceOfSubgroupMap N M ⁻¹' {Quotient.mk (orbitRel W M) m}) ≃ₜ
      orbitRel.Quotient N W) := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 hN.isCompact
  have : T2Space (orbitRel.Quotient N M) := t2Space_orbitRel_quotient
  let f₀ : orbitRel.Quotient N W → orbitRel.Quotient N M :=
    Quotient.lift (fun w : W => Quotient.mk (orbitRel N M) (w • m)) fun a b hab => by
      obtain ⟨n, rfl⟩ := hab
      exact Quotient.sound ⟨n, (mul_smul (n : W) b m).symm⟩
  have hf₀ : Continuous f₀ :=
    (continuous_quotient_mk'.comp (continuous_id.smul continuous_const)).quotient_lift _
  have hmem : ∀ q, f₀ q ∈ orbitSpaceOfSubgroupMap N M ⁻¹' {Quotient.mk (orbitRel W M) m} := by
    intro q
    induction q using Quotient.inductionOn with | h w => ?_
    exact Quotient.sound ⟨w, rfl⟩
  let f : orbitRel.Quotient N W →
      ↥(orbitSpaceOfSubgroupMap N M ⁻¹' {Quotient.mk (orbitRel W M) m}) := fun q => ⟨f₀ q, hmem q⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn with | h a => ?_
      induction b using Quotient.inductionOn with | h b => ?_
      obtain ⟨n, hn⟩ : ∃ n : N, n • (b • m) = a • m := Quotient.exact (congrArg Subtype.val hab)
      have hn : (n : W) • b • m = a • m := hn
      refine Quotient.sound ⟨n, ?_⟩
      have := hm (a⁻¹ * (n * b)) (by rw [mul_smul, mul_smul, hn, inv_smul_smul])
      exact (inv_mul_eq_one.1 this).symm
    · rintro ⟨q, hq⟩
      induction q using Quotient.inductionOn with | h x => ?_
      obtain ⟨w, hw⟩ : ∃ w : W, w • m = x := Quotient.exact hq
      exact ⟨Quotient.mk _ w, Subtype.ext (congrArg (Quotient.mk _) hw)⟩
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
    (hf₀.subtype_mk _)).symm⟩

omit [IsTopologicalGroup W] in
/-- **Orbit spaces under a subgroup with acyclic quotient**: let `W` act freely off the closed
invariant set `M₀ ⊆ M`, and let `N ≤ W` be a closed subgroup such that `N\W` has the cohomology of a
point with coefficients `𝔽_p` for some prime `p`. Then `χ(M/N, M₀/N) = χ(M/W, M₀/W)`, if these
pairs are of finite type. -/
theorem eulerChar_orbit_eq_of_isAcyclicFor {N : Subgroup W} (hN : IsClosed (N : Set W)) {p : ℕ}
    [Fact p.Prime] (hac : ∀ (F : Type u) [TopologicalSpace F],
      Nonempty (F ≃ₜ orbitRel.Quotient N W) →
        IsAcyclicFor (Smith.fieldCoeff.{0, u} (ZMod p)) F)
    {M₀ : Set M} (hM₀ : IsClosed M₀) (hinv : ∀ w : W, w • M₀ ⊆ M₀)
    (hfree : ∀ m ∉ M₀, ∀ w : W, w • m = m → w = 1)
    (h₁ : CohomologyFG (orbitRel.Quotient N M) (Quotient.mk (orbitRel N M) '' M₀) intCoeff.{u})
    (h₂ : CohomologyFG (orbitRel.Quotient W M) (Quotient.mk (orbitRel W M) '' M₀) intCoeff.{u}) :
    Cech.eulerChar (orbitRel.Quotient N M) (Quotient.mk (orbitRel N M) '' M₀) =
      Cech.eulerChar (orbitRel.Quotient W M) (Quotient.mk (orbitRel W M) '' M₀) := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 hN.isCompact
  have : T2Space (orbitRel.Quotient N M) := t2Space_orbitRel_quotient
  have : T2Space (orbitRel.Quotient W M) := t2Space_orbitRel_quotient
  have hpre : orbitSpaceOfSubgroupMap N M ⁻¹' (Quotient.mk (orbitRel W M) '' M₀) =
      Quotient.mk (orbitRel N M) '' M₀ := by
    ext q
    induction q using Quotient.inductionOn with | h m => ?_
    exact (mk_mem_image_mk_iff hinv).trans (mk_mem_image_mk_iff (G := N) fun n => hinv n).symm
  have E := cohomologyEquivOfAcyclicFibres (Smith.fieldCoeff.{0, u} (ZMod p))
    (orbitSpaceOfSubgroupMap N M) (isClosed_image_mk hM₀ hinv) (fun y hy => by
      induction y using Quotient.inductionOn with | h m => ?_
      exact hac _ (nonempty_fibre_homeomorph hN (hfree m fun hm => hy ⟨m, hm, rfl⟩)))
  rw [hpre] at E
  rw [eulerChar_eq_mod p h₁, eulerChar_eq_mod p h₂]
  exact finsum_congr fun i => by rw [(E i).finrank_eq]

omit [IsTopologicalGroup W] in
/-- **Orbit spaces under a torus and under its normalizer**: let `W` act freely off the closed
invariant set `M₀ ⊆ M`, and let `T ≤ N` be closed subgroups of `W`, `T` normal of finite index in
`N`, such that `N\W` has the cohomology of a point modulo all primes not dividing the order of
`N/T`. Then `χ(M/T, M₀/T) = |N/T| χ(M/W, M₀/W)`. -/
theorem eulerChar_orbit_torus {T N : Subgroup W} (hTN : T ≤ N) (hT : IsClosed (T : Set W))
    (hN : IsClosed (N : Set W)) [(T.subgroupOf N).Normal] [Finite (N ⧸ T.subgroupOf N)]
    (hac : ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ Nat.card (N ⧸ T.subgroupOf N) →
      ∀ (F : Type u) [TopologicalSpace F], Nonempty (F ≃ₜ orbitRel.Quotient N W) →
        IsAcyclicFor (Smith.fieldCoeff.{0, u} (ZMod p)) F)
    {M₀ : Set M} (hM₀ : IsClosed M₀) (hinv : ∀ w : W, w • M₀ ⊆ M₀)
    (hfree : ∀ m ∉ M₀, ∀ w : W, w • m = m → w = 1)
    (h : ∀ L : Subgroup W, IsClosed (L : Set W) →
      CohomologyFG (orbitRel.Quotient L M) (Quotient.mk (orbitRel L M) '' M₀) intCoeff.{u})
    (h' : CohomologyFG (orbitRel.Quotient W M) (Quotient.mk (orbitRel W M) '' M₀) intCoeff.{u}) :
    Cech.eulerChar (orbitRel.Quotient T M) (Quotient.mk (orbitRel T M) '' M₀) =
      Nat.card (N ⧸ T.subgroupOf N) *
        Cech.eulerChar (orbitRel.Quotient W M) (Quotient.mk (orbitRel W M) '' M₀) := by
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT.isCompact
  have : T2Space (orbitRel.Quotient T M) := t2Space_orbitRel_quotient
  let e := orbitSubgroupOfHomeomorph' hTN M
  have : T2Space (orbitRel.Quotient (T.subgroupOf N) M) := e.symm.t2Space
  have he : e ⁻¹' (Quotient.mk (orbitRel T M) '' M₀) =
      Quotient.mk (orbitRel (T.subgroupOf N) M) '' M₀ := by
    ext q
    induction q using Quotient.inductionOn with | h m => ?_
    exact (mk_mem_image_mk_iff (G := T) fun t => hinv t).trans
      (mk_mem_image_mk_iff (G := T.subgroupOf N) fun t => hinv (t : N)).symm
  obtain ⟨p, hpc, hp⟩ := Nat.exists_infinite_primes (Nat.card (N ⧸ T.subgroupOf N) + 1)
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : ¬ p ∣ Nat.card (N ⧸ T.subgroupOf N) := fun hd => by
    have := Nat.le_of_dvd Nat.card_pos hd
    omega
  rw [← eulerChar_orbit_eq_of_isAcyclicFor hN (hac p hdvd) hM₀ hinv hfree (h N hN) h',
    ← eulerChar_eq_of_homeomorph e he]
  exact eulerChar_quotient_normal (T.subgroupOf N) hM₀ (fun n => hinv n)
    (fun m hm n hn => by
      have : n = 1 := Subtype.ext (hfree m hm n hn)
      rw [this]
      exact Subgroup.one_mem _)
    ((cohomologyFG_iff_of_homeomorph e he).2 (h T hT)) (h N hN)

end Change

section Product

variable {V F : Type u} [TopologicalSpace V] [CompactSpace V] [T2Space V] [MulAction W V]
  [TopologicalSpace F] [CompactSpace F] [T2Space F] [MulAction W F]
  [ContinuousSMul W V] [ContinuousSMul W F] [CompactSpace W]

/-- **The product formula for bundles with compact structure group**: let the compact Lie group `W`
act on the compact Hausdorff spaces `V` and `F`, freely off the closed invariant set `V₀ ⊆ V`.
Suppose that `F` and the orbit spaces of `V` and `V₀` under closed subgroups of `W` are Euclidean
neighbourhood retracts, that the pairs `((V × F)/L, (V₀ × F)/L)` are of finite type, and that closed
commutative subgroups have finitely many isotropy groups on `V` and `F`. Then
`χ((V × F)/W, (V₀ × F)/W) = χ(V/W, V₀/W) χ(F)`. -/
theorem eulerChar_orbit_prod (hW : TopologicalGroup.IsFiniteDimRealLieGroup W) {V₀ : Set V}
    (hV₀ : IsClosed V₀) (hinv : ∀ w : W, w • V₀ ⊆ V₀)
    (hfree : ∀ v ∉ V₀, ∀ w : W, w • v = v → w = 1) (hF : IsENR F)
    (hVE : ∀ L : Subgroup W, IsClosed (L : Set W) → IsENR (orbitRel.Quotient L V) ∧
      IsENR ↥(Quotient.mk (orbitRel L V) '' V₀))
    (hVW : CohomologyFG (orbitRel.Quotient W V) (Quotient.mk (orbitRel W V) '' V₀) intCoeff.{u})
    (h : ∀ L : Subgroup W, IsClosed (L : Set W) →
      CohomologyFG (orbitRel.Quotient L (V × F))
        (Quotient.mk (orbitRel L (V × F)) '' (Prod.fst ⁻¹' V₀)) intCoeff.{u})
    (h' : CohomologyFG (orbitRel.Quotient W (V × F))
        (Quotient.mk (orbitRel W (V × F)) '' (Prod.fst ⁻¹' V₀)) intCoeff.{u})
    (hfin : ∀ L : Subgroup W, IsClosed (L : Set W) → (∀ a b : L, a * b = b * a) →
      (range fun v : V => stabilizer L v).Finite ∧ (range fun f : F => stabilizer L f).Finite) :
    Cech.eulerChar (orbitRel.Quotient W (V × F))
        (Quotient.mk (orbitRel W (V × F)) '' (Prod.fst ⁻¹' V₀)) =
      Cech.eulerChar (orbitRel.Quotient W V) (Quotient.mk (orbitRel W V) '' V₀) *
        Cech.eulerChar F ∅ := by
  have := hW.isTopologicalGroup
  obtain ⟨T, N, k, hTN, hT, hN, ⟨c⟩, _, _, hac⟩ := exists_torus_isAcyclicFor.{v, u} hW
  have hc : ∀ a b : T, a * b = b * a := fun a b => c.injective (by
    rw [map_mul, map_mul, mul_comm])
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT.isCompact
  have hinv' : ∀ w : W, w • (Prod.fst ⁻¹' V₀ : Set (V × F)) ⊆ Prod.fst ⁻¹' V₀ := by
    rintro w _ ⟨x, hx, rfl⟩
    exact hinv w ⟨x.1, hx, rfl⟩
  have hVFG : ∀ L : Subgroup W, IsClosed (L : Set W) →
      CohomologyFG (orbitRel.Quotient L V) (Quotient.mk (orbitRel L V) '' V₀) intCoeff.{u} :=
    fun L hL => by
      have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
      exact (hVE L hL).1.cohomologyFG_pair (isClosed_image_mk hV₀ fun l => hinv l) (hVE L hL).2
  have h₁ := eulerChar_orbit_torus hTN hT hN hac hV₀ hinv hfree hVFG hVW
  have h₂ := eulerChar_orbit_torus hTN hT hN hac (hV₀.preimage (continuous_fst (Y := F))) hinv'
    (fun x hx w hw => hfree x.1 hx w (congrArg Prod.fst hw)) h h'
  have h₃ := eulerChar_orbit_prod_of_torus hc V F c hV₀ (fun t => hinv t)
    (fun v hv t ht => Subtype.ext (hfree v hv t ht)) (hfin T hT hc).1 (hfin T hT hc).2 hF
    (hVE T hT).1 (hVE T hT).2 (h T hT)
  have hcard : (Nat.card (N ⧸ T.subgroupOf N) : ℤ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  refine mul_left_cancel₀ hcard ?_
  rw [← h₂, h₃, h₁, mul_assoc]

end Product

/-! ### Equivariant Euclidean neighbourhood retracts -/

section Retracts

variable [CompactSpace W] {V F : Type u} [TopologicalSpace V] [CompactSpace V] [MulAction W V]
  [TopologicalSpace F] [CompactSpace F] [MulAction W F]

omit [CompactSpace V] in
/-- **Commutative groups acting on `W`-ENRs**: a closed commutative subgroup of a compact Lie group
`W` has finitely many isotropy groups on a `W`-ENR. -/
theorem IsGENR.finite_range_stabilizer (hW : TopologicalGroup.IsFiniteDimRealLieGroup W)
    (hV : IsGENR W V) {L : Subgroup W} (hL : IsClosed (L : Set W))
    (hc : ∀ a b : L, a * b = b * a) : (range fun v : V => stabilizer L v).Finite := by
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
  have hV' : IsGENR L V := hV.of_monoidHom L.subtype continuous_subtype_val fun _ _ => rfl
  have h := hV'.finite_range_orbitTypeOf (isFiniteDimRealLieGroup_subgroup_of_isClosed hW _ hL)
  refine Set.Finite.of_finite_image (f := OrbitType.mk) (h.subset ?_) ?_
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, rfl⟩
  · intro A _ B _ hAB
    obtain ⟨a, rfl⟩ := orbitType_mk_eq_mk_iff.1 hAB
    ext x
    simp [Subgroup.mem_map, MulAut.conj_apply, hc a]

omit [CompactSpace V] in
/-- The restriction of a `W`-ENR to a closed subgroup, with the invariant subspace `V₀`: both orbit
spaces are Euclidean neighbourhood retracts. -/
theorem IsGENR.isENR_orbitSpace_subgroup (hW : TopologicalGroup.IsFiniteDimRealLieGroup W)
    (hV : IsGENR W V) (V₀ : SubMulAction W V) (hV₀E : IsGENR W V₀) {L : Subgroup W}
    (hL : IsClosed (L : Set W)) : IsENR (orbitRel.Quotient L V) ∧
      IsENR ↥(Quotient.mk (orbitRel L V) '' (V₀ : Set V)) := by
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
  have hLL := isFiniteDimRealLieGroup_subgroup_of_isClosed hW _ hL
  have := hV.continuousSMul
  have hV' : IsGENR L V := hV.of_monoidHom L.subtype continuous_subtype_val fun _ _ => rfl
  let S : SubMulAction L V := ⟨V₀, fun l _ hv => V₀.smul_mem (l : W) hv⟩
  have hS : IsGENR L S := (hV₀E.of_monoidHom L.subtype continuous_subtype_val
    fun _ _ => rfl : IsGENR L V₀)
  exact ⟨hV'.isENR_orbitSpace hLL,
    (hS.isENR_orbitSpace hLL).of_homeomorph (orbitQuotientSubHomeomorph S)⟩

/-- The part `V₀ × F` of the product `V × F`, for an invariant subspace `V₀` of `V`. -/
def prodSubMulAction (V₀ : SubMulAction W V) (F : Type u) [MulAction W F] :
    SubMulAction W (V × F) where
  carrier := Prod.fst ⁻¹' (V₀ : Set V)
  smul_mem' w _ hx := V₀.smul_mem w hx

omit [CompactSpace V] [CompactSpace F] in
/-- `V₀ × F` is a `W`-ENR if `V₀` and `F` are. -/
theorem IsGENR.isGENR_prodSubMulAction (hW : TopologicalGroup.IsFiniteDimRealLieGroup W)
    {V₀ : SubMulAction W V} (hV₀ : IsGENR W V₀) (hF : IsGENR W F) :
    IsGENR W (prodSubMulAction V₀ F) := by
  refine (hV₀.prod hW hF).of_homeomorph
    { toFun := fun x => ⟨(x.1, x.2), x.1.2⟩
      invFun := fun x => (⟨x.1.1, x.2⟩, x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val) } fun _ _ => rfl

/-- **The product formula for associated bundles of `W`-ENRs**: let `W` be a compact Lie group, `V`
and `F` compact `W`-ENRs and `V₀ ⊆ V` a closed `W`-subspace which is a `W`-ENR, such that `W` acts
freely on `V ∖ V₀`. Then `χ((V × F)/W, (V₀ × F)/W) = χ(V/W, V₀/W) χ(F)`. -/
theorem IsGENR.eulerChar_orbit_prod (hW : TopologicalGroup.IsFiniteDimRealLieGroup W)
    (hV : IsGENR W V) (hF : IsGENR W F) (V₀ : SubMulAction W V) (hV₀ : IsClosed (V₀ : Set V))
    (hV₀E : IsGENR W V₀) (hfree : ∀ v ∉ V₀, ∀ w : W, w • v = v → w = 1) :
    Cech.eulerChar (orbitRel.Quotient W (V × F))
        (Quotient.mk (orbitRel W (V × F)) '' (Prod.fst ⁻¹' (V₀ : Set V))) =
      Cech.eulerChar (orbitRel.Quotient W V) (Quotient.mk (orbitRel W V) '' (V₀ : Set V)) *
        Cech.eulerChar F ∅ := by
  have := hV.continuousSMul
  have := hF.continuousSMul
  have := hV.isENR.metrizableSpace
  have := hF.isENR.metrizableSpace
  have hVF := hV.prod hW hF
  have hVF₀ := hV₀E.isGENR_prodSubMulAction hW hF
  have hcl : IsClosed (prodSubMulAction V₀ F : Set (V × F)) := hV₀.preimage continuous_fst
  refine TopComb.eulerChar_orbit_prod hW hV₀ (fun w => ?_) hfree hF.isENR
    (fun L hL => hV.isENR_orbitSpace_subgroup hW V₀ hV₀E hL)
    (hV.cohomologyFG_orbit_pair hW V₀ hV₀ hV₀E) (fun L hL => ?_)
    (hVF.cohomologyFG_orbit_pair hW (prodSubMulAction V₀ F) hcl hVF₀)
    fun L hL hc => ⟨hV.finite_range_stabilizer hW hL hc, hF.finite_range_stabilizer hW hL hc⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact V₀.smul_mem w hv
  · have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
    obtain ⟨h₁, h₂⟩ := hVF.isENR_orbitSpace_subgroup hW (prodSubMulAction V₀ F) hVF₀ hL
    exact h₁.cohomologyFG_pair (isClosed_image_mk hcl fun l => by
      rintro _ ⟨v, hv, rfl⟩
      exact (prodSubMulAction V₀ F).smul_mem (l : W) hv) h₂

/-- **The product formula for a map which is an associated bundle off a closed set**: let
`f : X → Y` be a map of compact Hausdorff spaces, `B ⊆ Y` closed and `A = f⁻¹(B)`. Suppose that over
`Y ∖ B` the map `f` is the bundle with fibre `F` associated with a principal `W`-bundle, for a
compact Lie group `W`, in the following sense: there are compact `W`-ENRs `V` and `F`, a closed
`W`-subspace `V₀ ⊆ V` which is a `W`-ENR and off which `W` acts freely, and maps `β : V → Y`,
`α : V × F → X` over `Y`, constant on orbits, with `V₀ = β⁻¹(B)`, which induce bijections from the
orbits in `V ∖ V₀` to `Y ∖ B` and from the orbits in `(V ∖ V₀) × F` to `X ∖ A`. Then
`χ(X, A) = χ(F) χ(Y, B)`. -/
theorem IsGENR.eulerChar_of_associatedBundle (hW : TopologicalGroup.IsFiniteDimRealLieGroup W)
    (hV : IsGENR W V) (hF : IsGENR W F) (V₀ : SubMulAction W V) (hV₀ : IsClosed (V₀ : Set V))
    (hV₀E : IsGENR W V₀) (hfree : ∀ v ∉ V₀, ∀ w : W, w • v = v → w = 1) {X Y : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] (f : C(X, Y)) {B : Set Y} (hB : IsClosed B) (β : C(V, Y)) (α : C(V × F, X))
    (hβα : ∀ x, f (α x) = β x.1) (hβ₀ : β ⁻¹' B = V₀) (hβ : ∀ (w : W) v, β (w • v) = β v)
    (hα : ∀ (w : W) x, α (w • x) = α x) (hβs : ∀ y ∉ B, ∃ v, β v = y)
    (hαs : ∀ x, f x ∉ B → ∃ z, α z = x)
    (hβi : ∀ v ∉ V₀, ∀ v', β v' = β v → ∃ w : W, w • v' = v)
    (hαi : ∀ x : V × F, x.1 ∉ V₀ → ∀ x', α x' = α x → ∃ w : W, w • x' = x) :
    Cech.eulerChar X (f ⁻¹' B) = Cech.eulerChar F ∅ * Cech.eulerChar Y B := by
  have := hW.isTopologicalGroup
  have := hV.continuousSMul
  have := hF.continuousSMul
  have := hV.isENR.metrizableSpace
  have := hF.isENR.metrizableSpace
  have : T2Space (orbitRel.Quotient W V) := t2Space_orbitRel_quotient
  have : T2Space (orbitRel.Quotient W (V × F)) := t2Space_orbitRel_quotient
  have hi : ∀ w : W, w • (V₀ : Set V) ⊆ V₀ := by
    rintro w _ ⟨v, hv, rfl⟩
    exact V₀.smul_mem w hv
  have hi' : ∀ w : W, w • (Prod.fst ⁻¹' (V₀ : Set V) : Set (V × F)) ⊆ Prod.fst ⁻¹' V₀ := by
    rintro w _ ⟨x, hx, rfl⟩
    exact V₀.smul_mem w hx
  let b : orbitRel.Quotient W V → Y := Quotient.lift β fun v v' h => by
    obtain ⟨w, rfl⟩ := h
    exact hβ w v'
  let a : orbitRel.Quotient W (V × F) → X := Quotient.lift α fun x x' h => by
    obtain ⟨w, rfl⟩ := h
    exact hα w x'
  have hb : Continuous b := β.continuous.quotient_lift _
  have ha : Continuous a := α.continuous.quotient_lift _
  have hmem : ∀ v, β v ∈ B ↔ v ∈ (V₀ : Set V) := fun v => by rw [← hβ₀]; rfl
  have hbB : b ⁻¹' B = Quotient.mk (orbitRel W V) '' (V₀ : Set V) := by
    ext q
    induction q using Quotient.inductionOn with | h v => ?_
    exact (hmem v).trans (mk_mem_image_mk_iff hi).symm
  have haA : a ⁻¹' (f ⁻¹' B) = Quotient.mk (orbitRel W (V × F)) '' (Prod.fst ⁻¹' (V₀ : Set V)) := by
    ext q
    induction q using Quotient.inductionOn with | h x => ?_
    refine Iff.trans ?_ (mk_mem_image_mk_iff hi').symm
    change f (α x) ∈ B ↔ _
    rw [hβα]
    exact hmem x.1
  have h₁ := eulerChar_eq_of_relHomeomorph hb hB (eq_univ_of_forall fun y => by
      by_cases hy : y ∈ B
      · exact Or.inr hy
      · obtain ⟨v, hv⟩ := hβs y hy
        exact Or.inl ⟨Quotient.mk _ v, hv⟩) (by
      intro q _ q' hq' h
      induction q using Quotient.inductionOn with | h v => ?_
      induction q' using Quotient.inductionOn with | h v' => ?_
      obtain ⟨w, hw⟩ := hβi v' (fun hv => hq' ((hmem v').2 hv)) v h
      exact (Quotient.sound ⟨w, hw⟩ : Quotient.mk (orbitRel W V) v' = _).symm)
  have h₂ := eulerChar_eq_of_relHomeomorph ha (hB.preimage f.continuous)
    (eq_univ_of_forall fun x => by
      by_cases hx : f x ∈ B
      · exact Or.inr hx
      · obtain ⟨z, hz⟩ := hαs x hx
        exact Or.inl ⟨Quotient.mk _ z, hz⟩) (by
      intro q _ q' hq' h
      induction q using Quotient.inductionOn with | h x => ?_
      induction q' using Quotient.inductionOn with | h x' => ?_
      have hx' : x'.1 ∉ V₀ := fun hx => hq' (by
        change f (α x') ∈ B
        rw [hβα]
        exact (hmem _).2 hx)
      obtain ⟨w, hw⟩ := hαi x' hx' x h
      exact (Quotient.sound ⟨w, hw⟩ : Quotient.mk (orbitRel W (V × F)) x' = _).symm)
  rw [hbB] at h₁
  rw [haA] at h₂
  rw [← h₁, ← h₂, hV.eulerChar_orbit_prod hW hF V₀ hV₀ hV₀E hfree, mul_comm]

end Retracts

end TopComb
