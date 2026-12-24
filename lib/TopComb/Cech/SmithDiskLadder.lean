module

public import TopComb.Smith.Explicit

/-!
# The explicit isomorphism (5.3) does not depend on `ρ`

Bredon, *Introduction to Compact Transformation Groups*, the remark after (5.3) (pp. 130–131): let
`G` be cyclic of prime order `p` acting on a finite-dimensional complex `K` with an invariant
subcomplex `L`, `(K, L)` a mod `p` homology `n`-disk and `(K^G, L^G)` a mod `p` homology `r`-disk.
The isomorphism `H_n(K, L) ≅ H_r(K^G, L^G)` of (5.3) is the same for `ρ = σ` and `ρ = τ`, by the
maps (3.6) and (3.7) between the Smith sequences. The proof gives this for all `ρ = τ^i`,
`1 ≤ i ≤ p − 1`.

For `1 ≤ i < j ≤ p − 1` the maps between the sequences of `τ^i` and `τ^j` are

* the form of (3.6) for `i`, `j`, from the sequence of `τ^j` to that of `τ^i`: `τ^{j−i}` on
  `C(K, L)` and on `τ^{p−j} C(K, L)`, `0` on `C(K^G, L^G)`, and the inclusion
  `τ^j C(K, L) ⊆ τ^i C(K, L)` (`Smith.smithLadderInclusion`);
* the form of (3.7) for `i`, `j`, from the sequence of `τ^i` to that of `τ^j`: the identity of
  `C(K, L)` and of `C(K^G, L^G)`, the inclusion `τ^{p−i} C(K, L) ⊆ τ^{p−j} C(K, L)`, and
  `τ^{j−i} : τ^i C(K, L) → τ^j C(K, L)` (`Smith.smithLadderPow`).

So the composites of the connecting maps agree along `τ^{j−i}` when their number is odd and along
the inclusion when it is even (`Smith.smithDiskChainEquiv_smithPowMap`,
`Smith.smithDiskChainEquiv_smithChainInclusion`). The number of connecting maps from degree `n` to
degree `r` is `n − r`, and the inclusion is compatible with `i_*`, so the isomorphisms agree if
`n − r` is even (`Smith.smithDiskEquiv_eq_of_even`), which holds for `p > 2` by Theorem III.5.2;
for `p = 2` there is only `ρ = τ = σ` (`Smith.smithDiskEquiv_eq`).
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace TopComb.Smith

universe u

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [K.IsSimplicialAction G] [IsInvariant L G] {p : ℕ} {g : G}

/-- The inclusion `τ^j C(K, L) ⊆ τ^i C(K, L)` for `i ≤ j`. -/
def smithChainInclusion (g : G) {i j : ℕ} (hij : i ≤ j) :
    smithChainComplex K L p g j ⟶ smithChainComplex K L p g i :=
  ChainComplex.ofHom
    (fun n => ModuleCat.ofHom (Submodule.inclusion (smithChains_anti (K := K) (L := L) hij)))
    fun n => by
      rw [smithChainComplex_d, smithChainComplex_d]
      rfl

/-- The inclusions `τ^j C ⊆ τ^i C ⊆ C` compose to `τ^j C ⊆ C`. -/
theorem smithChainInclusion_comp_smithInclusion (g : G) {i j : ℕ} (hij : i ≤ j) :
    smithChainInclusion (K := K) (L := L) (p := p) g hij ≫ smithInclusion g i =
      smithInclusion g j := by
  ext n : 1
  rfl

variable [Fact p.Prime]

/-- **The form of (3.6) for `τ^i` and `τ^j`**, `1 ≤ i < j ≤ p`: the map from the Smith sequence of
`τ^j` to that of `τ^i` given by `τ^{j−i} ⊕ 0`, `τ^{j−i}` and the inclusion (Bredon, (3.6), p. 124,
for `i = 1`, `j = p − 1`). -/
def smithLadderInclusion (hS : SmithHypotheses K p g) {i j k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k)
    (hkj : i + k = j) (hjp : j ≤ p) :
    smithShortComplex K L p hS (i := j) (by omega) hjp ⟶
      smithShortComplex K L p hS hi (by omega) where
  τ₁ := prodChainComplex.fst _ _ ≫ smithPowMap g k (by omega) ≫ prodChainComplex.inl _ _
  τ₂ := relChainComplexTauPow g k
  τ₃ := smithChainInclusion g (by omega)
  comm₁₂ := by
    ext n : 1
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (x : smithChains (K := K) (L := L) p g (p - j) n ×
      RelChain (fixedComplex G K) (preFixedComplex G L) (ZMod p) n) => ?_
    change (tauChain p g n ^ k) (x.1 : RelChain K L (ZMod p) n) + fixedChainMap G (ZMod p) n 0 =
      (tauChain p g n ^ k) ((x.1 : RelChain K L (ZMod p) n) + fixedChainMap G (ZMod p) n x.2)
    rw [map_add, map_zero, add_zero, left_eq_add, tauChain_eq_tauOp hS.mono]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ, mul_apply_eq_comp, tauOp_of_mem_fixedChains, map_zero]
    rw [fixedChains, ← range_fixedCellMap (L := L) (n := n) hS.conditionA',
      ← Set.image_univ, ← Finsupp.lmapDomain_supported, ← fixedChainMap_eq_lmapDomain]
    exact ⟨x.2, by simp, rfl⟩
  comm₂₃ := by
    ext n : 1
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (x : RelChain K L (ZMod p) n) => Subtype.ext ?_
    change (tauChain p g n ^ i) ((tauChain p g n ^ k) x) = (tauChain p g n ^ j) x
    rw [← mul_apply_eq_comp, ← pow_add, hkj]

/-- **The form of (3.7) for `τ^i` and `τ^j`**, `1 ≤ i ≤ j ≤ p`: the map from the Smith sequence of
`τ^i` to that of `τ^j` given by the inclusion plus the identity, the identity and `τ^{j−i}`
(Bredon, (3.7), p. 124, for `i = 1`, `j = p − 1`). -/
def smithLadderPow (hS : SmithHypotheses K p g) {i j k : ℕ} (hi : 1 ≤ i) (hkj : i + k = j)
    (hjp : j ≤ p) :
    smithShortComplex K L p hS hi (by omega) ⟶
      smithShortComplex K L p hS (i := j) (by omega) hjp where
  τ₁ := prodChainComplex.fst _ _ ≫ smithChainInclusion g (by omega) ≫ prodChainComplex.inl _ _ +
    prodChainComplex.snd _ _ ≫ prodChainComplex.inr _ _
  τ₂ := 𝟙 _
  τ₃ := smithPowMap g k hkj
  comm₁₂ := by
    ext n : 1
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (x : smithChains (K := K) (L := L) p g (p - i) n ×
      RelChain (fixedComplex G K) (preFixedComplex G L) (ZMod p) n) => ?_
    change ((x.1 : RelChain K L (ZMod p) n) + 0) + fixedChainMap G (ZMod p) n (0 + x.2) =
      (x.1 : RelChain K L (ZMod p) n) + fixedChainMap G (ZMod p) n x.2
    rw [add_zero, zero_add]
  comm₂₃ := by
    ext n : 1
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (x : RelChain K L (ZMod p) n) => Subtype.ext ?_
    change (tauChain p g n ^ j) x = (tauChain p g n ^ k) ((tauChain p g n ^ i) x)
    rw [← mul_apply_eq_comp, ← pow_add, ← hkj, Nat.add_comm]

/-- The first component of (3.6) for `τ^i`, `τ^j` on `τ^{p−j} C(K, L) ⊕ C(K^G, L^G)` is
`τ^{j−i}`. -/
theorem smithLadderInclusion_τ₁_fst (hS : SmithHypotheses K p g) {i j k : ℕ} (hi : 1 ≤ i)
    (hk : 1 ≤ k) (hkj : i + k = j) (hjp : j ≤ p) :
    (smithLadderInclusion (L := L) hS hi hk hkj hjp).τ₁ ≫ prodChainComplex.fst _ _ =
      prodChainComplex.fst _ _ ≫ smithPowMap g k (by omega : p - j + k = p - i) := by
  change (prodChainComplex.fst _ _ ≫ smithPowMap g k _ ≫ prodChainComplex.inl _ _) ≫ _ = _
  rw [Category.assoc, Category.assoc, prodChainComplex.inl_fst, Category.comp_id]

/-- The second component of (3.6) for `τ^i`, `τ^j` is `0`. -/
theorem smithLadderInclusion_τ₁_snd (hS : SmithHypotheses K p g) {i j k : ℕ} (hi : 1 ≤ i)
    (hk : 1 ≤ k) (hkj : i + k = j) (hjp : j ≤ p) :
    (smithLadderInclusion (L := L) hS hi hk hkj hjp).τ₁ ≫ prodChainComplex.snd _ _ =
      prodChainComplex.snd _ _ ≫ 0 := by
  change (prodChainComplex.fst _ _ ≫ smithPowMap g k _ ≫ prodChainComplex.inl _ _) ≫ _ = _
  rw [Category.assoc, Category.assoc, prodChainComplex.inl_snd, Limits.comp_zero,
    Limits.comp_zero, Limits.comp_zero]

/-- The first component of (3.7) for `τ^i`, `τ^j` on `τ^{p−i} C(K, L) ⊕ C(K^G, L^G)` is the
inclusion. -/
theorem smithLadderPow_τ₁_fst (hS : SmithHypotheses K p g) {i j k : ℕ} (hi : 1 ≤ i)
    (hkj : i + k = j) (hjp : j ≤ p) :
    (smithLadderPow (L := L) hS hi hkj hjp).τ₁ ≫ prodChainComplex.fst _ _ =
      prodChainComplex.fst _ _ ≫ smithChainInclusion g (by omega : p - j ≤ p - i) := by
  ext n : 1
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun (x : smithChains (K := K) (L := L) p g (p - i) n ×
    RelChain (fixedComplex G K) (preFixedComplex G L) (ZMod p) n) => add_zero _

/-- The second component of (3.7) for `τ^i`, `τ^j` is the identity. -/
theorem smithLadderPow_τ₁_snd (hS : SmithHypotheses K p g) {i j k : ℕ} (hi : 1 ≤ i)
    (hkj : i + k = j) (hjp : j ≤ p) :
    (smithLadderPow (L := L) hS hi hkj hjp).τ₁ ≫ prodChainComplex.snd _ _ =
      prodChainComplex.snd _ _ ≫ 𝟙 _ := by
  ext n : 1
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun (x : smithChains (K := K) (L := L) p g (p - i) n ×
    RelChain (fixedComplex G K) (preFixedComplex G L) (ZMod p) n) => zero_add _

/-- The connecting maps of two Smith sequences are compatible with a map of the sequences whose
first component is a direct sum `α ⊕ β`. -/
theorem smithConnecting_shortComplexMap (hS : SmithHypotheses K p g) {i j : ℕ} (hi : 1 ≤ i)
    (hip : i ≤ p - 1) (hj : 1 ≤ j) (hjp : j ≤ p - 1)
    (Φ : smithShortComplex K L p hS hi (hip.trans (Nat.sub_le p 1)) ⟶
      smithShortComplex K L p hS hj (hjp.trans (Nat.sub_le p 1)))
    (α : smithChainComplex K L p g (p - i) ⟶ smithChainComplex K L p g (p - j))
    (β : relChainComplex (fixedComplex G K) (preFixedComplex G L) (ZMod p) ⟶
      relChainComplex (fixedComplex G K) (preFixedComplex G L) (ZMod p))
    (h1 : Φ.τ₁ ≫ prodChainComplex.fst _ _ = prodChainComplex.fst _ _ ≫ α)
    (h2 : Φ.τ₁ ≫ prodChainComplex.snd _ _ = prodChainComplex.snd _ _ ≫ β) (n : ℕ)
    (x : smithHomology K L p g i (n + 1)) :
    smithConnecting (L := L) hS hj hjp n ((homologyMap Φ.τ₃ (n + 1)).hom x) =
      ((homologyMap α n).hom (smithConnecting hS hi hip n x).1,
        (homologyMap β n).hom (smithConnecting hS hi hip n x).2) := by
  have hS1 := smithShortComplex_shortExact (L := L) hS hi hip
  have hS2 := smithShortComplex_shortExact (L := L) hS hj hjp
  have h1' : homologyMap Φ.τ₁ n ≫ homologyMap (prodChainComplex.fst _ _) n =
      homologyMap (prodChainComplex.fst _ _) n ≫ homologyMap α n :=
    (homologyMap_comp _ _ n).symm.trans
      ((congrArg (homologyMap · n) h1).trans (homologyMap_comp _ _ n))
  have h2' : homologyMap Φ.τ₁ n ≫ homologyMap (prodChainComplex.snd _ _) n =
      homologyMap (prodChainComplex.snd _ _) n ≫ homologyMap β n :=
    (homologyMap_comp _ _ n).symm.trans
      ((congrArg (homologyMap · n) h2).trans (homologyMap_comp _ _ n))
  have E1 := (HomologySequence.δ_naturality_assoc Φ hS1 hS2 (n + 1) n rfl
    (homologyMap (prodChainComplex.fst _ _) n)).symm.trans
      (congrArg (hS1.δ (n + 1) n rfl ≫ ·) h1')
  have E2 := (HomologySequence.δ_naturality_assoc Φ hS1 hS2 (n + 1) n rfl
    (homologyMap (prodChainComplex.snd _ _) n)).symm.trans
      (congrArg (hS1.δ (n + 1) n rfl ≫ ·) h2')
  exact Prod.ext (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom E1) x)
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom E2) x)

/-- **The ladder (3.6) in homology**, for `i < j`: `δ_* incl_* = (τ^{j−i}_* ⊕ 0) δ_*` on
`H^{τ^j}_{n+1}(K, L)`. -/
theorem smithConnecting_smithChainInclusion (hS : SmithHypotheses K p g) {i j k : ℕ} (hi : 1 ≤ i)
    (hk : 1 ≤ k) (hkj : i + k = j) (hjp : j ≤ p - 1) (n : ℕ)
    (x : smithHomology K L p g j (n + 1)) :
    smithConnecting (L := L) hS hi (by omega) n
        ((homologyMap (smithChainInclusion g (by omega : i ≤ j)) (n + 1)).hom x) =
      ((homologyMap (smithPowMap g k (by omega : p - j + k = p - i)) n).hom
        (smithConnecting hS (by omega) hjp n x).1, 0) := by
  refine (smithConnecting_shortComplexMap hS (by omega) hjp hi (by omega)
    (smithLadderInclusion hS hi hk hkj (hjp.trans (Nat.sub_le p 1)))
    (smithPowMap g k (by omega)) 0 (smithLadderInclusion_τ₁_fst hS hi hk hkj _)
    (smithLadderInclusion_τ₁_snd hS hi hk hkj _) n x).trans (Prod.ext rfl ?_)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (homologyMap_zero
      (relChainComplex (fixedComplex G K) (preFixedComplex G L) (ZMod p))
      (relChainComplex (fixedComplex G K) (preFixedComplex G L) (ZMod p)) n)) _

/-- **The ladder (3.7) in homology**, for `i ≤ j`: `δ_* τ^{j−i}_* = (incl_* ⊕ 1) δ_*` on
`H^{τ^i}_{n+1}(K, L)`. -/
theorem smithConnecting_smithPowMap (hS : SmithHypotheses K p g) {i j k : ℕ} (hi : 1 ≤ i)
    (hkj : i + k = j) (hjp : j ≤ p - 1) (n : ℕ) (x : smithHomology K L p g i (n + 1)) :
    smithConnecting (L := L) hS (by omega) hjp n
        ((homologyMap (smithPowMap g k hkj) (n + 1)).hom x) =
      ((homologyMap (smithChainInclusion g (by omega : p - j ≤ p - i)) n).hom
        (smithConnecting hS hi (by omega) n x).1, (smithConnecting hS hi (by omega) n x).2) := by
  refine (smithConnecting_shortComplexMap hS hi (by omega) (by omega) hjp
    (smithLadderPow hS hi hkj (hjp.trans (Nat.sub_le p 1)))
    (smithChainInclusion g (by omega)) (𝟙 _) (smithLadderPow_τ₁_fst hS hi hkj _)
    (smithLadderPow_τ₁_snd hS hi hkj _) n x).trans (Prod.ext rfl ?_)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (homologyMap_id
      (relChainComplex (fixedComplex G K) (preFixedComplex G L) (ZMod p)) n)) _

section Disk

variable (hS : SmithHypotheses K p g) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n r : ℕ}
  (hdisk : IsModHomologyDisk p K L n)
  (hfix : IsModHomologyDisk p (fixedComplex G K) (preFixedComplex G L) r)

/-- The two comparisons of the composites of connecting maps, by induction on their number. -/
theorem smithDiskChainEquiv_comparison (hrn : r < n) (m : ℕ) :
    ∀ {i j k : ℕ} (hi : 1 ≤ i) (_ : 1 ≤ k) (hkj : i + k = j) (hjp : j ≤ p - 1)
      (hm : r + 1 + m ≤ n),
      (Even m → ∀ v : smithHomology K L p g i (r + 1 + m),
        smithDiskChainEquiv hS hK hdisk hfix hrn m (i := j) (by omega) hjp hm
            ((homologyMap (smithPowMap g k hkj) (r + 1 + m)).hom v) =
          smithDiskChainEquiv hS hK hdisk hfix hrn m hi (by omega) hm v) ∧
      (Odd m → ∀ u : smithHomology K L p g j (r + 1 + m),
        smithDiskChainEquiv hS hK hdisk hfix hrn m hi (by omega) hm
            ((homologyMap (smithChainInclusion g (by omega : i ≤ j)) (r + 1 + m)).hom u) =
          smithDiskChainEquiv hS hK hdisk hfix hrn m (i := j) (by omega) hjp hm u) := by
  induction m with
  | zero =>
    intro i j k hi hk hkj hjp hm
    exact ⟨fun _ v => congrArg Prod.snd (smithConnecting_smithPowMap hS hi hkj hjp r v),
      fun h => absurd h (by decide)⟩
  | succ m ih =>
    intro i j k hi hk hkj hjp hm
    have h := ih (i := p - j) (j := p - i) (k := k) (by omega) hk (by omega) (by omega)
      (by omega)
    refine ⟨fun he v => ?_, fun ho u => ?_⟩
    · have hodd : Odd m := by
        rcases Nat.even_or_odd m with h' | h'
        · exact absurd he (Nat.not_even_iff_odd.2 h'.add_one)
        · exact h'
      exact (congrArg (smithDiskChainEquiv hS hK hdisk hfix hrn m (i := p - j) (by omega)
        (by omega) (by omega)) (congrArg Prod.fst
          (smithConnecting_smithPowMap hS hi hkj hjp (r + 1 + m) v))).trans (h.2 hodd _)
    · have heven : Even m := by
        rcases Nat.even_or_odd m with h' | h'
        · exact h'
        · exact absurd ho (Nat.not_odd_iff_even.2 h'.add_one)
      exact (congrArg (smithDiskChainEquiv hS hK hdisk hfix hrn m (i := p - i) (by omega)
        (by omega) (by omega)) (congrArg Prod.fst
          (smithConnecting_smithChainInclusion hS hi hk hkj hjp (r + 1 + m) u))).trans
            (h.1 heven _)

/-- **An odd number of connecting maps is compatible with `τ^{j−i}`**: the composites
`H^{τ^i}_{r+1+m} ≅ H_r(K^G, L^G)` and `H^{τ^j}_{r+1+m} ≅ H_r(K^G, L^G)` of `m + 1` connecting maps
agree along `τ^{j−i}_*` for `m` even. -/
theorem smithDiskChainEquiv_smithPowMap (hrn : r < n) {m i j k : ℕ} (hme : Even m) (hi : 1 ≤ i)
    (hk : 1 ≤ k) (hkj : i + k = j) (hjp : j ≤ p - 1) (hm : r + 1 + m ≤ n)
    (v : smithHomology K L p g i (r + 1 + m)) :
    smithDiskChainEquiv hS hK hdisk hfix hrn m (i := j) (by omega) hjp hm
        ((homologyMap (smithPowMap g k hkj) (r + 1 + m)).hom v) =
      smithDiskChainEquiv hS hK hdisk hfix hrn m hi (by omega) hm v :=
  (smithDiskChainEquiv_comparison hS hK hdisk hfix hrn m hi hk hkj hjp hm).1 hme v

/-- **An even number of connecting maps is compatible with the inclusion**: the composites
`H^{τ^i}_{r+1+m} ≅ H_r(K^G, L^G)` and `H^{τ^j}_{r+1+m} ≅ H_r(K^G, L^G)` of `m + 1` connecting maps
agree along the map induced by `τ^j C(K, L) ⊆ τ^i C(K, L)` for `m` odd. -/
theorem smithDiskChainEquiv_smithChainInclusion (hrn : r < n) {m i j k : ℕ} (hmo : Odd m)
    (hi : 1 ≤ i) (hk : 1 ≤ k) (hkj : i + k = j) (hjp : j ≤ p - 1) (hm : r + 1 + m ≤ n)
    (u : smithHomology K L p g j (r + 1 + m)) :
    smithDiskChainEquiv hS hK hdisk hfix hrn m hi (by omega) hm
        ((homologyMap (smithChainInclusion g (by omega : i ≤ j)) (r + 1 + m)).hom u) =
      smithDiskChainEquiv hS hK hdisk hfix hrn m (i := j) (by omega) hjp hm u :=
  (smithDiskChainEquiv_comparison hS hK hdisk hfix hrn m hi hk hkj hjp hm).2 hmo u

/-- Induced maps in homology commute with the identification of equal degrees. -/
theorem homologyMap_eqToIso_hom {A B : ChainComplex (ModuleCat.{u} (ZMod p)) ℕ} (φ : A ⟶ B)
    {a b : ℕ} (h : a = b) (x : A.homology a) :
    (homologyMap φ b).hom
        ((eqToIso (congrArg (fun c => A.homology c) h)).toLinearEquiv x) =
      (eqToIso (congrArg (fun c => B.homology c) h)).toLinearEquiv ((homologyMap φ a).hom x) := by
  subst h
  rfl

/-- **The isomorphism (5.3) is the same for `τ^i` and `τ^j`, `i < j`, if `n − r` is even.** -/
theorem smithDiskEquiv_eq_of_lt (heven : Even (n - r)) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjp : j ≤ p - 1) :
    smithDiskEquiv hS hK hdisk hfix hi (by omega) =
      smithDiskEquiv hS hK hdisk hfix (i := j) (by omega) hjp := by
  by_cases hrn : r < n
  · refine LinearEquiv.ext fun x => ?_
    obtain ⟨u, rfl⟩ := (bijective_smithInclusion_top hS hK hdisk hfix hrn (i := j) (by omega)
      hjp).2 x
    have hodd : Odd (n - (r + 1)) := by
      obtain ⟨a, ha⟩ := heven
      exact ⟨a - 1, by omega⟩
    have hx : (homologyMap (smithInclusion (K := K) (L := L) (p := p) g j) n).hom u =
        (homologyMap (smithInclusion (K := K) (L := L) (p := p) g i) n).hom
          ((homologyMap (smithChainInclusion g hij.le) n).hom u) := by
      rw [← smithChainInclusion_comp_smithInclusion g hij.le, homologyMap_comp]
      rfl
    have key : ∀ {l : ℕ} (hl : 1 ≤ l) (hlp : l ≤ p - 1) (w : smithHomology K L p g l n),
        smithDiskEquiv hS hK hdisk hfix hl hlp
            ((homologyMap (smithInclusion (K := K) (L := L) (p := p) g l) n).hom w) =
          smithDiskChainEquiv hS hK hdisk hfix hrn (n - (r + 1)) hl hlp (by omega)
            ((eqToIso (congrArg (smithHomology K L p g l) (by omega :
              n = r + 1 + (n - (r + 1))))).toLinearEquiv w) := fun {l} hl hlp w => by
      rw [smithDiskEquiv, dite_eq_left hrn]
      exact congrArg (fun z => smithDiskChainEquiv hS hK hdisk hfix hrn (n - (r + 1)) hl hlp
        (by omega) ((eqToIso (congrArg (smithHomology K L p g l) (by omega :
          n = r + 1 + (n - (r + 1))))).toLinearEquiv z))
        ((LinearEquiv.ofBijective _
          (bijective_smithInclusion_top hS hK hdisk hfix hrn hl hlp)).symm_apply_apply w)
    refine ((congrArg _ hx).trans (key hi (by omega) _)).trans (Eq.trans ?_
      (key (l := j) (by omega) hjp u).symm)
    exact (congrArg _ (homologyMap_eqToIso_hom (smithChainInclusion g hij.le)
      (by omega : n = r + 1 + (n - (r + 1))) u).symm).trans
      (smithDiskChainEquiv_smithChainInclusion hS hK hdisk hfix hrn hodd hi (k := j - i)
        (by omega) (by omega) hjp (by omega) _)
  · rw [smithDiskEquiv, smithDiskEquiv, dite_eq_right hrn, dite_eq_right hrn]

/-- **The isomorphism (5.3) does not depend on `ρ = τ^i` if `n − r` is even.** -/
theorem smithDiskEquiv_eq_of_even (heven : Even (n - r)) {i j : ℕ} (hi : 1 ≤ i)
    (hip : i ≤ p - 1) (hj : 1 ≤ j) (hjp : j ≤ p - 1) :
    smithDiskEquiv hS hK hdisk hfix hi hip = smithDiskEquiv hS hK hdisk hfix hj hjp := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact smithDiskEquiv_eq_of_lt hS hK hdisk hfix heven hi h hjp
  · rfl
  · exact (smithDiskEquiv_eq_of_lt hS hK hdisk hfix heven hj h hip).symm

end Disk

section Regular

variable {K : AbstractSimplicialComplex ι} [IsRegularAction K G]
  (hS : SmithHypotheses K p g) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n r : ℕ}
  (hdisk : IsModHomologyDisk p K L n)
  (hfix : IsModHomologyDisk p (fixedComplex G K) (preFixedComplex G L) r)

include hS hK hdisk hfix in
/-- **`n − r` is even for `p` odd** (Theorem III.5.2), for the dimensions `n` of `(K, L)` and `r` of
`(K^G, L^G)`. -/
theorem even_sub_of_isModHomologyDisk_fixed (hp : p ≠ 2) : Even (n - r) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hS.card_eq]; exact (Fact.out : p.Prime).ne_zero)
  have hG : IsPGroup p G := IsPGroup.of_card (n := 1) (by rw [hS.card_eq, pow_one])
  obtain ⟨r', -, hr', heven⟩ := fixed_isModHomologyDisk _ rfl hG K L hS.mono hK hdisk
  obtain rfl : r = r' := by
    by_contra hne
    have h := hr' r
    rw [ite_eq_right hne] at h
    exact one_ne_zero (hfix.rankENat_self.symm.trans h)
  exact heven hp

/-- **The isomorphism (5.3) `H_n(K, L) ≅ H_r(K^G, L^G)` does not depend on the choice of `ρ`**
(Bredon, *Introduction to Compact Transformation Groups*, the remark after (5.3), pp. 130–131, for
`ρ = σ` and `ρ = τ`): it is the same for all `ρ = τ^i`, `1 ≤ i ≤ p − 1`. -/
theorem smithDiskEquiv_eq {i j : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1)
    (hj : 1 ≤ j) (hjp : j ≤ p - 1) :
    smithDiskEquiv hS hK hdisk hfix hi hip = smithDiskEquiv hS hK hdisk hfix hj hjp := by
  by_cases hp : p = 2
  · obtain rfl : i = j := by omega
    rfl
  · exact smithDiskEquiv_eq_of_even hS hK hdisk hfix
      (even_sub_of_isModHomologyDisk_fixed hS hK hdisk hfix hp) hi hip hj hjp

end Regular

end TopComb.Smith
