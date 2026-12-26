module

public import TopComb.PosetHomology.GroupAction
public import TopComb.PosetProducts.ChainSupremum
public import TopComb.SubgroupComplexesWebb.OrbitMatching
public import TopComb.SubgroupComplexesWebb.PartialContraction

/-!
# The augmented chain complex of a poset with a group action

Let a finite group `G` act by order automorphisms on a finite poset `P`. The chains with `n`
elements form a `G`-set, and the alternating sums `s ↦ ∑ (-1)^i s ∖ {sᵢ}` make the permutation
modules on these sets the augmented (reduced) chain complex of the order complex of `P`. It is
indexed by the number of elements: the empty chain is in degree `0`, the elements of `P` are in
degree `1`.

* `TopComb.SubgroupComplexes.PosetChain`, `TopComb.SubgroupComplexes.chainBoundary`: the sets of
  chains and the boundary maps.
* `TopComb.SubgroupComplexes.isPermComplex_chainBoundary`: the boundary maps are equivariant, and
  the stabilizer of a chain fixes its faces.
* `TopComb.SubgroupComplexes.isFixedAcyclic_chainBoundary`: the subcomplex of the chains fixed by a
  subgroup `H` is the augmented chain complex of the poset of the fixed points. It is acyclic if
  the reduced homology of this poset vanishes.
-/

@[expose] public section

noncomputable section

open MulAction TopComb.SetChain TauCeti.AbstractSimplicialComplex

namespace TopComb.SubgroupComplexes

/-! ### Chains and boundary maps -/

/-- The chains with `n` elements in a partially ordered set. -/
abbrev PosetChain (P : Type*) [PartialOrder P] (n : ℕ) : Type _ :=
  {s : Finset P // IsChain (· ≤ ·) (s : Set P) ∧ s.card = n}

variable {P : Type*} [PartialOrder P]

open Classical in
/-- A chain without one of its elements. -/
def PosetChain.erase {n : ℕ} (s : PosetChain P (n + 1)) (v : P) (hv : v ∈ s.1) : PosetChain P n :=
  ⟨s.1.erase v, s.2.1.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)), by
    rw [Finset.card_erase_of_mem hv, s.2.2, Nat.add_sub_cancel]⟩

open Classical in
variable (P) in
/-- The boundary map of the augmented chain complex: a chain `s` is mapped to the alternating sum of
the chains `s ∖ {v}`, with the sign `(-1)^i` if `i` elements of `s` are smaller than `v`. -/
def chainBoundary (k : Type*) [CommRing k] (n : ℕ) :
    (PosetChain P (n + 1) →₀ k) →ₗ[k] (PosetChain P n →₀ k) :=
  Finsupp.linearCombination k fun s => ∑ v ∈ s.1.attach,
    (-1 : k) ^ (s.1.filter (· < v.1)).card • Finsupp.single (s.erase v.1 v.2) 1

/-! ### Comparison with the chain complex of a linear extension -/

section Compare

variable (k : Type*) [CommRing k]

/-- A chain of `P` as a finite subset of a linear extension of `P`. -/
def PosetChain.toFinset {n : ℕ} (s : PosetChain P n) : Finset (LinearExtension P) := s.1

/-- The inclusion in the chains on all finite subsets. -/
def chainInclusion (n : ℕ) :
    (PosetChain P n →₀ k) →ₗ[k] (Finset (LinearExtension P) →₀ k) :=
  Finsupp.lmapDomain k k PosetChain.toFinset

theorem chainInclusion_single {n : ℕ} (s : PosetChain P n) (a : k) :
    chainInclusion k n (Finsupp.single s a) = Finsupp.single s.toFinset a :=
  Finsupp.mapDomain_single

theorem chainInclusion_injective (n : ℕ) : Function.Injective (chainInclusion (P := P) k n) :=
  Finsupp.mapDomain_injective fun _ _ h => Subtype.ext h

theorem chainInclusion_chainBoundary {n : ℕ} (c : PosetChain P (n + 1) →₀ k) :
    chainInclusion k n (chainBoundary P k n c) = bd k (chainInclusion k (n + 1) c) := by
  classical
  suffices h : chainInclusion k n ∘ₗ chainBoundary P k n = bd k ∘ₗ chainInclusion k (n + 1) from
    LinearMap.congr_fun h c
  ext s : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [chainInclusion_single]
  refine Eq.trans ?_ (bd_single_one k _).symm
  rw [chainBoundary, Finsupp.linearCombination_single, one_smul, map_sum]
  refine Eq.trans ?_ (Finset.sum_attach s.toFinset fun v =>
    sgn k s.toFinset v • Finsupp.single (s.toFinset.erase v) (1 : k))
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, chainInclusion_single]
  have hsgn : (-1 : k) ^ (s.1.filter (· < v.1)).card = sgn k s.toFinset v.1 := by
    refine congrArg ((-1 : k) ^ ·) (congrArg Finset.card (Finset.ext fun w => ?_))
    have hmono : ∀ {a b : P}, a ≤ b → toLinearExtension a ≤ toLinearExtension b :=
      fun h => toLinearExtension.monotone h
    refine (@Finset.mem_filter _ _ (_) _ _).trans (Iff.trans (and_congr_right fun hw => ?_)
      (@Finset.mem_filter _ _ (_) _ _).symm)
    constructor
    · exact fun h => lt_of_le_of_ne (hmono h.le) h.ne
    · intro h
      rcases s.2.1.total hw v.2 with h' | h'
      · exact lt_of_le_of_ne h' fun h'' => h.ne (congrArg toLinearExtension h'')
      · exact ((hmono h').not_gt h).elim
  have herase : (s.erase v.1 v.2).toFinset = s.toFinset.erase v.1 := by
    ext w
    exact (@Finset.mem_erase _ (_) _ _ _).trans (@Finset.mem_erase _ (_) _ _ _).symm
  rw [hsgn, herase]

end Compare

/-! ### The group action -/

section Action

variable {G : Type*} [Group G] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)]

theorem isChain_translate (g : G) {s : Finset P} (h : IsChain (· ≤ ·) (s : Set P)) :
    IsChain (· ≤ ·) (translate G g s : Set P) := by
  rw [Finset.coe_map]
  exact h.image_of_map_rel _ _ _ fun _ _ h => smul_le_smul_of_covariant g h

/-- The action on the chains with `n` elements. -/
instance posetChainMulAction (n : ℕ) : MulAction G (PosetChain P n) where
  smul g s := ⟨translate G g s.1, isChain_translate g s.2.1, (Finset.card_map _).trans s.2.2⟩
  one_smul s := Subtype.ext (by
    change translate G 1 s.1 = s.1
    ext; simp [translate])
  mul_smul g h s := Subtype.ext (by
    change translate G (g * h) s.1 = translate G g (translate G h s.1)
    ext; simp [translate, mul_smul])

theorem coe_smul_posetChain (g : G) {n : ℕ} (s : PosetChain P n) :
    (g • s).1 = translate G g s.1 := rfl

variable (k : Type*) [CommRing k]

theorem chainBoundary_permRep (n : ℕ) (g : G) (c : PosetChain P (n + 1) →₀ k) :
    chainBoundary P k n (permRep k G _ g c) = permRep k G _ g (chainBoundary P k n c) := by
  classical
  suffices h : chainBoundary P k n ∘ₗ permRep k G _ g = permRep k G _ g ∘ₗ chainBoundary P k n from
    LinearMap.congr_fun h c
  ext s : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, permRep_single]
  rw [chainBoundary, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
    one_smul, map_sum]
  symm
  refine Finset.sum_bij (fun v _ => ⟨g • v.1, Finset.mem_map_of_mem _ v.2⟩)
    (fun _ _ => Finset.mem_attach _ _) (fun v _ w _ h => ?_) (fun w _ => ?_) fun v _ => ?_
  · exact Subtype.ext (MulAction.injective g (congrArg Subtype.val h))
  · obtain ⟨v, hv, h⟩ := Finset.mem_map.1 w.2
    exact ⟨⟨v, hv⟩, Finset.mem_attach _ _, Subtype.ext h⟩
  · rw [map_smul, permRep_single]
    congr 1
    · congr 1
      change _ = ((translate G g s.1).filter (· < g • v.1)).card
      rw [translate, Finset.filter_map, Finset.card_map]
      refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
      have hle (a b : P) : g • a ≤ g • b ↔ a ≤ b :=
        ⟨fun h => by simpa using smul_le_smul_of_covariant g⁻¹ h, smul_le_smul_of_covariant g⟩
      exact (lt_iff_lt_of_le_iff_le' (hle _ _) (hle _ _)).symm
    · congr 1
      refine Subtype.ext ?_
      exact Finset.map_erase ⟨(g • ·), MulAction.injective g⟩ s.1 v.1

variable [Finite G]

/-- The stabilizer of a chain fixes its elements. -/
theorem smul_eq_of_mem_stabilizer {n : ℕ} {s : PosetChain P n} {g : G} (hg : g ∈ stabilizer G s)
    {v : P} (hv : v ∈ s.1) : g • v = v := by
  refine smul_eq_of_map_eq_orderComplex (smul_eq_of_smul_le_of_finite (G := G)) g
    (mem_orderComplex_iff.2 ⟨⟨v, hv⟩, s.2.1⟩) (congrArg Subtype.val hg) v hv

theorem mem_stabilizer_posetChain_iff {n : ℕ} {s : PosetChain P n} {g : G} :
    g ∈ stabilizer G s ↔ ∀ v ∈ s.1, g • v = v := by
  refine ⟨fun hg v hv => smul_eq_of_mem_stabilizer hg hv, fun h => ?_⟩
  refine mem_stabilizer_iff.2 (Subtype.ext ?_)
  rw [coe_smul_posetChain]
  ext v
  rw [Finset.mem_map]
  exact ⟨fun ⟨w, hw, h'⟩ => (h w hw).symm.trans h' ▸ hw, fun hv => ⟨v, hv, h v hv⟩⟩

variable (P G) in
/-- **The augmented chain complex of a poset with a group action.** The boundary maps are
equivariant, and the stabilizer of a chain fixes its faces. -/
theorem isPermComplex_chainBoundary : IsPermComplex G (chainBoundary P k) where
  comp_zero n c := chainInclusion_injective k n (by
    rw [chainInclusion_chainBoundary, chainInclusion_chainBoundary, bd_bd, map_zero])
  equivariant := chainBoundary_permRep k
  mem_fixedChains n s := by
    classical
    rw [chainBoundary, Finsupp.linearCombination_single, one_smul]
    refine sum_mem fun v _ => Submodule.smul_mem _ _ (single_mem_fixedChains (fun g hg => ?_) _)
    exact mem_stabilizer_posetChain_iff.2 fun w hw =>
      smul_eq_of_mem_stabilizer hg (Finset.mem_of_mem_erase hw)

omit [CovariantClass G P (· • ·) (· ≤ ·)] [Finite G] in
variable (P) in
/-- The inclusion of the elements fixed by `H` in a linear extension of `P`. -/
def fixedInclusion (H : Subgroup G) (v : fixedPoints H P) : LinearExtension P := v.1

/-- The image of the chains fixed by `H`. -/
theorem map_fixedChains (H : Subgroup G) (n : ℕ) :
    (fixedChains k (PosetChain P n) H).map (chainInclusion k n) =
      Finsupp.supported k k (faces (augFaces ((orderComplex (fixedPoints H
        P)).toPreAbstractSimplicialComplex.map (fixedInclusion P H))) n) := by
  classical
  refine (Finsupp.lmapDomain_supported k k _ _).trans (congrArg _ (Set.ext fun s => ?_))
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨?_, s.2.2⟩
    rcases s.1.eq_empty_or_nonempty with h | h
    · exact .inl h
    · refine .inr (PreAbstractSimplicialComplex.mem_map_iff.2
        ⟨@Finset.subtype P (· ∈ fixedPoints H P) (Classical.decPred _) s.1,
          mem_orderComplex_iff.2 ⟨?_, ?_⟩, ?_⟩)
      · obtain ⟨v, hv⟩ := h
        exact ⟨⟨v, fun g => smul_eq_of_mem_stabilizer (hs g.2) hv⟩, Finset.mem_subtype.2 hv⟩
      · intro v hv w hw hne
        exact s.2.1 (Finset.mem_subtype.1 hv) (Finset.mem_subtype.1 hw)
          fun h => hne (Subtype.ext h)
      · ext v
        refine Finset.mem_image.trans ⟨?_, fun hv => ?_⟩
        · rintro ⟨w, hw, rfl⟩
          exact (@Finset.mem_subtype _ _ (_) _ _).1 hw
        · exact ⟨⟨v, fun g => smul_eq_of_mem_stabilizer (hs g.2) hv⟩, Finset.mem_subtype.2 hv, rfl⟩
  · rintro ⟨h | h, hn⟩
    · subst h
      exact ⟨⟨∅, by simp, hn⟩, fun g _ => mem_stabilizer_posetChain_iff.2 (by simp), rfl⟩
    · obtain ⟨t, ht, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.1 h
      have hch := (mem_orderComplex_iff.1 ht).2
      let u : Finset P := (t.image (fixedInclusion P H) : Finset (LinearExtension P))
      have hu (v : P) (hv : v ∈ u) : ∃ w ∈ t, w.1 = v :=
        (@Finset.mem_image _ _ (_) _ _ _).1 hv
      refine ⟨⟨u, fun v hv w hw hne => ?_, hn⟩, fun g hg => mem_stabilizer_posetChain_iff.2
        fun v hv => ?_, rfl⟩
      · obtain ⟨v, hv', rfl⟩ := hu v hv
        obtain ⟨w, hw', rfl⟩ := hu w hw
        exact hch hv' hw' fun h => hne (congrArg _ h)
      · obtain ⟨w, _, rfl⟩ := hu v hv
        exact w.2 ⟨g, hg⟩

/-- **Fixed points in the augmented chain complex.** If the reduced homology of the poset of the
elements fixed by `H` vanishes, then the complex of the chains fixed by `H` is acyclic. -/
theorem isFixedAcyclic_chainBoundary (H : Subgroup G)
    (h : ∀ m, IsAcyclicBelow k (orderComplex (fixedPoints H P)).toPreAbstractSimplicialComplex m) :
    IsFixedAcyclic (chainBoundary P k) H := by
  intro n z hz hz'
  classical
  have hac := isAcyclicBelow_iff.1 ((isAcyclicBelow_map_iff (R := k)
    (f := fixedInclusion P H) Subtype.val_injective).2 (h (n + 1)))
      n n.lt_succ_self
  have hsup : supp k _ n (chainInclusion k n z) :=
    (map_fixedChains k H n).le (Submodule.mem_map_of_mem hz)
  obtain ⟨y, hy, hyz⟩ := hac _ hsup (by
    cases n with
    | zero =>
      have hle : Finsupp.supported k k (faces (augFaces ((orderComplex (fixedPoints H
          P)).toPreAbstractSimplicialComplex.map (fixedInclusion P H))) 0) ≤
            LinearMap.ker (bd k) := by
        rw [Finsupp.supported_eq_span_single, Submodule.span_le]
        rintro _ ⟨s, ⟨-, hs⟩, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, bd_single_one, Finset.card_eq_zero.1 hs]
        simp [bdFace]
      exact hle hsup
    | succ n => rw [← chainInclusion_chainBoundary, show chainBoundary P k n z = 0 from hz',
        map_zero])
  obtain ⟨c, hc, rfl⟩ := (map_fixedChains k H (n + 1)).ge hy
  exact ⟨c, hc, chainInclusion_injective k n (by rw [chainInclusion_chainBoundary, hyz])⟩

/-- The complex of the chains fixed by `H` is acyclic if the poset of the elements fixed by `H` is
contractible. -/
theorem isFixedAcyclic_chainBoundary_of_contractibleSpace [Finite P] (H : Subgroup G)
    [ContractibleSpace (orderComplex (fixedPoints H P)).Realization] :
    IsFixedAcyclic (chainBoundary P k) H :=
  isFixedAcyclic_chainBoundary k H fun m => PosetProducts.isAcyclicBelow_of_contractibleSpace _ m

end Action

end TopComb.SubgroupComplexes
