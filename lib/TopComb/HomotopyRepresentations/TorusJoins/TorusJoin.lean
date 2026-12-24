module

public import TopComb.EquivariantHomotopy.TorusRep.RepresentationGroups
public import TopComb.HomotopyRepresentations.TorusJoins.FixedSetDimension
public import TopComb.HomotopyRepresentations.TorusJoins.JoinSystem
public import TopComb.TransformationGroups.FamilyExtension

/-!
# The join of two homotopy representations of a torus

The join of two homotopy representations of a torus has the equivariant homotopy type of a
homotopy representation, and the dimension functions are added (T. tom Dieck, *Transformation
Groups*, II (10.5), p. 169). This holds for generalized homotopy representations, with the
condition on the dimensions of the fixed sets, with all conditions of II (10.1), and for finite
complexes. So the types of homotopy representations of a torus form monoids.

The product of two orbits of a torus is in general not an orbit. The cells of the join are obtained
from the products of cells and from cell structures of the orbit spaces `T/KL` of `T/K × T/L`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

universe u

namespace TopComb

open HomotopyRep

namespace TorusRep

/-! ### Conditions (v) and (vi) -/

section Isotropy

variable {T : Type u} [CommGroup T] [TopologicalSpace T] {X Y : Type u}
  [TopologicalSpace X] [MulAction T X] [TopologicalSpace Y] [MulAction T Y]
  {d d' : Subgroup T → ℕ}

/-- A nonempty fixed set is the fixed set of an isotropy group. -/
theorem exists_stabilizer (h : Ordinary X d) [T2Space X] {H : Subgroup T}
    (hH : IsClosed (H : Set T)) {x : X} (hx : H ≤ stabilizer T x) :
    ∃ z : X, H ≤ stabilizer T z ∧ stabilizer T z ≤ stabilizer T x ∧ d H = d (stabilizer T z) := by
  have := h.continuous
  have hf : {K : Subgroup T | H ≤ K ∧ ∃ z : X, stabilizer T z = K}.Finite :=
    (finite_stabilizers h.orbitTypes).subset fun K ⟨_, z, hz⟩ => ⟨z, hz⟩
  obtain ⟨K, hKx, ⟨hHK, z, rfl⟩, hmin⟩ := hf.exists_le_minimal
    (show stabilizer T x ∈ _ from ⟨hx, x, rfl⟩)
  refine ⟨z, hHK, hKx, ?_⟩
  have he : fixedPoints H X = fixedPoints (stabilizer T z) X := by
    ext y
    rw [mem_fixedPoints_iff_le, mem_fixedPoints_iff_le]
    refine ⟨fun hy => ?_, hHK.trans⟩
    obtain ⟨w, hw⟩ := h.intersection y z
    have := hmin ⟨hw ▸ le_inf hy hHK, w, rfl⟩ (hw ▸ inf_le_right)
    exact this.trans (hw ▸ inf_le_left)
  exact (h.spheres H hH).unique (he ▸ h.spheres _ (isClosed_stabilizer' z))

theorem ordinary_antitone (h : Ordinary X d) [T2Space X] {H L : Subgroup T}
    (hH : IsClosed (H : Set T)) (hL : IsClosed (L : Set T)) (hHL : H ≤ L) : d L ≤ d H := by
  have := h.continuous
  rcases isEmpty_or_nonempty (fixedPoints L X) with hLe | ⟨⟨x, hx⟩⟩
  · rw [(h.spheres L hL).zero_iff.mpr hLe]
    exact Nat.zero_le _
  obtain ⟨z, hz, -, hdz⟩ := exists_stabilizer h hL (mem_fixedPoints_iff_le.mp hx)
  obtain ⟨w, hw, hwz, hdw⟩ := exists_stabilizer h hH (hHL.trans hz)
  rw [hdz, hdw]
  rcases hwz.eq_or_lt with he | hlt
  · rw [he]
  · exact (h.strict w _ (isClosed_stabilizer' z) hlt).le

/-- The strict inequality (v) for subgroups of isotropy groups. -/
theorem ordinary_lt_of_not_le (h : Ordinary X d) [T2Space X] {H L : Subgroup T}
    (hH : IsClosed (H : Set T)) (hL : IsClosed (L : Set T)) (hHL : H ≤ L) {x : X}
    (hx : H ≤ stabilizer T x) (hLx : ¬ L ≤ stabilizer T x) : d L < d H := by
  have := h.continuous
  rcases isEmpty_or_nonempty (fixedPoints L X) with hLe | ⟨⟨y, hy⟩⟩
  · rw [(h.spheres L hL).zero_iff.mpr hLe, Nat.pos_iff_ne_zero, ne_eq,
      (h.spheres H hH).zero_iff, not_isEmpty_iff]
    exact ⟨x, mem_fixedPoints_iff_le.mpr hx⟩
  obtain ⟨z, hz, -, hdz⟩ := exists_stabilizer h hL (mem_fixedPoints_iff_le.mp hy)
  obtain ⟨w, hw⟩ := h.intersection x z
  have hlt : stabilizer T w < stabilizer T z :=
    lt_of_le_of_ne (hw ▸ inf_le_right) fun he => hLx (hz.trans (he ▸ hw ▸ inf_le_left))
  rw [hdz]
  exact (h.strict w _ (isClosed_stabilizer' z) hlt).trans_le
    (ordinary_antitone h hH (isClosed_stabilizer' w) (hw ▸ le_inf hx (hHL.trans hz)))

/-- **Condition (v) for a join.** -/
theorem strict_join (h : Ordinary X d) (h' : Ordinary Y d') [T2Space X] [T2Space Y]
    (p : PairJoin X Y) {L : Subgroup T} (hLc : IsClosed (L : Set T)) (hL : stabilizer T p < L) :
    d L + d' L < d (stabilizer T p) + d' (stabilizer T p) := by
  have := h.continuous
  have := h'.continuous
  rcases stabilizer_join (G := T) p with ⟨x, hp⟩ | ⟨y, hp⟩ | ⟨x, y, hp⟩
  · have hc : IsClosed (stabilizer T p : Set T) := hp ▸ isClosed_stabilizer' x
    exact add_lt_add_of_lt_of_le (ordinary_lt_of_not_le h hc hLc hL.le hp.le (hp ▸ hL.not_ge))
      (ordinary_antitone h' hc hLc hL.le)
  · have hc : IsClosed (stabilizer T p : Set T) := hp ▸ isClosed_stabilizer' y
    exact add_lt_add_of_le_of_lt (ordinary_antitone h hc hLc hL.le)
      (ordinary_lt_of_not_le h' hc hLc hL.le hp.le (hp ▸ hL.not_ge))
  · have hc : IsClosed (stabilizer T p : Set T) := by
      rw [hp]
      exact (isClosed_stabilizer' x).inter (isClosed_stabilizer' y)
    by_cases hx : L ≤ stabilizer T x
    · refine add_lt_add_of_le_of_lt (ordinary_antitone h hc hLc hL.le)
        (ordinary_lt_of_not_le h' (x := y) hc hLc hL.le (hp ▸ inf_le_right) fun hy =>
          hL.not_ge ?_)
      exact hp ▸ le_inf hx hy
    · exact add_lt_add_of_lt_of_le
        (ordinary_lt_of_not_le h (x := x) hc hLc hL.le (hp ▸ inf_le_left) hx)
        (ordinary_antitone h' hc hLc hL.le)

end Isotropy

/-! ### Dimensions in terms of cells -/

section Dimension

variable {T : Type u} [CommGroup T] [TopologicalSpace T] {X : Type u} [TopologicalSpace X]
  [MulAction T X]

/-- The number `k - 1` is the maximal dimension of a cell `T/L × D^m` with `H ≤ L`. -/
def CellDim (K : GCWComplex.{u, u} T (univ : Set X)) (H : Subgroup T) (k : ℕ) : Prop :=
  (∀ m L, K.HasCell m L → H ≤ L → m + quotDim L < k) ∧
    (k = 0 ∨ ∃ m L, K.HasCell m L ∧ H ≤ L ∧ m + quotDim L + 1 = k)

variable [ContinuousSMul T X] [CompactSpace T]
  (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)

include hT

/-- The expected dimension of a fixed set in terms of cells. -/
theorem hasExpectedDimension_iff_cellDim (K : GCWComplex.{u, u} T (univ : Set X)) {D : ℕ}
    (hD : K.skeletonLT D = univ) (H : Subgroup T) (k : ℕ) :
    HomotopySphere.HasExpectedDimension (fixedPoints H X) k ↔ CellDim K H k := by
  have h := hasCoveringDimLT_fixedPoints_iff hT K hD H
  rw [HomotopySphere.hasExpectedDimension_iff]
  constructor
  · rintro ⟨hk, hm⟩
    refine ⟨(h k).mp hk, ?_⟩
    rcases k with - | k
    · exact .inl rfl
    have h' := hm k (Nat.lt_succ_self k)
    rw [h] at h'
    push Not at h'
    obtain ⟨m, L, hc, hL, hkc⟩ := h'
    exact .inr ⟨m, L, hc, hL,
      congrArg _ (le_antisymm (Nat.lt_succ_iff.mp ((h _).mp hk m L hc hL)) hkc)⟩
  · rintro ⟨hk, hc⟩
    refine ⟨(h k).mpr hk, fun m hm hlt => ?_⟩
    rcases hc with rfl | ⟨n, L, hc, hL, rfl⟩
    · exact Nat.not_lt_zero _ hm
    · exact absurd ((h m).mp hlt n L hc hL) (Nat.lt_succ_iff.mp hm).not_gt

end Dimension

end TorusRep

/-- The isotropy groups of the points of an open cell. -/
theorem GCellSystem.stabilizer_eq {T : Type u} [CommGroup T] [TopologicalSpace T] {X : Type u}
    [TopologicalSpace X] [MulAction T X] (S : GCellSystem T X) {c : S.Cell} {t : X}
    (h : t ∈ S.openCell c) : stabilizer T t = S.iso c := by
  obtain ⟨⟨g, x⟩, hx, rfl⟩ := h
  ext a
  change a • g • S.chr c x = g • S.chr c x ↔ _
  rw [smul_comm, smul_left_cancel_iff]
  exact ⟨fun h => (S.injective a hx hx h).2, fun h => S.smul_chr c a h x⟩

namespace HomotopyRep

section Join

variable {T : Type u} [CommGroup T] [TopologicalSpace T] [CompactSpace T] [ConnectedSpace T]
  (hT : TopologicalGroup.IsFiniteDimRealLieGroup T) {X Y : Type u}
  [TopologicalSpace X] [MulAction T X] [TopologicalSpace Y] [MulAction T Y]
  {d d' : Subgroup T → ℕ}

include hT

open TorusRep GCellSystem

/-- **The join of two homotopy representations of a torus** has the equivariant homotopy type of a
homotopy representation, in each version of the definition, and the dimension functions are
added. -/
theorem Generalized.exists_join_torus (h : Generalized X d) (h' : Generalized Y d') :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : MulAction T Z),
      GHomotopyEquivalent T Z (PairJoin X Y) ∧ Generalized Z (d + d') ∧
      (Geometric X d → Geometric Y d' → Geometric Z (d + d')) ∧
      (Ordinary X d → Ordinary Y d' → Ordinary Z (d + d')) ∧
      (FiniteComplex T X → FiniteComplex T Y → FiniteComplex T Z) := by
  have := hT.isTopologicalGroup
  have := hT.t2Space
  have := t2Space_of_generalized h
  have := t2Space_of_generalized h'
  have := h.continuous
  have := h'.continuous
  obtain ⟨K, n, hn, hK⟩ := h.exists_complex
  obtain ⟨L, m, hm, hL⟩ := h'.exists_complex
  let S := ofComplex K
  let R := ofComplex L
  have hcl (a : S.Cell) (b : R.Cell) :
      IsClosed ((S.iso a ⊔ R.iso b : Subgroup T) : Set T) :=
    isClosed_sup (S.isClosed_iso a) (R.isClosed_iso b)
  choose O hO using fun a b => exists_orbitCells hT (hcl a b)
  let M := quotDim (⊥ : Subgroup T)
  have hM (a b) : (O a b).rank ≤ M := by
    rw [hO]
    exact quotDim_antitone hT (by rw [Subgroup.coe_bot]; exact isClosed_singleton) (hcl a b) bot_le
  let J := S.join R O (fun _ => rfl) (fun _ => rfl) hM
  have horb (c : J.Cell) : orbDim S R O c ≤ M := by
    rcases c with a | b | ⟨⟨a, b⟩, i⟩
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact ((O a b).dim_le i).trans (hM a b)
  have hjd (c : J.Cell) : joinDim S R O c < n + m := by
    have h₁ (a : S.Cell) : S.dim a < n := le_of_ordCell K hn a.2
    have h₂ (b : R.Cell) : R.dim b < m := le_of_ordCell L hm b.2
    rcases c with a | b | ⟨⟨a, b⟩, i⟩
    · exact (h₁ a).trans_le (Nat.le_add_right _ _)
    · exact (h₂ b).trans_le (Nat.le_add_left _ _)
    · have := h₁ a
      have := h₂ b
      change S.dim a + 1 + R.dim b < n + m
      omega
  have hrank (c : J.Cell) : J.rank c = joinDim S R O c * (M + 1) + orbDim S R O c := rfl
  have hdim (c : J.Cell) : J.dim c = joinDim S R O c + orbDim S R O c := rfl
  obtain ⟨Z, Q, f, hf, hQ, hQD, hZ⟩ := J.exists_gcwComplex
    (δ := fun k => k / (M + 1) + k % (M + 1)) (fun c => by
      have := Nat.lt_succ_of_le (horb c)
      rw [hdim, hrank, Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos M), Nat.div_eq_of_lt this,
        Nat.mul_add_mod, Nat.mod_eq_of_lt this, add_zero])
    (N := (n + m) * (M + 1)) (fun c => by
      have := Nat.mul_le_mul_right (M + 1) (Nat.succ_le_of_lt (hjd c))
      have := horb c
      rw [Nat.succ_mul] at *
      rw [hrank]
      omega)
    (D := n + m + M) fun c => by
      have := hjd c
      have := horb c
      rw [hdim]
      omega
  -- the homotopy type
  obtain ⟨f₁, hf₁, hfL⟩ := K.exists_locallyCompactMap hn
  obtain ⟨g₁, hg₁, hgL⟩ := L.exists_locallyCompactMap hm
  have he₁ : GHomotopyEquivalent T J.Weak (PairJoin X Y) :=
    gHomotopyEquivalent_weak S R O (fun _ => rfl) (fun _ => rfl) hM (compactFinite_ofComplex K)
      (compactFinite_ofComplex L) hf₁ hfL hg₁ hgL
  have he₂ : GHomotopyEquivalent T J.Weak Z := by
    obtain ⟨g, ⟨F, hF⟩, ⟨F', hF'⟩⟩ := hf
    exact ⟨⟨f.toFun, fun k x => f.map_smul k x⟩, ⟨g.toFun, fun k x => g.map_smul k x⟩,
      ⟨F.toContinuousMap, fun k t x => hF t k x, F.map_zero_left, F.map_one_left⟩,
      ⟨F'.toContinuousMap, fun k t x => hF' t k x, F'.map_zero_left, F'.map_one_left⟩⟩
  have he : GHomotopyEquivalent T Z (PairJoin X Y) := he₂.symm.trans he₁
  -- the isotropy groups
  have hcell (k N) : Q.HasCell k N ↔ ∃ c : J.Cell, J.dim c = k ∧ J.iso c = N := by
    rw [hQ]
    refine exists_congr fun c => and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact (J.stabilizer_eq ht).symm
    · rintro rfl
      have h0 : J.chr c (CubeDisk.center _) ∈ J.openCell c :=
        ⟨(1, CubeDisk.center _), by
          rw [mem_ofPred_eq, CubeDisk.norm_center]; exact zero_lt_one, one_smul _ _⟩
      exact ⟨_, h0, J.stabilizer_eq h0⟩
  have hst₁ (z : Z) : ∃ p : PairJoin X Y, stabilizer T p = stabilizer T z := by
    obtain ⟨c, g, x, hx, hz⟩ := Q.exists_openCell z
    obtain ⟨c, -, t, -, ht⟩ := (hQ c.1 _).mp ((hasCell_iff Q).mpr ⟨c.2, rfl⟩)
    refine ⟨t, ht.trans ?_⟩
    rw [← hz]
    exact (stabilizer_smul_charMap (Q.cells _) _ g hx).symm
  have hst₂ (p : PairJoin X Y) : ∃ z : Z, stabilizer T z = stabilizer T p := by
    obtain ⟨c, hc⟩ := J.exists_mem_openCell p
    obtain ⟨z, -, -, hz⟩ := (hQ _ _).mpr ⟨c, rfl, p, hc, rfl⟩
    exact ⟨z, hz⟩
  have hotypes : (range (orbitTypeOf T : Z → OrbitType T)).Finite := by
    refine (PairJoin.finite_orbitTypes_of_lie hT (fun x : X => isClosed_stabilizer' x)
      (fun y : Y => isClosed_stabilizer' y) h.orbitTypes h'.orbitTypes).subset ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨p, hp⟩ := hst₁ z
    exact ⟨p, congrArg OrbitType.mk hp⟩
  have hG : Generalized Z (d + d') := by
    refine ⟨inferInstance, ⟨Q, n + m + M, ?_⟩, hotypes,
      he.hasDimensions (h.spheres.join h'.spheres)⟩
    have h₁ : Q.skeletonLT (n + m + M) ⊆ Q.skeleton (n + m + M) :=
      Q.skeletonLT_mono (Nat.le_succ _)
    exact eq_univ_of_univ_subset (hQD.symm.subset.trans h₁)
  -- the dimensions
  have hgeo (hX : Geometric X d) (hY : Geometric Y d') : Geometric Z (d + d') := by
    refine ⟨hG, fun H hH => (TorusRep.hasExpectedDimension_iff_cellDim hT Q hQD H _).mpr ?_⟩
    obtain ⟨h₁, h₂⟩ := (TorusRep.hasExpectedDimension_iff_cellDim hT K hn H _).mp
      (hX.dimension H hH)
    obtain ⟨h₁', h₂'⟩ := (TorusRep.hasExpectedDimension_iff_cellDim hT L hm H _).mp
      (hY.dimension H hH)
    have hSc (a : S.Cell) : K.HasCell (S.dim a) (S.iso a) := (hasCell_iff K).mpr ⟨a.2, rfl⟩
    have hRc (b : R.Cell) : L.HasCell (R.dim b) (R.iso b) := (hasCell_iff L).mpr ⟨b.2, rfl⟩
    have hsum (a : S.Cell) (b : R.Cell) := quotDim_inf_add_sup hT (S.isClosed_iso a)
      (R.isClosed_iso b)
    constructor
    · intro k N hN hHN
      obtain ⟨c, rfl, rfl⟩ := (hcell _ _).mp hN
      change _ < d H + d' H
      rcases c with a | b | ⟨⟨a, b⟩, i⟩
      · exact (h₁ _ _ (hSc a) hHN).trans_le (Nat.le_add_right _ _)
      · exact (h₁' _ _ (hRc b) hHN).trans_le (Nat.le_add_left _ _)
      · have e₁ := h₁ _ _ (hSc a) (hHN.trans inf_le_left)
        have e₂ := h₁' _ _ (hRc b) (hHN.trans inf_le_right)
        have e₃ := hsum a b
        have e₄ := ((O a b).dim_le i).trans_eq (hO a b)
        change S.dim a + 1 + R.dim b + (O a b).dim i + quotDim (S.iso a ⊓ R.iso b) < _
        omega
    · change d H + d' H = 0 ∨ ∃ k N, _ ∧ _ ∧ _ = d H + d' H
      rcases h₂ with h₂ | ⟨k, N, hk, hN, h₂⟩ <;> rcases h₂' with h₂' | ⟨k', N', hk', hN', h₂'⟩
      · exact .inl (by rw [h₂, h₂'])
      · obtain ⟨b, rfl⟩ := (hasCell_iff L).mp hk'
        exact .inr ⟨k', _, (hcell _ _).mpr ⟨.inr (.inl ⟨k', b⟩), rfl, rfl⟩, hN',
          show k' + quotDim (L.isotropy k' b) + 1 = _ by omega⟩
      · obtain ⟨a, rfl⟩ := (hasCell_iff K).mp hk
        exact .inr ⟨k, _, (hcell _ _).mpr ⟨.inl ⟨k, a⟩, rfl, rfl⟩, hN,
          show k + quotDim (K.isotropy k a) + 1 = _ by omega⟩
      · obtain ⟨a, rfl⟩ := (hasCell_iff K).mp hk
        obtain ⟨b, rfl⟩ := (hasCell_iff L).mp hk'
        let a' : S.Cell := ⟨k, a⟩
        let b' : R.Cell := ⟨k', b⟩
        have e₃ : quotDim (K.isotropy k a ⊓ L.isotropy k' b) + quotDim (S.iso a' ⊔ R.iso b') =
          quotDim (K.isotropy k a) + quotDim (L.isotropy k' b) := hsum a' b'
        have e₄ := (O a' b').dim_top.trans (hO a' b')
        refine .inr ⟨k + 1 + k' + (O a' b').dim (O a' b').top, _, (hcell _ _).mpr
          ⟨.inr (.inr ⟨(a', b'), (O a' b').top⟩), rfl, rfl⟩, le_inf hN hN', ?_⟩
        change _ + quotDim (K.isotropy k a ⊓ L.isotropy k' b) + 1 = _
        omega
  refine ⟨Z, inferInstance, inferInstance, he, hG, hgeo, fun hX hY =>
    ⟨hgeo hX.toGeometric hY.toGeometric, fun z N hN hzN => ?_, fun z w => ?_⟩, fun hX hY => ?_⟩
  · obtain ⟨p, hp⟩ := hst₁ z
    rw [← hp] at hzN ⊢
    exact TorusRep.strict_join hX hY p hN hzN
  · obtain ⟨p, hp⟩ := hst₁ z
    obtain ⟨q, hq⟩ := hst₁ w
    obtain ⟨r, hr⟩ := intersection_join hX hY p q
    obtain ⟨v, hv⟩ := hst₂ r
    exact ⟨v, by rw [hv, hr, hp, hq]⟩
  · have : Finite S.Cell := hK hX
    have : Finite R.Cell := hL hY
    have (a : S.Cell) (b : R.Cell) : Finite (O a b).Cell := (O a b).finite
    have : Finite J.Cell := inferInstanceAs (Finite (_ ⊕ _ ⊕ Σ c : S.Cell × R.Cell, _))
    have := hZ this
    have : T2Space Z := t2Space_of_generalized hG
    have hfin := Q.finite_cells_of_isCompact isCompact_univ
    refine ⟨Q, finite_univ_iff.mp (hfin.subset fun c _ => ?_)⟩
    rw [mem_ofPred_eq, univ_inter]
    exact (Q.cells c.1).openCell_nonempty c.2

end Join

end HomotopyRep

namespace TorusRep

/-! ### The monoids of types -/

section Types

open GHType

theorem mem_generatedTypes_iff {G : Type u} [Group G] [TopologicalSpace G]
    {P : GSpaceCat G → (Subgroup G → ℕ) → Prop} (h₀ : P ⟨PEmpty⟩ 0)
    (hP : ∀ X Y d d', P X d → P Y d' →
      ∃ Z : GSpaceCat G, GHomotopyEquivalent G Z (PairJoin X Y) ∧ P Z (d + d'))
    {a : GHType G} : a ∈ generatedTypes G P ↔
      ∃ (X : GSpaceCat G) (d : Subgroup G → ℕ), mk (G := G) X = a ∧ P X d := by
  refine ⟨fun ha => ?_, fun ⟨X, d, ha, hX⟩ => ha ▸ mk_mem_generatedTypes hX⟩
  induction ha using AddSubmonoid.closure_induction with
  | mem a ha => exact ha
  | zero => exact ⟨⟨PEmpty⟩, 0, rfl, h₀⟩
  | add a b _ _ iha ihb =>
    obtain ⟨X, d, rfl, hX⟩ := iha
    obtain ⟨Y, d', rfl, hY⟩ := ihb
    obtain ⟨Z, hZ, h⟩ := hP X Y d d' hX hY
    exact ⟨Z, d + d', mk_eq_mk.mpr hZ, h⟩

variable {T : Type u} [CommGroup T] [TopologicalSpace T] [CompactSpace T] [ConnectedSpace T]
  (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)

include hT

/-- For a torus the types of finite homotopy representations are closed under joins. -/
theorem mem_finiteRepTypes_iff {a : GHType T} : a ∈ finiteRepTypes T ↔
    ∃ (X : GSpaceCat T) (d : Subgroup T → ℕ), mk (G := T) X = a ∧ Ordinary X d ∧
      FiniteComplex T X :=
  mem_generatedTypes_iff (ordinary_empty T) fun X Y d d' hX hY => by
    obtain ⟨Z, _, _, hZ, h, -, ho, hf⟩ :=
      hX.1.toGeneralized.exists_join_torus hT hY.1.toGeneralized
    have := h.continuous
    exact ⟨⟨Z⟩, hZ, ho hX.1 hY.1, hf hX.2 hY.2⟩

/-- For a torus the types of homotopy representations are closed under joins. -/
theorem mem_repTypes_iff {a : GHType T} : a ∈ repTypes T ↔
    ∃ (X : GSpaceCat T) (d : Subgroup T → ℕ), mk (G := T) X = a ∧ Ordinary X d :=
  mem_generatedTypes_iff (P := fun X d => Ordinary X d) (ordinary_empty T).1
    fun X Y d d' hX hY => by
      obtain ⟨Z, _, _, hZ, h, -, ho, -⟩ :=
        hX.toGeneralized.exists_join_torus hT hY.toGeneralized
      have := h.continuous
      exact ⟨⟨Z⟩, hZ, ho hX hY⟩

/-- For a torus the types of generalized homotopy representations are closed under joins. -/
theorem mem_generalizedRepTypes_iff {a : GHType T} : a ∈ generalizedRepTypes T ↔
    ∃ (X : GSpaceCat T) (d : Subgroup T → ℕ), mk (G := T) X = a ∧ Generalized X d :=
  mem_generatedTypes_iff (P := fun X d => Generalized X d) (ordinary_empty T).1.toGeneralized
    fun X Y d d' hX hY => by
      obtain ⟨Z, _, _, hZ, h, -⟩ := hX.exists_join_torus hT hY
      have := h.continuous
      exact ⟨⟨Z⟩, hZ, h⟩

end Types

end TorusRep

end TopComb
