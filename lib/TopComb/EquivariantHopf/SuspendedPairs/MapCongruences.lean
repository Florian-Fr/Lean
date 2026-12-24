module

public import TopComb.EquivariantHopf.CircleTargets.Suspension
public import TopComb.EquivariantHopf.SuspendedPairs.SuspendedAssumptions
public import TopComb.EquivariantHopf.SuspensionMaps.RationalCongruence

/-!
# Congruences between the degrees of `G`-maps `X → Y`

T. tom Dieck, *Transformation Groups*, p. 130. Let `G` be a finite group and let the `G`-complex `X`
and the `G`-space `Y` satisfy the assumptions II(4.10), with `1 + dim X^{>K} < n(K)` for the groups
`K` in `φ(G, X, Y)`. There is no group structure on `[X, Y]_G`, but the suspensions `Σ²(σX)` and
`Σ²(σY)` satisfy the assumptions of II(4.16)–(4.18), and `Σ²(σf)` has the same degrees as `f`. This
gives congruences for the degrees `d(f^K)` of the `G`-maps `f : X → Y`.

* `TopComb.HopfAssumptions.exists_suspensionHopf`: the passage to `Σ²(σX)` and `Σ²(σY)`.
* `TopComb.HopfAssumptions.exists_index_degree_sub`: there is a subgroup of index `∏ |WK|` in the
  group of the systems of degrees which contains the differences of the systems of degrees of any
  two `G`-maps.
* `TopComb.HopfAssumptions.exists_rational_congruence`: for every `K` in `φ(G, X, Y)` a congruence
  `d(f^K) ≡ c + ∑ a_L d(f^L)` modulo `|WK|` with rational numbers `a_L`, `a_K = 0`, and `c`; one can
  take `c = 0` unless `X^G = Y^G = ∅`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TopologicalSpace

namespace TopComb

/-- An orientation as an orientation in an equal degree. -/
def CohomologyOrientation.cast {U : Type} [TopologicalSpace U] {p q : ℕ} (h : p = q)
    (o : CohomologyOrientation U p) : CohomologyOrientation U q := h ▸ o

theorem mapDegree_cast {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {p q : ℕ} (h : p = q)
    (oU : CohomologyOrientation U p) (oV : CohomologyOrientation V p) (f : C(U, V)) :
    mapDegree (oU.cast h) (oV.cast h) f = mapDegree oU oV f := by
  subst h
  rfl

/-- Rational congruences for vectors in `ℤ^{R ∪ N}` whose coordinates in `N` are constant. -/
theorem exists_rational_congruence_union {α ι : Type*} {R N : Set α} (hRN : Disjoint R N)
    [Fintype R] [Finite N] (D : AddSubgroup ((R ∪ N : Set α) → ℤ)) (r : R) (M : ℤ)
    (hD : ∀ z ∈ D, (∀ i, i ≠ ⟨r.1, .inl r.2⟩ → z i = 0) → M ∣ z ⟨r.1, .inl r.2⟩)
    (d : ι → R → ℤ) (v : ι → (R ∪ N : Set α) → ℤ) (hv : ∀ f, v f ∈ D)
    (hvd : ∀ f (i : R), v f ⟨i.1, .inl i.2⟩ = d f i)
    (hvN : ∀ f f' (i : N), v f ⟨i.1, .inr i.2⟩ = v f' ⟨i.1, .inr i.2⟩) :
    ∃ (a : R → ℚ) (c : ℚ), a r = 0 ∧ (IsEmpty N → c = 0) ∧
      ∀ f, ∃ m : ℤ, (m : ℚ) = c + ∑ i, a i * d f i ∧ d f r ≡ m [ZMOD M] := by
  classical
  have : Fintype N := .ofFinite _
  obtain ⟨a, ha0, h⟩ := exists_rational_congruence D ⟨r.1, .inl r.2⟩ M hD
  let e : R ⊕ N ≃ (R ∪ N : Set α) := (Equiv.Set.union hRN).symm
  have he (i : R) : e (.inl i) = ⟨i.1, .inl i.2⟩ := Equiv.Set.union_symm_apply_left hRN i
  have he' (i : N) : e (.inr i) = ⟨i.1, .inr i.2⟩ := Equiv.Set.union_symm_apply_right hRN i
  by_cases hf : Nonempty ι
  · obtain ⟨f₀⟩ := hf
    refine ⟨fun i ↦ a ⟨i.1, .inl i.2⟩,
      ∑ i : N, a ⟨i.1, .inr i.2⟩ * v f₀ ⟨i.1, .inr i.2⟩, ha0, fun _ ↦ Finset.sum_of_isEmpty _,
      fun f ↦ ?_⟩
    obtain ⟨m, hm, hm'⟩ := h _ (hv f)
    refine ⟨m, hm.trans ?_, hvd f r ▸ hm'⟩
    rw [← e.sum_comp, Fintype.sum_sum_type, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [he', hvN f f₀]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [he, hvd]
  · exact ⟨0, 0, rfl, fun _ ↦ rfl, fun f ↦ (hf ⟨f⟩).elim⟩

variable {G : Type} [Group G]

theorem mapConjSubgroup_top (g : G) : mapConjSubgroup g ⊤ = ⊤ := by
  have h := mapConjSubgroup_mapConjSubgroup_inv g (⊤ : Subgroup G)
  exact eq_top_iff.2 (h.ge.trans (mapConjSubgroup_mono g le_top))

theorem suspendedDimension_conj {X : Type} [MulAction G X] {n : Subgroup G → ℕ}
    (hn : ∀ g H, n (mapConjSubgroup g H) = n H) (k : ℕ) (g : G) (H : Subgroup G) :
    suspendedDimension X n k (mapConjSubgroup g H) = suspendedDimension X n k H := by
  have h1 (g : G) (H : Subgroup G) (h : Nonempty (MulAction.fixedPoints H X)) :
      Nonempty (MulAction.fixedPoints (mapConjSubgroup g H) X) := by
    obtain ⟨x, hx⟩ := h
    refine ⟨⟨g • x, fun l ↦ ?_⟩⟩
    obtain ⟨_, l, hl, rfl⟩ := l
    change (g * l * g⁻¹) • g • x = g • x
    rw [mul_smul, inv_smul_smul, mul_smul]
    exact congrArg (g • ·) (hx ⟨l, hl⟩)
  by_cases h : IsEmpty (MulAction.fixedPoints H X)
  · rw [suspendedDimension_of_isEmpty h, suspendedDimension_of_isEmpty]
    rw [← not_nonempty_iff]
    intro h'
    have h2 := h1 g⁻¹ _ h'
    rw [mapConjSubgroup_inv_mapConjSubgroup] at h2
    exact h2.elim h.false
  · rw [not_isEmpty_iff] at h
    rw [suspendedDimension_of_nonempty h, suspendedDimension_of_nonempty (h1 g H h), hn]

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G] {X Y : Type} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  {n : Subgroup G → ℕ} {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {H : Subgroup G}

/-- The degrees `d(f^H)`, `H ∈ R`, of a `G`-map `f : X → Y`. -/
def HopfOrientation.degrees (O : HopfOrientation G X Y n) {R : Set (Subgroup G)}
    (hR : HopfRepresentatives X Y n R) (h0 : ∀ H ∈ hopfSupport X Y n, 0 < n H)
    (f : GMap G X Y) (H : R) : ℤ :=
  O.degree (hR.subset H.2) (h0 _ (hR.subset H.2)) f

namespace HopfAssumptions

/-- The group `G` as an additional group in `φ(G, Σᵏ(σX), Σᵏ(σY))`. -/
def newGroups (G X Y : Type) [Group G] [MulAction G X] [MulAction G Y] : Set (Subgroup G) :=
  {L | L = ⊤ ∧ IsEmpty (MulAction.fixedPoints L X) ∧ IsEmpty (MulAction.fixedPoints L Y)}

/-- **The set `φ(G, Σᵏ(σX), Σᵏ(σY))`**, `k ≥ 2`, is the union of `φ(G, X, Y)` and, in the case
`X^G = Y^G = ∅`, of `{G}`. -/
theorem hopfSupport_iteratedSuspension (A : HopfAssumptions K Y n)
    (h0 : ∀ H ∈ hopfSupport X Y n, 0 < n H) (k : ℕ) :
    hopfSupport (TopComb.iteratedSuspension G X (k + 2)).carrier
      (TopComb.iteratedSuspension G Y (k + 2)).carrier (suspendedDimension X n (k + 2)) =
        hopfSupport X Y n ∪ newGroups G X Y := by
  ext H
  refine ⟨mem_hopfSupport_iteratedSuspension A, ?_⟩
  let y : MulAction.fixedPoints H (TopComb.iteratedSuspension G Y (k + 2)).carrier :=
    ⟨_, fun g ↦ (TopComb.iteratedSuspension G Y (k + 2)).smul_base g⟩
  rintro (h1 | ⟨rfl, hX, hY⟩)
  · refine ⟨mem_isotropyTypes_iteratedSuspension.2 (.inl h1.1), y, ?_⟩
    rw [suspendedDimension_of_nonempty (nonempty_fixedPoints_of_mem_isotropyTypes h1.1)]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (h0 H h1)
    rw [Nat.zero_add] at hj
    obtain ⟨z⟩ := A.nonempty H h1.1
    have h2 := A.isConnBelow h1.1
    rw [hj] at h2 ⊢
    obtain ⟨e⟩ := nonempty_homotopyEquiv_iteratedSuspension h2 z
      (A.homotopy_equiv H h1 j hj z) (k + 2) y
    rw [show j + 1 + (k + 2) + 1 = j + (k + 2) + 2 by omega]
    exact e.toEquiv.nontrivial
  · refine ⟨mem_isotropyTypes_iteratedSuspension.2 (.inr ⟨rfl, hX⟩), y, ?_⟩
    rw [suspendedDimension_of_isEmpty hX]
    obtain ⟨e⟩ := nonempty_homotopyEquiv_of_isEmpty hY k y
    exact e.toEquiv.nontrivial

open Classical in
/-- The orientations of the suspensions: those which correspond to the orientations of `X` and `Y`
under suspension, and any orientations for the additional group `G`. -/
def suspendedOrientation (A : HopfAssumptions K Y n) (O : HopfOrientation G X Y n)
    (h0 : ∀ H ∈ hopfSupport X Y n, 0 < n H) (k : ℕ) :
    HopfOrientation G (TopComb.iteratedSuspension G X (k + 2)).carrier
      (TopComb.iteratedSuspension G Y (k + 2)).carrier (suspendedDimension X n (k + 2)) where
  source H hH hH0 :=
    if h : H ∈ hopfSupport X Y n then
      ((O.source H h (h0 H h)).iteratedSuspension (h0 H h) (k + 2)).cast
        (suspendedDimension_of_nonempty (nonempty_fixedPoints_of_mem_isotropyTypes h.1) _).symm
    else ((A.iteratedSuspension h0 k).cohomology H hH hH0).some
  target H hH hH0 :=
    if h : H ∈ hopfSupport X Y n then
      ((O.target H h (h0 H h)).iteratedSuspension (h0 H h) (k + 2)).cast
        (suspendedDimension_of_nonempty (nonempty_fixedPoints_of_mem_isotropyTypes h.1) _).symm
    else
      ((A.iteratedSuspension h0 k).behaviour H hH hH0).choose.trans
        ((A.iteratedSuspension h0 k).cohomology H hH hH0).some

/-- **Suspension does not change the degrees.** -/
theorem degree_suspendedOrientation (A : HopfAssumptions K Y n) (O : HopfOrientation G X Y n)
    (h0 : ∀ H ∈ hopfSupport X Y n, 0 < n H) (k : ℕ) (h : H ∈ hopfSupport X Y n) (hH hH0)
    (f : GMap G X Y) :
    (A.suspendedOrientation O h0 k).degree (H := H) hH hH0
      (iteratedSuspensionMap f (k + 2)).toGMap = O.degree h (h0 H h) f := by
  unfold HopfOrientation.degree suspendedOrientation
  simp only [h, ↓reduceDIte]
  rw [mapDegree_cast]
  exact mapDegree_iteratedSuspension (h0 H h) _ _ f (k + 2)

variable {R : Set (Subgroup G)}

/-- Representatives for the conjugacy classes in `φ(G, Σᵏ(σX), Σᵏ(σY))`. -/
theorem representatives_iteratedSuspension (A : HopfAssumptions K Y n)
    (h0 : ∀ H ∈ hopfSupport X Y n, 0 < n H) (hR : HopfRepresentatives X Y n R) (k : ℕ) :
    HopfRepresentatives (TopComb.iteratedSuspension G X (k + 2)).carrier
      (TopComb.iteratedSuspension G Y (k + 2)).carrier (suspendedDimension X n (k + 2))
      (R ∪ newGroups G X Y) where
  subset := by
    rw [A.hopfSupport_iteratedSuspension h0 k]
    exact union_subset_union_left _ hR.subset
  exists_conj := by
    rw [A.hopfSupport_iteratedSuspension h0 k]
    rintro L (hL | hL)
    · obtain ⟨g, hg⟩ := hR.exists_conj L hL
      exact ⟨g, .inl hg⟩
    · exact ⟨1, .inr (by rwa [mapConjSubgroup_one])⟩
  eq_of_conj := by
    rintro H (hH | ⟨rfl, -⟩) g hg
    · rcases hg with hg | ⟨hg, -⟩
      · exact hR.eq_of_conj H hH g hg
      · have h1 := congrArg (mapConjSubgroup g⁻¹) hg
        rw [mapConjSubgroup_inv_mapConjSubgroup, mapConjSubgroup_top] at h1
        rw [hg, h1]
    · exact mapConjSubgroup_top g

/-- **The passage to `Σᵏ(σX)` and `Σᵏ(σY)`**, `k ≥ 2` (tom Dieck, p. 130). Let `X` and `Y` satisfy
II(4.10) and let `1 + dim X^{>K} < n(K)` for the groups `K` in `φ(G, X, Y)`. Then the suspensions
satisfy the assumptions of II(4.16)–(4.18), and the suspension of a `G`-map `f` has the degrees
`d(f^K)`. -/
theorem exists_suspensionHopf (A : HopfAssumptions K Y n) (O : HopfOrientation G X Y n)
    (hn : ∀ g H, n (mapConjSubgroup g H) = n H)
    (hdim : ∀ H ∈ hopfSupport X Y n, 0 < n H ∧ fixedAbove H X ⊆ K.skeletonLT (n H - 1))
    (hR : HopfRepresentatives X Y n R) (k : ℕ) :
    ∃ P : SuspensionHopf (TopComb.iteratedSuspension G X (k + 1)).smul_base
        (TopComb.iteratedSuspension G Y (k + 2)).base (iteratedSuspensionComplex K (k + 1))
        (suspendedDimension X n (k + 2)) (R ∪ newGroups G X Y),
      ∀ (f : GMap G X Y) (H : R),
        P.degreeVector (iteratedSuspensionMap f (k + 2)).toGMap ⟨H.1, .inl H.2⟩ =
          O.degrees hR (fun H h ↦ (hdim H h).1) f H := by
  have h0 := fun H h ↦ (hdim H h).1
  refine ⟨SuspensionHopf.ofSimplyConnected (A.iteratedSuspension h0 k)
    (A.suspendedOrientation O h0 k) (suspendedDimension_conj hn (k + 2)) (fun H hH ↦ ?_)
    (TopComb.iteratedSuspension G Y (k + 2)).smul_base
    (simplyConnected_fixedPoints_iteratedSuspension Y (by omega))
    (A.representatives_iteratedSuspension h0 hR k), fun f H ↦
      A.degree_suspendedOrientation O h0 k (hR.subset H.2) _ _ f⟩
  rcases mem_hopfSupport_iteratedSuspension A (k := k + 2) hH with
    h1 | ⟨rfl, hX, -⟩
  · rw [suspendedDimension_of_nonempty (nonempty_fixedPoints_of_mem_isotropyTypes h1.1)]
    refine ⟨Nat.succ_pos _, ?_⟩
    rw [suspendedComplex_skeletonLT K _ (by omega)]
    have h := stabilizer_subset_iteratedSuspension K (𝔖 := {L | H ≤ L ∧ L ≠ H})
      (m := n H - 1) (fun x hx ↦ (hdim H h1).2 ⟨fun g ↦ hx.1 g.2, hx.2⟩) (k + 2)
    have := h0 H h1
    rw [show n H - 1 + (k + 2) + 1 = n H + (k + 2) + 1 - 1 by omega] at h
    exact fun z hz ↦ h ⟨fun g hg ↦ hz.1 ⟨g, hg⟩, hz.2⟩
  · rw [suspendedDimension_of_isEmpty hX]
    refine ⟨Nat.succ_pos _, fun z hz ↦ (hz.2 ?_).elim⟩
    exact eq_top_iff.2 fun g _ ↦ hz.1 ⟨g, trivial⟩

omit [DiscreteTopology G] in
/-- If `X^H = Y^H = ∅`, the map `(Σᵏ(σf))^H` does not depend on `f`. -/
theorem fixed_iteratedSuspensionMap_eq (hX : IsEmpty (MulAction.fixedPoints H X))
    (f f' : GMap G X Y) (k : ℕ) : (iteratedSuspensionMap f k).toGMap.fixed H =
      (iteratedSuspensionMap f' k).toGMap.fixed H := by
  let E : SubMulAction G X := ⊥
  have hE : IsEmpty E := inferInstanceAs (IsEmpty (∅ : Set X))
  let i : GMap G E X := ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ ↦ rfl⟩
  refine ContinuousMap.ext fun z ↦ Subtype.ext ?_
  obtain ⟨w, hw⟩ := exists_of_mem_fixedPoints hX i k z.1 z.2
  change (iteratedSuspensionMap f k).1 z.1 = (iteratedSuspensionMap f' k).1 z.1
  rw [← hw, ← iteratedSuspensionMap_comp_apply, ← iteratedSuspensionMap_comp_apply]
  have h : f.comp i = f'.comp i := Subtype.ext (ContinuousMap.ext fun x ↦ isEmptyElim x)
  rw [h]

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [TopologicalSpace Y] in
theorem disjoint_newGroups (hR : R ⊆ isotropyTypes G X) : Disjoint R (newGroups G X Y) :=
  disjoint_left.2 fun _ h1 h2 ↦
    h2.2.1.elim (nonempty_fixedPoints_of_mem_isotropyTypes (hR h1)).some

section Congruences

variable [T2Space X] (A : HopfAssumptions K Y n) (O : HopfOrientation G X Y n)
  (hn : ∀ g H, n (mapConjSubgroup g H) = n H)
  (hdim : ∀ H ∈ hopfSupport X Y n, 0 < n H ∧ fixedAbove H X ⊆ K.skeletonLT (n H - 1))
  (hR : HopfRepresentatives X Y n R)

include A hn in
/-- **Congruences between the degrees of `G`-maps** (tom Dieck, p. 130). For every `H ∈ R` there are
rational numbers `a_L`, `L ∈ R`, with `a_H = 0`, and `c` such that for all `G`-maps `f : X → Y` the
number `c + ∑ a_L d(f^L)` is an integer and `d(f^H)` is congruent to it modulo `|WH|`. If `X^G` or
`Y^G` is not empty, then `c = 0`. -/
theorem exists_rational_congruence [Fintype R] (H : R) :
    ∃ (a : R → ℚ) (c : ℚ), a H = 0 ∧
      (Nonempty (MulAction.fixedPoints G X) ∨ Nonempty (MulAction.fixedPoints G Y) → c = 0) ∧
      ∀ f : GMap G X Y, ∃ m : ℤ,
        (m : ℚ) = c + ∑ L, a L * O.degrees hR (fun H h ↦ (hdim H h).1) f L ∧
        O.degrees hR (fun H h ↦ (hdim H h).1) f H ≡ m
          [ZMOD Nat.card (NormalizerQuotient H.1)] := by
  classical
  have := t2Space_iteratedSuspension G X 1
  obtain ⟨P, hP⟩ := A.exists_suspensionHopf O hn hdim hR 0
  obtain ⟨a, c, ha, hc, h⟩ := exists_rational_congruence_union
    (disjoint_newGroups fun L hL ↦ (hR.subset hL).1) P.degreeSubgroup H
    (Nat.card (NormalizerQuotient H.1)) (by
      rintro _ ⟨f, rfl⟩ hz
      exact P.dvd_degreeVector f.toGMap ⟨H.1, .inl H.2⟩ fun L hL _ ↦ hz L hL)
    (O.degrees hR fun H h ↦ (hdim H h).1)
    (fun f ↦ P.degreeVector (iteratedSuspensionMap f 2).toGMap)
    (fun f ↦ ⟨iteratedSuspensionMap f 2, rfl⟩) hP
    fun f f' L ↦ congrArg (mapDegree _ _) (fixed_iteratedSuspensionMap_eq L.2.2.1 f f' 2)
  refine ⟨a, c, ha, fun hG ↦ hc ⟨fun ⟨L, hL, h1, h2⟩ ↦ ?_⟩, h⟩
  rcases hG with ⟨x, hx⟩ | ⟨x, hx⟩
  exacts [h1.false ⟨x, fun g ↦ hx g⟩, h2.false ⟨x, fun g ↦ hx g⟩]

include A hn in
/-- **The group of the congruences** (tom Dieck, p. 130). There is a subgroup of index `∏ |WH|` in
`ℤ^R`, the product over `H ∈ R`, which contains the differences of the systems of degrees
`(d(f^H))` of any two `G`-maps `X → Y`. -/
theorem exists_index_degree_sub [Fintype R] :
    ∃ D : AddSubgroup (R → ℤ), D.index = ∏ H : R, Nat.card (NormalizerQuotient H.1) ∧
      ∀ f f' : GMap G X Y, O.degrees hR (fun H h ↦ (hdim H h).1) f -
        O.degrees hR (fun H h ↦ (hdim H h).1) f' ∈ D := by
  classical
  have := t2Space_iteratedSuspension G X 1
  obtain ⟨P, hP⟩ := A.exists_suspensionHopf O hn hdim hR 0
  let E : (R → ℤ) →+ ((R ∪ newGroups G X Y : Set (Subgroup G)) → ℤ) :=
    { toFun z L := if h : L.1 ∈ R then z ⟨L.1, h⟩ else 0
      map_zero' := by
        ext L
        by_cases h : L.1 ∈ R <;> simp [h]
      map_add' z z' := by
        ext L
        by_cases h : L.1 ∈ R <;> simp [h] }
  have hE (z : R → ℤ) (L : R) : E z ⟨L.1, .inl L.2⟩ = z L := dite_eq_left L.2
  have hE' (z : R → ℤ) (L) (hL : L.1 ∉ R) : E z L = 0 := dite_eq_right hL
  refine ⟨P.degreeSubgroup.comap E, ?_, fun f f' ↦ ?_⟩
  · refine index_eq_prod_of_triangular _ _ (fun H L ↦ ∃ g : G, mapConjSubgroup g H.1 ≤ L.1)
      (fun H ↦ Nat.card H.1) ?_ ?_ fun H ↦ ?_
    · rintro H L ⟨g, hg⟩
      rcases hg.eq_or_lt with h | h
      · refine .inl (Subtype.ext ?_)
        rw [← h]
        exact hR.eq_of_conj H.1 H.2 g (h ▸ L.2)
      · have h1 := card_lt_of_lt h
        rw [card_mapConjSubgroup] at h1
        exact .inr h1
    · rintro z ⟨f, hf⟩ H hz
      have h1 := P.dvd_degreeVector f.toGMap ⟨H.1, .inl H.2⟩ fun L hL hg ↦ by
        change (fun f : PointedGMap G _ _ ↦ P.degreeVector f.toGMap) f L = 0
        rw [hf]
        by_cases h : L.1 ∈ R
        · refine (hE z ⟨L.1, h⟩).trans (hz ⟨L.1, h⟩ (fun h' ↦ hL (Subtype.ext ?_)) hg)
          exact congrArg (fun L : R ↦ L.1) h'
        · exact hE' z L h
      rw [← hE z H, ← hf]
      exact h1
    · obtain ⟨f, h1, h2⟩ := P.exists_degreeVector_eq ⟨H.1, .inl H.2⟩
      refine ⟨fun L ↦ P.degreeVector f.toGMap ⟨L.1, .inl L.2⟩, ⟨f, ?_⟩, h1, fun L hL ↦ h2 _ hL⟩
      funext L
      by_cases h : L.1 ∈ R
      · exact (hE (fun L ↦ P.degreeVector f.toGMap ⟨L.1, .inl L.2⟩) ⟨L.1, h⟩).symm
      · refine Eq.trans (h2 L ?_) (hE' _ L h).symm
        rintro ⟨g, hg⟩
        rcases L.2 with h' | h'
        · exact h h'
        · rw [h'.1, mapConjSubgroup_top] at hg
          exact h (h'.1.trans (top_le_iff.1 hg).symm ▸ H.2)
  · have h1 : E (O.degrees hR (fun H h ↦ (hdim H h).1) f -
        O.degrees hR (fun H h ↦ (hdim H h).1) f') =
          P.degreeVector (iteratedSuspensionMap f 2).toGMap -
            P.degreeVector (iteratedSuspensionMap f' 2).toGMap := by
      funext L
      by_cases h : L.1 ∈ R
      · refine (hE _ ⟨L.1, h⟩).trans ?_
        rw [Pi.sub_apply, Pi.sub_apply, ← hP, ← hP]
      · refine (hE' _ L h).trans (sub_eq_zero.2 ?_).symm
        have hL := L.2.resolve_left h
        exact congrArg (mapDegree _ _) (fixed_iteratedSuspensionMap_eq hL.2.1 f f' 2)
    change E _ ∈ P.degreeSubgroup
    rw [h1]
    exact P.degreeSubgroup.sub_mem ⟨iteratedSuspensionMap f 2, rfl⟩
      ⟨iteratedSuspensionMap f' 2, rfl⟩

end Congruences

end HopfAssumptions

end TopComb
