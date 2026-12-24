module

public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.DegreeChange
public import TopComb.EquivariantHomotopy.RepresentationSpheresLie.HopfTheorem
public import TopComb.TransformationGroups.SubgroupSpace.Classes

/-!
# Induction over the isotropy groups

Let `G` be a compact Lie group and let `T` and `T'` be `G`-spaces with cell models with the same
dimension function `d`. A condition `Q K a` on an integer `a` for every closed subgroup `K` is
given, with the following properties.

* The condition is invariant under conjugation, and `Q K̂ a` implies `Q K a` for the largest group
  `K̂ ≥ K` with `d(K̂) = d(K)`.
* If `d(K) = 0`, then `Q K 1` holds, and if `d(K) = 1`, then `Q K a` holds for `a = ±1`.
* If `d(K) ≥ 2` and `d(L) < d(K)` for all closed groups `L` larger than `K`, and if the degrees of
  `f` satisfy the condition at these groups `L`, then an integer congruent to `d(f^K)` modulo `|WK|`
  satisfies the condition at `K`.

Then every `G`-map can be changed to a map such that the degree at every closed subgroup `K` with
finite `WK` satisfies the condition (`TopComb.HomotopyRep.CellModel.exists_gmap_of_condition`). The
groups with infinite `WK` do not enter, and there are finitely many steps, one for every orbit type
of `T` with finite Weyl group.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb.HomotopyRep

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {T T' : Type} [TopologicalSpace T]
  [MulAction G T] [TopologicalSpace T'] [MulAction G T'] {d : Subgroup G → ℕ}

include hG

/-- If `WK` is finite and `K ≤ L` are closed subgroups of a compact Lie group, then `WL` is finite.
-/
theorem finite_normalizerQuotient_mono {K L : Subgroup G} (hK : IsClosed (K : Set G))
    (hL : IsClosed (L : Set G)) (hW : Finite (NormalizerQuotient K)) (hle : K ≤ L) :
    Finite (NormalizerQuotient L) := by
  have := hG.isTopologicalGroup
  exact mk_mem_finiteWeylClasses_iff.mp (mem_finiteWeylClasses_of_le hG
    (c := .mk ⟨K, hK⟩) (d := .mk ⟨L, hL⟩) (mk_mem_finiteWeylClasses_iff.mpr hW)
    (orbitType_mk_mono hle))

/-- A property of the degrees at the isotropy groups `K` with finite `WK` holds for all closed
subgroups with finite Weyl group if it passes from `K̂` to `K` and holds for empty fixed sets. -/
theorem SphericalSpace.forall_of_stabilizers (hT : SphericalSpace T d) {P : Subgroup G → Prop}
    (h0 : ∀ K, d K = 0 → P K)
    (hP : ∀ K : Subgroup G, IsClosed (K : Set G) → Finite (NormalizerQuotient K) →
      P (dimHull d K) → P K)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) (hW : Finite (NormalizerQuotient K))
    (h : ∀ x : T, K ≤ stabilizer G x → Finite (NormalizerQuotient (stabilizer G x)) →
      P (stabilizer G x)) : P K := by
  have := hG.isTopologicalGroup
  rcases Nat.eq_zero_or_pos (d K) with hd | hd
  · exact h0 K hd
  · have hle := (hT.isGreatest_dimHull hG K).1.1
    have hW' := finite_normalizerQuotient_mono hG hK (hT.isClosed_dimHull hG K) hW hle
    obtain ⟨x, hx⟩ := hT.exists_stabilizer_eq_dimHull hG hd hW'
    exact hP K hK hW (hx ▸ h x (hx ▸ hle) (hx ▸ hW'))

variable (M : CellModel G T d) (M' : CellModel G T' d) (oT : RepOrientation T d)
  (oT' : RepOrientation T' d)

include M M'

/-- **Induction over the isotropy groups.** For the conditions `Q` described above, there is a
`G`-map `T → T'` such that the degree at every closed subgroup `K` with finite `WK` satisfies the
condition. The new map agrees with the given map `f` on the points with orbit type in a given upper
set `Φ`, if the degrees of `f` satisfy the condition for the isotropy groups with type in `Φ`. -/
theorem CellModel.exists_gmap_of_condition [ContinuousConstSMul G T] [ContinuousConstSMul G T']
    (ho : Coherent oT oT') {Q : Subgroup G → ℤ → Prop}
    (hconj : ∀ g K a, Q K a → Q (mapConjSubgroup g K) a)
    (hhull : ∀ K : Subgroup G, IsClosed (K : Set G) → Finite (NormalizerQuotient K) → ∀ a,
      Q (dimHull d K) a → Q K a)
    (h0 : ∀ K, d K = 0 → Q K 1) (h1 : ∀ K, d K = 1 → ∀ a, IsUnit a → Q K a)
    (hstep : ∀ K : Subgroup G, IsClosed (K : Set G) → Finite (NormalizerQuotient K) → 2 ≤ d K →
      (∀ L : Subgroup G, IsClosed (L : Set G) → K < L → d L < d K) → ∀ f : GMap G T T',
      (∀ L : Subgroup G, IsClosed (L : Set G) → K < L → Q L (degreeFunction oT oT' f L)) →
      ∃ k : ℤ, k ≡ degreeFunction oT oT' f K [ZMOD Nat.card (NormalizerQuotient K)] ∧ Q K k)
    {Φ : Set (OrbitType G)} (hΦ : IsUpperSet Φ) (f : GMap G T T')
    (hf : ∀ x : T, orbitTypeOf G x ∈ Φ → Finite (NormalizerQuotient (stabilizer G x)) →
      Q (stabilizer G x) (degreeFunction oT oT' f (stabilizer G x))) :
    ∃ h : GMap G T T', (∀ x, orbitTypeOf G x ∈ Φ → h.1 x = f.1 x) ∧
      ∀ K : Subgroup G, IsClosed (K : Set G) → Finite (NormalizerQuotient K) →
        Q K (degreeFunction oT oT' h K) := by
  have := hG.isTopologicalGroup
  have hT := M.spherical
  have hT' := M'.spherical
  have := hT.t2
  have := hT.continuous
  have ext_deg (f : GMap G T T') {K : Subgroup G} (hK : IsClosed (K : Set G))
      (hW : Finite (NormalizerQuotient K))
      (h : ∀ x : T, K ≤ stabilizer G x → Finite (NormalizerQuotient (stabilizer G x)) →
        Q (stabilizer G x) (degreeFunction oT oT' f (stabilizer G x))) :
      Q K (degreeFunction oT oT' f K) := by
    refine hT.forall_of_stabilizers hG (P := fun K => Q K (degreeFunction oT oT' f K))
      (fun K hd => ?_) (fun K hK hW hQ => hhull K hK hW _ ?_) hK hW h
    · rw [degreeFunction_of_eq_zero _ _ _ hd]
      exact h0 K hd
    · have h2 := (hT.isGreatest_dimHull hG K).1
      rwa [hT.degreeFunction_eq_of_le hG hT' oT oT' f h2.1 h2.2.symm]
  obtain ⟨m, hm⟩ : ∃ m, (range (orbitTypeOf G : T → OrbitType G) \ Φ).ncard = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing Φ f with
  | ind m ih =>
  by_cases hgood : ∀ x : T, Finite (NormalizerQuotient (stabilizer G x)) →
      Q (stabilizer G x) (degreeFunction oT oT' f (stabilizer G x))
  · exact ⟨f, fun _ _ => rfl, fun K hK hW => ext_deg f hK hW fun x _ => hgood x⟩
  -- a maximal type for which the condition fails
  push Not at hgood
  let B : Set (OrbitType G) := orbitTypeOf G '' {x : T |
    Finite (NormalizerQuotient (stabilizer G x)) ∧
      ¬ Q (stabilizer G x) (degreeFunction oT oT' f (stabilizer G x))}
  have hB : B.Finite := hT.orbitTypes.subset (image_subset_range _ _)
  obtain ⟨_, ⟨⟨x, ⟨hW, hQ⟩, rfl⟩, hmax⟩⟩ :=
    hB.exists_maximal (let ⟨x, hx⟩ := hgood; ⟨_, x, hx, rfl⟩)
  set K := stabilizer G x with hKdef
  have hK : IsClosed (K : Set G) := hT.isClosed_stabilizer x
  have hxΦ : OrbitType.mk K ∉ Φ := fun h => hQ (hf x h hW)
  let Φ₁ : Set (OrbitType G) := Φ ∪ {τ | OrbitType.mk K < τ}
  have hΦ₁ : IsUpperSet Φ₁ := hΦ.union fun a b hab ha => lt_of_lt_of_le ha hab
  have hKΦ₁ : OrbitType.mk K ∉ Φ₁ := fun h => h.elim hxΦ fun h => lt_irrefl (OrbitType.mk K) h
  have hf₁ (y : T) (hy : orbitTypeOf G y ∈ Φ₁)
      (hWy : Finite (NormalizerQuotient (stabilizer G y))) :
      Q (stabilizer G y) (degreeFunction oT oT' f (stabilizer G y)) := by
    rcases hy with hy | hy
    · exact hf y hy hWy
    · by_contra hn
      exact not_le_of_gt hy (hmax ⟨y, ⟨hWy, hn⟩, rfl⟩ hy.le)
  have hlarge (L : Subgroup G) (hL : IsClosed (L : Set G)) (hKL : K < L) :
      Q L (degreeFunction oT oT' f L) :=
    ext_deg f hL (finite_normalizerQuotient_mono hG hK hL hW hKL.le) fun y hy hWy =>
      hf₁ y (.inr (orbitType_mk_lt_mk_of_lt hK (hKL.trans_le hy))) hWy
  have hlt (L : Subgroup G) (hL : IsClosed (L : Set G)) (hKL : K < L) : d L < d K := by
    refine lt_of_le_of_ne (hT.antitone hKL.le) fun hd => hQ ?_
    refine hhull K hK hW _ ?_
    have h2 := (hT.isGreatest_dimHull hG K).1
    have h3 := (hT.isGreatest_dimHull hG K).2 ⟨hKL.le, hd⟩
    rw [hT.degreeFunction_eq_of_le hG hT' oT oT' f h2.1 h2.2.symm]
    exact hlarge _ (hT.isClosed_dimHull hG K) (hKL.trans_le h3)
  -- the change of the map at `K`
  obtain ⟨h, hh, hhf⟩ : ∃ h : GMap G T T', Q K (degreeFunction oT oT' h K) ∧
      ∀ y, orbitTypeOf G y ∈ Φ₁ → h.1 y = f.1 y := by
    have hΦK (L : Subgroup G) (hL : IsClosed (L : Set G)) (hKL : K < L) : OrbitType.mk L ∈ Φ₁ :=
      .inr (orbitType_mk_lt_mk_of_lt hK hKL)
    have hd : d K ≠ 0 := fun h => (hT.dim_eq_zero_iff.mp h).le (show x ∈ fixedPoints K T from
      fun k => k.2)
    rcases Nat.lt_or_ge (d K) 2 with h2 | h2
    · obtain ⟨h, hu, hh⟩ := M.exists_isUnit_degreeFunction hG hK hΦ₁ hKΦ₁ hΦK hlt hW oT oT' M'
        (by omega) f
      exact ⟨h, h1 K (by omega) _ hu, hh⟩
    · obtain ⟨k, hk, hQk⟩ := hstep K hK hW h2 hlt f hlarge
      obtain ⟨h, rfl, hh⟩ := M.exists_degreeFunction_eq hG hK hΦ₁ hKΦ₁ hΦK hlt hW oT oT' M' h2 f hk
      exact ⟨h, hQk, hh⟩
  have hdeg (y : T) (hy : orbitTypeOf G y ∈ Φ₁) :
      degreeFunction oT oT' h (stabilizer G y) = degreeFunction oT oT' f (stabilizer G y) := by
    have h2 : fixedPointsMap h.1 h.2 (stabilizer G y) = fixedPointsMap f.1 f.2 (stabilizer G y) :=
      ContinuousMap.ext fun z => Subtype.ext (hhf z (hΦ₁ (orbitType_mk_mono fun g hg =>
        z.2 ⟨g, hg⟩) hy))
    unfold degreeFunction
    rw [h2]
  let Φ₂ : Set (OrbitType G) := Φ₁ ∪ Ici (OrbitType.mk K)
  have hΦΦ : Φ ⊆ Φ₂ := fun _ h => .inl (.inl h)
  obtain ⟨h', h3, h4⟩ := ih _ (by
    rw [← hm]
    refine ncard_lt_ncard ?_ (hT.orbitTypes.subset sdiff_subset)
    exact ⟨sdiff_subset_sdiff_right hΦΦ, fun hle =>
      (hle ⟨mem_range_self x, hxΦ⟩).2 (.inr self_mem_Ici)⟩)
    (hΦ₁.union (IsUpperSet.Ici _)) h (fun y hy hWy => by
      by_cases hy₁ : orbitTypeOf G y ∈ Φ₁
      · rw [hdeg y hy₁]
        exact hf₁ y hy₁ hWy
      · have h5 : OrbitType.mk K ≤ orbitTypeOf G y := hy.resolve_left hy₁
        have h6 : orbitTypeOf G y ≤ OrbitType.mk K := by
          by_contra h
          exact hy₁ (.inr (lt_of_le_not_ge h5 h))
        obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (orbitType_mk_eq_of_le_of_le hK h5 h6)
        change mapConjSubgroup g K = _ at hg
        rw [← hg, hT.degreeFunction_eq_of_conj ho]
        exact hconj g K _ hh) rfl
  exact ⟨h', fun y hy => (h3 y (hΦΦ hy)).trans (hhf y (.inl hy)), h4⟩

end TopComb.HomotopyRep
