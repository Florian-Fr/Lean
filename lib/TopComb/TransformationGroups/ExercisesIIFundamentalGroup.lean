module

public import TopComb.TransformationGroups.OrbitFundamentalGroup

/-!
# Orders of elements of `π₁(X/G)`: Exercise II.1

Exercise 1 of Chapter II of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 112, for a compact Lie group `G` acting on a Hausdorff space `X`.

* `TopComb.finite_connectedComponents_orbit`: an orbit has finitely many components.
* `TopComb.exists_pow_mem_range_of_card_connectedComponents`: if the orbit of `x` has `n`
  components, then for every element `c` of `π₁(X/G, π x)` some power `c ^ m`, `0 < m ≤ n`, is
  in the image of `π₁(X, x)`.
* `TopComb.orderOf_le_of_card_connectedComponents_orbit`: if `X` is simply connected and some
  orbit has `n` components, every element of `π₁(X/G)` (at any base point) has finite order
  at most `n`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {X : Type*}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-- The map `g ↦ g x` of `G` onto the orbit of `x`. -/
def orbitSurj (x : X) : G → orbit G x := fun g => ⟨g • x, mem_orbit x g⟩

omit [CompactSpace G] [T2Space X] in
theorem continuous_orbitSurj (x : X) : Continuous (orbitSurj (G := G) x) :=
  (continuous_id.smul continuous_const).subtype_mk _

omit [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X] [ContinuousSMul G X]
  [T2Space X] in
theorem surjective_orbitSurj (x : X) : Surjective (orbitSurj (G := G) x) :=
  fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩

/-- An orbit of a compact Lie group is locally path connected: it is the image of the locally
path connected group `G` under the quotient map `g ↦ g x`. -/
theorem locallyPathConnectedSpace_orbit (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (x : X) : LocallyPathConnectedSpace (orbit G x) := by
  have := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hG
  exact ((continuous_orbitSurj x).isClosedMap.isQuotientMap (continuous_orbitSurj x)
    (surjective_orbitSurj x)).locallyPathConnectedSpace

omit [T2Space X] in
/-- An orbit of a compact Lie group has finitely many components. -/
theorem finite_connectedComponents_orbit (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (x : X) : Finite (ConnectedComponents (orbit G x)) := by
  have := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hG
  have : Finite (ConnectedComponents G) := finite_of_compact_of_discrete
  refine Finite.of_surjective ((continuous_orbitSurj x).connectedComponentsMap) fun c => ?_
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨g, rfl⟩ := surjective_orbitSurj (G := G) x y
  exact ⟨ConnectedComponents.mk g, rfl⟩

omit [CompactSpace G] [T2Space X] in
/-- If `g^i x` and `g^j x`, `i < j`, lie in the same component of the orbit of `x`, then
`g^(j - i) x` lies in the component of `x`. -/
theorem pow_sub_smul_mem_connectedComponent [IsTopologicalGroup G] (x : X) (g : G) {i j : ℕ}
    (hij : i ≤ j) (h : ConnectedComponents.mk (orbitSurj (G := G) x (g ^ i)) =
      ConnectedComponents.mk (orbitSurj (G := G) x (g ^ j))) :
    orbitSurj (G := G) x (g ^ (j - i)) ∈ connectedComponent (orbitSurj (G := G) x 1) := by
  let τ : orbit G x → orbit G x := fun y => ⟨(g ^ i)⁻¹ • (y : X), mem_orbit_of_mem_orbit _ y.2⟩
  have hτ : Continuous τ := (continuous_const_smul _ |>.comp continuous_subtype_val).subtype_mk _
  have hmem : orbitSurj (G := G) x (g ^ j) ∈ connectedComponent (orbitSurj (G := G) x (g ^ i)) := by
    rw [ConnectedComponents.coe_eq_coe.1 h]
    exact mem_connectedComponent
  have h1 := hτ.image_connectedComponent_subset _ (mem_image_of_mem τ hmem)
  have hi : τ (orbitSurj x (g ^ i)) = orbitSurj (G := G) x 1 :=
    Subtype.ext (by simp [τ, orbitSurj, smul_smul])
  have hj : τ (orbitSurj x (g ^ j)) = orbitSurj (G := G) x (g ^ (j - i)) := by
    refine Subtype.ext ?_
    simp only [τ, orbitSurj]
    rw [show g ^ j = g ^ i * g ^ (j - i) by rw [← pow_add, Nat.add_sub_cancel' hij], ← smul_smul,
      inv_smul_smul]
  rwa [hi, hj] at h1

/-- **Powers of loops lift, with a bound** (the argument of Exercise II.1 of Bredon,
*Introduction to Compact Transformation Groups*, p. 112). For a compact Lie group `G` acting on a
Hausdorff space `X` and a point `x` whose orbit has `n` components, for every element `c` of
`π₁(X/G, π x)` some power `c ^ m` with `0 < m ≤ n` is the image of an element of `π₁(X, x)`. A
loop lifts to a path from `x` to `g x`; two of the points `g^i x`, `0 ≤ i ≤ n`, lie in one
component of the orbit, so `g^m x` and `x` are joined by a path in the orbit for some
`0 < m ≤ n`; the translates of the lift by `1, g, …, g^(m-1)`, followed by that path, form a loop
at `x` over the `m`-th power of the loop. -/
theorem exists_pow_mem_range_of_card_connectedComponents
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (x : X) {n : ℕ}
    (hn : Nat.card (ConnectedComponents (orbit G x)) = n)
    (c : FundamentalGroup (orbitRel.Quotient G X) (orbitMap G X x)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ c ^ m ∈ (FundamentalGroup.map (orbitMap G X) x).range := by
  have := hG.isTopologicalGroup
  obtain ⟨a⟩ := c
  induction a using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨l, hl, hl0⟩ := exists_lift_path_of_mk_eq hG γ.toContinuousMap (x₀ := x) γ.source.symm
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact ((hl 1).trans γ.target)))
  -- two of the points `g^i x`, `0 ≤ i ≤ n`, lie in one component of the orbit
  have := finite_connectedComponents_orbit hG x
  let _ := Fintype.ofFinite (ConnectedComponents (orbit G x))
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n + 1) => ConnectedComponents.mk (orbitSurj (G := G) x (g ^ (i : ℕ))))
    (by rw [← Nat.card_eq_fintype_card, hn, Fintype.card_fin]; omega)
  have key : ∃ m : ℕ, 0 < m ∧ m ≤ n ∧
      orbitSurj (G := G) x (g ^ m) ∈ connectedComponent (orbitSurj (G := G) x 1) := by
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with h | h
    · exact ⟨j - i, by omega, by omega, pow_sub_smul_mem_connectedComponent x g h.le heq⟩
    · exact ⟨i - j, by omega, by omega, pow_sub_smul_mem_connectedComponent x g h.le heq.symm⟩
  obtain ⟨m, hm, hmn, hgm⟩ := key
  have := locallyPathConnectedSpace_orbit hG x
  rw [← pathComponent_eq_connectedComponent] at hgm
  -- the closing path in the orbit, from `g^m x` to `x`
  let k₀ : Path (orbitSurj (G := G) x 1) (orbitSurj (G := G) x (g ^ m)) :=
    (show Joined _ _ from hgm).somePath
  let k : Path (g ^ m • x) x :=
    (k₀.symm.map continuous_subtype_val).cast rfl (one_smul G x).symm
  have hk : ∀ t, k t ∈ orbit G x := fun t => (k₀.symm t).2
  let L : Path x (g • x) := ⟨l, hl0, hg.symm⟩
  -- the translate of the lift by `gᵖ`, from `gᵖ x` to `gᵖ⁺¹ x`
  let Lm : ∀ p : ℕ, Path (g ^ p • x) (g ^ (p + 1) • x) := fun p =>
    (L.map (continuous_const_smul (g ^ p))).cast rfl (by rw [pow_succ, mul_smul])
  let Q : ∀ p : ℕ, Path x (g ^ p • x) := fun p =>
    Nat.rec ((Path.refl x).cast rfl (by rw [pow_zero, one_smul])) (fun p q => q.trans (Lm p)) p
  let R : ℕ → Path (orbitMap G X x) (orbitMap G X x) := fun p =>
    Nat.rec (Path.refl _) (fun _ r => r.trans γ) p
  have hQR : ∀ p t, orbitMap G X (Q p t) = R p t := by
    intro p
    induction p with
    | zero => exact fun t => rfl
    | succ p ih =>
      intro t
      change orbitMap G X (((Q p).trans (Lm p)) t) = ((R p).trans γ) t
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact ih _
      · change Quotient.mk (orbitRel G X) (g ^ p • l _) = γ _
        rw [quotient_mk_orbitRel_smul, hl]
        rfl
  have hR : ∀ p, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (R p)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ^ p := by
    intro p
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [pow_succ', ← ih]
      change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((R p).trans γ)) = _
      rw [Path.Homotopic.Quotient.mk_trans]
      rfl
  refine ⟨m, hm, hmn,
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((Q m).trans k)), ?_⟩
  rw [TauCeti.FundamentalGroup.map_fromPath, ← hR]
  congr 1
  refine (Path.Homotopic.Quotient.eq.mpr ⟨?_⟩).trans
    (Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.transRefl (R m)⟩)
  refine Path.Homotopy.refl _ |>.cast rfl (Path.ext (funext fun t => ?_))
  simp only [Path.map_coe, comp_apply, Path.trans_apply, Path.refl_apply]
  split_ifs
  · exact hQR m _
  · exact Quotient.sound (orbitRel_apply.2 (hk _))

/-- **Orders of elements of `π₁(X/G)`** (Bredon, *Introduction to Compact Transformation
Groups*, Chapter II, Exercise 1 (p. 112)). Let `X` be a simply connected Hausdorff space with an
action of a compact Lie group `G`. If the orbit of `x₀` has `n` components, then every element
`c` of the fundamental group of `X/G`, at any base point, has finite order at most `n`. -/
theorem orderOf_le_of_card_connectedComponents_orbit
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [SimplyConnectedSpace X] {x₀ : X} {n : ℕ}
    (hn : Nat.card (ConnectedComponents (orbit G x₀)) = n) (y : orbitRel.Quotient G X)
    (c : FundamentalGroup (orbitRel.Quotient G X) y) : 0 < orderOf c ∧ orderOf c ≤ n := by
  obtain ⟨x₁, rfl⟩ := Quotient.exists_rep y
  revert c
  show ∀ c : FundamentalGroup (orbitRel.Quotient G X) (orbitMap G X x₁),
    0 < orderOf c ∧ orderOf c ≤ n
  intro c
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath
    ((PathConnectedSpace.somePath x₀ x₁).map (orbitMap G X).continuous)
  rw [← e.apply_symm_apply c, e.orderOf_eq]
  obtain ⟨m, hm, hmn, d, hd⟩ :=
    exists_pow_mem_range_of_card_connectedComponents hG x₀ hn (e.symm c)
  have h1 : e.symm c ^ m = 1 := by
    rw [← hd, Subsingleton.elim d 1, map_one]
  exact ⟨(isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, h1⟩).orderOf_pos,
    (orderOf_le_of_pow_eq_one hm h1).trans hmn⟩

end TopComb
