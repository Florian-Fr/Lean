module

public import TopComb.GCW.ObstructionLie.HomotopyTheory
public import TopComb.TransformationGroups.EquivariantJoinMapsCohomology

/-!
# Equivariant homotopies between constant maps on the skeleta of free complexes

Let `G` be a topological group, `N` a path connected normal subgroup with discrete quotient, for
example the identity component of a compact Lie group, and let `E` be a free `G`-complex. Let `x`
and `y` be fixed points of an action of `G` on a simply connected space `M`. The constant maps of
`E` to `x` and to `y` are homotopic through equivariant maps on the skeleton of dimension `m`, if
the equivariant cellular cohomology groups `H^i(E; π_i(M))` vanish for `2 ≤ i ≤ m`. The proof is
the obstruction theory of T. tom Dieck, *Transformation Groups*, Section II.3, for the complex
`E × I` relative to `E × {0, 1}`: the obstructions are in `H^{i+1}(E × (I, ∂I); π_i(M))`, which is
`H^i(E; π_i(M))`.

* `TopComb.isNSimple_of_simplyConnected`: simply connected spaces are `n`-simple.
* `TopComb.SimpleTarget.homotopyRep_ρ_fixed`, `TopComb.homotopyCoefficients_ρ_fixed`: at a fixed
  point `x` the coset of `g` acts on `π_i(M, x)` by the homomorphism induced by the translation.
* `TopComb.RelGCWComplex.skeletonAction`: the skeleta as `G`-spaces.
* `TopComb.RelGCWComplex.exists_cylinder_extension`: the maps on the skeleta of the cylinder.
* `TopComb.RelGCWComplex.exists_homotopy_skeleton`: the homotopy on `E^(m)`.
* `TopComb.RelGCWComplex.exists_map_of_contractible`: a free `G`-complex has an equivariant map to
  every contractible `G`-space.
* `TopComb.RelGCWComplex.exists_homotopy_skeleton_of_contractible`: if `E` is contractible, the
  homotopy exists on the skeleton of dimension `m` of every free `G`-complex.

This is the first part of the proof of G. E. Bredon, *Introduction to Compact Transformation
Groups*, Theorem VI.10.2 (p. 355).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval CategoryTheory

namespace TopComb

/-- A simply connected space is `n`-simple for every `n`. -/
theorem isNSimple_of_simplyConnected {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (n : ℕ) : TopologicalSpace.IsNSimple n Y := fun y ↦
  TopologicalSpace.isNSimpleAt_iff.2 fun γ a ↦ by
    have : Subsingleton (FundamentalGroup Y y) := inferInstance
    rw [Subsingleton.elim γ 1, one_smul]

/-- The action of `g` on `π_n(M)`, at a fixed point `x` of the action on the `n`-simple space `M`,
is the homomorphism of `π_n(M, x)` induced by the translation `z ↦ g z`. -/
theorem SimpleTarget.homotopyRep_ρ_fixed {G : Type} [Group G] {M : Type} [TopologicalSpace M]
    [PathConnectedSpace M] [MulAction G M] [ContinuousConstSMul G M] {n : ℕ}
    (hM : TopologicalSpace.IsNSimple (n + 2) M) {x : M} (hx : ∀ g : G, g • x = x) (g : G)
    (a : HomotopyGroup (Fin (n + 2)) M x) :
    (SimpleTarget.homotopyRep G hM x).ρ g (Additive.ofMul a) =
      Additive.ofMul (smulHom (Fin (n + 2)) hx g a) := by
  have key : ∀ (z : M) (h : g • x = z), hM.homotopyGroupMulEquiv (g • x) z
      (HomotopyGroup.mapHom (SimpleTarget.translation g) rfl a) =
        HomotopyGroup.mapHom (SimpleTarget.translation g) h a := by
    rintro _ rfl
    rw [hM.homotopyGroupMulEquiv_refl]
    rfl
  exact congrArg Additive.ofMul (key x (hx g))

/-- The coset of `g` acts on the coefficients `π_n(M)`, at a fixed point `x`, by the homomorphism of
`π_n(M, x)` induced by the translation `z ↦ g z`. -/
theorem homotopyCoefficients_ρ_fixed {G : Type} [Group G] [TopologicalSpace G] {M : Type}
    [TopologicalSpace M] [PathConnectedSpace M] [MulAction G M] [ContinuousSMul G M]
    (N : Subgroup G) [N.Normal] [PathConnectedSpace N] {n : ℕ}
    (hM : TopologicalSpace.IsNSimple (n + 2) M) {x : M} (hx : ∀ g : G, g • x = x) (g : G)
    (a : HomotopyGroup (Fin (n + 2)) M x) :
    (homotopyCoefficients N hM x).ρ (g : G ⧸ N) (Additive.ofMul a) =
      Additive.ofMul (smulHom (Fin (n + 2)) hx g a) :=
  SimpleTarget.homotopyRep_ρ_fixed hM hx g a

namespace RelGCWComplex

variable {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E]
  [MulAction G E] [ContinuousSMul G E] {M : Type} [TopologicalSpace M] [SimplyConnectedSpace M]
  [MulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal] [DiscreteTopology (G ⧸ N)]
  [PathConnectedSpace N]

/-- **Maps on the skeleta of the cylinder.** Let `E` be a free `G`-complex and let `x`, `y` be fixed
points of the simply connected `G`-space `M`. If `H^i(E; π_i(M)) = 0` for `2 ≤ i ≤ m`, then for
`n = d + 2 ≤ m + 1` there is an equivariant map on the skeleton of dimension `n` of the cylinder
`E × (I, ∂I)`, that is on `E × ∂I ∪ E^(n-1) × I`, which is constant with the values `x` and `y` on
the two ends. -/
theorem exists_cylinder_extension (K : GCWComplex G (univ : Set E))
    (hfree : ∀ (g : G) (z : E), g • z = z → g = 1) {x y : M} (hx : ∀ g : G, g • x = x)
    (hy : ∀ g : G, g • y = y) (y₀ : M) {m : ℕ}
    (hH : ∀ i, i + 2 ≤ m → Subsingleton (K.componentCohomology ℤ N
      (homotopyCoefficients N (isNSimple_of_simplyConnected (Y := M) (i + 2)) y₀) (i + 2)))
    (d : ℕ) (hd : d ≤ m - 1) : ∃ a : SkeletonGMap K.cylinder (Y := M) (d + 2),
      (∀ p : K.cylinder.skeletonLT (d + 2 + 1), p.1.1 = 0 → a.toFun p = x) ∧
        ∀ p : K.cylinder.skeletonLT (d + 2 + 1), p.1.1 = 1 → a.toFun p = y := by
  classical
  have hs : ∀ p ∈ {p : GCyl E | p.2 ∈ (univ : Set E)}, p ∉ cylBase (C := univ) (D := ∅) →
      MulAction.stabilizer G p = ⊥ := fun p _ _ ↦ by
    rw [GCyl.stabilizer_eq]
    exact (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ hfree g _ hg
  have hb0 (p : GCyl E) (h : p.1 = 0) : p ∈ cylBase (C := univ) (D := ∅) := .inl ⟨.inl h, trivial⟩
  have hb1 (p : GCyl E) (h : p.1 = 1) : p ∈ cylBase (C := univ) (D := ∅) := .inl ⟨.inr h, trivial⟩
  induction d with
  | zero =>
    let κ : GCyl E → M := fun p ↦ if p.1 = 0 then x else y
    have hκ : ContinuousOn κ (cylBase (C := univ) (D := ∅)) := by
      have hc (t : I) : IsClosed {p : GCyl E | p.1 = t} :=
        isClosed_singleton.preimage (continuous_fst.comp GCyl.homeomorphProd.continuous)
      refine ContinuousOn.mono (s := {p : GCyl E | p.1 = 0} ∪ {p : GCyl E | p.1 = 1})
        (ContinuousOn.union_of_isClosed ?_ ?_ (hc 0) (hc 1)) ?_
      · exact continuousOn_const.congr fun p hp ↦ ite_eq_left hp
      · exact continuousOn_const.congr fun p hp ↦ ite_eq_right (hp.trans_ne one_ne_zero)
      · rintro p (h | h)
        exacts [h.1, h.elim]
    obtain ⟨L, hL, hLG, hLκ⟩ := K.cylinder.exists_extend_skeletonLT_of_free hs (m := 2)
      (Y := M) (fun k hk z ↦ by
        interval_cases k
        · exact (HomotopyGroup.pi0EquivZerothHomotopy (x := z)).subsingleton
        · have : Subsingleton (FundamentalGroup M z) := inferInstance
          exact (HomotopyGroup.pi1EquivFundamentalGroup (x := z)).subsingleton) κ hκ
      (fun g p _ ↦ by
        change (if p.1 = 0 then x else y) = g • if p.1 = 0 then x else y
        split_ifs
        exacts [(hx g).symm, (hy g).symm])
    refine ⟨⟨⟨fun p ↦ L p, continuousOn_iff_continuous_domRestrict.1 hL⟩,
      fun g p ↦ hLG g p.1 p.2⟩, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · exact (hLκ _ (hb0 p.1 hp)).trans (ite_eq_left hp)
    · exact (hLκ _ (hb1 p.1 hp)).trans (ite_eq_right (hp.trans_ne one_ne_zero))
  | succ d ih =>
    obtain ⟨a, h0, h1⟩ := ih (by omega)
    let T := SimpleTarget.obstructionTheory N (isNSimple_of_simplyConnected (Y := M) (d + 2)) y₀
    have hz : T.obstructionClass a = 0 := by
      have := hH d (by omega)
      have h := (K.componentCohomologySuspensionIso ℤ N T.coeff (d + 2)).toLinearEquiv
      exact (h.symm.toEquiv.subsingleton_congr.2 this).elim _ _
    have : Nonempty M := ⟨x⟩
    obtain ⟨b, hb⟩ := (T.obstructionClass_eq_zero_iff (K.cylinder.isotropy_eq_bot_of_free hs _)
      (K.cylinder.isotropy_eq_bot_of_free hs _) a).1 hz
    have hbe (p : GCyl E) (hp : p ∈ cylBase (C := univ) (D := ∅)) (h' h'') :
        b.toFun ⟨p, h''⟩ = a.toFun ⟨p, h'⟩ :=
      (hb p (K.cylinder.base_subset_skeletonLT _ hp)).symm
    refine ⟨b, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · exact (hbe p.1 (hb0 _ hp) (K.cylinder.base_subset_skeletonLT _ (hb0 _ hp)) p.2).trans
        (h0 ⟨p.1, _⟩ hp)
    · exact (hbe p.1 (hb1 _ hp) (K.cylinder.base_subset_skeletonLT _ (hb1 _ hp)) p.2).trans
        (h1 ⟨p.1, _⟩ hp)

/-! ### Skeleta as spaces with an action -/

section Skeleton

omit [IsTopologicalGroup G]

/-- The skeleton of dimension `m` of a `G`-complex as an invariant subspace. -/
def skeletonAction {C D : Set E} (K : RelGCWComplex G C D) (m : ℕ) : SubMulAction G E where
  carrier := K.skeleton m
  smul_mem' g _ hz := K.smul_mem_skeletonLT g hz

omit [ContinuousSMul G E] in
theorem coe_skeletonAction {C D : Set E} (K : RelGCWComplex G C D) (m : ℕ) :
    (K.skeletonAction m : Set E) = K.skeleton m := rfl

/-- The skeleta of a complex of a compact group are compact, if there are finitely many cells in
each dimension. -/
theorem isCompact_skeletonLT_of_finite [CompactSpace G] {C : Set E} (K : GCWComplex G C)
    (m : ℕ) (hfin : ∀ n < m, Finite (K.cell n)) : IsCompact (K.skeletonLT m) := by
  induction m with
  | zero => exact K.skeletonLT_zero.symm ▸ isCompact_empty
  | succ m ih =>
    have := isCompact_iff_compactSpace.1 (ih fun n hn ↦ hfin n (hn.trans m.lt_succ_self))
    have : Finite (K.cells m).ι := hfin m m.lt_succ_self
    have h := isCompact_range (K.cells m).continuous_total
    rw [(K.cells m).total_surjective.range_eq] at h
    exact isCompact_iff_isCompact_univ.2 h

end Skeleton

/-! ### Homotopies on the skeleta -/

/-- **The homotopy between two constant maps on a skeleton.** Let `E` be a free `G`-complex and let
`x`, `y` be fixed points of the simply connected `G`-space `M`. If `H^i(E; π_i(M)) = 0` for
`2 ≤ i ≤ m`, then the constant maps to `x` and `y` are homotopic on the skeleton `E^(m)` through
equivariant maps. -/
theorem exists_homotopy_skeleton (K : GCWComplex G (univ : Set E))
    (hfree : ∀ (g : G) (z : E), g • z = z → g = 1) {x y : M} (hx : ∀ g : G, g • x = x)
    (hy : ∀ g : G, g • y = y) (y₀ : M) {m : ℕ}
    (hH : ∀ i, i + 2 ≤ m → Subsingleton (K.componentCohomology ℤ N
      (homotopyCoefficients N (isNSimple_of_simplyConnected (Y := M) (i + 2)) y₀) (i + 2))) :
    ∃ F : C(K.skeletonAction m × I, M), (∀ (g : G) z s, F (g • z, s) = g • F (z, s)) ∧
      (∀ z, F (z, 0) = x) ∧ ∀ z, F (z, 1) = y := by
  obtain ⟨a, h0, h1⟩ := K.exists_cylinder_extension N hfree hx hy y₀ hH (m - 1) le_rfl
  have hm (z : K.skeletonAction m) (s : I) :
      GCyl.homeomorphProd.symm (s, (z : E)) ∈ K.cylinder.skeletonLT (m - 1 + 2 + 1) :=
    (K.mem_cylinder_skeletonLT_iff _ _).2 (.inr (K.skeletonLT_mono (by omega) z.2))
  refine ⟨⟨fun p ↦ a.toFun ⟨GCyl.homeomorphProd.symm (p.2, (p.1 : E)), hm p.1 p.2⟩, ?_⟩,
    fun g z s ↦ a.map_smul g ⟨_, hm z s⟩, fun z ↦ h0 _ rfl, fun z ↦ h1 _ rfl⟩
  exact a.toFun.continuous.comp ((GCyl.homeomorphProd.symm.continuous.comp
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).subtype_mk _)

omit [IsTopologicalGroup G] in
/-- **Maps of free complexes.** Every free `G`-complex `X` has an equivariant map to every
contractible `G`-space `E`. -/
theorem exists_map_of_contractible {X : Type} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (L : GCWComplex G (univ : Set X))
    (hfree : ∀ (g : G) (z : X), g • z = z → g = 1) [ContractibleSpace E] :
    ∃ f : C(X, E), ∀ (g : G) z, f (g • z) = g • f z := by
  have hb : ∀ n j, L.isotropy n j = ⊥ := L.isotropy_eq_bot_of_free fun z _ _ ↦
    (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ hfree g z hg
  have hE : ∀ n, ∀ k < n, ∀ z : E, Subsingleton (HomotopyGroup (Fin k) E z) :=
    fun n k _ z ↦ inferInstance
  obtain ⟨-, f, -, -, -, hfc, hfG, -⟩ := L.exists_extend_lift
    (ContinuousMap.const E ()) (fun _ _ ↦ rfl) (S := fun _ ↦ univ) (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ _ ↦ mem_univ _) (fun n j ↦ by
      rw [hb n j]
      exact hasDiskLifting_fixedRestrict_bot (hE n) le_rfl _ rfl) (fun _ ↦ ())
    continuousOn_const (fun _ _ _ _ ↦ rfl) (fun _ ↦ Classical.arbitrary E) continuousOn_const
    (fun _ _ h ↦ h.elim) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ rfl)
  exact ⟨⟨f, continuousOn_univ.1 hfc⟩, fun g z ↦ hfG g z trivial⟩

/-- **The homotopy on the skeleta of all free complexes.** Let `E` be a contractible free
`G`-complex and let `x`, `y` be fixed points of the simply connected `G`-space `M`. If
`H^i(E; π_i(M)) = 0` for `2 ≤ i ≤ m`, then on the skeleton of dimension `m` of every free
`G`-complex `X` the constant maps to `x` and `y` are homotopic through equivariant maps. In
particular the statement does not depend on the choice of `E`. -/
theorem exists_homotopy_skeleton_of_contractible (K : GCWComplex G (univ : Set E))
    [ContractibleSpace E] (hfree : ∀ (g : G) (z : E), g • z = z → g = 1) {x y : M}
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) (y₀ : M) {m : ℕ}
    (hH : ∀ i, i + 2 ≤ m → Subsingleton (K.componentCohomology ℤ N
      (homotopyCoefficients N (isNSimple_of_simplyConnected (Y := M) (i + 2)) y₀) (i + 2)))
    {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (L : GCWComplex G (univ : Set X)) (hL : ∀ (g : G) (z : X), g • z = z → g = 1) :
    ∃ F : C(L.skeletonAction m × I, M), (∀ (g : G) z s, F (g • z, s) = g • F (z, s)) ∧
      (∀ z, F (z, 0) = x) ∧ ∀ z, F (z, 1) = y := by
  obtain ⟨F, hF, h0, h1⟩ := K.exists_homotopy_skeleton N hfree hx hy y₀ hH
  obtain ⟨f, hf⟩ := exists_map_of_contractible (E := E) L hL
  obtain ⟨H, hHG, -, hH1⟩ := L.exists_cellular_homotopy K f hf
  have hm (z : L.skeletonAction m) : H (1, (z : X)) ∈ K.skeletonAction m := hH1 m z z.2
  let c : C(L.skeletonAction m, K.skeletonAction m) := ⟨fun z ↦ ⟨H (1, z), hm z⟩, by fun_prop⟩
  have hc (g : G) (z : L.skeletonAction m) : c (g • z) = g • c z := Subtype.ext (hHG g 1 z)
  refine ⟨F.comp (c.prodMap (.id I)), fun g z s ↦ ?_, fun z ↦ h0 _, fun z ↦ h1 _⟩
  exact (congrArg (fun w ↦ F (w, s)) (hc g z)).trans (hF g _ s)

end RelGCWComplex

end TopComb
