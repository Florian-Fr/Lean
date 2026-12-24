module

public import TopComb.CompactLie.StructureFactors
public import TopComb.CompactLie.StructureOpen

/-!
# Simplicity of the factors of a compact connected Lie group

A topological group is *simple* in the sense of Bredon, *Introduction to Compact Transformation
Groups*, p. 29, if it is nonabelian and has no nontrivial proper connected normal subgroups
(`TopComb.CompactLieStructure.IsConnectedSimple`). For a compact connected Lie group `G` with
simple ideals `J` of its Lie algebra, the factors `G_J` (`TopComb.CompactLieStructure.simpleFactor`)
are simple in this sense, and they are exactly the normal subgroups of `G` that are simple in this
sense. This is part of Theorem 0.6.9 (p. 30).

The key step (`TopComb.CompactLieStructure.simpleFactor_le_of_not_commute`) is that a subgroup of
`G_J` normalized by `G_J` and containing an element `n` outside the centre of `G_J` is all of
`G_J`: for `X ∈ J` with `Ad n X ≠ X` the vectors `Ad g (X - Ad n X)`, `g ∈ G_J`, span `J`, the
elements `g exp (t X) n exp (-t X) n⁻¹ g⁻¹` lie in the subgroup, and products of them cover a
neighbourhood of `1` in `G_J` (`TopComb.CompactLieStructure.exists_nhds_lieExp_eq_list_prod`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter TauCeti TauCeti.Lie
open scoped ContDiff Manifold

namespace TopComb.CompactLieStructure

/-- **Simple topological groups** (Bredon, *Introduction to Compact Transformation Groups*,
p. 29): `K` is nonabelian and has no nontrivial proper connected normal subgroups. -/
def IsConnectedSimple (K : Type*) [Group K] [TopologicalSpace K] : Prop :=
  (∃ a b : K, a * b ≠ b * a) ∧
    ∀ H : Subgroup K, H.Normal → IsConnected (H : Set K) → H = ⊥ ∨ H = ⊤

/-- A preconnected finite set in a `T₁` space has at most one point. -/
theorem subsingleton_of_finite_of_isPreconnected {X : Type*} [TopologicalSpace X] [T1Space X]
    {s : Set X} (hs : s.Finite) (hc : IsPreconnected s) : s.Subsingleton := by
  have : Finite s := hs.to_subtype
  have : PreconnectedSpace s := Subtype.preconnectedSpace hc
  intro x hx y hy
  have h := (isPreconnected_univ (α := s)).subsingleton (mem_univ ⟨x, hx⟩) (mem_univ ⟨y, hy⟩)
  exact congrArg Subtype.val h

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] finiteDimensional_lieAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Hm : Type*} [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ E Hm} {G : Type*} [TopologicalSpace G] [ChartedSpace Hm G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [IsTopologicalGroup G] [CompactSpace G]
  [ConnectedSpace G]

omit [IsTopologicalGroup G] in
/-- **A criterion for central elements**: if `Ad g` fixes the Lie algebra, `g` is central. -/
theorem mem_center_of_forall_Ad_eq {g : G}
    (hg : ∀ X : LeftInvariantDerivation I G, Ad (I := I) g X = X) : g ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro h
  obtain ⟨X, rfl⟩ := lieExp_surjective_of_compact_connected (I := I) (G := G) h
  have := conj_lieExp (I := I) g X
  rw [hg X] at this
  calc lieExp (I := I) X * g = g * lieExp (I := I) X * g⁻¹ * g := by rw [this]
    _ = g * lieExp (I := I) X := by group

/-- **Elements commuting with all factors are central.** -/
theorem mem_center_of_forall_commute {g : G}
    (hg : ∀ J ∈ simpleIdeals ℝ (LeftInvariantDerivation I G), ∀ x ∈ simpleFactor J,
      Commute x g) : g ∈ Subgroup.center G := by
  obtain ⟨Φ, hinv, hsymm, hΦ⟩ := exists_invariant_form (I := I) (G := G)
  apply mem_center_of_forall_Ad_eq (I := I)
  let S : Submodule ℝ (LeftInvariantDerivation I G) :=
    { carrier := {X | Ad (I := I) g X = X}
      add_mem' := fun {X Y} (hX : Ad (I := I) g X = X) (hY : Ad (I := I) g Y = Y) ↦ by
        change Ad (I := I) g (X + Y) = X + Y
        rw [map_add, hX, hY]
      zero_mem' := map_zero _
      smul_mem' := fun c X (hX : Ad (I := I) g X = X) ↦ by
        change Ad (I := I) g (c • X) = c • X
        rw [map_smul, hX] }
  have htop : (⊤ : Submodule ℝ (LeftInvariantDerivation I G)) ≤ S := by
    have h := center_sup_sSup_simpleIdeals hinv hsymm.isRefl hΦ
    have h' := congrArg LieSubmodule.toSubmodule h
    rw [LieSubmodule.sup_toSubmodule, LieSubmodule.sSup_toSubmodule,
      LieSubmodule.top_toSubmodule] at h'
    rw [← h']
    refine sup_le ?_ (sSup_le ?_)
    · intro z hz
      have hz' : z ∈ lieSubalgebraOfSubgroup (I := I) (Subgroup.center G) := by
        rw [lieSubalgebraOfSubgroup_center]
        exact hz
      exact Ad_apply_eq_self_of_mem_centralizer
        (fun c hc ↦ (Subgroup.mem_center_iff.1 hc g).symm) hz'
    · rintro _ ⟨J, hJ, rfl⟩ X hX
      have hX' : X ∈ lieSubalgebraOfSubgroup (I := I) (simpleFactor J) := by
        rw [lieSubalgebraOfSubgroup_simpleFactor hJ]
        exact hX
      exact Ad_apply_eq_self_of_mem_centralizer (fun x hx ↦ (hg J hJ x hx).eq) hX'
  exact fun X ↦ htop (Submodule.mem_top (x := X))

/-- An element of a factor `G_J` commuting with `G_J` is central in `G`. -/
theorem mem_center_of_mem_simpleFactor {J : LieIdeal ℝ (LeftInvariantDerivation I G)}
    (hJ : J ∈ simpleIdeals ℝ (LeftInvariantDerivation I G)) {m : G} (hm : m ∈ simpleFactor J)
    (hcomm : ∀ x ∈ simpleFactor J, Commute x m) : m ∈ Subgroup.center G := by
  refine mem_center_of_forall_commute (I := I) fun J' hJ' x hx ↦ ?_
  by_cases h : J' = J
  · subst h
    exact hcomm x hx
  · exact commute_of_mem_simpleFactor hJ h hx hm

/-- **`Ad`-invariant subspaces of a simple ideal.** A nonzero subspace `R ⊆ J` invariant under
`Ad g` for all `g ∈ G_J` is all of `J`. -/
theorem le_of_Ad_mem {J : LieIdeal ℝ (LeftInvariantDerivation I G)}
    (hJ : J ∈ simpleIdeals ℝ (LeftInvariantDerivation I G))
    {R : Submodule ℝ (LeftInvariantDerivation I G)} (hRJ : R ≤ J.toSubmodule) (hR : R ≠ ⊥)
    (hAd : ∀ g ∈ simpleFactor J, ∀ Y ∈ R, Ad (I := I) g Y ∈ R) : J.toSubmodule ≤ R := by
  obtain ⟨Φ, hinv, hsymm, hΦ⟩ := exists_invariant_form (I := I) (G := G)
  have hRc : IsClosed (R : Set (LeftInvariantDerivation I G)) := R.isClosed_of_finiteDimensional
  have hJbr : ∀ X ∈ J, ∀ Y ∈ R, ⁅X, Y⁆ ∈ R := by
    intro X hX Y hY
    have hX' : X ∈ lieSubalgebraOfSubgroup (I := I) (simpleFactor J) := by
      rw [lieSubalgebraOfSubgroup_simpleFactor hJ]
      exact hX
    have hmem : ∀ s : ℝ, Ad (I := I) (lieExp (I := I) (s • X)) Y ∈ R := fun s ↦
      hAd _ ((mem_lieSubalgebraOfSubgroup (isClosed_simpleFactor J)).1 hX' s) Y hY
    set φ : ℝ → LeftInvariantDerivation I G := fun s ↦ Ad (I := I) (lieExp (I := I) (s • X)) Y
    have hd : HasDerivAt φ ⁅X, Y⁆ 0 := hasDerivAt_Ad_lieExp_smul_apply_zero (I := I) X Y
    have hslope : ∀ s : ℝ, slope φ 0 s ∈ R := by
      intro s
      rw [slope_def_module]
      exact R.smul_mem _ (R.sub_mem (hmem s) (hmem 0))
    exact hRc.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd) (Eventually.of_forall hslope)
  let T : Submodule ℝ (LeftInvariantDerivation I G) :=
    { carrier := {X | ∀ Y ∈ R, ⁅X, Y⁆ ∈ R}
      add_mem' := fun {X X'} (hX : ∀ Y ∈ R, ⁅X, Y⁆ ∈ R) (hX' : ∀ Y ∈ R, ⁅X', Y⁆ ∈ R) Y hY ↦ by
        rw [add_lie]
        exact R.add_mem (hX Y hY) (hX' Y hY)
      zero_mem' := fun Y _ ↦ by rw [zero_lie]; exact R.zero_mem
      smul_mem' := fun c X (hX : ∀ Y ∈ R, ⁅X, Y⁆ ∈ R) Y hY ↦ by
        rw [smul_lie]
        exact R.smul_mem c (hX Y hY) }
  have hT : (⊤ : Submodule ℝ (LeftInvariantDerivation I G)) ≤ T := by
    have h := congrArg LieSubmodule.toSubmodule (center_sup_sSup_simpleIdeals hinv hsymm.isRefl hΦ)
    rw [LieSubmodule.sup_toSubmodule, LieSubmodule.sSup_toSubmodule,
      LieSubmodule.top_toSubmodule] at h
    rw [← h]
    refine sup_le ?_ (sSup_le ?_)
    · intro z hz Y _
      have hz' := (LieModule.mem_maxTrivSubmodule ℝ (LeftInvariantDerivation I G) _ z).1 hz Y
      rw [← lie_skew, hz', neg_zero]
      exact R.zero_mem
    · rintro _ ⟨J', hJ', rfl⟩ X hX Y hY
      by_cases h : J' = J
      · subst h
        exact hJbr X hX Y hY
      · rw [lie_eq_zero_of_ne hJ' hJ h hX (hRJ hY)]
        exact R.zero_mem
  let R' : LieIdeal ℝ (LeftInvariantDerivation I G) :=
    { R with lie_mem := fun {X Y} hY ↦ hT (Submodule.mem_top (x := X)) Y hY }
  have hle : R' ≤ J := hRJ
  rcases hJ.1.le_iff.1 hle with h | h
  · exfalso
    apply hR
    have := congrArg LieSubmodule.toSubmodule h
    exact this
  · intro Y hY
    have : Y ∈ R' := h ▸ hY
    exact this

/-- **Subgroups normalized by a factor.** A subgroup `M` of `G`, normalized by `G_J` and
containing an element `n` that does not commute with some element of `G_J`, contains `G_J`. -/
theorem simpleFactor_le_of_not_commute {J : LieIdeal ℝ (LeftInvariantDerivation I G)}
    (hJ : J ∈ simpleIdeals ℝ (LeftInvariantDerivation I G)) {M : Subgroup G}
    (hMn : ∀ g ∈ simpleFactor J, ∀ m ∈ M, g * m * g⁻¹ ∈ M)
    {n : G} (hn : n ∈ M) (hnc : ∃ x ∈ simpleFactor J, ¬Commute x n) : simpleFactor J ≤ M := by
  set K := simpleFactor (I := I) J with hKdef
  have hKc : IsClosed (K : Set G) := isClosed_simpleFactor J
  have hLie := lieSubalgebraOfSubgroup_simpleFactor hJ
  have hmemK : ∀ {X}, X ∈ J → ∀ t : ℝ, lieExp (I := I) (t • X) ∈ K := fun {X} hX t ↦ by
    have hX' : X ∈ lieSubalgebraOfSubgroup (I := I) K := by rw [hLie]; exact hX
    exact (mem_lieSubalgebraOfSubgroup hKc).1 hX' t
  -- an element of `J` not fixed by `Ad n`
  obtain ⟨X, hXJ, hXn⟩ : ∃ X ∈ J, Ad (I := I) n X ≠ X := by
    by_contra h
    push Not at h
    obtain ⟨x, hx, hxn⟩ := hnc
    apply hxn
    have hcen : n ∈ Subgroup.centralizer (K : Set G) :=
      (mem_centralizer_iff_forall_Ad_apply_eq_self (I := I) hKc
        (isConnected_simpleFactor J).isPreconnected n).2
        fun X hX ↦ h X (by rw [hLie] at hX; exact hX)
    exact Subgroup.mem_centralizer_iff.1 hcen x hx
  set W₀ := X - Ad (I := I) n X with hW₀def
  have hW₀J : W₀ ∈ J := J.sub_mem hXJ (Ad_mem_of_mem J n hXJ)
  have hW₀ : W₀ ≠ 0 := sub_ne_zero.2 (Ne.symm hXn)
  -- the `Ad (G_J)`-orbit of `W₀` spans `J`
  let S : Set (LeftInvariantDerivation I G) := {Y | ∃ g ∈ K, Ad (I := I) g W₀ = Y}
  have hSJ : S ⊆ J := by
    rintro _ ⟨g, -, rfl⟩
    exact Ad_mem_of_mem J g hW₀J
  have hJS : J.toSubmodule ≤ Submodule.span ℝ S := by
    refine le_of_Ad_mem hJ (Submodule.span_le.2 hSJ) ?_ ?_
    · intro h
      have : W₀ ∈ Submodule.span ℝ S := Submodule.subset_span ⟨1, K.one_mem, by rw [Ad_one]; rfl⟩
      rw [h] at this
      exact hW₀ ((Submodule.mem_bot ℝ).1 this)
    · intro g hg Y hY
      have hle : Submodule.span ℝ S ≤
          (Submodule.span ℝ S).comap (Ad (I := I) g).toLinearEquiv.toLinearMap := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨h, hh, rfl⟩
        refine Submodule.subset_span ⟨g * h, K.mul_mem hg hh, ?_⟩
        rw [Ad_mul, LieEquiv.trans_apply]
        rfl
      exact hle hY
  -- a finite spanning family in the orbit
  obtain ⟨B, hBS, hBspan, hBli⟩ := exists_linearIndependent ℝ S
  have : Finite B := hBli.finite
  have : Fintype B := Fintype.ofFinite B
  let eqv := Fintype.equivFin B
  let w : Fin (Fintype.card B) → LeftInvariantDerivation I G := fun k ↦ (eqv.symm k : _)
  have hwS : ∀ k, w k ∈ S := fun k ↦ hBS (eqv.symm k).2
  choose g hgK hgw using hwS
  have hrange : Set.range w = B := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      exact (eqv.symm k).2
    · intro hy
      exact ⟨eqv ⟨y, hy⟩, by simp [w]⟩
  let a : Fin (Fintype.card B) → LeftInvariantDerivation I G := fun k ↦ Ad (I := I) (g k) X
  let b : Fin (Fintype.card B) → LeftInvariantDerivation I G := fun k ↦ -Ad (I := I) (g k * n) X
  have hab : (fun k ↦ a k + b k) = w := by
    funext k
    rw [← hgw k]
    simp only [a, b, hW₀def, Ad_mul, LieEquiv.trans_apply, sub_eq_add_neg, map_add, map_neg]
  have ha : ∀ k, a k ∈ lieSubalgebraOfSubgroup (I := I) K := fun k ↦ by
    rw [hLie]
    exact Ad_mem_of_mem J _ hXJ
  have hb : ∀ k, b k ∈ lieSubalgebraOfSubgroup (I := I) K := fun k ↦ by
    rw [hLie]
    exact J.neg_mem (Ad_mem_of_mem J _ hXJ)
  have hspan : (lieSubalgebraOfSubgroup (I := I) K).toSubmodule ≤
      Submodule.span ℝ (Set.range fun k ↦ a k + b k) := by
    rw [hab, hrange, hBspan, hLie]
    exact hJS
  obtain ⟨V, hV, hcover⟩ := exists_nhds_lieExp_eq_list_prod hKc a b ha hb hspan
  -- the factors of the products lie in `M`
  have hfac : ∀ k (t : ℝ), lieExp (I := I) (t • a k) * lieExp (I := I) (t • b k) ∈ M := by
    intro k t
    have h1 : lieExp (I := I) (t • a k) = g k * lieExp (I := I) (t • X) * (g k)⁻¹ := by
      rw [conj_lieExp, map_smul]
    have h2 : lieExp (I := I) (t • b k) =
        (g k * n) * lieExp (I := I) (-(t • X)) * (g k * n)⁻¹ := by
      rw [conj_lieExp, map_neg, map_smul, smul_neg]
    have hc : lieExp (I := I) (t • X) * n * (lieExp (I := I) (t • X))⁻¹ * n⁻¹ ∈ M :=
      M.mul_mem (hMn _ (hmemK hXJ t) n hn) (M.inv_mem hn)
    have := hMn (g k) (hgK k) _ hc
    rw [h1, h2, lieExp_neg]
    convert this using 1
    group
  -- exponentials of small elements of `J` lie in `M`
  have hsmall : ∀ Y ∈ lieSubalgebraOfSubgroup (I := I) K, Y ∈ V → lieExp (I := I) Y ∈ M := by
    intro Y hY hYV
    obtain ⟨t, ht⟩ := hcover Y hY hYV
    rw [← ht]
    exact list_prod_mem fun x hx ↦ by
      obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ x).1 hx
      exact hfac k (t k)
  have hnhds : {g | g ∈ K → g ∈ M} ∈ 𝓝 (1 : G) := by
    filter_upwards [eventually_exists_lieExp_eq (I := I) hKc hV] with g hg hgK
    obtain ⟨Y, hY, hYV, rfl⟩ := hg hgK
    exact hsmall Y hY hYV
  -- `M ∩ G_J` is an open subgroup of the connected group `G_J`
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 (isConnected_simpleFactor J)
  have hopen : IsOpen (M.subgroupOf K : Set K) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    rw [nhds_subtype_eq_comap]
    exact ⟨_, hnhds, fun x hx ↦ hx x.2⟩
  have huniv := IsClopen.eq_univ ⟨(M.subgroupOf K).isClosed_of_isOpen hopen, hopen⟩
    ⟨1, (M.subgroupOf K).one_mem⟩
  intro k hk
  have : (⟨k, hk⟩ : K) ∈ (M.subgroupOf K : Set K) := huniv ▸ mem_univ _
  exact Subgroup.mem_subgroupOf.1 this

/-- **The factors are simple** in the sense of Bredon, p. 29. -/
theorem isConnectedSimple_simpleFactor {J : LieIdeal ℝ (LeftInvariantDerivation I G)}
    (hJ : J ∈ simpleIdeals ℝ (LeftInvariantDerivation I G)) :
    IsConnectedSimple (simpleFactor (I := I) J) := by
  set K := simpleFactor (I := I) J with hKdef
  have hLie := lieSubalgebraOfSubgroup_simpleFactor hJ
  constructor
  · by_contra h
    push Not at h
    obtain ⟨Φ, hinv, hsymm, hΦ⟩ := exists_invariant_form (I := I) (G := G)
    obtain ⟨X, hX, hX0⟩ := (Submodule.ne_bot_iff _).1
      (fun h' ↦ hJ.1.1 ((LieSubmodule.toSubmodule_eq_bot _).1 h'))
    apply hX0
    refine eq_zero_of_forall_lie_eq_zero hinv hsymm hΦ hJ hX fun Y hY ↦ ?_
    have hKc : K ≤ Subgroup.centralizer (K : Set G) := fun x hx y hy ↦
      congrArg Subtype.val (h ⟨y, hy⟩ ⟨x, hx⟩)
    have hX' : X ∈ lieSubalgebraOfSubgroup (I := I) K := by rw [hLie]; exact hX
    have hY' : Y ∈ lieSubalgebraOfSubgroup (I := I) K := by rw [hLie]; exact hY
    exact lie_eq_zero_of_mem_lieSubalgebraOfSubgroup_centralizer
      (lieSubalgebraOfSubgroup_mono hKc hX') hY'
  · intro H hH hHc
    let M := H.map K.subtype
    have hMK : M ≤ K := Subgroup.map_subtype_le H
    have hMn : ∀ g ∈ K, ∀ m ∈ M, g * m * g⁻¹ ∈ M := by
      rintro g hg _ ⟨m, hm, rfl⟩
      exact ⟨⟨g, hg⟩ * m * ⟨g, hg⟩⁻¹, hH.conj_mem m hm ⟨g, hg⟩, rfl⟩
    by_cases hc : ∃ n ∈ M, ∃ x ∈ K, ¬Commute x n
    · right
      obtain ⟨n, hn, hnc⟩ := hc
      have hle := simpleFactor_le_of_not_commute hJ hMn hn hnc
      rw [eq_top_iff]
      rintro ⟨k, hk⟩ -
      obtain ⟨m, hm, hmk⟩ := hle hk
      have : m = ⟨k, hk⟩ := Subtype.ext hmk
      rw [← this]
      exact hm
    · left
      push Not at hc
      have hfin : (M : Set G).Finite := (finite_simpleFactor_inter_center hJ).subset
        fun m hm ↦ ⟨hMK hm, mem_center_of_mem_simpleFactor hJ (hMK hm) fun x hx ↦ hc m hm x hx⟩
      have hconn : IsPreconnected (M : Set G) := by
        rw [Subgroup.coe_map]
        exact hHc.isPreconnected.image _ continuous_subtype_val.continuousOn
      have hsub := subsingleton_of_finite_of_isPreconnected hfin hconn
      rw [eq_bot_iff]
      intro h hh
      have : (h : G) = 1 := hsub ⟨h, hh, rfl⟩ ⟨1, H.one_mem, rfl⟩
      exact Subgroup.mem_bot.2 (Subtype.ext this)

/-- **Every simple normal subgroup is a factor.** A normal subgroup of `G` that is simple in the
sense of Bredon, p. 29, is one of the factors `G_J`. -/
theorem exists_eq_simpleFactor {N : Subgroup G} (hN : N.Normal) (hNs : IsConnectedSimple N) :
    ∃ J ∈ simpleIdeals ℝ (LeftInvariantDerivation I G), N = simpleFactor (I := I) J := by
  obtain ⟨⟨a, b, hab⟩, hHs⟩ := hNs
  obtain ⟨n, hnN, hn⟩ : ∃ n ∈ N, n ∉ Subgroup.center G := by
    by_contra h
    push Not at h
    exact hab (Subtype.ext (Subgroup.mem_center_iff.1 (h b b.2) a))
  obtain ⟨J, hJ, x, hx, hxn⟩ : ∃ J ∈ simpleIdeals ℝ (LeftInvariantDerivation I G),
      ∃ x ∈ simpleFactor (I := I) J, ¬Commute x n := by
    by_contra h
    push Not at h
    exact hn (mem_center_of_forall_commute (I := I) h)
  set K := simpleFactor (I := I) J with hKdef
  have hKn : K.Normal := simpleFactor_normal J
  let M := N ⊓ K
  have hMn : ∀ g ∈ K, ∀ m ∈ M, g * m * g⁻¹ ∈ M := fun g hg m hm ↦
    ⟨hN.conj_mem m hm.1 g, hKn.conj_mem m hm.2 g⟩
  let f : G → G := fun y ↦ y * n * y⁻¹ * n⁻¹
  have hfM : ∀ y ∈ K, f y ∈ M := by
    intro y hy
    refine ⟨N.mul_mem (hN.conj_mem n hnN y) (N.inv_mem hnN), ?_⟩
    have := K.mul_mem hy (hKn.conj_mem _ (K.inv_mem hy) n)
    rw [show f y = y * (n * y⁻¹ * n⁻¹) by simp only [f, mul_assoc]]
    exact this
  have hM : ∃ m ∈ M, ∃ x ∈ K, ¬Commute x m := by
    by_contra h
    push Not at h
    have hfin : (M : Set G).Finite := (finite_simpleFactor_inter_center hJ).subset
      fun m hm ↦ ⟨hm.2, mem_center_of_mem_simpleFactor hJ hm.2 fun x hx ↦ h m hm x hx⟩
    have hf : Continuous f := by fun_prop
    have hconn : IsPreconnected (f '' K) :=
      (isConnected_simpleFactor J).isPreconnected.image f hf.continuousOn
    have hsub := subsingleton_of_finite_of_isPreconnected
      (hfin.subset (by rintro _ ⟨y, hy, rfl⟩; exact hfM y hy)) hconn
    apply hxn
    have h1 : f x = f 1 := hsub ⟨x, hx, rfl⟩ ⟨1, K.one_mem, rfl⟩
    simp only [f, one_mul, inv_one, mul_one, mul_inv_cancel] at h1
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
    exact h1
  obtain ⟨m, hm, hmc⟩ := hM
  have hKN : K ≤ N := (simpleFactor_le_of_not_commute hJ hMn hm hmc).trans inf_le_left
  refine ⟨J, hJ, ?_⟩
  let H := K.subgroupOf N
  have hHn : H.Normal := hKn.subgroupOf N
  have hHc : IsConnected (H : Set N) := by
    refine ⟨⟨1, H.one_mem⟩, ?_⟩
    rw [Subgroup.coe_subgroupOf, ← Topology.IsInducing.subtypeVal.isPreconnected_image]
    convert (isConnected_simpleFactor J).isPreconnected using 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y, hKN hy⟩, hy, rfl⟩
  rcases hHs H hHn hHc with h | h
  · exfalso
    have hxH : (⟨x, hKN hx⟩ : N) ∈ H := hx
    rw [h] at hxH
    apply hxn
    have hx1 : x = 1 := congrArg Subtype.val (Subgroup.mem_bot.1 hxH)
    rw [hx1]
    exact Commute.one_left n
  · refine le_antisymm (fun y hy ↦ ?_) hKN
    have : (⟨y, hy⟩ : N) ∈ H := h ▸ Subgroup.mem_top _
    exact this

/-- **The factors are distinct**: `J ↦ G_J` is injective on simple ideals. -/
theorem simpleFactor_injOn :
    Set.InjOn (simpleFactor (I := I) (G := G)) (simpleIdeals ℝ (LeftInvariantDerivation I G)) := by
  intro J hJ J' hJ' h
  have h1 := lieSubalgebraOfSubgroup_simpleFactor hJ
  rw [h, lieSubalgebraOfSubgroup_simpleFactor hJ'] at h1
  ext Y
  rw [← LieIdeal.mem_toLieSubalgebra, ← LieIdeal.mem_toLieSubalgebra, h1]

end TopComb.CompactLieStructure
