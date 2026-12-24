module

public import TopComb.GCW.HopfTheoremLie.OrbitStep
public import TopComb.GCW.HopfTheoremLie.DegreeFunction

/-!
# The equivariant Hopf theorem for compact Lie groups

T. tom Dieck, *Transformation Groups*, Theorem II(4.11). Let `X` be a `G`-complex and `Y` a
`G`-space for a compact Lie group `G`, and let `n(K)` be an integer for each isotropy group `K` of
`X` such that `Y^K` is nonempty and `(n(K) - 1)`-connected. In this file the condition on the
dimension of `X^K` is a condition on cells: the cells of type `G/K` have dimension at most `n(K)`,
and dimension less than `n(K)` if `WK = NK/K` is infinite. It follows from the corresponding
condition on the topological dimension of `X^K` (see
`TopComb.GCW.HopfTheoremLie.TopologicalDimension`). For finite `G` it is weaker than the condition
in `TopComb.HopfAssumptions`.

The set `φ(G, X, Y)` consists of the isotropy groups `K` of `X` with finite `WK` for which `Y^K` is
not `n(K)`-connected. For these groups we assume `Hⁿ(X^K; ℤ) ≅ ℤ`, `πₙ(Y^K) ≅ ℤ`, `n = n(K) > 0`,
and that `Hⁿ(X^K; ℤ)` and `Hⁿ(Y^K; ℤ)` are isomorphic `WK`-modules. There are no conditions of this
kind for the groups `K` with infinite `WK`.

* `TopComb.weylSupport`, `TopComb.degreeSupport`: the set `φ(G, X, Y)` and its subset with
  `n(K) > 0`.
* `TopComb.CellHopfAssumptions`: the assumptions.
* `TopComb.CellHopfAssumptions.nonempty_gHomotopySet`: there is a `G`-map `X → Y` (4.11)(i).
* `TopComb.CellHopfAssumptions.exists_extension`: `G`-maps on `X(𝔉)` extend to `X`.
* `TopComb.CellHopfAssumptions.exists_degree_eq`: (4.11)(ii).
* `TopComb.CellHopfAssumptions.degree_modEq`: (4.11)(iii).
* `TopComb.CellHopfAssumptions.exists_isGHomotopyOn`: extension of `G`-homotopies between maps with
  the same degrees; `TopComb.CellHopfAssumptions.isGHomotopic_iff`: (4.11)(iv).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology unitInterval

namespace TopComb

open RelGCWComplex (isotropyIn)

variable {G : Type} [Group G]

/-- The set `φ(G, X, Y)` of the isotropy groups `K` of `X` with finite `WK` and `π_{n(K)}(Y^K) ≠ 0`
(tom Dieck, (4.10)(iii)). -/
def weylSupport (X Y : Type) [MulAction G X] [MulAction G Y] [TopologicalSpace Y]
    (n : Subgroup G → ℕ) : Set (Subgroup G) :=
  {H | H ∈ hopfSupport X Y n ∧ Finite (NormalizerQuotient H)}

/-- The set of the groups `K` in `φ(G, X, Y)` with `n(K) > 0`. -/
def degreeSupport (X Y : Type) [MulAction G X] [MulAction G Y] [TopologicalSpace Y]
    (n : Subgroup G → ℕ) : Set (Subgroup G) :=
  {H | H ∈ weylSupport X Y n ∧ 0 < n H}

section Conjugation

variable {X Y : Type} [MulAction G X] [MulAction G Y] [TopologicalSpace Y]
  {n : Subgroup G → ℕ}

/-- The groups `WH` of conjugate subgroups `H` are finite at the same time. -/
theorem finite_normalizerQuotient_mapConjSubgroup {H : Subgroup G}
    (h : Finite (NormalizerQuotient H)) (g : G) :
    Finite (NormalizerQuotient (mapConjSubgroup g H)) := by
  have he : OrbitType.mk (mapConjSubgroup g H) = OrbitType.mk H :=
    orbitType_mk_eq_mk_iff.2 ⟨g⁻¹, mapConjSubgroup_inv_mapConjSubgroup g H⟩
  have h1 : (OrbitType.mk H).HasFiniteWeylGroup := h
  rwa [← he] at h1

variable [ContinuousConstSMul G Y]

/-- If `n(K)` depends only on the conjugacy class of `K`, the set `φ(G, X, Y)` is closed under
conjugation. -/
theorem conj_mem_weylSupport (hn : ∀ g H, n (mapConjSubgroup g H) = n H) (g : G) {H : Subgroup G}
    (hH : H ∈ weylSupport X Y n) : mapConjSubgroup g H ∈ weylSupport X Y n :=
  ⟨conj_mem_hopfSupport hn g hH.1, finite_normalizerQuotient_mapConjSubgroup hH.2 g⟩

theorem conj_mem_degreeSupport (hn : ∀ g H, n (mapConjSubgroup g H) = n H) (g : G)
    {H : Subgroup G} (hH : H ∈ degreeSupport X Y n) :
    mapConjSubgroup g H ∈ degreeSupport X Y n :=
  ⟨conj_mem_weylSupport hn g hH.1, (hn g H).symm ▸ hH.2⟩

end Conjugation

variable [TopologicalSpace G] [IsTopologicalGroup G] {X Y : Type} [MulAction G X] [MulAction G Y]
  [TopologicalSpace X] [TopologicalSpace Y] [ContinuousSMul G X] [ContinuousSMul G Y]

/-- **The assumptions II(4.10)** on a `G`-complex `X`, a `G`-space `Y` and the integers `n(K)`, in
cellular form. The cells of type `G/K` have dimension at most `n(K)`, and less than `n(K)` if `WK`
is infinite. The last three conditions concern the groups `K` in `φ(G, X, Y)` with `n(K) > 0`; for
`n(K) = 0` only `Y^K ≠ ∅` is needed. -/
structure CellHopfAssumptions (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) (Y : Type)
    [MulAction G Y] [TopologicalSpace Y] [ContinuousSMul G Y] (n : Subgroup G → ℕ) : Prop where
  dim_le : ∀ H ∈ isotropyTypes G X,
    MulAction.fixedPoints H X ⊆ fixedAbove H X ∪ K.skeletonLT (n H + 1)
  dim_lt : ∀ H ∈ isotropyTypes G X, Infinite (NormalizerQuotient H) →
    MulAction.fixedPoints H X ⊆ fixedAbove H X ∪ K.skeletonLT (n H)
  nonempty : ∀ H ∈ isotropyTypes G X, Nonempty (MulAction.fixedPoints H Y)
  connected : ∀ H ∈ isotropyTypes G X, ∀ k < n H, ∀ y : MulAction.fixedPoints H Y,
    Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y)
  cohomology : ∀ H ∈ degreeSupport X Y n,
    Nonempty (CohomologyOrientation (MulAction.fixedPoints H X) (n H))
  homotopy_equiv : ∀ H ∈ degreeSupport X Y n, ∀ m, n H = m + 1 → ∀ y : MulAction.fixedPoints H Y,
    Nonempty (HomotopyGroup (Fin (m + 1)) (MulAction.fixedPoints H Y) y ≃* Multiplicative ℤ)
  behaviour : ∀ H ∈ degreeSupport X Y n,
    ∃ φ : integralCohomology (MulAction.fixedPoints H Y) (n H) ≃ₗ[ℤ]
      integralCohomology (MulAction.fixedPoints H X) (n H),
    ∀ (w : NormalizerQuotient H) v,
      φ (integralPullback (translation (MulAction.fixedPoints H Y) w) (n H) v) =
        integralPullback (translation (MulAction.fixedPoints H X) w) (n H) (φ v)

namespace CellHopfAssumptions

variable {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {n : Subgroup G → ℕ} {H : Subgroup G}
  (A : CellHopfAssumptions K Y n)

include A

/-- The assumption (4.10)(iii) on `Y` implies `Hⁿ(Y^K; ℤ) ≅ ℤ`, for `K` in `φ(G, X, Y)` and
`n = n(K) ≥ 1`. -/
theorem nonempty_target (hH : H ∈ degreeSupport X Y n) :
    Nonempty (CohomologyOrientation (MulAction.fixedPoints H Y) (n H)) := by
  have := A.nonempty H hH.1.1.1
  have hc := A.connected H hH.1.1.1
  have he := A.homotopy_equiv H hH
  have hp := hH.2
  generalize n H = q at hp hc he ⊢
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  exact (CyclicTarget.of_homotopy hc (he m rfl)).nonempty_cohomologyOrientation

/-- Orientations exist: for all `K` in `φ(G, X, Y)` with `n = n(K) ≥ 1` the groups `Hⁿ(X^K; ℤ)` and
`Hⁿ(Y^K; ℤ)` are infinite cyclic. -/
theorem nonempty_orientation : Nonempty (HopfOrientationOn (degreeSupport X Y n) X Y n) :=
  ⟨⟨fun H hH ↦ (A.cohomology H hH).some, fun _ hH ↦ (A.nonempty_target hH).some⟩⟩

/-- **Extension of `G`-maps** (tom Dieck, p. 127: there are no obstructions). A `G`-map on
`X(𝔉)`, `𝔉` a closed family, extends to a `G`-map on `X`. -/
theorem exists_extension {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉) (κ : X → Y)
    (hκ : ContinuousOn κ (isotropyIn 𝔉))
    (hκG : ∀ (g : G), ∀ x ∈ isotropyIn (X := X) 𝔉, κ (g • x) = g • κ x) :
    ∃ f : GMap G X Y, ∀ x ∈ isotropyIn (X := X) 𝔉, f.1 x = κ x := by
  have hA := K.isSubcomplex_of_isClosedFamily h𝔉
  have hiso (m : ℕ) (j : hA.rel.cell m) : hA.rel.isotropy m j ∈ isotropyTypes G X :=
    ⟨_, hA.rel.stabilizer_charMap_center m j⟩
  have hm (m : ℕ) (j : hA.rel.cell m) : m ≤ n (hA.rel.isotropy m j) := by
    by_contra h
    have h1 := hA.rel.charMap_center_mem m j
    have h2 := hA.rel.stabilizer_charMap_center m j
    rcases A.dim_le _ (hiso m j) (fun l ↦ h2.ge l.2) with h3 | h3
    · exact h3.2 h2
    · exact h1.2 (.inr (K.skeletonLT_mono (by omega) h3))
  obtain ⟨L, hLc, hLG, hL⟩ := hA.rel.exists_extend_of_connected
    (fun m j ↦ A.nonempty _ (hiso m j))
    (fun m j k hk ↦ A.connected _ (hiso m j) k (hk.trans_le (hm m j))) κ hκ hκG
  exact ⟨⟨⟨L, continuousOn_univ.1 hLc⟩, fun g x ↦ hLG g x (mem_univ x)⟩, hL⟩

/-- **Theorem II(4.11)(i).** The set `[X, Y]_G` is not empty. -/
theorem nonempty_gHomotopySet : Nonempty (GHomotopySet G X Y) := by
  obtain ⟨f, -⟩ := A.exists_extension isClosedFamily_empty
    (fun x ↦ (A.nonempty _ ⟨x, rfl⟩).some)
    (fun _ h ↦ absurd h (notMem_empty _)) fun _ _ h ↦ absurd h (notMem_empty _)
  exact ⟨Quotient.mk _ f⟩

variable [T2Space X]

/-- The hypotheses for one subgroup in `φ(G, X, Y)`, with the chosen orientations. -/
def orbit (O : HopfOrientationOn (degreeSupport X Y n) X Y n) (H : degreeSupport X Y n) :
    ClosedHopfOrbit K Y H (n H) where
  isClosed := by
    obtain ⟨x, hx⟩ := H.2.1.1.1
    exact hx ▸ isClosed_stabilizer_of_continuousSMul x
  finite_weyl := H.2.1.2
  dim_le := A.dim_le H H.2.1.1.1
  nonempty := A.nonempty H H.2.1.1.1
  connected := A.connected H H.2.1.1.1
  homotopy_equiv := A.homotopy_equiv H H.2
  source := O.source H H.2
  target := O.target H H.2
  behaviour := A.behaviour H H.2

variable [CompactSpace G] [T2Space G] [FiniteFixedOrbits G]
  (O : HopfOrientationOn (degreeSupport X Y n) X Y n)

/-- The first step of II(4.11)(ii): if `dim X^{>K} < n(K)` and `d ≡ d(f^K)` modulo `|WK|`, there is
a `G`-map `h` with `d(h^K) = d` which agrees with `f` on `X(𝔉)`, for every closed family `𝔉` which
contains all groups larger than `K` but not `K`. -/
theorem exists_degree_eq_of_family (H : degreeSupport X Y n)
    (hdim : fixedAbove H.1 X ⊆ K.skeletonLT (n H)) {𝔉 : Set (Subgroup G)}
    (h𝔉 : IsClosedFamily 𝔉) (hH𝔉 : H.1 ∉ 𝔉) (hH' : ∀ L, H.1 < L → L ∈ 𝔉) (f : GMap G X Y) {d : ℤ}
    (hd : d ≡ O.degree f H [ZMOD Nat.card (NormalizerQuotient H.1)]) :
    ∃ h : GMap G X Y, O.degree h H = d ∧ ∀ x ∈ isotropyIn (X := X) 𝔉, h.1 x = f.1 x := by
  obtain ⟨g, hg, hgf, hgd⟩ := (A.orbit O H).exists_weylMap H.2.2 hdim f hd
  have he := isotropyIn_inter_fixedPoints (X := X) hH𝔉 hH'
  obtain ⟨F, hFc, hFG, hFf, hFg⟩ := exists_glue_fixedPoints_of_compact (T := Unit) h𝔉 hH'
    (K.isSubcomplex_of_isClosedFamily h𝔉).isClosed (isClosed_fixedPoints_of_subgroup H.1)
    (fun p ↦ f.1 p.2) (by fun_prop) (fun g _ x _ ↦ f.2 g x) (g.comp ContinuousMap.snd)
    (fun w _ x ↦ hg w x) fun _ x hx ↦ (congrArg Subtype.val (hgf x (he.le ⟨hx, x.2⟩))).symm
  obtain ⟨h, hh⟩ := A.exists_extension (h𝔉.addClass hH') (fun x ↦ F ((), x))
    (hFc.comp (by fun_prop) fun x hx ↦ ⟨mem_univ _, hx⟩) fun g x hx ↦ hFG g () x hx
  refine ⟨h, ?_, fun x hx ↦ (hh x (.inl hx)).trans (hFf () x hx)⟩
  rw [← hgd]
  refine congrArg (mapDegree _ _) (ContinuousMap.ext fun x ↦ Subtype.ext ?_)
  refine (hh x ((mem_isotropyIn_addClass_iff h𝔉 hH' _).2 (.inr ⟨1, ?_⟩))).trans (hFg () x)
  rw [inv_one, one_smul]
  exact x.2

/-- **Theorem II(4.11)(ii)** for a compact Lie group `G`. Let `K` be in `φ(G, X, Y)` with
`n(K) > 0`. If `dim X^{>K} < n(K)` and `d ≡ d(f^K)` modulo `|WK|`, there is a `G`-map `h` with
`d(h^K) = d` which agrees with `f` on `X^{>K}`. -/
theorem exists_degree_eq (H : degreeSupport X Y n)
    (hdim : fixedAbove H.1 X ⊆ K.skeletonLT (n H)) (f : GMap G X Y) {d : ℤ}
    (hd : d ≡ O.degree f H [ZMOD Nat.card (NormalizerQuotient H.1)]) :
    ∃ h : GMap G X Y, O.degree h H = d ∧ ∀ x ∈ fixedAbove H.1 X, h.1 x = f.1 x := by
  have hHc := (A.orbit O H).isClosed
  obtain ⟨h, h1, h2⟩ := A.exists_degree_eq_of_family O H hdim isClosedFamily_aboveFamily
    (notMem_aboveFamily_of_isClosed hHc) (fun _ ↦ mem_aboveFamily_of_lt) f hd
  exact ⟨h, h1, fun x hx ↦ h2 x ((isotropyIn_aboveFamily_inter hHc).ge hx).1⟩

/-- **Theorem II(4.11)(iii)** for a compact Lie group `G`. Let `K` be in `φ(G, X, Y)` with
`n(K) > 0`. If the restrictions of `f₀` and `f₁` to `X^{>K}` are homotopic as `WK`-maps to `Y^K`,
then `d(f₀^K) ≡ d(f₁^K)` modulo `|WK|`. -/
theorem degree_modEq (H : degreeSupport X Y n) (f₀ f₁ : GMap G X Y)
    (h : I × MulAction.fixedPoints H.1 X → MulAction.fixedPoints H.1 Y)
    (hc : ContinuousOn h (univ ×ˢ ((↑) ⁻¹' fixedAbove H.1 X)))
    (hG : ∀ (w : NormalizerQuotient H.1) t, ∀ x : MulAction.fixedPoints H.1 X,
      (x : X) ∈ fixedAbove H.1 X → h (t, w • x) = w • h (t, x))
    (h0 : ∀ x : MulAction.fixedPoints H.1 X, (x : X) ∈ fixedAbove H.1 X →
      h (0, x) = f₀.fixed H.1 x)
    (h1 : ∀ x : MulAction.fixedPoints H.1 X, (x : X) ∈ fixedAbove H.1 X →
      h (1, x) = f₁.fixed H.1 x) :
    O.degree f₀ H ≡ O.degree f₁ H [ZMOD Nat.card (NormalizerQuotient H.1)] :=
  (A.orbit O H).degree_modEq H.2.2 f₀ f₁ h hc hG h0 h1

/-- **Theorem II(4.11)(iii)** for a `G`-homotopy on `X(𝔉)`, where `𝔉` is a closed family which
contains all groups larger than `K`. -/
theorem degree_modEq_of_isGHomotopyOn (H : degreeSupport X Y n) {f₀ f₁ : GMap G X Y}
    {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉) (hH' : ∀ L, H.1 < L → L ∈ 𝔉) {h : I × X → Y}
    (hh : IsGHomotopyOn f₀ f₁ 𝔉 h) :
    O.degree f₀ H ≡ O.degree f₁ H [ZMOD Nat.card (NormalizerQuotient H.1)] := by
  classical
  have hsub : ∀ x ∈ fixedAbove H.1 X, x ∈ isotropyIn (X := X) 𝔉 := fixedAbove_subset_isotropyIn hH'
  let h' : I × MulAction.fixedPoints H.1 X → MulAction.fixedPoints H.1 Y := fun p ↦
    if hp : (p.2 : X) ∈ isotropyIn (X := X) 𝔉 then
      ⟨h (p.1, p.2), hh.mem_fixedPoints p.1 hp p.2.2⟩ else f₀.fixed H.1 p.2
  have hv (t : I) (x : MulAction.fixedPoints H.1 X) (hx : (x : X) ∈ fixedAbove H.1 X) :
      (h' (t, x) : Y) = h (t, x) := congrArg Subtype.val (dite_eq_left (hsub x hx))
  refine A.degree_modEq O H f₀ f₁ h' ?_ (fun w t x hx ↦ ?_)
    (fun x hx ↦ Subtype.ext ((hv 0 x hx).trans (hh.map_zero x (hsub x hx))))
    fun x hx ↦ Subtype.ext ((hv 1 x hx).trans (hh.map_one x (hsub x hx)))
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    refine (hh.continuousOn.comp (f := fun p : I × MulAction.fixedPoints H.1 X ↦ (p.1, (p.2 : X)))
      (s := univ ×ˢ (Subtype.val ⁻¹' fixedAbove H.1 X)) (by fun_prop)
      fun p hp ↦ ⟨mem_univ _, hsub _ hp.2⟩).congr fun p hp ↦ hv p.1 p.2 hp.2
  · induction w using QuotientGroup.induction_on with | H g =>
    have h1 : ((g : G) • (x : X)) ∈ isotropyIn (X := X) 𝔉 :=
      (mem_isotropyIn_smul_iff h𝔉 (g : G) _).2 (hsub x hx)
    refine Subtype.ext ((congrArg Subtype.val (dite_eq_left h1)).trans ?_)
    exact (hh.map_smul g t x (hsub x hx)).trans (congrArg _ (hv t x hx).symm)

omit [T2Space X] [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] [TopologicalSpace G]
  [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G Y] A in
/-- A `G`-homotopy on `X(𝔉)` is one on `X(𝔉')` if `X(𝔉') ⊆ X(𝔉)`. -/
theorem _root_.TopComb.IsGHomotopyOn.mono {f₀ f₁ : GMap G X Y} {𝔉 𝔉' : Set (Subgroup G)}
    {h : I × X → Y} (hh : IsGHomotopyOn f₀ f₁ 𝔉 h)
    (he : isotropyIn (X := X) 𝔉' ⊆ isotropyIn (X := X) 𝔉) : IsGHomotopyOn f₀ f₁ 𝔉' h :=
  ⟨hh.continuousOn.mono (prod_mono_right he), fun g t x hx ↦ hh.map_smul g t x (he hx),
    fun x hx ↦ hh.map_zero x (he hx), fun x hx ↦ hh.map_one x (he hx)⟩

/-- **The induction for II(4.11)(iv).** Let `X` have finitely many orbit types, and let `𝔉₀ ⊆ 𝔊` be
closed families. Let `f₀`, `f₁` be `G`-maps and `h₀` a `G`-homotopy between their restrictions to
`X(𝔉₀)`. Suppose that `1 + dim X^{>K} < n(K)` and `d(f₀^K) = d(f₁^K)` for all `K` in `φ(G, X, Y)`
which belong to `𝔊`, but not to `𝔉₀`. Then `h₀` extends to a `G`-homotopy on `X(𝔊)`. -/
theorem exists_isGHomotopyOn (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite)
    {𝔉₀ 𝔊 : Set (Subgroup G)} (h𝔉₀ : IsClosedFamily 𝔉₀) (h𝔊 : IsClosedFamily 𝔊) (h𝔉𝔊 : 𝔉₀ ⊆ 𝔊)
    (hdim : ∀ H ∈ weylSupport X Y n, H ∈ 𝔊 → H ∉ 𝔉₀ →
      0 < n H ∧ fixedAbove H X ⊆ K.skeletonLT (n H - 1))
    {f₀ f₁ : GMap G X Y} (hd : ∀ H : degreeSupport X Y n, H.1 ∈ 𝔊 → H.1 ∉ 𝔉₀ →
      O.degree f₀ H = O.degree f₁ H) {h₀ : I × X → Y} (hh₀ : IsGHomotopyOn f₀ f₁ 𝔉₀ h₀) :
    ∃ h, IsGHomotopyOn f₀ f₁ 𝔊 h ∧ ∀ t, ∀ x ∈ isotropyIn (X := X) 𝔉₀, h (t, x) = h₀ (t, x) := by
  let P : Set X → Prop := fun S ↦ ∃ (𝔉 : Set (Subgroup G)) (h : I × X → Y),
    isotropyIn 𝔉 = S ∩ isotropyIn 𝔊 ∧ IsGHomotopyOn f₀ f₁ 𝔉 h ∧
      ∀ t, ∀ x ∈ isotropyIn (X := X) 𝔉₀, h (t, x) = h₀ (t, x)
  suffices hP : P univ by
    obtain ⟨𝔉, h, he, hh, hh'⟩ := hP
    exact ⟨h, hh.mono (by rw [he, univ_inter]), hh'⟩
  refine isotropyIn_induction (fun H ⟨x, hx⟩ ↦ hx ▸ isClosed_stabilizer_of_continuousSMul x) hfin
    h𝔉₀ ⟨𝔉₀, h₀, (inter_eq_left (s := isotropyIn (X := X) 𝔉₀).2 fun _ hx ↦ h𝔉𝔊 hx).symm, hh₀,
      fun _ _ _ ↦ rfl⟩ ?_
  rintro 𝔉 H h𝔉 hsub₀ hi hH hH' ⟨𝔉₁, h, he, hh, hh'⟩
  have hh : IsGHomotopyOn f₀ f₁ (𝔉 ∩ 𝔊) h := hh.mono he.ge
  have h𝔉' : IsClosedFamily (𝔉 ∩ 𝔊) := h𝔉.inter h𝔊
  by_cases hG : H ∈ 𝔊
  swap
  · refine ⟨addClass 𝔉 H ∩ 𝔊, h, rfl, hh.mono ?_, hh'⟩
    rintro x ⟨hx | ⟨g, hg⟩, hx'⟩
    · exact ⟨hx, hx'⟩
    · exact absurd (h𝔊.of_conj (g := g) (show mapConjSubgroup g H ∈ 𝔊 from by
        rwa [show mapConjSubgroup g H = _ from hg])) hG
  have hsub : isotropyIn (X := X) (addClass 𝔉 H ∩ 𝔊) ⊆ isotropyIn (addClass (𝔉 ∩ 𝔊) H) := by
    rintro x ⟨hx | hx, hx'⟩
    · exact .inl ⟨hx, hx'⟩
    · exact .inr hx
  have hH'' : ∀ L, H < L → L ∈ 𝔉 ∩ 𝔊 := fun L hL ↦ ⟨hH' L hL, h𝔊.mono H hG L hL.le⟩
  suffices h' : ∃ h', IsGHomotopyOn f₀ f₁ (addClass (𝔉 ∩ 𝔊) H) h' ∧
      ∀ t, ∀ x ∈ isotropyIn (X := X) (𝔉 ∩ 𝔊), h' (t, x) = h (t, x) by
    obtain ⟨h', h1, h2⟩ := h'
    exact ⟨_, h', rfl, h1.mono hsub, fun t x hx ↦
      (h2 t x ⟨hsub₀ hx, h𝔉𝔊 hx⟩).trans (hh' t x hx)⟩
  have hHc : IsClosed (H : Set G) := by
    obtain ⟨x, hx⟩ := hi
    exact hx ▸ isClosed_stabilizer_of_continuousSMul x
  by_cases hs : H ∈ weylSupport X Y n
  · have h1 := hdim H hs hG fun h ↦ hH (hsub₀ h)
    exact (A.orbit O ⟨H, hs, h1.1⟩).exists_homotopy h1.1 h1.2 h𝔉' (fun h ↦ hH h.1) hH''
      (hd ⟨H, hs, h1.1⟩ hG fun h ↦ hH (hsub₀ h)) hh
  -- in the other cases there are no obstructions
  obtain ⟨q, hq, hY⟩ : ∃ q, MulAction.fixedPoints H X ⊆ fixedAbove H X ∪ K.skeletonLT (q + 1) ∧
      ∀ k < q + 1, ∀ y : MulAction.fixedPoints H Y,
        Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y) := by
    rcases finite_or_infinite (NormalizerQuotient H) with hf | hf
    · refine ⟨n H, A.dim_le H hi, fun k hk y ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
      · exact A.connected H hi k hk' y
      · by_contra hn
        exact hs ⟨⟨hi, y, not_subsingleton_iff_nontrivial.1 hn⟩, hf⟩
    · have h1 := A.dim_lt H hi hf
      have h2 : n H ≠ 0 := fun h0 ↦ by
        obtain ⟨x, hx⟩ := hi
        rw [h0, K.skeletonLT_zero, union_empty] at h1
        exact (h1 (fun l ↦ hx.ge l.2 : x ∈ MulAction.fixedPoints H X)).2 hx
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h2
      refine ⟨m, by rwa [hm] at h1, fun k hk ↦ A.connected H hi k (by omega)⟩
  exact exists_homotopy_addClass_of_isClosed hHc h𝔉' hH'' hq (A.nonempty H hi) hY hh

/-- **Theorem II(4.11)(iv)** for a compact Lie group `G` and a `G`-complex `X` with finitely many
orbit types. Suppose that `1 + dim X^{>K} < n(K)` for all `K` in `φ(G, X, Y)`. Two `G`-maps `X → Y`
are `G`-homotopic if and only if `d(f₀^K) = d(f₁^K)` for all `K` in `φ(G, X, Y)`. -/
theorem isGHomotopic_iff (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite)
    (hdim : ∀ H ∈ weylSupport X Y n, 0 < n H ∧ fixedAbove H X ⊆ K.skeletonLT (n H - 1))
    (f₀ f₁ : GMap G X Y) : IsGHomotopic G f₀.1 f₁.1 ↔ O.degree f₀ = O.degree f₁ := by
  refine ⟨O.degree_eq_of_isGHomotopic, fun hd ↦ ?_⟩
  obtain ⟨h, hh, -⟩ := A.exists_isGHomotopyOn O hfin isClosedFamily_empty isClosedFamily_univ
    (empty_subset _) (fun H hH _ _ ↦ hdim H hH) (fun H _ _ ↦ congrFun hd H)
    (h₀ := fun p ↦ f₀.1 p.2) ⟨by fun_prop, fun g _ x _ ↦ f₀.2 g x, fun _ _ ↦ rfl,
      fun _ h ↦ absurd h (notMem_empty _)⟩
  have hu (x : X) : x ∈ isotropyIn (X := X) (univ : Set (Subgroup G)) := mem_univ _
  exact ⟨⟨h, continuousOn_univ.1 (hh.continuousOn.mono fun p _ ↦ ⟨mem_univ _, hu p.2⟩)⟩,
    fun g t x ↦ hh.map_smul g t x (hu x), fun x ↦ hh.map_zero x (hu x),
    fun x ↦ hh.map_one x (hu x)⟩

/-- **Remark (i) after II(4.11).** If `φ(G, X, Y)` is empty, all `G`-maps `X → Y` are
`G`-homotopic. -/
theorem isGHomotopic_of_weylSupport_eq_empty
    (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite) (he : weylSupport X Y n = ∅)
    (f₀ f₁ : GMap G X Y) : IsGHomotopic G f₀.1 f₁.1 := by
  have h (H : Subgroup G) (hH : H ∈ weylSupport X Y n) : False := by
    rw [he] at hH
    exact hH
  exact (A.isGHomotopic_iff ⟨fun H hH ↦ (h H hH.1).elim, fun H hH ↦ (h H hH.1).elim⟩ hfin
    (fun H hH ↦ (h H hH).elim) f₀ f₁).2 (funext fun H ↦ (h H H.2.1).elim)

end CellHopfAssumptions

end TopComb
