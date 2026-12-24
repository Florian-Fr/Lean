module

public import TopComb.GCW.HopfTheorem.OrbitStep

/-!
# The equivariant Hopf theorem for finite groups

T. tom Dieck, *Transformation Groups*, Theorem II(4.11), for a finite group `G`. Let `X` be a
`G`-complex and `Y` a `G`-space, and let `n(K)` be an integer for each isotropy group `K` of `X`,
such that `X^K` has dimension at most `n(K)` and `Y^K` is nonempty and `(n(K) - 1)`-connected. Let
`φ(G, X, Y)` be the set of the isotropy groups `K` of `X` for which `Y^K` is not `n(K)`-connected.
For these groups we assume `Hⁿ(X^K; ℤ) ≅ ℤ`, `πₙ(Y^K) ≅ ℤ`, `n = n(K) > 0`, and that `Hⁿ(X^K; ℤ)`
and `Hⁿ(Y^K; ℤ)` are isomorphic `WK`-modules. After a choice of generators a `G`-map `f` has
degrees `d(f^K)`.

* `TopComb.isotropyTypes`, `TopComb.hopfSupport`: the sets `Iso(X)` and `φ(G, X, Y)`.
* `TopComb.HopfAssumptions`, `TopComb.HopfOrientation`, `TopComb.HopfOrientation.degree`.
* `TopComb.HopfAssumptions.nonempty_gHomotopySet`: there is a `G`-map `X → Y`.
* `TopComb.HopfAssumptions.exists_extension`: `G`-maps on `X(𝔉)` extend to `X`.
* `TopComb.HopfAssumptions.exists_degree_eq`: if `dim X^{>K} < n(K)`, all integers congruent to
  `d(f^K)` modulo `|WK|` are degrees of `G`-maps which agree with `f` on `X^{>K}`.
* `TopComb.HopfAssumptions.degree_modEq`: `d(f₀^K) ≡ d(f₁^K)` modulo `|WK|` if `f₀` and `f₁` are
  `WK`-homotopic on `X^{>K}`.
* `TopComb.HopfAssumptions.exists_degree_eq_of_family`,
  `TopComb.HopfAssumptions.degree_modEq_of_isGHomotopyOn`,
  `TopComb.HopfAssumptions.exists_isGHomotopyOn`: versions for the subspace `X(𝔉)` of a closed
  family `𝔉`.
* `TopComb.HopfAssumptions.isGHomotopic_iff`: if `1 + dim X^{>K} < n(K)` for all `K ∈ φ(G, X, Y)`,
  two `G`-maps are `G`-homotopic if and only if all their degrees agree.
* `TopComb.HopfAssumptions.isGHomotopic_of_hopfSupport_eq_empty`: if `φ(G, X, Y)` is empty, all
  `G`-maps `X → Y` are `G`-homotopic.

The statements about degrees are proved for `n(K) ≥ 2`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology unitInterval

namespace TopComb

open RelGCWComplex (isotropyIn)

variable {G : Type} [Group G]

variable (G) in
/-- The set `Iso(X)` of the isotropy groups of `X`. -/
def isotropyTypes (X : Type) [MulAction G X] : Set (Subgroup G) :=
  range (MulAction.stabilizer G : X → Subgroup G)

/-- The set `φ(G, X, Y)` of the isotropy groups `K` of `X` with `π_{n(K)}(Y^K) ≠ 0`
(tom Dieck, (4.10)(iii)). For finite `G` the groups `WK` are finite. -/
def hopfSupport (X Y : Type) [MulAction G X] [MulAction G Y] [TopologicalSpace Y]
    (n : Subgroup G → ℕ) : Set (Subgroup G) :=
  {H | H ∈ isotropyTypes G X ∧ ∃ y : MulAction.fixedPoints H Y,
    Nontrivial (HomotopyGroup (Fin (n H)) (MulAction.fixedPoints H Y) y)}

variable {X Y : Type} [MulAction G X] [MulAction G Y] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X] [ContinuousSMul G Y]

/-- **The assumptions II(4.10)** on a `G`-complex `X`, a `G`-space `Y` and the integers `n(K)`, for
finite `G`. The space `X^K` is only required to have dimension at most `n(K)`. The last three
conditions concern the groups `K` in `φ(G, X, Y)` with `n(K) > 0`; for `n(K) = 0` only
`Y^K ≠ ∅` is needed. -/
structure HopfAssumptions (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) (Y : Type) [MulAction G Y]
    [TopologicalSpace Y] [ContinuousSMul G Y] (n : Subgroup G → ℕ) : Prop where
  dim_le : ∀ H ∈ isotropyTypes G X, MulAction.fixedPoints H X ⊆ K.skeletonLT (n H + 1)
  nonempty : ∀ H ∈ isotropyTypes G X, Nonempty (MulAction.fixedPoints H Y)
  connected : ∀ H ∈ isotropyTypes G X, ∀ k < n H, ∀ y : MulAction.fixedPoints H Y,
    Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y)
  cohomology : ∀ H ∈ hopfSupport X Y n, 0 < n H →
    Nonempty (CohomologyOrientation (MulAction.fixedPoints H X) (n H))
  homotopy_equiv : ∀ H ∈ hopfSupport X Y n, ∀ m, n H = m + 1 → ∀ y : MulAction.fixedPoints H Y,
    Nonempty (HomotopyGroup (Fin (m + 1)) (MulAction.fixedPoints H Y) y ≃* Multiplicative ℤ)
  behaviour : ∀ H ∈ hopfSupport X Y n, 0 < n H →
    ∃ φ : integralCohomology (MulAction.fixedPoints H Y) (n H) ≃ₗ[ℤ]
      integralCohomology (MulAction.fixedPoints H X) (n H),
    ∀ (w : NormalizerQuotient H) v,
      φ (integralPullback (translation (MulAction.fixedPoints H Y) w) (n H) v) =
        integralPullback (translation (MulAction.fixedPoints H X) w) (n H) (φ v)

/-- **Orientations** of `X` and `Y` (tom Dieck, p. 126): generators `z(K, X)` of `Hⁿ(X^K; ℤ)` and
`z(K, Y)` of `Hⁿ(Y^K; ℤ)` for all `K` in `φ(G, X, Y)` with `n = n(K) > 0`. -/
structure HopfOrientation (G X Y : Type) [Group G] [MulAction G X] [MulAction G Y]
    [TopologicalSpace X] [TopologicalSpace Y] (n : Subgroup G → ℕ) where
  /-- The generator `z(K, X)`. -/
  source : ∀ H ∈ hopfSupport X Y n, 0 < n H →
    CohomologyOrientation (MulAction.fixedPoints H X) (n H)
  /-- The generator `z(K, Y)`. -/
  target : ∀ H ∈ hopfSupport X Y n, 0 < n H →
    CohomologyOrientation (MulAction.fixedPoints H Y) (n H)

variable {n : Subgroup G → ℕ} {H : Subgroup G}

/-- The degree `d(f^K)` of a `G`-map `f`, for `K` in `φ(G, X, Y)` with `n(K) > 0`. -/
def HopfOrientation.degree (O : HopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n)
    (h0 : 0 < n H) (f : GMap G X Y) : ℤ :=
  mapDegree (O.source H hH h0) (O.target H hH h0) (f.fixed H)

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- `(f^K)^* z(K, Y) = d(f^K) z(K, X)`. -/
theorem HopfOrientation.degree_spec (O : HopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n)
    (h0 : 0 < n H) (f : GMap G X Y) :
    integralPullback (f.fixed H) (n H) (O.target H hH h0).generator =
      O.degree hH h0 f • (O.source H hH h0).generator :=
  mapDegree_spec _ _ _

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- `G`-homotopic maps have the same degrees. -/
theorem HopfOrientation.degree_eq_of_isGHomotopic (O : HopfOrientation G X Y n)
    (hH : H ∈ hopfSupport X Y n) (h0 : 0 < n H) {f₀ f₁ : GMap G X Y}
    (h : IsGHomotopic G f₀.1 f₁.1) : O.degree hH h0 f₀ = O.degree hH h0 f₁ := by
  obtain ⟨F, hG, hF0, hF1⟩ := h
  refine mapDegree_eq_of_homotopic _ _ ⟨?_⟩
  exact
    { toFun := fun p ↦ ⟨F (p.1, p.2), fun l ↦
        (hG l p.1 p.2).symm.trans (congrArg (fun x ↦ F (p.1, x)) (p.2.2 l))⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ Subtype.ext (hF0 x)
      map_one_left := fun x ↦ Subtype.ext (hF1 x) }

namespace HopfAssumptions

variable {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} (A : HopfAssumptions K Y n)

include A

/-- The assumption (4.10)(iii) on `Y` implies `Hⁿ(Y^K; ℤ) ≅ ℤ`, for `n = n(K) ≥ 2`. -/
theorem nonempty_target (hH : H ∈ hopfSupport X Y n) (h2 : 2 ≤ n H) :
    Nonempty (CohomologyOrientation (MulAction.fixedPoints H Y) (n H)) := by
  obtain ⟨y⟩ := A.nonempty H hH.1
  have hc := A.connected H hH.1
  have he := A.homotopy_equiv H hH
  generalize n H = q at h2 hc he ⊢
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  obtain ⟨i⟩ := he (m + 1) rfl y
  exact nonempty_cohomologyOrientation (fun k hk ↦ hc k hk y) i

/-- The hypotheses for one subgroup in `φ(G, X, Y)`, with the chosen orientations. -/
def orbit (O : HopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n) (h0 : 0 < n H) :
    HopfOrbit K Y H (n H) where
  dim_le := A.dim_le H hH.1
  nonempty := A.nonempty H hH.1
  connected := A.connected H hH.1
  homotopy_equiv := A.homotopy_equiv H hH
  source := O.source H hH h0
  target := O.target H hH h0
  behaviour := A.behaviour H hH h0

variable [Finite G] [T2Space X]

omit [Finite G] [T2Space X] in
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
    refine h1.2 (.inr (K.skeletonLT_mono (by omega) (A.dim_le _ (hiso m j) fun l ↦ ?_)))
    exact (hA.rel.stabilizer_charMap_center m j).ge l.2
  obtain ⟨L, hLc, hLG, hL⟩ := hA.rel.exists_extend_of_connected
    (fun m j ↦ A.nonempty _ (hiso m j))
    (fun m j k hk ↦ A.connected _ (hiso m j) k (hk.trans_le (hm m j))) κ hκ hκG
  exact ⟨⟨⟨L, continuousOn_univ.1 hLc⟩, fun g x ↦ hLG g x (mem_univ x)⟩, hL⟩

omit [Finite G] [T2Space X] in
/-- **Theorem II(4.11)(i).** The set `[X, Y]_G` is not empty. -/
theorem nonempty_gHomotopySet : Nonempty (GHomotopySet G X Y) := by
  have h𝔉 : IsClosedFamily (∅ : Set (Subgroup G)) :=
    ⟨fun _ h ↦ absurd h (notMem_empty _), fun _ h ↦ absurd h (notMem_empty _)⟩
  obtain ⟨f, -⟩ := A.exists_extension h𝔉 (fun x ↦ (A.nonempty _ ⟨x, rfl⟩).some)
    (fun _ h ↦ absurd h (notMem_empty _)) fun _ _ h ↦ absurd h (notMem_empty _)
  exact ⟨Quotient.mk _ f⟩

/-- The first step of II(4.11)(ii), for finite `G` and `n(K) ≥ 2`: if `dim X^{>K} < n(K)` and
`d ≡ d(f^K)` modulo `|WK|`, there is a `G`-map `h` with `d(h^K) = d` which agrees with `f` on
`X(𝔉)`, for every closed family `𝔉` which contains all groups larger than `K` but not `K`. -/
theorem exists_degree_eq_of_family (O : HopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n)
    (h2 : 2 ≤ n H) (hdim : fixedAbove H X ⊆ K.skeletonLT (n H)) {𝔉 : Set (Subgroup G)}
    (h𝔉 : IsClosedFamily 𝔉) (hH𝔉 : H ∉ 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉) (f : GMap G X Y) {d : ℤ}
    (hd : d ≡ O.degree hH (by omega) f [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ h : GMap G X Y, O.degree hH (by omega) h = d ∧
      ∀ x ∈ isotropyIn (X := X) 𝔉, h.1 x = f.1 x := by
  obtain ⟨g, hg, hgf, hgd⟩ := (A.orbit O hH (by omega)).exists_weylMap h2 hdim f hd
  have he := isotropyIn_inter_fixedPoints (X := X) hH𝔉 hH'
  obtain ⟨F, hFc, hFG, hFf, hFg⟩ := exists_glue_fixedPoints (T := Unit) h𝔉 hH'
    (K.isSubcomplex_of_isClosedFamily h𝔉).isClosed (isClosed_fixedPoints_of_subgroup H)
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

/-- **Theorem II(4.11)(ii)** for finite `G` and `n(K) ≥ 2`. If `dim X^{>K} < n(K)` and
`d ≡ d(f^K)` modulo `|WK|`, there is a `G`-map `h` with `d(h^K) = d` which agrees with `f` on
`X^{>K}`. -/
theorem exists_degree_eq (O : HopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n)
    (h2 : 2 ≤ n H) (hdim : fixedAbove H X ⊆ K.skeletonLT (n H)) (f : GMap G X Y) {d : ℤ}
    (hd : d ≡ O.degree hH (by omega) f [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ h : GMap G X Y, O.degree hH (by omega) h = d ∧ ∀ x ∈ fixedAbove H X, h.1 x = f.1 x := by
  have hH' : ∀ L, H < L → L ∈ aboveFamily H := fun _ ↦ mem_aboveFamily_of_lt
  obtain ⟨h, h1, h2⟩ := A.exists_degree_eq_of_family O hH h2 hdim isClosedFamily_aboveFamily
    notMem_aboveFamily hH' f hd
  exact ⟨h, h1, fun x hx ↦ h2 x ((isotropyIn_inter_fixedPoints notMem_aboveFamily hH').ge hx).1⟩

/-- **Theorem II(4.11)(iii)** for finite `G` and `n(K) ≥ 2`. If the restrictions of `f₀` and `f₁` to
`X^{>K}` are homotopic as `WK`-maps to `Y^K`, then `d(f₀^K) ≡ d(f₁^K)` modulo `|WK|`. -/
theorem degree_modEq (O : HopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n)
    (h2 : 2 ≤ n H) (f₀ f₁ : GMap G X Y)
    (h : I × MulAction.fixedPoints H X → MulAction.fixedPoints H Y)
    (hc : ContinuousOn h (univ ×ˢ ((↑) ⁻¹' fixedAbove H X)))
    (hG : ∀ (w : NormalizerQuotient H) t, ∀ x : MulAction.fixedPoints H X,
      (x : X) ∈ fixedAbove H X → h (t, w • x) = w • h (t, x))
    (h0 : ∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (0, x) = f₀.fixed H x)
    (h1 : ∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (1, x) = f₁.fixed H x) :
    O.degree hH (by omega) f₀ ≡ O.degree hH (by omega) f₁
      [ZMOD Nat.card (NormalizerQuotient H)] :=
  (A.orbit O hH (by omega)).degree_modEq h2 f₀ f₁ h hc hG h0 h1

/-- **Theorem II(4.11)(iii)** for a `G`-homotopy on `X(𝔉)`, where `𝔉` is a closed family which
contains all groups larger than `K`. -/
theorem degree_modEq_of_isGHomotopyOn (O : HopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n)
    (h2 : 2 ≤ n H) {f₀ f₁ : GMap G X Y} {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉)
    (hH' : ∀ L, H < L → L ∈ 𝔉) {h : I × X → Y} (hh : IsGHomotopyOn f₀ f₁ 𝔉 h) :
    O.degree hH (by omega) f₀ ≡ O.degree hH (by omega) f₁
      [ZMOD Nat.card (NormalizerQuotient H)] := by
  classical
  have hsub (x : X) (hx : x ∈ fixedAbove H X) : x ∈ isotropyIn (X := X) 𝔉 :=
    hH' _ (lt_of_le_of_ne (fun l hl ↦ hx.1 ⟨l, hl⟩) (Ne.symm hx.2))
  let h' : I × MulAction.fixedPoints H X → MulAction.fixedPoints H Y := fun p ↦
    if hp : (p.2 : X) ∈ isotropyIn (X := X) 𝔉 then
      ⟨h (p.1, p.2), hh.mem_fixedPoints p.1 hp p.2.2⟩ else f₀.fixed H p.2
  have hv (t : I) (x : MulAction.fixedPoints H X) (hx : (x : X) ∈ fixedAbove H X) :
      (h' (t, x) : Y) = h (t, x) := congrArg Subtype.val (dite_eq_left (hsub x hx))
  refine A.degree_modEq O hH h2 f₀ f₁ h' ?_ (fun w t x hx ↦ ?_)
    (fun x hx ↦ Subtype.ext ((hv 0 x hx).trans (hh.map_zero x (hsub x hx))))
    fun x hx ↦ Subtype.ext ((hv 1 x hx).trans (hh.map_one x (hsub x hx)))
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    refine (hh.continuousOn.comp (f := fun p : I × MulAction.fixedPoints H X ↦ (p.1, (p.2 : X)))
      (s := univ ×ˢ (Subtype.val ⁻¹' fixedAbove H X)) (by fun_prop)
      fun p hp ↦ ⟨mem_univ _, hsub _ hp.2⟩).congr fun p hp ↦ hv p.1 p.2 hp.2
  · induction w using QuotientGroup.induction_on with | H g =>
    have h1 : ((g : G) • (x : X)) ∈ isotropyIn (X := X) 𝔉 :=
      (mem_isotropyIn_smul_iff h𝔉 (g : G) _).2 (hsub x hx)
    refine Subtype.ext ((congrArg Subtype.val (dite_eq_left h1)).trans ?_)
    exact (hh.map_smul g t x (hsub x hx)).trans (congrArg _ (hv t x hx).symm)

/-- **The induction for II(4.11)(iv).** Suppose that `n(K) ≠ 1` and `1 + dim X^{>K} < n(K)` for all
`K` in `φ(G, X, Y)`. If `d(f₀^K) = d(f₁^K)` for all `K` in `φ(G, X, Y)` which belong to the closed
family `𝔊`, then `f₀` and `f₁` are `G`-homotopic on `X(𝔊)`. -/
theorem exists_isGHomotopyOn (O : HopfOrientation G X Y n)
    (hdim : ∀ H ∈ hopfSupport X Y n, 0 < n H ∧ fixedAbove H X ⊆ K.skeletonLT (n H - 1))
    (hone : ∀ H ∈ hopfSupport X Y n, n H ≠ 1) (f₀ f₁ : GMap G X Y) {𝔊 : Set (Subgroup G)}
    (h𝔊 : IsClosedFamily 𝔊) (hd : ∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n), H ∈ 𝔊 →
      O.degree hH (hdim H hH).1 f₀ = O.degree hH (hdim H hH).1 f₁) :
    ∃ h, IsGHomotopyOn f₀ f₁ 𝔊 h := by
  have h𝔉₀ : IsClosedFamily (∅ : Set (Subgroup G)) :=
    ⟨fun _ h ↦ absurd h (notMem_empty _), fun _ h ↦ absurd h (notMem_empty _)⟩
  -- a homotopy on `X(𝔉)` is one on `X(𝔉')` if `X(𝔉') ⊆ X(𝔉)`
  have hmono {𝔉 𝔉' : Set (Subgroup G)} {h : I × X → Y} (hh : IsGHomotopyOn f₀ f₁ 𝔉 h)
      (he : isotropyIn (X := X) 𝔉' ⊆ isotropyIn (X := X) 𝔉) : IsGHomotopyOn f₀ f₁ 𝔉' h :=
    ⟨hh.continuousOn.mono (prod_mono_right he), fun g t x hx ↦ hh.map_smul g t x (he hx),
      fun x hx ↦ hh.map_zero x (he hx), fun x hx ↦ hh.map_one x (he hx)⟩
  obtain ⟨h, hh⟩ := h𝔉₀.induction (P := fun 𝔉 ↦ ∃ h, IsGHomotopyOn f₀ f₁ (𝔉 ∩ 𝔊) h)
    ⟨fun p ↦ f₀.1 p.2, by fun_prop, fun _ _ _ h ↦ absurd h.1 (notMem_empty _),
      fun _ h ↦ absurd h.1 (notMem_empty _), fun _ h ↦ absurd h.1 (notMem_empty _)⟩ (by
    rintro 𝔉 H h𝔉 hH hH' - ⟨h, hh⟩
    have h𝔉' : IsClosedFamily (𝔉 ∩ 𝔊) :=
      ⟨fun L hL g ↦ ⟨h𝔉.conj L hL.1 g, h𝔊.conj L hL.2 g⟩,
        fun L hL L' hLL ↦ ⟨h𝔉.mono L hL.1 L' hLL, h𝔊.mono L hL.2 L' hLL⟩⟩
    by_cases hG : H ∈ 𝔊
    swap
    · refine ⟨h, hmono hh ?_⟩
      rintro x ⟨hx | ⟨g, hg⟩, hx'⟩
      · exact ⟨hx, hx'⟩
      · exact absurd (h𝔊.of_conj (g := g) (show mapConjSubgroup g H ∈ 𝔊 from by
          rwa [show mapConjSubgroup g H = _ from hg])) hG
    have hsub : isotropyIn (X := X) (addClass 𝔉 H ∩ 𝔊) ⊆ isotropyIn (addClass (𝔉 ∩ 𝔊) H) := by
      rintro x ⟨hx | hx, hx'⟩
      · exact .inl ⟨hx, hx'⟩
      · exact .inr hx
    have hH'' : ∀ L, H < L → L ∈ 𝔉 ∩ 𝔊 := fun L hL ↦ ⟨hH' L hL, h𝔊.mono H hG L hL.le⟩
    suffices h : ∃ h', IsGHomotopyOn f₀ f₁ (addClass (𝔉 ∩ 𝔊) H) h' from
      h.imp fun h' hh' ↦ hmono hh' hsub
    by_cases hi : H ∈ isotropyTypes G X
    · by_cases hs : H ∈ hopfSupport X Y n
      · have := hdim H hs
        have := hone H hs
        exact (A.orbit O hs (by omega)).exists_homotopy (by omega) (hdim H hs).2 h𝔉'
          (fun h ↦ hH h.1) hH'' (hd H hs hG) hh
      · refine exists_homotopy_addClass_of_connected h𝔉' hH'' (A.dim_le H hi) (A.nonempty H hi)
          (fun k hk y ↦ ?_) hh
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
        · exact A.connected H hi k hk' y
        · by_contra hn
          exact hs ⟨hi, y, not_subsingleton_iff_nontrivial.1 hn⟩
    · refine ⟨h, hmono hh fun x hx ↦ ?_⟩
      by_contra hx'
      obtain ⟨g, hg⟩ := ((mem_isotropyIn_addClass_iff h𝔉' hH'' x).1 hx).resolve_left hx'
      exact hi ⟨_, stabilizer_eq_of_notMem hH'' hg
        fun h ↦ hx' ((mem_isotropyIn_smul_iff h𝔉' _ _).1 h)⟩)
  exact ⟨h, hmono hh fun x hx ↦ ⟨mem_univ _, hx⟩⟩

/-- **Theorem II(4.11)(iv)** for finite `G`, if no `K` in `φ(G, X, Y)` has `n(K) = 1`. Suppose that
`1 + dim X^{>K} < n(K)` for all `K` in `φ(G, X, Y)`. Two `G`-maps `X → Y` are `G`-homotopic if and
only if `d(f₀^K) = d(f₁^K)` for all `K` in `φ(G, X, Y)`. -/
theorem isGHomotopic_iff (O : HopfOrientation G X Y n)
    (hdim : ∀ H ∈ hopfSupport X Y n, 0 < n H ∧ fixedAbove H X ⊆ K.skeletonLT (n H - 1))
    (hone : ∀ H ∈ hopfSupport X Y n, n H ≠ 1) (f₀ f₁ : GMap G X Y) :
    IsGHomotopic G f₀.1 f₁.1 ↔ ∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n),
      O.degree hH (hdim H hH).1 f₀ = O.degree hH (hdim H hH).1 f₁ := by
  refine ⟨fun h H hH ↦ O.degree_eq_of_isGHomotopic hH _ h, fun hd ↦ ?_⟩
  obtain ⟨h, hh⟩ := A.exists_isGHomotopyOn O hdim hone f₀ f₁ (𝔊 := univ)
    ⟨fun _ _ _ ↦ mem_univ _, fun _ _ _ _ ↦ mem_univ _⟩ fun H hH _ ↦ hd H hH
  have hu (x : X) : x ∈ isotropyIn (X := X) (univ : Set (Subgroup G)) := mem_univ _
  exact ⟨⟨h, continuousOn_univ.1 (hh.continuousOn.mono fun p _ ↦ ⟨mem_univ _, hu p.2⟩)⟩,
    fun g t x ↦ hh.map_smul g t x (hu x), fun x ↦ hh.map_zero x (hu x),
    fun x ↦ hh.map_one x (hu x)⟩

/-- **Remark (i) after II(4.11).** If `φ(G, X, Y)` is empty, all `G`-maps `X → Y` are
`G`-homotopic. -/
theorem isGHomotopic_of_hopfSupport_eq_empty (he : hopfSupport X Y n = ∅) (f₀ f₁ : GMap G X Y) :
    IsGHomotopic G f₀.1 f₁.1 := by
  have h (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) : False := by
    rw [he] at hH
    exact hH
  exact (A.isGHomotopic_iff ⟨fun H hH ↦ (h H hH).elim, fun H hH ↦ (h H hH).elim⟩
    (fun H hH ↦ (h H hH).elim) (fun H hH ↦ (h H hH).elim) f₀ f₁).2 fun H hH ↦ (h H hH).elim

end HopfAssumptions

end TopComb
