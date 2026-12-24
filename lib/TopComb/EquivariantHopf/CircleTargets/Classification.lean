module

public import TopComb.EquivariantHopf.CircleTargets.FreePair
public import TopComb.GCW.HopfTheorem.Classification
public import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# The equivariant Hopf theorem without the condition `n(K) ≠ 1`

T. tom Dieck, *Transformation Groups*, Theorem II(4.11), pp. 126–127, for a finite group `G`. The
assumptions are those of `TopComb.HopfAssumptions`. The statements (ii), (iii) and (iv) about the
degrees `d(f^K)`, `K` in `φ(G, X, Y)`, are proved in `TopComb.GCW.HopfTheorem.Classification` for
`n(K) ≥ 2`. Here they are proved for all `n(K) ≥ 1`.

If `n(K) = 1`, then `X^K` is a graph with `H¹(X^K; ℤ) ≅ ℤ`, and `Y^K` is path connected with
infinite cyclic fundamental group. Neither space needs to be homotopy equivalent to a circle. In
(iv) the condition `1 + dim X^{>K} < n(K)` says for `n(K) = 1` that `X^{>K}` is empty.

* `TopComb.HopfAssumptions.nonempty_target_of_pos`: `Hⁿ(Y^K; ℤ) ≅ ℤ`.
* `TopComb.HopfAssumptions.exists_degree_eq_of_pos` (ii), `degree_modEq_of_pos` (iii),
  `isGHomotopic_iff_of_pos` (iv), and versions for closed families of subgroups.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology unitInterval

namespace TopComb

open RelGCWComplex (isotropyIn)

section Orbit

variable {G : Type} [Group G] {X Y : Type} [MulAction G X] [MulAction G Y]
  [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace G] [DiscreteTopology G] [Finite G] [T2Space X] [ContinuousSMul G X]
  [ContinuousSMul G Y] {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {H : Subgroup G} {q : ℕ}

namespace HopfOrbit

variable {m : ℕ}

/-- The hypotheses for the relative `WH`-complex `(X^H, A^H)`, for a subcomplex `A = X(𝔉)` which
contains the points of `X^H` with isotropy group larger than `H`. -/
def cyclicPair (P : HopfOrbit K Y H (m + 1)) {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉)
    (hH' : ∀ L, H < L → L ∈ 𝔉) :
    CyclicPair ((K.isSubcomplex_of_isClosedFamily h𝔉).weylRel H) (MulAction.fixedPoints H Y) m where
  dim_le := (K.isSubcomplex_of_isClosedFamily h𝔉).univ_subset_weylRel H P.dim_le
  free u hu := weyl_stabilizer_eq_bot hH' u hu
  nonempty := P.nonempty
  cyclic := have := P.nonempty
    .of_homotopy P.connected (P.homotopy_equiv m rfl)
  source := P.source
  target := P.target
  sign_eq := by
    obtain ⟨φ, hφ⟩ := P.behaviour
    exact orientationSign_eq_of_equivariant P.source P.target φ hφ

/-- **Theorem II(4.11)(iii) for one subgroup.** -/
theorem degree_modEq_of_pos (P : HopfOrbit K Y H q) (hq : 0 < q) (f₀ f₁ : GMap G X Y)
    (h : I × MulAction.fixedPoints H X → MulAction.fixedPoints H Y)
    (hc : ContinuousOn h (univ ×ˢ ((↑) ⁻¹' fixedAbove H X)))
    (hG : ∀ (w : NormalizerQuotient H) t, ∀ x : MulAction.fixedPoints H X,
      (x : X) ∈ fixedAbove H X → h (t, w • x) = w • h (t, x))
    (h0 : ∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (0, x) = f₀.fixed H x)
    (h1 : ∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (1, x) = f₁.fixed H x) :
    P.degree f₀ ≡ P.degree f₁ [ZMOD Nat.card (NormalizerQuotient H)] := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  let := Fintype.ofFinite (NormalizerQuotient H)
  have hB : ((↑) ⁻¹' isotropyIn (X := X) (aboveFamily H) : Set (MulAction.fixedPoints H X)) =
      (↑) ⁻¹' fixedAbove H X := by
    rw [← isotropyIn_inter_fixedPoints notMem_aboveFamily fun _ ↦ mem_aboveFamily_of_lt]
    ext x
    exact ⟨fun h ↦ ⟨h, x.2⟩, fun h ↦ h.1⟩
  have hB' (x : MulAction.fixedPoints H X)
      (hx : x ∈ ((↑) ⁻¹' isotropyIn (X := X) (aboveFamily H) : Set _)) :
      (x : X) ∈ fixedAbove H X := hB.le hx
  rw [Nat.card_eq_fintype_card]
  exact (P.cyclicPair isClosedFamily_aboveFamily fun _ ↦ mem_aboveFamily_of_lt).degree_modEq
    (fixedPointsMap_smul f₀.1 f₀.2 H) (fixedPointsMap_smul f₁.1 f₁.2 H) h (by rwa [hB])
    (fun w t x hx ↦ hG w t x (hB' x hx)) (fun x hx ↦ h0 x (hB' x hx)) fun x hx ↦ h1 x (hB' x hx)

/-- **Theorem II(4.11)(ii) for one subgroup**, on `X^H`: if `X^{>H}` has dimension less than `q`,
every integer congruent to `d(f^H)` modulo `|WH|` is the degree of a `WH`-map `X^H → Y^H` which
agrees with `f^H` on `X^{>H}`. -/
theorem exists_weylMap_of_pos (P : HopfOrbit K Y H q) (hq : 0 < q)
    (hdim : fixedAbove H X ⊆ K.skeletonLT q) (f : GMap G X Y) {d : ℤ}
    (hd : d ≡ P.degree f [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ g : C(MulAction.fixedPoints H X, MulAction.fixedPoints H Y),
      (∀ (w : NormalizerQuotient H) x, g (w • x) = w • g x) ∧
      (∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → g x = f.fixed H x) ∧
      mapDegree P.source P.target g = d := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  let := Fintype.ofFinite (NormalizerQuotient H)
  have hA := K.isSubcomplex_of_isClosedFamily (isClosedFamily_aboveFamily (H := H))
  have he : isotropyIn (X := X) (aboveFamily H) ∩ MulAction.fixedPoints H X = fixedAbove H X :=
    isotropyIn_inter_fixedPoints notMem_aboveFamily fun _ ↦ mem_aboveFamily_of_lt
  rw [Nat.card_eq_fintype_card] at hd
  obtain ⟨g, hg, hgf, hgd⟩ := (P.cyclicPair isClosedFamily_aboveFamily fun _ ↦
    mem_aboveFamily_of_lt).exists_degree_eq
      (hA.isZero_integralCohomology H (he.le.trans hdim) le_rfl (by omega))
      (fixedPointsMap_smul f.1 f.2 H) hd
  exact ⟨g, hg, fun x hx ↦ hgf x (he.ge hx).1, hgd⟩

end HopfOrbit

variable {𝔉 : Set (Subgroup G)} {f₀ f₁ : GMap G X Y}

/-- **The step of II(4.11)(iv)** for a subgroup in `φ(G, X, Y)`. If `1 + dim X^{>H} < q` and
`d(f₀^H) = d(f₁^H)`, a `G`-homotopy on `X(𝔉)` extends to one on `X(𝔉 ∪ (H))`. -/
theorem HopfOrbit.exists_homotopy_of_pos (P : HopfOrbit K Y H q) (hq : 0 < q)
    (hdim : fixedAbove H X ⊆ K.skeletonLT (q - 1)) (h𝔉 : IsClosedFamily 𝔉) (hH : H ∉ 𝔉)
    (hH' : ∀ L, H < L → L ∈ 𝔉) (hd : P.degree f₀ = P.degree f₁) {h : I × X → Y}
    (hh : IsGHomotopyOn f₀ f₁ 𝔉 h) : ∃ h', IsGHomotopyOn f₀ f₁ (addClass 𝔉 H) h' := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hA := K.isSubcomplex_of_isClosedFamily h𝔉
  refine hh.exists_addClass hA h𝔉 hH' fun h' hc hG h0 h1 ↦ ?_
  have hB : isotropyIn (X := X) 𝔉 ∩ MulAction.fixedPoints H X ⊆ K.skeletonLT m :=
    (isotropyIn_inter_fixedPoints hH hH').le.trans hdim
  have hz : IsZero (integralCohomology
      ((↑) ⁻¹' isotropyIn (X := X) 𝔉 : Set (MulAction.fixedPoints H X)) m) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : IsEmpty ((↑) ⁻¹' isotropyIn (X := X) 𝔉 : Set (MulAction.fixedPoints H X)) :=
        ⟨fun x ↦ by
          have h1 := hB ⟨x.2, x.1.2⟩
          rw [K.skeletonLT_zero] at h1
          exact h1⟩
      exact isZero_singularCohomology_of_isEmpty Fundamental.Z ℤ Fundamental.Z (TopCat.of _) 0
    · exact hA.isZero_integralCohomology H hB le_rfl hm
  refine (P.cyclicPair h𝔉 hH').exists_homotopy hz
    (fixedPointsMap_smul f₀.1 f₀.2 H) (fixedPointsMap_smul f₁.1 f₁.2 H) hd h' hc hG h0 h1

end Orbit

variable {G : Type} [Group G] {X Y : Type} [MulAction G X] [MulAction G Y] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X]
  [ContinuousSMul G Y] {n : Subgroup G → ℕ} {H : Subgroup G}

namespace HopfAssumptions

variable {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} (A : HopfAssumptions K Y n)

include A

/-- The assumption (4.10)(iii) on `Y` implies `Hⁿ(Y^K; ℤ) ≅ ℤ`, for `n = n(K) ≥ 1`. -/
theorem nonempty_target_of_pos (hH : H ∈ hopfSupport X Y n) (hp : 0 < n H) :
    Nonempty (CohomologyOrientation (MulAction.fixedPoints H Y) (n H)) := by
  have := A.nonempty H hH.1
  have hc := A.connected H hH.1
  have he := A.homotopy_equiv H hH
  generalize n H = q at hp hc he ⊢
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  exact (CyclicTarget.of_homotopy hc (he m rfl)).nonempty_cohomologyOrientation

/-- Orientations exist: for all `K` in `φ(G, X, Y)` with `n = n(K) ≥ 1` the groups `Hⁿ(X^K; ℤ)` and
`Hⁿ(Y^K; ℤ)` are infinite cyclic. -/
theorem nonempty_hopfOrientation : Nonempty (HopfOrientation G X Y n) :=
  ⟨⟨fun H hH h0 ↦ (A.cohomology H hH h0).some, fun _ hH h0 ↦ (A.nonempty_target_of_pos hH h0).some⟩⟩

variable [Finite G] [T2Space X]

/-- The first step of II(4.11)(ii), for finite `G` and `n(K) ≥ 1`: if `dim X^{>K} < n(K)` and
`d ≡ d(f^K)` modulo `|WK|`, there is a `G`-map `h` with `d(h^K) = d` which agrees with `f` on
`X(𝔉)`, for every closed family `𝔉` which contains all groups larger than `K` but not `K`. -/
theorem exists_degree_eq_of_family_of_pos (O : HopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n)
    (hp : 0 < n H) (hdim : fixedAbove H X ⊆ K.skeletonLT (n H)) {𝔉 : Set (Subgroup G)}
    (h𝔉 : IsClosedFamily 𝔉) (hH𝔉 : H ∉ 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉) (f : GMap G X Y) {d : ℤ}
    (hd : d ≡ O.degree hH hp f [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ h : GMap G X Y, O.degree hH hp h = d ∧
      ∀ x ∈ isotropyIn (X := X) 𝔉, h.1 x = f.1 x := by
  obtain ⟨g, hg, hgf, hgd⟩ := (A.orbit O hH hp).exists_weylMap_of_pos hp hdim f hd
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

/-- **Theorem II(4.11)(ii)** for finite `G` and `n(K) ≥ 1`. If `dim X^{>K} < n(K)` and
`d ≡ d(f^K)` modulo `|WK|`, there is a `G`-map `h` with `d(h^K) = d` which agrees with `f` on
`X^{>K}`. -/
theorem exists_degree_eq_of_pos (O : HopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n)
    (hp : 0 < n H) (hdim : fixedAbove H X ⊆ K.skeletonLT (n H)) (f : GMap G X Y) {d : ℤ}
    (hd : d ≡ O.degree hH hp f [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ h : GMap G X Y, O.degree hH hp h = d ∧ ∀ x ∈ fixedAbove H X, h.1 x = f.1 x := by
  have hH' : ∀ L, H < L → L ∈ aboveFamily H := fun _ ↦ mem_aboveFamily_of_lt
  obtain ⟨h, h1, h2⟩ := A.exists_degree_eq_of_family_of_pos O hH hp hdim isClosedFamily_aboveFamily
    notMem_aboveFamily hH' f hd
  exact ⟨h, h1, fun x hx ↦ h2 x ((isotropyIn_inter_fixedPoints notMem_aboveFamily hH').ge hx).1⟩

/-- **Theorem II(4.11)(iii)** for finite `G` and `n(K) ≥ 1`. If the restrictions of `f₀` and `f₁` to
`X^{>K}` are homotopic as `WK`-maps to `Y^K`, then `d(f₀^K) ≡ d(f₁^K)` modulo `|WK|`. -/
theorem degree_modEq_of_pos (O : HopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n)
    (hp : 0 < n H) (f₀ f₁ : GMap G X Y)
    (h : I × MulAction.fixedPoints H X → MulAction.fixedPoints H Y)
    (hc : ContinuousOn h (univ ×ˢ ((↑) ⁻¹' fixedAbove H X)))
    (hG : ∀ (w : NormalizerQuotient H) t, ∀ x : MulAction.fixedPoints H X,
      (x : X) ∈ fixedAbove H X → h (t, w • x) = w • h (t, x))
    (h0 : ∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (0, x) = f₀.fixed H x)
    (h1 : ∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (1, x) = f₁.fixed H x) :
    O.degree hH hp f₀ ≡ O.degree hH hp f₁
      [ZMOD Nat.card (NormalizerQuotient H)] :=
  (A.orbit O hH hp).degree_modEq_of_pos hp f₀ f₁ h hc hG h0 h1

/-- **Theorem II(4.11)(iii)** for a `G`-homotopy on `X(𝔉)`, where `𝔉` is a closed family which
contains all groups larger than `K`. -/
theorem degree_modEq_of_isGHomotopyOn_of_pos (O : HopfOrientation G X Y n)
    (hH : H ∈ hopfSupport X Y n)
    (hp : 0 < n H) {f₀ f₁ : GMap G X Y} {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉)
    (hH' : ∀ L, H < L → L ∈ 𝔉) {h : I × X → Y} (hh : IsGHomotopyOn f₀ f₁ 𝔉 h) :
    O.degree hH hp f₀ ≡ O.degree hH hp f₁
      [ZMOD Nat.card (NormalizerQuotient H)] := by
  classical
  have hsub (x : X) (hx : x ∈ fixedAbove H X) : x ∈ isotropyIn (X := X) 𝔉 :=
    hH' _ (lt_of_le_of_ne (fun l hl ↦ hx.1 ⟨l, hl⟩) (Ne.symm hx.2))
  let h' : I × MulAction.fixedPoints H X → MulAction.fixedPoints H Y := fun p ↦
    if hp : (p.2 : X) ∈ isotropyIn (X := X) 𝔉 then
      ⟨h (p.1, p.2), hh.mem_fixedPoints p.1 hp p.2.2⟩ else f₀.fixed H p.2
  have hv (t : I) (x : MulAction.fixedPoints H X) (hx : (x : X) ∈ fixedAbove H X) :
      (h' (t, x) : Y) = h (t, x) := congrArg Subtype.val (dite_eq_left (hsub x hx))
  refine A.degree_modEq_of_pos O hH hp f₀ f₁ h' ?_ (fun w t x hx ↦ ?_)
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

/-- **The induction for II(4.11)(iv).** Suppose that `1 + dim X^{>K} < n(K)` for all
`K` in `φ(G, X, Y)`. If `d(f₀^K) = d(f₁^K)` for all `K` in `φ(G, X, Y)` which belong to the closed
family `𝔊`, then `f₀` and `f₁` are `G`-homotopic on `X(𝔊)`. -/
theorem exists_isGHomotopyOn_of_pos (O : HopfOrientation G X Y n)
    (hdim : ∀ H ∈ hopfSupport X Y n, 0 < n H ∧ fixedAbove H X ⊆ K.skeletonLT (n H - 1))
    (f₀ f₁ : GMap G X Y) {𝔊 : Set (Subgroup G)}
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
      · exact (A.orbit O hs (hdim H hs).1).exists_homotopy_of_pos (hdim H hs).1 (hdim H hs).2 h𝔉'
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

/-- **Theorem II(4.11)(iv)** for finite `G`. Suppose that
`1 + dim X^{>K} < n(K)` for all `K` in `φ(G, X, Y)`. Two `G`-maps `X → Y` are `G`-homotopic if and
only if `d(f₀^K) = d(f₁^K)` for all `K` in `φ(G, X, Y)`. -/
theorem isGHomotopic_iff_of_pos (O : HopfOrientation G X Y n)
    (hdim : ∀ H ∈ hopfSupport X Y n, 0 < n H ∧ fixedAbove H X ⊆ K.skeletonLT (n H - 1))
    (f₀ f₁ : GMap G X Y) :
    IsGHomotopic G f₀.1 f₁.1 ↔ ∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n),
      O.degree hH (hdim H hH).1 f₀ = O.degree hH (hdim H hH).1 f₁ := by
  refine ⟨fun h H hH ↦ O.degree_eq_of_isGHomotopic hH _ h, fun hd ↦ ?_⟩
  obtain ⟨h, hh⟩ := A.exists_isGHomotopyOn_of_pos O hdim f₀ f₁ (𝔊 := univ)
    ⟨fun _ _ _ ↦ mem_univ _, fun _ _ _ _ ↦ mem_univ _⟩ fun H hH _ ↦ hd H hH
  have hu (x : X) : x ∈ isotropyIn (X := X) (univ : Set (Subgroup G)) := mem_univ _
  exact ⟨⟨h, continuousOn_univ.1 (hh.continuousOn.mono fun p _ ↦ ⟨mem_univ _, hu p.2⟩)⟩,
    fun g t x ↦ hh.map_smul g t x (hu x), fun x ↦ hh.map_zero x (hu x),
    fun x ↦ hh.map_one x (hu x)⟩

end HopfAssumptions

end TopComb
