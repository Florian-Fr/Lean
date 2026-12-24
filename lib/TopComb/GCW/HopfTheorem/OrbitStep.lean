module

public import TopComb.GCW.HopfTheorem.Extension
public import TopComb.GCW.WhiteheadSets

/-!
# The Hopf theorem for one orbit type

Let `G` be a finite group, `X` a `G`-complex, `Y` a `G`-space and `H` a subgroup. We apply the
results of `TopComb.GCW.HopfTheorem.FreePair` to the relative `WH`-complex `(X^H, X^{>H})` and the
`WH`-space `Y^H`, as in the proof of T. tom Dieck, *Transformation Groups*, Theorem II(4.11), pp.
126–127. The hypotheses for one subgroup `H` and one integer `q = n(H)` are collected in
`TopComb.HopfOrbit`. For `q ≥ 2`:

* `TopComb.HopfOrbit.degree_modEq`: `d(f₀^H) ≡ d(f₁^H)` modulo `|WH|` if `f₀` and `f₁` are
  `WH`-homotopic on `X^{>H}`;
* `TopComb.HopfOrbit.exists_weylMap`: if `dim X^{>H} < q`, all integers congruent to `d(f^H)`
  are degrees of `WH`-maps which agree with `f^H` on `X^{>H}`;
* `TopComb.HopfOrbit.exists_homotopy`: if `1 + dim X^{>H} < q` and `d(f₀^H) = d(f₁^H)`, a
  `G`-homotopy on `X(𝔉)` extends to `X(𝔉 ∪ (H))`;
* `TopComb.exists_homotopy_addClass_of_connected`: this holds without degrees if `Y^H` is
  `q`-connected, for all `q ≥ 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology unitInterval

namespace TopComb

open RelGCWComplex (isotropyIn)

variable {G : Type} [Group G] {X Y : Type} [MulAction G X] [MulAction G Y]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- The map `f^H : X^H → Y^H` of a `G`-map `f`. -/
abbrev GMap.fixed (f : GMap G X Y) (H : Subgroup G) :
    C(MulAction.fixedPoints H X, MulAction.fixedPoints H Y) :=
  fixedPointsMap f.1 f.2 H

variable [TopologicalSpace G] [DiscreteTopology G] [Finite G] [T2Space X] [ContinuousSMul G X]
  [ContinuousSMul G Y] {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {H : Subgroup G} {q : ℕ}

/-- **tom Dieck II(4.10) for one subgroup `H`** with `n(H) = q ≥ 1`, together with orientations.
The space `X^H` has dimension at most `q`, the space `Y^H` is nonempty and `(q - 1)`-connected with
`π_q(Y^H) ≅ ℤ`, and `H^q(X^H; ℤ) ≅ ℤ` and `H^q(Y^H; ℤ) ≅ ℤ` are isomorphic `WH`-modules. -/
structure HopfOrbit (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) (Y : Type) [MulAction G Y]
    [TopologicalSpace Y] [ContinuousSMul G Y] (H : Subgroup G) (q : ℕ) where
  dim_le : MulAction.fixedPoints H X ⊆ K.skeletonLT (q + 1)
  nonempty : Nonempty (MulAction.fixedPoints H Y)
  connected : ∀ k < q, ∀ y : MulAction.fixedPoints H Y,
    Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y)
  homotopy_equiv : ∀ m, q = m + 1 → ∀ y : MulAction.fixedPoints H Y,
    Nonempty (HomotopyGroup (Fin (m + 1)) (MulAction.fixedPoints H Y) y ≃* Multiplicative ℤ)
  /-- The orientation of `X^H`. -/
  source : CohomologyOrientation (MulAction.fixedPoints H X) q
  /-- The orientation of `Y^H`. -/
  target : CohomologyOrientation (MulAction.fixedPoints H Y) q
  behaviour : ∃ φ : integralCohomology (MulAction.fixedPoints H Y) q ≃ₗ[ℤ]
      integralCohomology (MulAction.fixedPoints H X) q,
    ∀ (w : NormalizerQuotient H) v,
      φ (integralPullback (translation (MulAction.fixedPoints H Y) w) q v) =
        integralPullback (translation (MulAction.fixedPoints H X) w) q (φ v)

namespace HopfOrbit

/-- The degree `d(f^H)`. -/
def degree (P : HopfOrbit K Y H q) (f : GMap G X Y) : ℤ :=
  mapDegree P.source P.target (f.fixed H)

variable {m : ℕ}

/-- The hypotheses for the relative `WH`-complex `(X^H, A^H)`, for a subcomplex `A = X(𝔉)` which
contains the points of `X^H` with isotropy group larger than `H`. -/
def pair (P : HopfOrbit K Y H (m + 2)) {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉)
    (hH' : ∀ L, H < L → L ∈ 𝔉) :
    HopfPair ((K.isSubcomplex_of_isClosedFamily h𝔉).weylRel H) (MulAction.fixedPoints H Y) m where
  dim_le := (K.isSubcomplex_of_isClosedFamily h𝔉).univ_subset_weylRel H P.dim_le
  free u hu := weyl_stabilizer_eq_bot hH' u hu
  nonempty := P.nonempty
  connected := P.connected
  homotopy_equiv := P.homotopy_equiv (m + 1) rfl
  source := P.source
  target := P.target
  sign_eq := by
    obtain ⟨φ, hφ⟩ := P.behaviour
    exact orientationSign_eq_of_equivariant P.source P.target φ hφ

/-- **Theorem II(4.11)(iii) for one subgroup.** -/
theorem degree_modEq (P : HopfOrbit K Y H q) (hq : 2 ≤ q) (f₀ f₁ : GMap G X Y)
    (h : I × MulAction.fixedPoints H X → MulAction.fixedPoints H Y)
    (hc : ContinuousOn h (univ ×ˢ ((↑) ⁻¹' fixedAbove H X)))
    (hG : ∀ (w : NormalizerQuotient H) t, ∀ x : MulAction.fixedPoints H X,
      (x : X) ∈ fixedAbove H X → h (t, w • x) = w • h (t, x))
    (h0 : ∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (0, x) = f₀.fixed H x)
    (h1 : ∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (1, x) = f₁.fixed H x) :
    P.degree f₀ ≡ P.degree f₁ [ZMOD Nat.card (NormalizerQuotient H)] := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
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
  exact (P.pair isClosedFamily_aboveFamily fun _ ↦ mem_aboveFamily_of_lt).degree_modEq
    (fixedPointsMap_smul f₀.1 f₀.2 H) (fixedPointsMap_smul f₁.1 f₁.2 H) h (by rwa [hB])
    (fun w t x hx ↦ hG w t x (hB' x hx)) (fun x hx ↦ h0 x (hB' x hx)) fun x hx ↦ h1 x (hB' x hx)

/-- **Theorem II(4.11)(ii) for one subgroup**, on `X^H`: if `X^{>H}` has dimension less than `q`,
every integer congruent to `d(f^H)` modulo `|WH|` is the degree of a `WH`-map `X^H → Y^H` which
agrees with `f^H` on `X^{>H}`. -/
theorem exists_weylMap (P : HopfOrbit K Y H q) (hq : 2 ≤ q)
    (hdim : fixedAbove H X ⊆ K.skeletonLT q) (f : GMap G X Y) {d : ℤ}
    (hd : d ≡ P.degree f [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ g : C(MulAction.fixedPoints H X, MulAction.fixedPoints H Y),
      (∀ (w : NormalizerQuotient H) x, g (w • x) = w • g x) ∧
      (∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → g x = f.fixed H x) ∧
      mapDegree P.source P.target g = d := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  let := Fintype.ofFinite (NormalizerQuotient H)
  have hA := K.isSubcomplex_of_isClosedFamily (isClosedFamily_aboveFamily (H := H))
  have he : isotropyIn (X := X) (aboveFamily H) ∩ MulAction.fixedPoints H X = fixedAbove H X :=
    isotropyIn_inter_fixedPoints notMem_aboveFamily fun _ ↦ mem_aboveFamily_of_lt
  rw [Nat.card_eq_fintype_card] at hd
  obtain ⟨g, hg, hgf, hgd⟩ := (P.pair isClosedFamily_aboveFamily fun _ ↦
    mem_aboveFamily_of_lt).exists_degree_eq
      (hA.isZero_integralCohomology H (he.le.trans hdim) le_rfl (by omega))
      (fixedPointsMap_smul f.1 f.2 H) hd
  exact ⟨g, hg, fun x hx ↦ hgf x (he.ge hx).1, hgd⟩

end HopfOrbit

section Homotopy

variable {𝔉 : Set (Subgroup G)}

/-- A `G`-homotopy between `f₀` and `f₁` on the subspace `X(𝔉)`. -/
structure IsGHomotopyOn (f₀ f₁ : GMap G X Y) (𝔉 : Set (Subgroup G)) (h : I × X → Y) : Prop where
  continuousOn : ContinuousOn h (univ ×ˢ isotropyIn 𝔉)
  map_smul : ∀ (g : G) t, ∀ x ∈ isotropyIn (X := X) 𝔉, h (t, g • x) = g • h (t, x)
  map_zero : ∀ x ∈ isotropyIn (X := X) 𝔉, h (0, x) = f₀.1 x
  map_one : ∀ x ∈ isotropyIn (X := X) 𝔉, h (1, x) = f₁.1 x

variable {f₀ f₁ : GMap G X Y}

omit [TopologicalSpace G] [DiscreteTopology G] [T2Space X] [ContinuousSMul G X]
  [ContinuousSMul G Y] [Finite G] in
theorem IsGHomotopyOn.mem_fixedPoints {h : I × X → Y} (hh : IsGHomotopyOn f₀ f₁ 𝔉 h) (t : I)
    {x : X} (hx : x ∈ isotropyIn (X := X) 𝔉) (hx' : x ∈ MulAction.fixedPoints H X) :
    h (t, x) ∈ MulAction.fixedPoints H Y := by
  intro l
  have h1 := hh.map_smul l t x hx
  rw [show (l : G) • x = x from hx' l] at h1
  exact h1.symm

omit [DiscreteTopology G] in
/-- A `G`-homotopy on `X(𝔉)` extends to `X(𝔉 ∪ (H))` if its restriction to `X(𝔉)^H` extends to a
`WH`-homotopy on `X^H`. -/
theorem IsGHomotopyOn.exists_addClass (hA : K.IsSubcomplex (isotropyIn 𝔉) ∅)
    (h𝔉 : IsClosedFamily 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉) {h : I × X → Y}
    (hh : IsGHomotopyOn f₀ f₁ 𝔉 h)
    (hex : ∀ h' : I × MulAction.fixedPoints H X → MulAction.fixedPoints H Y,
      ContinuousOn h' (univ ×ˢ ((↑) ⁻¹' isotropyIn (X := X) 𝔉)) →
      (∀ (w : NormalizerQuotient H) t, ∀ x ∈ ((↑) ⁻¹' isotropyIn (X := X) 𝔉 : Set _),
        h' (t, w • x) = w • h' (t, x)) →
      (∀ x ∈ ((↑) ⁻¹' isotropyIn (X := X) 𝔉 : Set _), h' (0, x) = f₀.fixed H x) →
      (∀ x ∈ ((↑) ⁻¹' isotropyIn (X := X) 𝔉 : Set _), h' (1, x) = f₁.fixed H x) →
      ∃ F : C(I × MulAction.fixedPoints H X, MulAction.fixedPoints H Y),
        (∀ (w : NormalizerQuotient H) t x, F (t, w • x) = w • F (t, x)) ∧
        (∀ x, F (0, x) = f₀.fixed H x) ∧ (∀ x, F (1, x) = f₁.fixed H x) ∧
        ∀ t, ∀ x ∈ ((↑) ⁻¹' isotropyIn (X := X) 𝔉 : Set _), F (t, x) = h' (t, x)) :
    ∃ h', IsGHomotopyOn f₀ f₁ (addClass 𝔉 H) h' := by
  classical
  let h' : I × MulAction.fixedPoints H X → MulAction.fixedPoints H Y := fun p ↦
    if hp : (p.2 : X) ∈ isotropyIn (X := X) 𝔉 then
      ⟨h (p.1, p.2), hh.mem_fixedPoints p.1 hp p.2.2⟩ else f₀.fixed H p.2
  have hv (t : I) (x : MulAction.fixedPoints H X) (hx : (x : X) ∈ isotropyIn (X := X) 𝔉) :
      (h' (t, x) : Y) = h (t, x) := congrArg Subtype.val (dite_eq_left hx)
  obtain ⟨F, hF, hF0, hF1, hFh⟩ := hex h' (by
      rw [IsInducing.subtypeVal.continuousOn_iff]
      refine (hh.continuousOn.comp (f := fun p : I × MulAction.fixedPoints H X ↦ (p.1, (p.2 : X)))
        (by fun_prop) fun p hp ↦ hp).congr fun p hp ↦ hv p.1 p.2 hp.2) (by
      intro w t x hx
      induction w using QuotientGroup.induction_on with | H n =>
      refine Subtype.ext ((hv t _ ((mem_isotropyIn_smul_iff h𝔉 (n : G) _).2 hx)).trans ?_)
      exact (hh.map_smul n t x hx).trans (congrArg _ (hv t x hx).symm))
    (fun x hx ↦ Subtype.ext ((hv 0 x hx).trans (hh.map_zero x hx)))
    fun x hx ↦ Subtype.ext ((hv 1 x hx).trans (hh.map_one x hx))
  obtain ⟨E, hEc, hEG, hEh, hEF⟩ := exists_glue_fixedPoints h𝔉 hH' hA.isClosed
    (isClosed_fixedPoints_of_subgroup H) h hh.continuousOn hh.map_smul F hF
    fun t x hx ↦ (hv t x hx).symm.trans (congrArg Subtype.val (hFh t x hx).symm)
  have hE (t : I) (f : GMap G X Y) (hf : ∀ x ∈ isotropyIn (X := X) 𝔉, h (t, x) = f.1 x)
      (hf' : ∀ x, F (t, x) = f.fixed H x) (x : X) (hx : x ∈ isotropyIn (X := X) (addClass 𝔉 H)) :
      E (t, x) = f.1 x := by
    rcases (mem_isotropyIn_addClass_iff h𝔉 hH' x).1 hx with hx' | ⟨g, hg⟩
    · exact (hEh t x hx').trans (hf x hx')
    · have h1 : g⁻¹ • x ∈ isotropyIn (X := X) (addClass 𝔉 H) :=
        (mem_isotropyIn_smul_iff (h𝔉.addClass hH') _ _).2 hx
      have h2 := hEG g t _ h1
      have h3 : E (t, g⁻¹ • x) = f.1 (g⁻¹ • x) :=
        (hEF t ⟨_, hg⟩).trans (congrArg Subtype.val (hf' ⟨_, hg⟩))
      rw [h3, ← f.2, smul_inv_smul] at h2
      exact h2
  exact ⟨E, hEc, hEG, hE 0 f₀ hh.map_zero hF0, hE 1 f₁ hh.map_one hF1⟩

/-- **The step of II(4.11)(iv)** for a subgroup in `φ(G, X, Y)`. If `1 + dim X^{>H} < q` and
`d(f₀^H) = d(f₁^H)`, a `G`-homotopy on `X(𝔉)` extends to one on `X(𝔉 ∪ (H))`. -/
theorem HopfOrbit.exists_homotopy (P : HopfOrbit K Y H q) (hq : 2 ≤ q)
    (hdim : fixedAbove H X ⊆ K.skeletonLT (q - 1)) (h𝔉 : IsClosedFamily 𝔉) (hH : H ∉ 𝔉)
    (hH' : ∀ L, H < L → L ∈ 𝔉) (hd : P.degree f₀ = P.degree f₁) {h : I × X → Y}
    (hh : IsGHomotopyOn f₀ f₁ 𝔉 h) : ∃ h', IsGHomotopyOn f₀ f₁ (addClass 𝔉 H) h' := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  have hA := K.isSubcomplex_of_isClosedFamily h𝔉
  refine hh.exists_addClass hA h𝔉 hH' fun h' hc hG h0 h1 ↦ ?_
  refine (P.pair h𝔉 hH').exists_homotopy (hA.isZero_integralCohomology H
    ((isotropyIn_inter_fixedPoints hH hH').le.trans hdim) (by omega) (by omega))
    (fixedPointsMap_smul f₀.1 f₀.2 H) (fixedPointsMap_smul f₁.1 f₁.2 H) hd h' hc hG h0 h1

/-- **The step of II(4.11)(iv)** for a subgroup outside `φ(G, X, Y)`: if `X^H` has dimension at
most `q` and `πₖ(Y^H) = 0` for `k ≤ q`, every `G`-homotopy on `X(𝔉)` extends to one on
`X(𝔉 ∪ (H))`. -/
theorem exists_homotopy_addClass_of_connected (h𝔉 : IsClosedFamily 𝔉)
    (hH' : ∀ L, H < L → L ∈ 𝔉) (hdim : MulAction.fixedPoints H X ⊆ K.skeletonLT (q + 1))
    (hne : Nonempty (MulAction.fixedPoints H Y))
    (hY : ∀ k < q + 1, ∀ y : MulAction.fixedPoints H Y,
      Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y))
    {h : I × X → Y} (hh : IsGHomotopyOn f₀ f₁ 𝔉 h) :
    ∃ h', IsGHomotopyOn f₀ f₁ (addClass 𝔉 H) h' := by
  have hA := K.isSubcomplex_of_isClosedFamily h𝔉
  exact hh.exists_addClass hA h𝔉 hH' fun h' hc hG h0 h1 ↦
    RelGCWComplex.exists_homotopy_of_connected (hA.univ_subset_weylRel H hdim)
      (fun u hu ↦ weyl_stabilizer_eq_bot hH' u hu) hY (fixedPointsMap_smul f₀.1 f₀.2 H)
      (fixedPointsMap_smul f₁.1 f₁.2 H) h' hc hG h0 h1

end Homotopy

end TopComb
