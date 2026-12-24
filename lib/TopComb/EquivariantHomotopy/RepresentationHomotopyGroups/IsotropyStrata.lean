module

public import TopComb.AdditiveInvariant.GComplex.Free
public import TopComb.EquivariantHomotopy.FamilyHomology.FixedPointExtension
public import TopComb.EquivariantHomotopy.RelativeHomotopySets.InverseExtension
public import TopComb.GCW.Whitehead

/-!
# Equivariant homotopy equivalences of spaces with numerable isotropy strata

Let `G` be a compact group and let `X` be a Hausdorff `G`-space with finitely many orbit types. For
an isotropy group `H` of `X` let `X_H` be the set of points with isotropy group `H`. Suppose that
`X_H` is a numerable free `NH/H`-space and that the inclusion `G (X^H ∖ X_H) ⊆ G X^H` is a
`G`-cofibration (`TopComb.HasNumerableStrata`).

* `TopComb.HasNumerableStrata.exists_lift`: if `p : Y → Z` is a `G`-map such that `p^H` is an
  ordinary homotopy equivalence for all closed subgroups `H`, then each `G`-map `X → Z` is
  `G`-homotopic to a composition `p f` with a `G`-map `f : X → Y`.
* `TopComb.HasNumerableStrata.exists_gHomotopyInverse`: a `G`-map `f : X → Y` between two such
  spaces for which `f^H` is an ordinary homotopy equivalence for all closed subgroups `H` is a
  `G`-homotopy equivalence.

The lift is constructed by induction over the orbit types. In each step the lift on the closed
subspace of the points of the previous types is extended over `X^H` by the theorem on numerable
free `NH/H`-spaces, and then to the saturation `G X^H`. This is T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, (2.11), Exercise 6 (p. 110).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval MulAction

namespace TopComb

universe u w

section Weyl

variable {G : Type w} [Group G] (H : Subgroup G) (X : Type u) [MulAction G X]

/-- The set `X^H ∖ X_H` of the points of `X^H` with an isotropy group larger than `H`. -/
def largerIsotropy : Set (fixedPoints H X) := {x | stabilizer G (x : X) ≠ H}

variable {H X}

theorem le_stabilizer_fixedPoints (x : fixedPoints H X) : H ≤ stabilizer G (x : X) :=
  fun k hk ↦ x.2 ⟨k, hk⟩

theorem stabilizer_smul_ne_of_mem_normalizer {n : G} (hn : n ∈ Subgroup.normalizer (H : Set G))
    {x : X} (hx : stabilizer G x ≠ H) : stabilizer G (n • x) ≠ H := by
  intro h
  refine hx (Subgroup.ext fun k ↦ ?_)
  rw [Subgroup.mem_normalizer_iff.1 hn k, ← h, mem_stabilizer_iff, mem_stabilizer_iff, mul_smul,
    mul_smul, inv_smul_smul, smul_left_cancel_iff]

/-- The set `X^H ∖ X_H` is invariant under `NH/H`. -/
theorem smul_mem_largerIsotropy (w : NormalizerQuotient H) (x : fixedPoints H X)
    (hx : x ∈ largerIsotropy H X) : w • x ∈ largerIsotropy H X := by
  induction w using QuotientGroup.induction_on with | H n =>
  exact stabilizer_smul_ne_of_mem_normalizer n.2 hx

variable (H X) in
/-- The `NH/H`-space `X_H` of the points of `X` with the isotropy group `H`. -/
def exactIsotropy : SubMulAction (NormalizerQuotient H) (fixedPoints H X) :=
  complementSub (largerIsotropy H X) smul_mem_largerIsotropy

theorem mem_exactIsotropy {x : fixedPoints H X} :
    x ∈ exactIsotropy H X ↔ stabilizer G (x : X) = H := not_not

variable (H X) in
/-- The subspace `G (X^H ∖ X_H)` of `G X^H`. -/
def largerSaturation : Set (fixedSaturation H X) :=
  {z | ∃ (g : G) (x : fixedPoints H X), x ∈ largerIsotropy H X ∧ (z : X) = g • (x : X)}

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X]

/-- The action of `NH/H` on `X^H` is continuous. -/
theorem continuousSMul_weyl : ContinuousSMul (NormalizerQuotient H) (fixedPoints H X) := by
  refine ⟨?_⟩
  have hq := ((QuotientGroup.isOpenQuotientMap_mk
    (N := H.subgroupOf (Subgroup.normalizer (H : Set G)))).prodMap
      (IsOpenQuotientMap.id (X := fixedPoints H X))).isQuotientMap
  refine hq.continuous_iff.2 (Continuous.subtype_mk (f := fun q :
    Subgroup.normalizer (H : Set G) × fixedPoints H X ↦ (q.1 : G) • (q.2 : X)) (by fun_prop) _)

/-- **Restriction of cofibrations to fixed point sets.** If `G (X^H ∖ X_H) ⊆ G X^H` is a
`G`-cofibration, `G` compact, then `X^H ∖ X_H ⊆ X^H` is an `NH/H`-cofibration. -/
theorem isGCofibration_largerIsotropy [CompactSpace G] (hH : IsClosed (H : Set G))
    (h : IsGCofibration G (largerSaturation H X)) :
    IsGCofibration (NormalizerQuotient H) (largerIsotropy H X) := by
  classical
  let j : fixedPoints H X → fixedSaturation H X := fun x ↦
    ⟨x, fixedPoints_subset_fixedSaturation x.2⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  -- the points of `X^H` in `G (X^H ∖ X_H)`
  have hjA : ∀ x : fixedPoints H X, j x ∈ largerSaturation H X ↔ x ∈ largerIsotropy H X := by
    refine fun x ↦ ⟨?_, fun hx ↦ ⟨1, x, hx, (one_smul G _).symm⟩⟩
    rintro ⟨g, y, hy, hxy⟩ hx
    refine hy (eq_of_le_of_map_conj_eq hH (le_stabilizer_fixedPoints y) (a := g) ?_)
    rw [← stabilizer_smul_eq_stabilizer_map_conj]
    exact (congrArg (stabilizer G) hxy).symm.trans hx
  -- the retraction of `I × G X^H` onto `0 × G X^H ∪ I × G (X^H ∖ X_H)`
  let : MulAction G I :=
    { smul := fun _ t ↦ t, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have : ContinuousSMul G I := ⟨continuous_snd⟩
  let Z : SubMulAction G (I × fixedSaturation H X) := {
    carrier := {p | p.1 = 0 ∨ p.2 ∈ largerSaturation H X}
    smul_mem' := fun g _ hp ↦ Or.imp_right (h.2.1 g _) hp }
  let f : C(fixedSaturation H X, Z) := ⟨fun x ↦ ⟨(0, x), Or.inl rfl⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩
  let ψ : I × fixedSaturation H X → Z := fun p ↦
    if hx : p.2 ∈ largerSaturation H X then ⟨p, Or.inr hx⟩ else f p.2
  have hψ (t : I) (a : fixedSaturation H X) (ha : a ∈ largerSaturation H X) :
      (ψ (t, a)).val = (t, a) := by simp [ψ, ha]
  have hψc : ContinuousOn ψ (univ ×ˢ largerSaturation H X) :=
    IsInducing.subtypeVal.continuousOn_iff.mpr
      (continuousOn_id.congr fun p hp ↦ hψ p.1 p.2 hp.2)
  obtain ⟨Φ, he, h0, hA⟩ := h.2.2 Z f ψ (fun _ _ ↦ rfl) hψc (by
    intro g t a ha
    apply Subtype.ext
    change (ψ (t, g • a)).val = g • (ψ (t, a)).val
    rw [hψ _ _ (h.2.1 g a ha), hψ _ _ ha]
    rfl) (fun a ha ↦ Subtype.ext (hψ 0 a ha))
  have hfix (t : I) (a : fixedSaturation H X) (ha : a ∈ largerSaturation H X) :
      (Φ (t, a)).val = (t, a) := (congrArg Subtype.val (hA t a ha)).trans (hψ t a ha)
  -- its restriction to `I × X^H`
  have hR : ∀ (t : I) (x : fixedPoints H X), ((Φ (t, j x)).val.2 : X) ∈ fixedPoints H X := by
    intro t x k
    have h1 := congrArg (fun z : Z ↦ (z.val.2 : X)) (he (k : G) t (j x))
    have h2 : (k : G) • j x = j x := Subtype.ext (x.2 k)
    rw [h2] at h1
    exact h1.symm
  let R : C(I × fixedPoints H X, I × fixedPoints H X) :=
    ⟨fun p ↦ ((Φ (p.1, j p.2)).val.1, ⟨(Φ (p.1, j p.2)).val.2, hR p.1 p.2⟩), by fun_prop⟩
  have hjR : ∀ p, j (R p).2 = (Φ (p.1, j p.2)).val.2 := fun _ ↦ rfl
  have hRZ : ∀ p, (R p).1 = 0 ∨ (R p).2 ∈ largerIsotropy H X := fun p ↦
    (Φ (p.1, j p.2)).2.imp_right fun h1 ↦ (hjA _).1 h1
  have hRG : ∀ (w : NormalizerQuotient H) t x, R (t, w • x) = ((R (t, x)).1, w • (R (t, x)).2) := by
    intro w t x
    induction w using QuotientGroup.induction_on with | H n =>
    have h1 := congrArg (fun z : Z ↦ z.val.1) (he (n : G) t (j x))
    have h2 := congrArg (fun z : Z ↦ (z.val.2 : X)) (he (n : G) t (j x))
    exact Prod.ext h1 (Subtype.ext h2)
  have hR0 : ∀ x, R (0, x) = (0, x) := fun x ↦ by
    have h1 := congrArg (fun z : Z ↦ z.val) (h0 (j x))
    exact Prod.ext (congrArg (fun z : I × fixedSaturation H X ↦ z.1) h1) (Subtype.ext
      (congrArg (fun z : I × fixedSaturation H X ↦ (z.2 : X)) h1))
  have hRA : ∀ t, ∀ x ∈ largerIsotropy H X, R (t, x) = (t, x) := fun t x hx ↦ by
    have h1 := hfix t (j x) ((hjA x).2 hx)
    exact Prod.ext (congrArg (fun z : I × fixedSaturation H X ↦ z.1) h1) (Subtype.ext
      (congrArg (fun z : I × fixedSaturation H X ↦ (z.2 : X)) h1))
  have hcl : IsClosed (largerIsotropy H X) := by
    have h1 := h.1.preimage hj
    rwa [show j ⁻¹' largerSaturation H X = largerIsotropy H X from ext hjA] at h1
  refine ⟨hcl, smul_mem_largerIsotropy, ?_⟩
  intro Q _ _ _ q φ hq hφ hφG hφ0
  let k : I × fixedPoints H X → Q := fun p ↦ if p.2 ∈ largerIsotropy H X then φ p else q p.2
  have hk1 : ∀ p : I × fixedPoints H X, p.2 ∈ largerIsotropy H X → k p = φ p := fun p hp ↦
    ite_eq_left hp
  have hk0 : ∀ p : I × fixedPoints H X, p.1 = 0 → k p = q p.2 := by
    rintro ⟨t, x⟩ (rfl : t = 0)
    by_cases hx : x ∈ largerIsotropy H X
    · exact (hk1 _ hx).trans (hφ0 x hx)
    · exact ite_eq_right hx
  have hkc : ContinuousOn k (univ ×ˢ largerIsotropy H X ∪ {p | p.1 = 0}) := by
    refine ContinuousOn.union_of_isClosed (hφ.congr fun p hp ↦ hk1 p hp.2)
      ((q.continuous.comp continuous_snd).continuousOn.congr fun p hp ↦ hk0 p hp)
      (isClosed_univ.prod hcl) (isClosed_eq continuous_fst continuous_const)
  have hkG : ∀ (w : NormalizerQuotient H) (p : I × fixedPoints H X),
      k (p.1, w • p.2) = w • k p := by
    intro w p
    by_cases hx : p.2 ∈ largerIsotropy H X
    · rw [hk1 p hx, hk1 (p.1, w • p.2) (smul_mem_largerIsotropy w _ hx)]
      exact hφG w p.1 p.2 hx
    · have hx' : w • p.2 ∉ largerIsotropy H X := fun h1 ↦ hx (by
        simpa using smul_mem_largerIsotropy w⁻¹ _ h1)
      exact (ite_eq_right hx').trans ((hq w p.2).trans (congrArg (w • ·) (ite_eq_right hx).symm))
  refine ⟨⟨fun p ↦ k (R p), hkc.comp_continuous R.continuous fun p ↦ ?_⟩, fun w t x ↦ ?_,
    fun x ↦ ?_, fun t x hx ↦ ?_⟩
  · exact (hRZ p).symm.imp_left fun h1 ↦ ⟨trivial, h1⟩
  · exact (congrArg k (hRG w t x)).trans (hkG w _)
  · exact (congrArg k (hR0 x)).trans (hk0 _ rfl)
  · exact (congrArg k (hRA t x hx)).trans (hk1 _ hx)

end Weyl

/-! ### Extension over one orbit type -/

section Step

variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G Y] [MulAction G Z]
  [ContinuousSMul G Y] [ContinuousSMul G Z]

/-- A `G`-map `f` on the subspace `B` and a `G`-homotopy from `h | B` to `p f`. The maps are
functions on the whole spaces, of which only the values on `B` and `I × B` are used. -/
structure IsPartialLift (p : GMap G Y Z) (h : GMap G X Z) (B : Set X) (f : X → Y)
    (H : I × X → Z) : Prop where
  /-- The map is continuous on `B`. -/
  continuousOn : ContinuousOn f B
  /-- The map is equivariant on `B`. -/
  map_smul : ∀ (g : G), ∀ x ∈ B, f (g • x) = g • f x
  /-- The homotopy is continuous on `I × B`. -/
  continuousOn_homotopy : ContinuousOn H (univ ×ˢ B)
  /-- The homotopy is equivariant on `I × B`. -/
  homotopy_smul : ∀ (g : G) t, ∀ x ∈ B, H (t, g • x) = g • H (t, x)
  /-- The homotopy starts at `h`. -/
  homotopy_zero : ∀ x ∈ B, H (0, x) = h.1 x
  /-- The homotopy ends at `p f`. -/
  homotopy_one : ∀ x ∈ B, H (1, x) = p.1 (f x)

/-- **Extension over one orbit type.** Let `H` be a closed subgroup such that `X_H` is a numerable
free `NH/H`-space and `G (X^H ∖ X_H) ⊆ G X^H` is a `G`-cofibration, and let `B` be a closed
invariant subset of `X` with `B ∩ X^H = X^H ∖ X_H`. If `p^H` is an ordinary homotopy equivalence,
then a partial lift on `B` extends to a partial lift on `B ∪ G X^H`. -/
theorem IsPartialLift.exists_extension {p : GMap G Y Z} {h : GMap G X Z} {B : Set X} {f : X → Y}
    {K : I × X → Z} (hf : IsPartialLift p h B f K) (hB : IsClosed B)
    (hBG : ∀ (g : G), ∀ x ∈ B, g • x ∈ B) {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hBH : ∀ x : fixedPoints H X, (x : X) ∈ B ↔ x ∈ largerIsotropy H X)
    (hcof : IsGCofibration G (largerSaturation H X))
    (hfree : MilnorJoin.IsNumerablePrincipal (NormalizerQuotient H) (exactIsotropy H X))
    (hp : ∃ e : ContinuousMap.HomotopyEquiv (fixedPoints H Y) (fixedPoints H Z),
      e.toFun = fixedSetMap p.1 p.2 H) :
    ∃ (f' : X → Y) (K' : I × X → Z), IsPartialLift p h (B ∪ fixedSaturation H X) f' K' := by
  classical
  have : ContinuousSMul (NormalizerQuotient H) (fixedPoints H X) := continuousSMul_weyl
  have : ContinuousSMul (NormalizerQuotient H) (fixedPoints H Y) := continuousSMul_weyl
  have : ContinuousSMul (NormalizerQuotient H) (fixedPoints H Z) := continuousSMul_weyl
  have hpW : ∀ (w : NormalizerQuotient H) y,
      fixedSetMap p.1 p.2 H (w • y) = w • fixedSetMap p.1 p.2 H y := by
    intro w y
    induction w using QuotientGroup.induction_on with | H n =>
    exact Subtype.ext (p.2 (n : G) y)
  have hhW : ∀ (w : NormalizerQuotient H) x,
      fixedSetMap h.1 h.2 H (w • x) = w • fixedSetMap h.1 h.2 H x := by
    intro w x
    induction w using QuotientGroup.induction_on with | H n =>
    exact Subtype.ext (h.2 (n : G) x)
  -- the values on `B ∩ X^H` are fixed by `H`
  have hfB : ∀ x : fixedPoints H X, (x : X) ∈ B → f x ∈ fixedPoints H Y := fun x hx k ↦
    (hf.map_smul (k : G) x hx).symm.trans (congrArg f (x.2 k))
  have hKB : ∀ t (x : fixedPoints H X), (x : X) ∈ B → K (t, x) ∈ fixedPoints H Z :=
    fun t x hx k ↦ (hf.homotopy_smul (k : G) t x hx).symm.trans
      (congrArg (fun y ↦ K (t, y)) (x.2 k))
  obtain ⟨e, he⟩ := id hp
  let fA : fixedPoints H X → fixedPoints H Y := fun x ↦
    if hx : (x : X) ∈ B then ⟨f x, hfB x hx⟩ else e.invFun (fixedSetMap h.1 h.2 H x)
  let KA : I × fixedPoints H X → fixedPoints H Z := fun q ↦
    if hx : (q.2 : X) ∈ B then ⟨K (q.1, q.2), hKB q.1 q.2 hx⟩ else fixedSetMap h.1 h.2 H q.2
  have hfA : ∀ x : fixedPoints H X, (x : X) ∈ B → (fA x : Y) = f x := fun x hx ↦ by
    simp only [fA, hx, ↓reduceDIte]
  have hKA : ∀ t (x : fixedPoints H X), (x : X) ∈ B → (KA (t, x) : Z) = K (t, x) := fun t x hx ↦ by
    simp only [KA, hx, ↓reduceDIte]
  obtain ⟨F, L, hLG, hL0, hL1, hFA, hLA⟩ := exists_gMap_extension_of_numerable
    (isGCofibration_largerIsotropy hH hcof) hfree ⟨fixedSetMap p.1 p.2 H, hpW⟩ hp
    ⟨fixedSetMap h.1 h.2 H, hhW⟩ fA
    (IsInducing.subtypeVal.continuousOn_iff.2 ((hf.continuousOn.comp
      continuous_subtype_val.continuousOn fun x hx ↦ (hBH x).2 hx).congr
        fun x hx ↦ hfA x ((hBH x).2 hx)))
    (fun w x hx ↦ by
      induction w using QuotientGroup.induction_on with | H n =>
      refine Subtype.ext ((hfA _ (hBG (n : G) x ((hBH x).2 hx))).trans ?_)
      refine (hf.map_smul (n : G) x ((hBH x).2 hx)).trans ?_
      exact congrArg ((n : G) • ·) (hfA x ((hBH x).2 hx)).symm)
    KA
    (IsInducing.subtypeVal.continuousOn_iff.2 ((hf.continuousOn_homotopy.comp
      (f := fun q : I × fixedPoints H X ↦ (q.1, (q.2 : X))) (by fun_prop)
      fun q (hq : q ∈ univ ×ˢ largerIsotropy H X) ↦
        ⟨trivial, (hBH q.2).2 hq.2⟩).congr fun q hq ↦ hKA q.1 q.2 ((hBH q.2).2 hq.2)))
    (fun w t x hx ↦ by
      induction w using QuotientGroup.induction_on with | H n =>
      refine Subtype.ext ((hKA t _ (hBG (n : G) x ((hBH x).2 hx))).trans ?_)
      refine (hf.homotopy_smul (n : G) t x ((hBH x).2 hx)).trans ?_
      exact congrArg ((n : G) • ·) (hKA t x ((hBH x).2 hx)).symm)
    (fun x hx ↦ Subtype.ext ((hKA 0 x ((hBH x).2 hx)).trans
      (hf.homotopy_zero x ((hBH x).2 hx))))
    (fun x hx ↦ Subtype.ext ((hKA 1 x ((hBH x).2 hx)).trans ((hf.homotopy_one x
      ((hBH x).2 hx)).trans (congrArg p.1 (hfA x ((hBH x).2 hx)).symm))))
  have hFB : ∀ x : fixedPoints H X, (x : X) ∈ B → (F.1 x : Y) = f x := fun x hx ↦
    (congrArg Subtype.val (hFA x ((hBH x).1 hx))).trans (hfA x hx)
  have hLB : ∀ t (x : fixedPoints H X), (x : X) ∈ B → (L (t, x) : Z) = K (t, x) := fun t x hx ↦
    (congrArg Subtype.val (hLA t x ((hBH x).1 hx))).trans (hKA t x hx)
  -- an element which moves a point of `X_H` into `X^H` normalizes `H`
  have hN : ∀ (x x' : fixedPoints H X) (g : G), g • (x : X) = x' → (x : X) ∉ B →
      ∃ n : Subgroup.normalizer (H : Set G), (n : G) = g ∧ (n : NormalizerQuotient H) • x = x' := by
    intro x x' g hg hx
    have h1 : stabilizer G (x : X) = H := by
      by_contra h2
      exact hx ((hBH x).2 h2)
    have h3 : stabilizer G (x' : X) = H := by
      by_contra h2
      refine hx ?_
      have h4 := hBG g⁻¹ _ ((hBH x').2 h2)
      rwa [← hg, inv_smul_smul] at h4
    have h5 : g ∈ Subgroup.normalizer (H : Set G) := by
      rw [← hg, stabilizer_smul_eq_stabilizer_map_conj, h1] at h3
      refine (mem_normalizer_iff_forall_conj_mem hH).2 fun k hk ↦ ?_
      rw [← h3]
      exact ⟨k, hk, rfl⟩
    exact ⟨⟨g, h5⟩, rfl, Subtype.ext hg⟩
  -- the extensions to `G X^H`
  obtain ⟨F', hF'G, hF'⟩ := exists_saturation_extension (H := H) (X := X)
    (⟨fun q ↦ (F.1 q.2 : Y), by fun_prop⟩ : C(I × fixedPoints H X, Y)) (by
      intro t x x' g hg
      by_cases hx : (x : X) ∈ B
      · refine (hFB x' (hg ▸ hBG g x hx)).trans ?_
        rw [← hg, hf.map_smul g x hx]
        exact congrArg (g • ·) (hFB x hx).symm
      · obtain ⟨n, rfl, hn⟩ := hN x x' g hg hx
        rw [← hn]
        exact congrArg Subtype.val (F.2 n x))
  obtain ⟨L', hL'G, hL'⟩ := exists_saturation_extension (H := H) (X := X)
    (⟨fun q ↦ (L q : Z), by fun_prop⟩ : C(I × fixedPoints H X, Z)) (by
      intro t x x' g hg
      by_cases hx : (x : X) ∈ B
      · refine (hLB t x' (hg ▸ hBG g x hx)).trans ?_
        rw [← hg, hf.homotopy_smul g t x hx]
        exact congrArg (g • ·) (hLB t x hx).symm
      · obtain ⟨n, rfl, hn⟩ := hN x x' g hg hx
        rw [← hn]
        exact congrArg Subtype.val (hLG n t x))
  -- each point of `G X^H` is a translate of a point of `X^H`
  have hrep : ∀ z : fixedSaturation H X, ∃ (g : G) (x : fixedPoints H X),
      z = g • (⟨x, fixedPoints_subset_fixedSaturation x.2⟩ : fixedSaturation H X) := by
    rintro ⟨z, g, hz⟩
    exact ⟨g⁻¹, ⟨g • z, hz⟩, Subtype.ext (inv_smul_smul g z).symm⟩
  have hF'B : ∀ z : fixedSaturation H X, (z : X) ∈ B → F' (0, z) = f z := by
    intro z hz
    obtain ⟨g, x, rfl⟩ := hrep z
    have hx : (x : X) ∈ B := by simpa using hBG g⁻¹ _ hz
    rw [hF'G, hF']
    exact (congrArg (g • ·) (hFB x hx)).trans (hf.map_smul g x hx).symm
  have hL'B : ∀ t (z : fixedSaturation H X), (z : X) ∈ B → L' (t, z) = K (t, z) := by
    intro t z hz
    obtain ⟨g, x, rfl⟩ := hrep z
    have hx : (x : X) ∈ B := by simpa using hBG g⁻¹ _ hz
    rw [hL'G, hL']
    exact (congrArg (g • ·) (hLB t x hx)).trans (hf.homotopy_smul g t x hx).symm
  have hL'0 : ∀ z : fixedSaturation H X, L' (0, z) = h.1 z := by
    intro z
    obtain ⟨g, x, rfl⟩ := hrep z
    rw [hL'G, hL']
    exact (congrArg (g • ·) (congrArg Subtype.val (hL0 x))).trans (h.2 g x).symm
  have hL'1 : ∀ z : fixedSaturation H X, L' (1, z) = p.1 (F' (0, z)) := by
    intro z
    obtain ⟨g, x, rfl⟩ := hrep z
    rw [hL'G, hL', hF'G, hF', p.2]
    exact congrArg (g • ·) (congrArg Subtype.val (hL1 x))
  -- glueing
  let f' : X → Y := fun z ↦ if hz : z ∈ fixedSaturation H X then F' (0, ⟨z, hz⟩) else f z
  let K' : I × X → Z := fun q ↦
    if hz : q.2 ∈ fixedSaturation H X then L' (q.1, ⟨q.2, hz⟩) else K q
  have hf'1 : ∀ z (hz : z ∈ fixedSaturation H X), f' z = F' (0, ⟨z, hz⟩) := fun z hz ↦
    dite_eq_left hz
  have hK'1 : ∀ t z (hz : z ∈ fixedSaturation H X), K' (t, z) = L' (t, ⟨z, hz⟩) := fun t z hz ↦
    dite_eq_left hz
  have hf'B : ∀ z ∈ B, f' z = f z := fun z hz ↦ by
    by_cases h1 : z ∈ fixedSaturation H X
    · exact (hf'1 z h1).trans (hF'B ⟨z, h1⟩ hz)
    · exact dite_eq_right h1
  have hK'B : ∀ t, ∀ z ∈ B, K' (t, z) = K (t, z) := fun t z hz ↦ by
    by_cases h1 : z ∈ fixedSaturation H X
    · exact (hK'1 t z h1).trans (hL'B t ⟨z, h1⟩ hz)
    · exact dite_eq_right h1
  have hS : IsClosed (fixedSaturation H X : Set X) := isClosed_fixedSaturation
  refine ⟨f', K', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.union_of_isClosed (hf.continuousOn.congr hf'B) ?_ hB hS
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact (show Continuous fun z : fixedSaturation H X ↦ F' (0, z) by fun_prop).congr
      fun z ↦ (hf'1 z z.2).symm
  · rintro g z (hz | hz)
    · rw [hf'B z hz, hf'B _ (hBG g z hz), hf.map_smul g z hz]
    · rw [hf'1 z hz, hf'1 _ ((fixedSaturation H X).smul_mem g hz)]
      exact hF'G 0 g ⟨z, hz⟩
  · rw [prod_union]
    refine ContinuousOn.union_of_isClosed
      (hf.continuousOn_homotopy.congr fun q hq ↦ hK'B q.1 q.2 hq.2) ?_
      (isClosed_univ.prod hB) (isClosed_univ.prod hS)
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact (show Continuous fun q : (univ ×ˢ (fixedSaturation H X : Set X) : Set (I × X)) ↦
      L' (q.1.1, ⟨q.1.2, q.2.2⟩) by fun_prop).congr fun q ↦ (hK'1 q.1.1 q.1.2 q.2.2).symm
  · rintro g t z (hz | hz)
    · rw [hK'B t z hz, hK'B t _ (hBG g z hz), hf.homotopy_smul g t z hz]
    · rw [hK'1 t z hz, hK'1 t _ ((fixedSaturation H X).smul_mem g hz)]
      exact hL'G t g ⟨z, hz⟩
  · rintro z (hz | hz)
    · rw [hK'B 0 z hz, hf.homotopy_zero z hz]
    · rw [hK'1 0 z hz, hL'0]
  · rintro z (hz | hz)
    · rw [hK'B 1 z hz, hf'B z hz, hf.homotopy_one z hz]
    · rw [hK'1 1 z hz, hf'1 z hz, hL'1]

end Step

/-! ### Induction over the orbit types -/

variable {G : Type w} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X]

variable (G X) in
/-- **Spaces with numerable isotropy strata.** The `G`-space `X` has finitely many orbit types, and
for each isotropy group `H` of `X` the set `X_H` of points with isotropy group `H` is a numerable
free `NH/H`-space and the inclusion `G (X^H ∖ X_H) ⊆ G X^H` is a `G`-cofibration. -/
structure HasNumerableStrata : Prop where
  /-- There are finitely many orbit types. -/
  finite_orbitTypes : (range (orbitTypeOf G : X → OrbitType G)).Finite
  /-- The spaces `X_H` are numerable free `NH/H`-spaces. -/
  numerable : ∀ x : X, MilnorJoin.IsNumerablePrincipal (NormalizerQuotient (stabilizer G x))
    (exactIsotropy (stabilizer G x) X)
  /-- The inclusions `G (X^H ∖ X_H) ⊆ G X^H` are cofibrations. -/
  cofibration : ∀ x : X, IsGCofibration G (largerSaturation (stabilizer G x) X)

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space X] [ContinuousSMul G X]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem isClosed_stabilizer_of_t2 (x : X) : IsClosed (stabilizer G x : Set G) :=
  isClosed_singleton.preimage (continuous_id.smul continuous_const : Continuous fun g : G ↦ g • x)

theorem orbitTypeOf_eq_of_le_of_le {x y : X} (h₁ : orbitTypeOf G x ≤ orbitTypeOf G y)
    (h₂ : orbitTypeOf G y ≤ orbitTypeOf G x) : orbitTypeOf G x = orbitTypeOf G y :=
  congrArg Subtype.val (ClosedOrbitType.antisymm
    (o := .mk (stabilizer G x) (isClosed_stabilizer_of_t2 x))
    (p := .mk (stabilizer G y) (isClosed_stabilizer_of_t2 y)) h₁ h₂)

namespace HasNumerableStrata

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G Y] [MulAction G Z]
  [ContinuousSMul G Y] [ContinuousSMul G Z]

/-- Partial lifts exist on the closed subspace of the points whose orbit types belong to a set `S`
of orbit types which contains with a type all larger types of `X`. -/
theorem exists_partialLift [Nonempty Y] (hX : HasNumerableStrata G X) {p : GMap G Y Z}
    (hp : ∀ H : Subgroup G, IsClosed (H : Set G) →
      ∃ e : ContinuousMap.HomotopyEquiv (fixedPoints H Y) (fixedPoints H Z),
        e.toFun = fixedSetMap p.1 p.2 H) (h : GMap G X Z) (S : Finset (OrbitType G))
    (hS : ∀ o ∈ S, ∃ x : X, orbitTypeOf G x = o)
    (hup : ∀ o ∈ S, ∀ x : X, o ≤ orbitTypeOf G x → orbitTypeOf G x ∈ S) :
    IsClosed {x : X | orbitTypeOf G x ∈ S} ∧
      ∃ f K, IsPartialLift p h {x : X | orbitTypeOf G x ∈ S} f K := by
  classical
  induction hn : S.card generalizing S with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hn
    have h1 : {x : X | orbitTypeOf G x ∈ (∅ : Finset (OrbitType G))} = ∅ := by simp
    rw [h1]
    exact ⟨isClosed_empty, fun _ ↦ Classical.arbitrary Y, fun q ↦ h.1 q.2, by
      constructor <;> simp⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := Finset.exists_minimal (Finset.card_pos.1 (n.succ_pos.trans_eq hn.symm))
    obtain ⟨x₀, rfl⟩ := hS m hm.1
    set H := stabilizer G x₀ with hHdef
    have hH : IsClosed (H : Set G) := isClosed_stabilizer_of_t2 x₀
    obtain ⟨hcl, f, K, hf⟩ := ih (S.erase (orbitTypeOf G x₀))
      (fun o ho ↦ hS o (Finset.mem_of_mem_erase ho)) (fun o ho x hx ↦ by
        refine Finset.mem_erase.2 ⟨fun h1 ↦ ?_, hup o (Finset.mem_of_mem_erase ho) x hx⟩
        obtain ⟨y, rfl⟩ := hS o (Finset.mem_of_mem_erase ho)
        rw [h1] at hx
        exact (Finset.ne_of_mem_erase ho) (orbitTypeOf_eq_of_le_of_le hx
          (hm.2 (Finset.mem_of_mem_erase ho) hx))) (by
        rw [Finset.card_erase_of_mem hm.1, hn, Nat.add_sub_cancel])
    have hle : ∀ x : fixedPoints H X, orbitTypeOf G (x : X) ∈ S := fun x ↦
      hup _ hm.1 x (OrbitType.mk_le_mk_iff.2 ⟨1, by
        rw [map_one, one_smul]
        exact le_stabilizer_fixedPoints x⟩)
    have hBH : ∀ x : fixedPoints H X, (x : X) ∈
        {x : X | orbitTypeOf G x ∈ S.erase (orbitTypeOf G x₀)} ↔ x ∈ largerIsotropy H X := by
      refine fun x ↦ ⟨fun h1 h2 ↦ Finset.ne_of_mem_erase h1 (congrArg OrbitType.mk h2),
        fun h1 ↦ Finset.mem_erase.2 ⟨fun h2 ↦ h1 ?_, hle x⟩⟩
      obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h2
      exact eq_of_le_of_map_conj_eq hH (le_stabilizer_fixedPoints x) ha
    have hun : {x : X | orbitTypeOf G x ∈ S} =
        {x : X | orbitTypeOf G x ∈ S.erase (orbitTypeOf G x₀)} ∪ fixedSaturation H X := by
      ext x
      constructor
      · intro hx
        by_cases h1 : orbitTypeOf G x = orbitTypeOf G x₀
        · obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h1
          refine .inr ⟨a, fun k ↦ ?_⟩
          have h2 : (k : G) ∈ stabilizer G (a • x) := by
            rw [stabilizer_smul_eq_stabilizer_map_conj, ha]
            exact k.2
          exact h2
        · exact .inl (Finset.mem_erase.2 ⟨h1, hx⟩)
      · rintro (hx | ⟨g, hg⟩)
        · exact Finset.mem_of_mem_erase hx
        · have h1 := hle ⟨g • x, hg⟩
          rwa [show orbitTypeOf G ((⟨g • x, hg⟩ : fixedPoints H X) : X) = orbitTypeOf G x from
            orbitTypeOf_smul G g x] at h1
    rw [hun]
    exact ⟨hcl.union isClosed_fixedSaturation, hf.exists_extension hcl
      (fun g x hx ↦ by rwa [mem_ofPred_eq, orbitTypeOf_smul]) hH hBH (hX.cofibration x₀)
      (hX.numerable x₀) (hp H hH)⟩

/-- **Lifting up to homotopy.** Let `X` be a space with numerable isotropy strata and `p : Y → Z` a
`G`-map such that `p^H : Y^H → Z^H` is an ordinary homotopy equivalence for all closed subgroups `H`
of `G`. Then each `G`-map `h : X → Z` is `G`-homotopic to `p f` for a `G`-map `f : X → Y`. -/
theorem exists_lift (hX : HasNumerableStrata G X) (p : GMap G Y Z)
    (hp : ∀ H : Subgroup G, IsClosed (H : Set G) →
      ∃ e : ContinuousMap.HomotopyEquiv (fixedPoints H Y) (fixedPoints H Z),
        e.toFun = fixedSetMap p.1 p.2 H) (h : GMap G X Z) :
    ∃ f : GMap G X Y, IsGHomotopic G h.1 (p.1.comp f.1) := by
  classical
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
  · exact ⟨⟨⟨isEmptyElim, continuous_iff_continuousAt.2 fun x ↦ isEmptyElim x⟩,
      fun _ x ↦ isEmptyElim x⟩,
      ⟨fun q ↦ isEmptyElim q.2, continuous_iff_continuousAt.2 fun q ↦ isEmptyElim q.2⟩,
      fun _ _ x ↦ isEmptyElim x,
      fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
  have : Nonempty Y := by
    obtain ⟨e, -⟩ := hp _ (isClosed_stabilizer_of_t2 (G := G) x₀)
    exact ⟨e.invFun (fixedSetMap h.1 h.2 _ ⟨x₀, fun k ↦ k.2⟩)⟩
  obtain ⟨-, f, K, hf⟩ := hX.exists_partialLift hp h hX.finite_orbitTypes.toFinset
    (fun o ho ↦ by simpa using ho) fun o _ x _ ↦ by simp
  have h1 : {x : X | orbitTypeOf G x ∈ hX.finite_orbitTypes.toFinset} = univ := by
    ext x
    simp
  rw [h1] at hf
  refine ⟨⟨⟨f, continuousOn_univ.1 hf.continuousOn⟩, fun g x ↦ hf.map_smul g x trivial⟩,
    ⟨K, ?_⟩, fun g t x ↦ hf.homotopy_smul g t x trivial, fun x ↦ hf.homotopy_zero x trivial,
    fun x ↦ hf.homotopy_one x trivial⟩
  have h2 := hf.continuousOn_homotopy
  rwa [univ_prod_univ, continuousOn_univ] at h2

/-- **Equivariant homotopy equivalences are detected on fixed point sets.** Let `X` and `Y` be
spaces with numerable isotropy strata and `f : X → Y` a `G`-map such that `f^H : X^H → Y^H` is an
ordinary homotopy equivalence for all closed subgroups `H` of `G`. Then `f` is a `G`-homotopy
equivalence (T. tom Dieck, *Transformation Groups*, II(2.11), Exercise 6). -/
theorem exists_gHomotopyInverse {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y]
    [ContinuousSMul G Y] (hX : HasNumerableStrata G X) (hY : HasNumerableStrata G Y)
    (f : GMap G X Y) (hf : ∀ H : Subgroup G, IsClosed (H : Set G) →
      ∃ e : ContinuousMap.HomotopyEquiv (fixedPoints H X) (fixedPoints H Y),
        e.toFun = fixedSetMap f.1 f.2 H) :
    ∃ q : GMap G Y X, IsGHomotopic G (q.1.comp f.1) (ContinuousMap.id X) ∧
      IsGHomotopic G (f.1.comp q.1) (ContinuousMap.id Y) := by
  obtain ⟨q, hq⟩ := hY.exists_lift f hf GMap.id
  -- the maps `q^H` are ordinary homotopy equivalences
  have hqe : ∀ H : Subgroup G, IsClosed (H : Set G) →
      ∃ e : ContinuousMap.HomotopyEquiv (fixedPoints H Y) (fixedPoints H X),
        e.toFun = fixedSetMap q.1 q.2 H := by
    intro H hH
    obtain ⟨e, he⟩ := hf H hH
    obtain ⟨L, hLG, hL0, hL1⟩ := hq
    have h1 : (e.toFun.comp (fixedSetMap q.1 q.2 H)).Homotopic (ContinuousMap.id _) := by
      rw [he]
      refine ContinuousMap.Homotopic.symm ⟨{
        toFun := fun r ↦ ⟨L (r.1, r.2), fun k ↦ (hLG (k : G) r.1 r.2).symm.trans
          (congrArg (fun y ↦ L (r.1, y)) (r.2.2 k))⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun y ↦ Subtype.ext (hL0 y)
        map_one_left := fun y ↦ Subtype.ext (hL1 y) }⟩
    have h2 : (fixedSetMap q.1 q.2 H).Homotopic e.invFun :=
      (e.left_inv.comp (ContinuousMap.Homotopic.refl (fixedSetMap q.1 q.2 H))).symm.trans
        ((ContinuousMap.Homotopic.refl e.invFun).comp h1)
    exact ⟨⟨fixedSetMap q.1 q.2 H, e.toFun, h1,
      (h2.comp (ContinuousMap.Homotopic.refl _)).trans e.left_inv⟩, rfl⟩
  obtain ⟨r, hr⟩ := hX.exists_lift q hqe GMap.id
  refine ⟨q, ?_, hq.symm⟩
  -- `f ≃ f q r ≃ r`, hence `q f ≃ q r ≃ id`
  have h1 : IsGHomotopic G f.1 (f.1.comp (q.1.comp r.1)) := hr.comp_left f
  have h2 : IsGHomotopic G r.1 (f.1.comp (q.1.comp r.1)) := hq.comp_right r
  exact ((h1.trans h2.symm).comp_left q).trans hr.symm

end HasNumerableStrata

end TopComb
