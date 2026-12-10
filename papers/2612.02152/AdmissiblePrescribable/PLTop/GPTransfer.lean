module

public import AdmissiblePrescribable.PLTop.PolyBasic
public import AdmissiblePrescribable.PLTop.Codim
public import AdmissiblePrescribable.PLTop.Transfer

@[expose] public section

/-!
# General position under gluing and pull-back (Thm 6.1)

The proof of Thm 6.1 feeds the PL inputs C1♭, C4′, C5 (`SurgeryCone`, `GPExtendInput`,
`GPApproxRelInput`) with relative general position and non-degeneracy, and reads `IsStrongGP`
and `IsGP` back from their outputs.

* `DimLE.image_of_isPiecewiseAffineOn`, `DimLE.inter_preimage`: PL images do not raise
  dimension; neither do preimages under a PL map injective on a convex set.
* `gpOn_union_of_gpRel`: a map equal to `Z` on `W` and to `F ∘ T⁻¹` on `T(b)` is in general
  position on `W ∪ T(b)` if `Z` is on `W` and `F` is relative to it (from the output of C1♭ to
  the input of C4′).
* `gpRel_of_gpOn`: conversely, `Z ∘ T` on `b` is in general position relative to `Z` on `W`
  when `T(b)` lies in a cell of dimension `p` (an input of C1♭).
* `isPieceInjOn_of_dimLE_pairs`: a PL map on a set that is the closure of its relative interior,
  whose double points have dimension `≤ dim`, is non-degenerate. Instances: strongly general
  position maps on `|K|` (`IsStrongGP.isPieceInjOn`) and maps in general position relative to a
  background on a PL ball (`GPRel.isPieceInjOn`).
* `IsPieceInjOn.congr`, `.union`, `.comp`.
* `isGP_of_localized'`: `isGP_of_localized` with coincidences over `U` allowed, provided each
  of them is a coincidence of the old map near which the two maps agree.
-/

noncomputable section

open Set Filter Topology Module

namespace AdmissiblePrescribable

/-! ### Auxiliary facts on convex polyhedra and PL maps -/

section Aux

/-- The empty set is a convex polyhedron. -/
private theorem isConvexPolyhedron_empty {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] : TauCeti.IsConvexPolyhedron (∅ : Set E) := by
  convert TauCeti.isConvexPolyhedron_setOf_le (ContinuousAffineMap.const ℝ E (1 : ℝ)) using 1
  ext x
  simp

/-- A finite intersection of convex polyhedra is a convex polyhedron. -/
private theorem isConvexPolyhedron_iInter {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {κ : Type*} [Finite κ] {C : κ → Set E}
    (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i)) : TauCeti.IsConvexPolyhedron (⋂ i, C i) := by
  choose m g hg using fun i => TauCeti.isConvexPolyhedron_iff.1 (hC i)
  convert TauCeti.isConvexPolyhedron_setOf_forall (ι := Σ i, Fin (m i)) (fun q => g q.1 q.2)
    using 1
  ext x
  simp only [mem_iInter, mem_ofPred_eq, Sigma.forall]
  exact forall_congr' fun i => by rw [hg i]; rfl

/-- A map into a finite product is PL if its components are. -/
private theorem isPiecewiseAffineOn_pi {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {m : ℕ}
    {f : E → Fin m → G} {s : Set E} (h : ∀ j, TauCeti.IsPiecewiseAffineOn (fun x => f x j) s) :
    TauCeti.IsPiecewiseAffineOn f s := by
  choose n C A hC hcov heq using fun j => TauCeti.isPiecewiseAffineOn_iff.1 (h j)
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := (j : Fin m) → Fin (n j))
    (C := fun σ => ⋂ j, C j (σ j))
    (A := fun σ => ⟨AffineMap.pi fun j => (A j (σ j)).toAffineMap,
      (AffineMap.pi fun j => (A j (σ j)).toAffineMap).continuous_of_finiteDimensional⟩)
    (fun σ => isConvexPolyhedron_iInter fun j => hC j (σ j)) ?_ ?_
  · intro x hx
    choose σ hσ using fun j => mem_iUnion.1 (hcov j hx)
    exact mem_iUnion.2 ⟨σ, mem_iInter.2 hσ⟩
  · intro σ x hx
    funext j
    exact heq j (σ j) ⟨hx.1, mem_iInter.1 hx.2 j⟩

/-- The constructor of `IsPieceInjOn` for a cover indexed by an arbitrary finite type. -/
private theorem isPieceInjOn_of_finite {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {h : E → F} {A : Set E} {κ : Type*} [Finite κ] {C : κ → Set E}
    (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i)) (hcov : A ⊆ ⋃ i, C i)
    (hinj : ∀ i, InjOn h (A ∩ C i)) : IsPieceInjOn h A := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨n, fun k => C (e.symm k), fun k => hC _, ?_, fun k => hinj _⟩
  rwa [e.symm.surjective.iUnion_comp fun i => C i]

end Aux

/-! ### Dimension under PL maps -/

section Dim

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A nonempty convex set contains a ball of its affine span (its intrinsic interior is
nonempty). -/
private theorem exists_ball_affineSpan_subset {X : Set E} (hX : Convex ℝ X) (hne : X.Nonempty) :
    ∃ z ∈ X, ∃ ε > 0, ∀ v ∈ affineSpan ℝ X, dist v z < ε → v ∈ X := by
  obtain ⟨z, hz⟩ := hne.intrinsicInterior hX
  rw [mem_intrinsicInterior] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
  obtain ⟨ε, hε, hball⟩ := hy
  refine ⟨y, hball (Metric.mem_ball_self hε), ε, hε, fun v hv hd => ?_⟩
  exact hball (show (⟨v, hv⟩ : affineSpan ℝ X) ∈ Metric.ball y ε from hd)

/-- An affine map injective on a convex set `X` is injective on the directions of `X`; so if it
maps `X` into `P`, then `dim X ≤ dim P`. -/
private theorem finrank_vectorSpan_le_of_injOn {X : Set E} (hX : Convex ℝ X) (A : E →ᵃ[ℝ] F)
    (hA : InjOn A X) {P : AffineSubspace ℝ F} (hXP : A '' X ⊆ P) :
    finrank ℝ (vectorSpan ℝ X) ≤ finrank ℝ P.direction := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · rw [vectorSpan_empty, finrank_bot]
    exact Nat.zero_le _
  obtain ⟨z, hzX, ε, hε, hball⟩ := exists_ball_affineSpan_subset hX hne
  have hinj : Function.Injective (A.linear.domRestrict (vectorSpan ℝ X)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, hv⟩ hAv
    have hAv' : A.linear v = 0 := by simpa using hAv
    set t : ℝ := ε / (2 * (‖v‖ + 1)) with ht_def
    have ht : 0 < t := by positivity
    have hmemS : t • v +ᵥ z ∈ affineSpan ℝ X :=
      AffineSubspace.vadd_mem_of_mem_direction
        (by rw [direction_affineSpan]; exact Submodule.smul_mem _ t hv)
        (subset_affineSpan _ _ hzX)
    have hdist : dist (t • v +ᵥ z) z < ε := by
      rw [dist_vadd_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ht_def]
      have h1 : 0 ≤ ‖v‖ := norm_nonneg v
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have hmem : t • v +ᵥ z ∈ X := hball _ hmemS hdist
    have hAeq : A (t • v +ᵥ z) = A z := by
      rw [A.map_vadd, map_smul, hAv', smul_zero, zero_vadd]
    have heq := hA hmem hzX hAeq
    rw [vadd_eq_add, add_eq_right, smul_eq_zero] at heq
    rcases heq with h | h
    · exact absurd h ht.ne'
    · exact Subtype.ext h
  have hmap : Submodule.map A.linear (vectorSpan ℝ X) ≤ P.direction := by
    rw [AffineMap.map_vectorSpan, AffineSubspace.direction_eq_vectorSpan]
    exact vectorSpan_mono ℝ hXP
  calc finrank ℝ (vectorSpan ℝ X)
      = finrank ℝ (LinearMap.range (A.linear.domRestrict (vectorSpan ℝ X))) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ = finrank ℝ (Submodule.map A.linear (vectorSpan ℝ X)) := by
        rw [LinearMap.range_domRestrict]
    _ ≤ finrank ℝ P.direction := Submodule.finrank_mono hmap

omit [FiniteDimensional ℝ F] in
/-- PL images do not raise the dimension. -/
theorem DimLE.image_of_isPiecewiseAffineOn {g : E → F} {V S : Set E}
    (hg : TauCeti.IsPiecewiseAffineOn g V) (hSV : S ⊆ V) {k : ℤ} (hS : DimLE S k) :
    DimLE (g '' S) k := by
  obtain ⟨n, C, A, -, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hg
  have hsub : g '' S ⊆ ⋃ i ∈ (univ : Set (Fin n)), (A i).toAffineMap '' S := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hSV hx))
    exact mem_biUnion (mem_univ i) ⟨x, hx, (heq i ⟨hSV hx, hi⟩).symm⟩
  exact (DimLE.biUnion finite_univ fun i _ => hS.image (A i).toAffineMap).mono hsub le_rfl

/-- Preimages under a PL map injective on a convex set do not raise the dimension. -/
theorem DimLE.inter_preimage {g : E → F} {V : Set E} (hV : Convex ℝ V)
    (hg : TauCeti.IsPiecewiseAffineOn g V) (hinj : InjOn g V) {S : Set F} {k : ℤ}
    (hS : DimLE S k) : DimLE (V ∩ g ⁻¹' S) k := by
  obtain ⟨n, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hg
  obtain ⟨m, P, hSP, hP⟩ := hS
  set X : Fin n × Fin m → Set E := fun q => V ∩ C q.1 ∩ (A q.1) ⁻¹' (P q.2)
  have hsub : V ∩ g ⁻¹' S ⊆ ⋃ q ∈ (univ : Set (Fin n × Fin m)), X q := by
    rintro x ⟨hxV, hxS⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hxV)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hSP hxS)
    refine mem_biUnion (mem_univ (i, j)) ⟨⟨hxV, hi⟩, ?_⟩
    rw [mem_preimage, ← heq i ⟨hxV, hi⟩]
    exact hj
  refine (DimLE.biUnion finite_univ fun q _ => ?_).mono hsub le_rfl
  refine dimLE_of_subset (P := affineSpan ℝ (X q)) (subset_affineSpan _ _) ?_
  rw [direction_affineSpan]
  have hconv : Convex ℝ (X q) :=
    (hV.inter (hC q.1).convex).inter ((P q.2).convex.affine_preimage (A q.1).toAffineMap)
  have hinjX : InjOn (A q.1).toAffineMap (X q) := fun x hx y hy hxy =>
    hinj hx.1.1 hy.1.1 (by
      rw [heq _ ⟨hx.1.1, hx.1.2⟩, heq _ ⟨hy.1.1, hy.1.2⟩]
      exact hxy)
  have hmaps : (A q.1).toAffineMap '' X q ⊆ P q.2 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  exact le_trans (by exact_mod_cast finrank_vectorSpan_le_of_injOn hconv _ hinjX hmaps) (hP q.2)

end Dim

/-! ### Relative general position -/

section Rel

variable {M p d : ℕ} {ι : Type*} {C : ι → Set (Fin M → ℝ)} {n : ι → ℕ}

/-- **Gluing.** Let `h = Z` on `W` and `h ∘ T = F` on `b`, with `T` PL and injective, and let
every cell meeting `T(b)` have dimension `≥ p`. If `Z` is in general position on `W` and `F`
relative to it, then `h` is in general position on `W ∪ T(b)`. -/
theorem gpOn_union_of_gpRel {Z h : (Fin M → ℝ) → Fin d → ℝ} {W : Set (Fin M → ℝ)}
    {b : Set (Fin p → ℝ)} {F : (Fin p → ℝ) → Fin d → ℝ} {T : (Fin p → ℝ) → Fin M → ℝ}
    (hT : TauCeti.IsPiecewiseAffineOn T univ) (hTinj : Function.Injective T)
    (hZ : EqOn h Z W) (hF : ∀ u ∈ b, h (T u) = F u)
    (hn : ∀ i, ∀ u ∈ b, T u ∈ C i → p ≤ n i) (hgp : GPOn C n Z W) (hrel : GPRel b F C n Z W) :
    GPOn C n h (W ∪ T '' b) := by
  classical
  intro m k hm
  -- split the multiple points according to the set `J` of indices over `T(b)`
  have hsub : multiSet C h (W ∪ T '' b) k ⊆ ⋃ J ∈ (univ : Set (Finset (Fin m))),
      {z | z ∈ multiSet C h (W ∪ T '' b) k ∧ ∀ j, z j ∈ T '' b ↔ j ∈ J} := by
    intro z hz
    exact mem_biUnion (mem_univ (Finset.univ.filter fun j => z j ∈ T '' b))
      ⟨hz, fun j => by simp⟩
  refine (DimLE.biUnion finite_univ fun J _ => ?_).mono hsub le_rfl
  rcases Set.eq_empty_or_nonempty
      {z | z ∈ multiSet C h (W ∪ T '' b) k ∧ ∀ j, z j ∈ T '' b ↔ j ∈ J} with
    hemp | ⟨z₀, hz₀, hz₀J⟩
  · rw [hemp]
    exact dimLE_empty _
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · -- no point over `T(b)`: multiple points of `Z` on `W`
    refine (hgp m k hm).mono (fun z hz => ?_) le_rfl
    obtain ⟨hz, hzJ⟩ := hz
    have hzW : ∀ j, z j ∈ W := fun j =>
      (hz.1 j).2.resolve_right fun h' => by simpa using (hzJ j).1 h'
    refine ⟨fun j => ⟨(hz.1 j).1, hzW j⟩, hz.2.1, fun j l => ?_⟩
    rw [← hZ (hzW j), ← hZ (hzW l)]
    exact hz.2.2 j l
  -- `a = #J` points over `T(b)` and `c = #Jᶜ` points of `W`
  set a := J.card with ha_def
  set c := Jᶜ.card with hc_def
  have hac : a + c = m := by rw [ha_def, hc_def, Finset.card_add_card_compl, Fintype.card_fin]
  let eJ : Fin a ≃ J := J.equivFin.symm
  let eW : Fin c ≃ (Jᶜ : Finset (Fin m)) := (Jᶜ).equivFin.symm
  let Φ : (Fin a → Fin p → ℝ) × (Fin c → Fin M → ℝ) → Fin m → Fin M → ℝ := fun q j =>
    if hj : j ∈ J then T (q.1 (J.equivFin ⟨j, hj⟩))
    else q.2 ((Jᶜ).equivFin ⟨j, Finset.mem_compl.2 hj⟩)
  have hΦ : TauCeti.IsPiecewiseAffineOn Φ univ := by
    refine isPiecewiseAffineOn_pi fun j => ?_
    by_cases hj : j ∈ J
    · refine (hT.comp (TauCeti.isPiecewiseAffineOn_continuousAffineMap
        ((ContinuousLinearMap.proj (J.equivFin ⟨j, hj⟩)).comp
          (ContinuousLinearMap.fst ℝ _ _)).toContinuousAffineMap univ)
        (mapsTo_univ _ _)).congr fun q _ => ?_
      simp [Φ, hj]
    · refine (TauCeti.isPiecewiseAffineOn_continuousAffineMap
        ((ContinuousLinearMap.proj ((Jᶜ).equivFin ⟨j, Finset.mem_compl.2 hj⟩)).comp
          (ContinuousLinearMap.snd ℝ _ _)).toContinuousAffineMap univ).congr fun q _ => ?_
      simp [Φ, hj]
  have hdim := (hrel a c (fun i => k (eW i)) (Finset.card_pos.2 hJne)
    (by omega)).image_of_isPiecewiseAffineOn hΦ (subset_univ _)
  refine hdim.mono ?_ ?_
  · rintro z ⟨hz, hzJ⟩
    have hzT : ∀ i, z (eJ i) ∈ T '' b := fun i => (hzJ _).2 (eJ i).2
    have hzW : ∀ i, z (eW i) ∈ W := fun i =>
      (hz.1 _).2.resolve_right fun h' => Finset.mem_compl.1 (eW i).2 ((hzJ _).1 h')
    have hinv : ∀ i, T (Function.invFun T (z (eJ i))) = z (eJ i) := fun i =>
      Function.invFun_eq (by obtain ⟨u, -, hu⟩ := hzT i; exact ⟨u, hu⟩)
    have hinvb : ∀ i, Function.invFun T (z (eJ i)) ∈ b := fun i => by
      obtain ⟨u, hu, hTu⟩ := hzT i
      rw [← hTu, Function.leftInverse_invFun hTinj u]
      exact hu
    have hhF : ∀ i, F (Function.invFun T (z (eJ i))) = h (z (eJ i)) := fun i => by
      rw [← hF _ (hinvb i), hinv]
    refine ⟨(fun i => Function.invFun T (z (eJ i)), fun i => z (eW i)),
      ⟨hinvb, fun i i' hii' => ?_, fun i => ⟨(hz.1 _).1, hzW i⟩, fun i i' hii' => ?_,
        fun i i' => ?_, fun i j => ?_⟩, ?_⟩
    · have h1 : z (eJ i) = z (eJ i') := by
        rw [← hinv i, ← hinv i']
        exact congrArg T hii'
      exact eJ.injective (Subtype.ext (hz.2.1 h1))
    · exact eW.injective (Subtype.ext (hz.2.1 hii'))
    · simp only
      rw [hhF, hhF]
      exact hz.2.2 _ _
    · simp only
      rw [hhF, ← hZ (hzW j)]
      exact hz.2.2 _ _
    · funext j
      by_cases hj : j ∈ J
      · simp only [Φ, hj, ↓reduceDIte]
        have : (eJ (J.equivFin ⟨j, hj⟩) : Fin m) = j := by simp [eJ]
        rw [hinv, this]
      · simp only [Φ, hj, ↓reduceDIte]
        have : (eW ((Jᶜ).equivFin ⟨j, Finset.mem_compl.2 hj⟩) : Fin m) = j := by simp [eW]
        rw [this]
  · -- the dimension count
    have hsumW : ∑ i : Fin c, (n (k (eW i)) : ℤ) = ∑ j ∈ Jᶜ, (n (k j) : ℤ) := by
      rw [Equiv.sum_comp eW (fun x => (n (k x) : ℤ)),
        Finset.sum_coe_sort Jᶜ (fun j => (n (k j) : ℤ))]
    have hsumJ : (a : ℤ) * p ≤ ∑ j ∈ J, (n (k j) : ℤ) := by
      have := Finset.card_nsmul_le_sum J (fun j => (n (k j) : ℤ)) (p : ℤ) fun j hj => by
        obtain ⟨u, hu, hTu⟩ := (hz₀J j).2 hj
        have hC := (hz₀.1 j).1
        rw [← hTu] at hC
        exact_mod_cast hn (k j) u hu hC
      rwa [nsmul_eq_mul] at this
    have hsum := Finset.sum_add_sum_compl J (fun j => (n (k j) : ℤ))
    have hac' : (a : ℤ) + c = m := by exact_mod_cast hac
    rw [hsumW, hac', ← hsum]
    linarith

/-- **Pulling back.** If `Z` is in general position on `W ∪ T(b)`, `T` PL and injective,
`T(b)` disjoint from `W` and inside a cell of dimension `p`, then `Z ∘ T` on `b` is in general
position relative to `Z` on `W`. -/
theorem gpRel_of_gpOn {Z : (Fin M → ℝ) → Fin d → ℝ} {W : Set (Fin M → ℝ)}
    {b : Set (Fin p → ℝ)} {T : (Fin p → ℝ) → Fin M → ℝ}
    (hT : TauCeti.IsPiecewiseAffineOn T univ) (hTinj : Function.Injective T)
    (hW : Disjoint W (T '' b)) (hgp : GPOn C n Z (W ∪ T '' b)) (i₀ : ι) (hi₀ : T '' b ⊆ C i₀)
    (hn : n i₀ = p) : GPRel b (Z ∘ T) C n Z W := by
  intro a c k ha hac
  let Ψ : (Fin a → Fin p → ℝ) × (Fin c → Fin M → ℝ) → Fin (a + c) → Fin M → ℝ :=
    fun q => Fin.append (fun i => T (q.1 i)) q.2
  have hΨ : TauCeti.IsPiecewiseAffineOn Ψ univ := by
    refine isPiecewiseAffineOn_pi fun j => ?_
    induction j using Fin.addCases with
    | left i =>
      refine (hT.comp (TauCeti.isPiecewiseAffineOn_continuousAffineMap
        ((ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.fst ℝ _ _)).toContinuousAffineMap univ)
        (mapsTo_univ _ _)).congr fun q _ => ?_
      simp [Ψ]
    | right i =>
      refine (TauCeti.isPiecewiseAffineOn_continuousAffineMap
        ((ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.snd ℝ _ _)).toContinuousAffineMap univ).congr fun q _ => ?_
      simp [Ψ]
  have hΨinj : InjOn Ψ univ := by
    rintro ⟨u, w⟩ - ⟨u', w'⟩ - hq
    have h1 : ∀ i, T (u i) = T (u' i) := fun i => by
      simpa [Ψ] using congr_fun hq (Fin.castAdd c i)
    have h2 : ∀ i, w i = w' i := fun i => by
      simpa [Ψ] using congr_fun hq (Fin.natAdd a i)
    exact Prod.ext (funext fun i => hTinj (h1 i)) (funext h2)
  let k' : Fin (a + c) → ι := Fin.append (fun _ => i₀) k
  have hsub : relMultiSet b (Z ∘ T) C Z W a k ⊆ univ ∩ Ψ ⁻¹' multiSet C Z (W ∪ T '' b) k' := by
    rintro ⟨u, w⟩ ⟨hub, huinj, hwC, hwinj, huu, huw⟩
    have hTW : ∀ i i', T (u i) ≠ w i' := fun i i' he =>
      Set.disjoint_left.1 hW (hwC i').2 ⟨u i, hub i, he⟩
    refine ⟨mem_univ _, fun j => ?_, fun j l hjl => ?_, fun j l => ?_⟩
    · induction j using Fin.addCases with
      | left i =>
        simp only [Ψ, k', Fin.append_left]
        exact ⟨hi₀ ⟨u i, hub i, rfl⟩, Or.inr ⟨u i, hub i, rfl⟩⟩
      | right i =>
        simp only [Ψ, k', Fin.append_right]
        exact ⟨(hwC i).1, Or.inl (hwC i).2⟩
    · induction j using Fin.addCases with
      | left i =>
        induction l using Fin.addCases with
        | left i' =>
          simp only [Ψ, Fin.append_left] at hjl
          rw [huinj (hTinj hjl)]
        | right i' =>
          simp only [Ψ, Fin.append_left, Fin.append_right] at hjl
          exact absurd hjl (hTW i i')
      | right i =>
        induction l using Fin.addCases with
        | left i' =>
          simp only [Ψ, Fin.append_left, Fin.append_right] at hjl
          exact absurd hjl.symm (hTW i' i)
        | right i' =>
          simp only [Ψ, Fin.append_right] at hjl
          rw [hwinj hjl]
    · have hall : ∀ j, Z (Ψ (u, w) j) = Z (T (u ⟨0, ha⟩)) := by
        intro j
        induction j using Fin.addCases with
        | left i =>
          simp only [Ψ, Fin.append_left]
          exact huu i _
        | right i =>
          simp only [Ψ, Fin.append_right]
          exact (huw _ i).symm
      rw [hall j, hall l]
  refine ((hgp (a + c) k' hac).inter_preimage convex_univ hΨ hΨinj).mono hsub (le_of_eq ?_)
  rw [Fin.sum_univ_add]
  simp only [k', Fin.append_left, Fin.append_right, hn, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  ring

end Rel

/-! ### Non-degeneracy -/

section NonDegen

variable {M d : ℕ}

/-- **Non-degeneracy from the double points.** Let `B` lie in an affine subspace `L` and be the
closure of its interior relative to `L`, and let `h` be PL on `B`. If the pairs of distinct
points of `B` with one image form a set of dimension `< dim L + 1`, then `h` is non-degenerate on
`B`: an affine piece with a kernel direction inside `L` would carry a `(dim L + 1)`-dimensional
family of such pairs. -/
theorem isPieceInjOn_of_dimLE_pairs {h : (Fin M → ℝ) → Fin d → ℝ} {B : Set (Fin M → ℝ)}
    (L : AffineSubspace ℝ (Fin M → ℝ)) (hBL : B ⊆ L)
    (hB : B ⊆ closure {u | u ∈ B ∧ ∀ᶠ v in 𝓝 u, v ∈ L → v ∈ B})
    (hh : TauCeti.IsPiecewiseAffineOn h B) {k : ℤ} (hk : k < finrank ℝ L.direction + 1)
    (hpairs : DimLE {z : Fin 2 → Fin M → ℝ | z 0 ∈ B ∧ z 1 ∈ B ∧ z 0 ≠ z 1 ∧ h (z 0) = h (z 1)}
      k) :
    IsPieceInjOn h B := by
  classical
  -- degenerate case: `L` has at most one point
  by_cases hL : L.direction = ⊥
  · refine ⟨1, fun _ => univ, fun _ => TauCeti.isConvexPolyhedron_univ,
      fun x _ => mem_iUnion.2 ⟨0, mem_univ _⟩, fun _ x hx y hy _ => ?_⟩
    have hxy := AffineSubspace.vsub_mem_direction (hBL hx.1) (hBL hy.1)
    rw [hL, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hxy
    exact hxy
  obtain ⟨nC, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hh
  -- the fat pieces: those containing a ball of `L` inside `B`
  let fat : Set (Fin nC) := {i | ∃ u ∈ L, ∃ ε > 0, ∀ v ∈ L, dist v u < ε → v ∈ B ∧ v ∈ C i}
  -- (a) on a fat piece, the affine map is injective on `L`
  have hfat_inj : ∀ i ∈ fat, ∀ x ∈ L, ∀ y ∈ L, A i x = A i y → x = y := by
    rintro i ⟨u, huL, ε, hε, hball⟩ x hx y hy hxy
    by_contra hne
    have hvL : x - y ∈ L.direction := AffineSubspace.vsub_mem_direction hx hy
    have hv0 : x - y ≠ 0 := sub_ne_zero.2 hne
    have hlin : (A i).linear (x - y) = 0 := by
      have h1 : A i x = (A i).linear (x - y) + A i y := by
        have := (A i).toAffineMap.map_vadd y (x - y)
        rwa [vadd_eq_add, sub_add_cancel, vadd_eq_add] at this
      rw [hxy] at h1
      exact add_eq_right.1 h1.symm
    generalize x - y = v at hvL hv0 hlin
    have hAv : ∀ (c : ℝ) (q : Fin M → ℝ), A i (c • v + q) = A i q := by
      intro c q
      have := (A i).toAffineMap.map_vadd q (c • v)
      rwa [vadd_eq_add, map_smul, hlin, smul_zero, vadd_eq_add, zero_add] at this
    -- the pairs `(z, z + t • v)` fill a relatively open part of a `(dim L + 1)`-space
    let φ : L.direction × ℝ →ₗ[ℝ] (Fin 2 → Fin M → ℝ) :=
      LinearMap.pi ![L.direction.subtype ∘ₗ LinearMap.fst ℝ _ _,
        L.direction.subtype ∘ₗ LinearMap.fst ℝ _ _ + (LinearMap.snd ℝ _ ℝ).smulRight v]
    have hφ0 : ∀ q, φ q 0 = q.1 := fun q => by simp [φ]
    have hφ1 : ∀ q, φ q 1 = q.1 + q.2 • v := fun q => by simp [φ]
    have hφinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨x', s⟩ hq
      have h0 : (x' : Fin M → ℝ) = 0 := by simpa [hφ0] using congr_fun hq 0
      have h1 : (x' : Fin M → ℝ) + s • v = 0 := by simpa [hφ1] using congr_fun hq 1
      rw [h0, zero_add, smul_eq_zero] at h1
      have hs : s = 0 := h1.resolve_right hv0
      simp only [Prod.mk_eq_zero]
      exact ⟨Subtype.ext h0, hs⟩
    have hrank : finrank ℝ (LinearMap.range φ) = finrank ℝ L.direction + 1 := by
      rw [LinearMap.finrank_range_of_inj hφinj, Module.finrank_prod, Module.finrank_self]
    obtain ⟨nQ, Q, hpQ, hQk⟩ := hpairs
    have hQ : ∀ l, ¬ LinearMap.range φ ≤ (Q l).direction := by
      intro l hle
      have h1 := Submodule.finrank_mono hle
      rw [hrank] at h1
      have h2 : ((finrank ℝ L.direction + 1 : ℕ) : ℤ) ≤ finrank ℝ (Q l).direction := by
        exact_mod_cast h1
      push_cast at h2
      linarith [hQk l]
    set t₀ : ℝ := ε / (2 * (‖v‖ + 1)) with ht₀_def
    have ht₀ : 0 < t₀ := by positivity
    have ht₀v : t₀ * ‖v‖ < ε := by
      rw [ht₀_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    have hO : ∀ w ∈ LinearMap.range φ, ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, ![u, u + t₀ • v] + t • w ∈
        {z : Fin 2 → Fin M → ℝ | z 0 ∈ B ∧ z 1 ∈ B ∧ z 0 ≠ z 1 ∧ h (z 0) = h (z 1)} := by
      rintro w ⟨⟨x', s⟩, rfl⟩
      have hx'L : (x' : Fin M → ℝ) ∈ L.direction := x'.2
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), dist (u + t • (x' : Fin M → ℝ)) u < ε ∧
          dist ((t₀ + t * s) • v + (u + t • (x' : Fin M → ℝ))) u < ε ∧ t₀ + t * s ≠ 0 := by
        refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
        · have hcont : Continuous fun t : ℝ => dist (u + t • (x' : Fin M → ℝ)) u := by fun_prop
          refine (hcont.tendsto 0).eventually (gt_mem_nhds ?_)
          simpa using hε
        · have hcont : Continuous fun t : ℝ =>
              dist ((t₀ + t * s) • v + (u + t • (x' : Fin M → ℝ))) u := by fun_prop
          refine (hcont.tendsto 0).eventually (gt_mem_nhds ?_)
          simpa [dist_eq_norm, norm_smul, abs_of_pos ht₀] using ht₀v
        · have hcont : Continuous fun t : ℝ => t₀ + t * s := by fun_prop
          exact (hcont.tendsto 0).eventually_ne (by simpa using ht₀.ne')
      obtain ⟨δ, hδ, hδt⟩ := Metric.eventually_nhds_iff.1 hev
      refine ⟨δ, hδ, fun t ht => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hδt (show dist t 0 < δ by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2)
      have hz0L : u + t • (x' : Fin M → ℝ) ∈ L := by
        have := AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem t hx'L) huL
        rwa [vadd_eq_add, add_comm] at this
      have hz1L : (t₀ + t * s) • v + (u + t • (x' : Fin M → ℝ)) ∈ L := by
        have := AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem (t₀ + t * s) hvL)
          hz0L
        rwa [vadd_eq_add] at this
      obtain ⟨hB0, hC0⟩ := hball _ hz0L h1
      obtain ⟨hB1, hC1⟩ := hball _ hz1L h2
      have e0 : (![u, u + t₀ • v] + t • φ (x', s)) 0 = u + t • (x' : Fin M → ℝ) := by
        simp [hφ0]
      have e1 : (![u, u + t₀ • v] + t • φ (x', s)) 1 =
          (t₀ + t * s) • v + (u + t • (x' : Fin M → ℝ)) := by
        simp only [Pi.add_apply, Pi.smul_apply, hφ1, Matrix.cons_val_one, Matrix.cons_val_zero]
        module
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [e0]
        exact hB0
      · rw [e1]
        exact hB1
      · rw [e0, e1]
        intro he
        rcases smul_eq_zero.1 (add_eq_right.1 he.symm) with h' | h'
        · exact h3 h'
        · exact hv0 h'
      · rw [e0, e1, heq i ⟨hB0, hC0⟩, heq i ⟨hB1, hC1⟩, hAv]
    obtain ⟨c, hcO, hc⟩ := exists_mem_forall_not_mem hO Q hQ
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hpQ hcO)
    exact hc l hl
  -- (b) every point of the relative interior of `B` lies in a fat piece
  have hfat_closed : IsClosed (⋃ i ∈ fat, C i) :=
    (Set.toFinite fat).isClosed_biUnion fun i _ => (hC i).isClosed
  have hrel : ∀ u, u ∈ B → (∀ᶠ v in 𝓝 u, v ∈ L → v ∈ B) → u ∈ ⋃ i ∈ fat, C i := by
    intro u huB hu
    by_contra hnot
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (hu.and (hfat_closed.isOpen_compl.mem_nhds hnot))
    -- `O = L ∩ ball(u, ε)` lies in `B` and misses the fat pieces
    set O : Set (Fin M → ℝ) := (L : Set (Fin M → ℝ)) ∩ Metric.ball u ε
    have hOB : ∀ v ∈ O, v ∈ B ∧ v ∉ ⋃ i ∈ fat, C i := fun v hv =>
      ⟨(hball (Metric.mem_ball.1 hv.2)).1 hv.1, (hball (Metric.mem_ball.1 hv.2)).2⟩
    -- so every piece meets `O` in a proper affine subspace of `L`
    have hQ : ∀ i, ¬ L.direction ≤ (affineSpan ℝ (C i ∩ O)).direction := by
      intro i hle
      rcases (C i ∩ O).eq_empty_or_nonempty with he | hne
      · rw [he, AffineSubspace.span_empty, AffineSubspace.direction_bot] at hle
        exact hL (le_bot_iff.1 hle)
      · have hconv : Convex ℝ (C i ∩ O) := (hC i).convex.inter (L.convex.inter (convex_ball u ε))
        obtain ⟨z, hz, δ, hδ, hzball⟩ := exists_ball_affineSpan_subset hconv hne
        have hle' : affineSpan ℝ (C i ∩ O) ≤ L := affineSpan_le.2 fun v hv => hv.2.1
        have hspan : affineSpan ℝ (C i ∩ O) = L :=
          AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
            (le_antisymm (AffineSubspace.direction_le hle') hle) ((affineSpan_nonempty ℝ).2 hne)
            hle'
        have hfat : i ∈ fat := ⟨z, hz.2.1, δ, hδ, fun v hv hdv => by
          have hv' := hzball v (by rw [hspan]; exact hv) hdv
          exact ⟨(hOB v hv'.2).1, hv'.1⟩⟩
        exact (hOB z hz.2).2 (mem_biUnion hfat hz.1)
    have hO : ∀ w ∈ L.direction, ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, u + t • w ∈ O := by
      intro w hw
      refine ⟨ε / (‖w‖ + 1), by positivity, fun t ht => ⟨?_, ?_⟩⟩
      · have := AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem t hw) (hBL huB)
        rwa [vadd_eq_add, add_comm] at this
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht.1]
        have := ht.2
        rw [lt_div_iff₀ (by positivity)] at this
        nlinarith [norm_nonneg w]
    obtain ⟨c, hcO, hc⟩ := exists_mem_forall_not_mem hO (fun i => affineSpan ℝ (C i ∩ O)) hQ
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hOB c hcO).1)
    exact hc i (subset_affineSpan _ _ ⟨hi, hcO⟩)
  have hcovfat : B ⊆ ⋃ i ∈ fat, C i :=
    hB.trans (closure_minimal (fun u hu => hrel u hu.1 hu.2) hfat_closed)
  refine ⟨nC, fun i => if i ∈ fat then C i else ∅, fun i => ?_, fun x hx => ?_, fun i => ?_⟩
  · dsimp only
    split_ifs
    · exact hC i
    · exact isConvexPolyhedron_empty
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcovfat hx)
    exact mem_iUnion.2 ⟨i, by simpa only [hi, ↓reduceIte] using hxi⟩
  · by_cases hi : i ∈ fat
    · simp only [hi, ↓reduceIte]
      intro x hx y hy hxy
      exact hfat_inj i hi x (hBL hx.1) y (hBL hy.1) (by rw [← heq i hx, ← heq i hy]; exact hxy)
    · simp only [hi, ↓reduceIte, inter_empty]
      exact injOn_empty _

theorem IsPieceInjOn.congr {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {f g : E → F} {A : Set E} (h : IsPieceInjOn f A) (hfg : EqOn f g A) : IsPieceInjOn g A := by
  obtain ⟨n, C, hC, hcov, hinj⟩ := h
  exact ⟨n, C, hC, hcov, fun i => (hinj i).congr (hfg.mono inter_subset_left)⟩

theorem IsPieceInjOn.mono {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {f : E → F} {A B : Set E} (h : IsPieceInjOn f A) (hBA : B ⊆ A) : IsPieceInjOn f B := by
  obtain ⟨n, C, hC, hcov, hinj⟩ := h
  exact ⟨n, C, hC, hBA.trans hcov, fun i => (hinj i).mono (inter_subset_inter_left _ hBA)⟩

theorem IsPieceInjOn.union {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {f : E → F} {A B : Set E}
    (hA : IsPieceInjOn f A) (hB : IsPieceInjOn f B) (hAp : IsPolyhedron A)
    (hBp : IsPolyhedron B) : IsPieceInjOn f (A ∪ B) := by
  obtain ⟨n, C, hC, hAC, hinjA⟩ := hA
  obtain ⟨m, D, hD, hBD, hinjB⟩ := hB
  obtain ⟨n', A', hA', rfl⟩ := hAp
  obtain ⟨m', B', hB', rfl⟩ := hBp
  refine isPieceInjOn_of_finite (κ := (Fin n × Fin n') ⊕ (Fin m × Fin m'))
    (C := Sum.elim (fun q => C q.1 ∩ A' q.2) (fun q => D q.1 ∩ B' q.2)) ?_ ?_ ?_
  · rintro (q | q)
    · exact (hC q.1).inter (hA' q.2)
    · exact (hD q.1).inter (hB' q.2)
  · rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hAC hx)
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨.inl (i, j), hi, hj⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hBD hx)
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨.inr (i, j), hi, hj⟩
  · rintro (q | q) x hx y hy hxy
    · exact hinjA q.1 ⟨mem_iUnion.2 ⟨q.2, hx.2.2⟩, hx.2.1⟩ ⟨mem_iUnion.2 ⟨q.2, hy.2.2⟩, hy.2.1⟩
        hxy
    · exact hinjB q.1 ⟨mem_iUnion.2 ⟨q.2, hx.2.2⟩, hx.2.1⟩ ⟨mem_iUnion.2 ⟨q.2, hy.2.2⟩, hy.2.1⟩
        hxy

/-- A non-degenerate map composed with a PL map injective on `S` and mapping `S` into its domain
is non-degenerate on `S`. -/
theorem IsPieceInjOn.comp {p : ℕ} {F : (Fin p → ℝ) → Fin d → ℝ} {b : Set (Fin p → ℝ)}
    {Tinv : (Fin M → ℝ) → Fin p → ℝ} {S : Set (Fin M → ℝ)} (hF : IsPieceInjOn F b)
    (hT : TauCeti.IsPiecewiseAffineOn Tinv S) (hTinj : InjOn Tinv S) (hTS : MapsTo Tinv S b) :
    IsPieceInjOn (F ∘ Tinv) S := by
  obtain ⟨m, D, hD, hbD, hinjF⟩ := hF
  obtain ⟨n, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hT
  refine isPieceInjOn_of_finite (κ := Fin n × Fin m) (C := fun q => C q.1 ∩ A q.1 ⁻¹' D q.2)
    (fun q => (hC q.1).inter ((hD q.2).preimage (A q.1))) (fun x hx => ?_) ?_
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hbD (hTS hx))
    refine mem_iUnion.2 ⟨(i, j), hi, ?_⟩
    rw [mem_preimage, ← heq i ⟨hx, hi⟩]
    exact hj
  · rintro ⟨i, j⟩ x ⟨hx, hxC, hxD⟩ y ⟨hy, hyC, hyD⟩ hxy
    rw [mem_preimage, ← heq i ⟨hx, hxC⟩] at hxD
    rw [mem_preimage, ← heq i ⟨hy, hyC⟩] at hyD
    exact hTinj hx hy (hinjF j ⟨hTS hx, hxD⟩ ⟨hTS hy, hyD⟩ hxy)

variable {N : ℕ}

/-- A nonempty face has a point in its open face (its barycenter). -/
private theorem exists_mem_openFace {σ : Finset (Fin (N + 1))} (hσ : σ.Nonempty) :
    ∃ c, c ∈ openFace σ := by
  classical
  have hpos : (0 : ℝ) < σ.card := Nat.cast_pos.2 hσ.card_pos
  refine ⟨fun w => if w ∈ σ then 1 / (σ.card : ℝ) else 0,
    mem_openFace_of_pos (fun u hu => ?_) (fun u hu => ?_) ?_⟩
  · simp only [hu, ↓reduceIte]
    positivity
  · simp only [hu, ↓reduceIte]
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp

/-- A closed face is contained in the closure of its open face. -/
private theorem face_subset_closure_openFace {σ : Finset (Fin (N + 1))} (hσ : σ.Nonempty) :
    face σ ⊆ closure (openFace σ) := by
  obtain ⟨c, hc⟩ := exists_mem_openFace hσ
  intro x hx
  have hseg : openSegment ℝ x c ⊆ openFace σ := by
    rintro _ ⟨a, a', ha, ha', haa, rfl⟩
    refine mem_openFace_of_pos (fun u hu => ?_) (fun u hu => ?_) ?_
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hx.1.1 u))
        (mul_pos ha' (pos_of_mem_openFace hc hu))
    · simp [zero_of_mem_face hx hu, eq_zero_of_mem_openFace hc hu]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.1.2, hc.1.2]
      linarith
  exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ x c))

/-- A map in strong general position is non-degenerate on `|K|` (faces of dimension `≤ d`). -/
theorem IsStrongGP.isPieceInjOn {K : Cx N} {g : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hg : IsStrongGP K g) (hPL : IsPLOn K g) (hK : ∀ ρ ∈ K.faces, ρ.card ≤ d + 1) :
    IsPieceInjOn g K.space := by
  classical
  have hface : ∀ σ : K.faces, IsPieceInjOn g (face (σ : Finset (Fin (N + 1)))) := by
    rintro ⟨σ, hσ⟩
    obtain ⟨c, hc⟩ := exists_mem_openFace (K.nonempty_of_mem σ hσ)
    -- the affine span of the face
    set L : AffineSubspace ℝ (Fin (N + 1) → ℝ) := AffineSubspace.mk' c (faceDir σ) with hL
    have hmemL : ∀ v, v ∈ L ↔ ∑ w, v w = 1 ∧ ∀ w ∉ σ, v w = 0 := by
      intro v
      rw [hL, AffineSubspace.mem_mk', vsub_eq_sub, mem_faceDir]
      have hsum : ∑ w, (v - c) w = ∑ w, v w - 1 := by
        simp [Finset.sum_sub_distrib, hc.1.2]
      rw [hsum, sub_eq_zero]
      refine and_congr_right fun _ => forall₂_congr fun w hw => ?_
      rw [Pi.sub_apply, eq_zero_of_mem_openFace hc hw, sub_zero]
    have hBL : face σ ⊆ L := fun x hx =>
      (hmemL x).2 ⟨hx.1.2, fun w hw => zero_of_mem_face hx hw⟩
    have hrelint : openFace σ ⊆ {u | u ∈ face σ ∧ ∀ᶠ v in 𝓝 u, v ∈ L → v ∈ face σ} := by
      intro u hu
      refine ⟨openFace_subset_face σ hu, ?_⟩
      have hev : ∀ᶠ v in 𝓝 u, ∀ w ∈ σ, 0 < v w := by
        rw [Filter.eventually_all_finset]
        intro w hw
        exact ((continuous_apply w).tendsto u).eventually
          (lt_mem_nhds (pos_of_mem_openFace hu hw))
      filter_upwards [hev] with v hv hvL
      obtain ⟨hsum, hzero⟩ := (hmemL v).1 hvL
      exact openFace_subset_face σ (mem_openFace_of_pos hv hzero hsum)
    have hdimL : ((σ.card : ℤ) - 1) ≤ finrank ℝ L.direction := by
      rw [hL, AffineSubspace.direction_mk']
      exact le_finrank_faceDir σ
    have hσd : (σ.card : ℤ) ≤ d + 1 := by exact_mod_cast hK σ hσ
    refine isPieceInjOn_of_dimLE_pairs (k := 2 * ((σ.card : ℤ) - 1) - d) L hBL
      ((face_subset_closure_openFace (K.nonempty_of_mem σ hσ)).trans (closure_mono hrelint))
      (hPL.isPiecewiseAffineOn.mono (face_subset_space hσ)) (by linarith) ?_
    -- the double points on `σ`
    refine (hg 2 ![σ, σ] le_rfl fun j => ?_).mono ?_ (le_of_eq ?_)
    · fin_cases j <;> exact hσ
    · rintro z ⟨h0, h1, hne, hz⟩
      refine ⟨fun j => ?_, fun i j hij => ?_, fun i j => ?_⟩
      · fin_cases j
        · exact h0
        · exact h1
      · fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hne
        · exact absurd hij.symm hne
        · rfl
      · fin_cases i <;> fin_cases j <;> simp [hz]
    · simp [Fin.sum_univ_two]
      ring
  -- combine the faces
  choose n C hC hcov hinj using hface
  refine isPieceInjOn_of_finite (κ := Σ σ : K.faces, Fin (n σ))
    (C := fun q => face (q.1 : Finset (Fin (N + 1))) ∩ C q.1 q.2)
    (fun q => (isConvexPolyhedron_face _).inter (hC q.1 q.2)) ?_ fun q => ?_
  · intro x hx
    rw [Cx.space_eq_biUnion_face] at hx
    obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ⟨σ, hσ⟩ hxσ)
    exact mem_iUnion.2 ⟨⟨⟨σ, hσ⟩, i⟩, hxσ, hi⟩
  · exact (hinj q.1 q.2).mono inter_subset_right

/-- A map on a PL ball, in general position relative to a background, is non-degenerate. -/
theorem GPRel.isPieceInjOn {p : ℕ} {ι : Type*} {C : ι → Set (Fin M → ℝ)} {n : ι → ℕ}
    {Z : (Fin M → ℝ) → Fin d → ℝ} {W : Set (Fin M → ℝ)} {b : Set (Fin p → ℝ)}
    {F : (Fin p → ℝ) → Fin d → ℝ} (hb : IsPLBall p b) (hF : TauCeti.IsPiecewiseAffineOn F b)
    (hp : p ≤ d) (hrel : GPRel b F C n Z W) : IsPieceInjOn F b := by
  have hdim := hrel 2 0 Fin.elim0 (by norm_num) le_rfl
  have hpairs : DimLE {z : Fin 2 → Fin p → ℝ | z 0 ∈ b ∧ z 1 ∈ b ∧ z 0 ≠ z 1 ∧ F (z 0) = F (z 1)}
      (2 * p - d) := by
    refine (hdim.image (LinearMap.fst ℝ (Fin 2 → Fin p → ℝ)
      (Fin 0 → Fin M → ℝ)).toAffineMap).mono ?_ (le_of_eq ?_)
    · rintro z ⟨h0, h1, hne, hz⟩
      refine ⟨(z, Fin.elim0), ⟨fun i => ?_, fun i j hij => ?_, fun j => j.elim0,
        Function.injective_of_subsingleton _, fun i i' => ?_, fun i j => j.elim0⟩, rfl⟩
      · fin_cases i
        · exact h0
        · exact h1
      · fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hne
        · exact absurd hij.symm hne
        · rfl
      · fin_cases i <;> fin_cases i' <;> simp [hz]
    · simp
  have hbcl : b ⊆ closure (interior b) := by
    obtain ⟨φ, hφ, -, hφb, hφint⟩ := hb
    have hcube : closure (interior (unitCube p)) = unitCube p := by
      rw [interior_unitCube, closure_pi_set, unitCube_eq_pi]
      simp only [closure_Ioo zero_ne_one]
    rw [← hφint, ← hφb]
    calc φ '' unitCube p = φ '' closure (interior (unitCube p)) := by rw [hcube]
      _ ⊆ closure (φ '' interior (unitCube p)) :=
        ContinuousOn.image_closure (by rw [hcube]; exact hφ.continuousOn)
  refine isPieceInjOn_of_dimLE_pairs ⊤ (fun x _ => AffineSubspace.mem_top ℝ _ x) ?_ hF ?_ hpairs
  · refine hbcl.trans (closure_mono fun u hu => ⟨interior_subset hu, ?_⟩)
    filter_upwards [mem_interior_iff_mem_nhds.1 hu] with v hv _ using hv
  · rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]
    have : (p : ℤ) ≤ d := by exact_mod_cast hp
    linarith

end NonDegen

/-! ### Localization with exceptions -/

variable {r N d : ℕ}

/-- **Localization with exceptions.** As `isGP_of_localized`, except that `g` may have
coincidences over `U`, provided each of them is a coincidence of `f` near which `g = f` on the
faces. Then `g` is in general position, keeps the coincidences of `f` outside `U`, has no
coincidences that `f` does not have, and keeps their signs and image points. -/
theorem isGP_of_localized' {K : Cx N} {dd : Fin r → ℕ}
    {f g : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : IsGP K dd f) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hgPL : IsPLOn K g) (hgc : ContinuousOn g K.space)
    (hagree : ∀ p ∈ K.space, f p ∉ U → g p = f p)
    (hpre : ∀ p ∈ K.space, g p ∈ U ↔ f p ∈ U)
    (hfr : ∀ ν, IsPiCell K dd ν → ∀ x ∈ interPts f ν, ∀ k, f (x k) ∉ frontier U)
    (hin : ∀ ν, IsPiCell K dd ν → ∀ x ∈ interPts g ν, (∃ k, g (x k) ∈ U) →
      x ∈ interPts f ν ∧ ∀ k, AgreeNear f g (ν k) (x k)) :
    IsGP K dd g ∧
      (∀ ν, IsPiCell K dd ν → ∀ x ∈ interPts f ν, (∀ k, f (x k) ∉ U) → x ∈ interPts g ν) ∧
      (∀ ν, IsPiCell K dd ν → interPts g ν ⊆ interPts f ν) ∧
      (∀ ν, IsCell K dd ((r - 1) * d) ν → ∀ x ∈ interPts g ν,
        localSign g ν x = localSign f ν x) ∧
      ∀ ν, IsPiCell K dd ν → ∀ x ∈ interPts g ν, ∀ k, g (x k) = f (x k) := by
  obtain ⟨-, hfc, hlow, htop⟩ := hf
  -- every coincidence of `g` is one of `f`, near which `g = f` on the faces
  have hkey : ∀ ν, IsPiCell K dd ν → ∀ x ∈ interPts g ν,
      x ∈ interPts f ν ∧ ∀ k, AgreeNear f g (ν k) (x k) := by
    intro ν hν x hx
    by_cases hU' : ∃ k, g (x k) ∈ U
    · exact hin ν hν x hx hU'
    push Not at hU'
    have hxK : ∀ k, x k ∈ K.space := fun k => face_subset_space (hν.1 k) (hx.1 k)
    have hfU : ∀ k, f (x k) ∉ U := fun k hk => hU' k ((hpre _ (hxK k)).2 hk)
    have hxf : x ∈ interPts f ν := ⟨hx.1, fun i j => by
      rw [← hagree _ (hxK i) (hfU i), ← hagree _ (hxK j) (hfU j)]
      exact hx.2 i j⟩
    refine ⟨hxf, fun k => agreeNear_of_not_mem_closure hfc hagree (hν.1 k) (hx.1 k) ?_⟩
    intro hcl
    have hk := hfr ν hν x hxf k
    rw [hU.frontier_eq] at hk
    exact hk ⟨hcl, hfU k⟩
  refine ⟨⟨hgPL, hgc, fun ν hν hlt => ?_, fun ν hν => ?_⟩, fun ν hν x hx hfU => ?_,
    fun ν hν x hx => (hkey ν hν x hx).1, fun ν hν x hx => ?_, fun ν hν x hx k => ?_⟩
  · refine Set.eq_empty_of_subset_empty fun x hx => ?_
    rw [← hlow ν hν hlt]
    exact (hkey ν hν x hx).1
  · obtain ⟨hfin, hall⟩ := htop ν hν
    refine ⟨hfin.subset fun x hx => (hkey ν hν.1 x hx).1, fun x hx => ?_⟩
    obtain ⟨hxf, hag⟩ := hkey ν hν.1 x hx
    obtain ⟨hloc, hsign⟩ := hall x hxf
    refine ⟨fun i => ⟨(hloc i).1, isAffineNear_congr (hag i) (hloc i).2⟩, ?_⟩
    rw [← localSign_congr (fun i => (hloc i).1) hag]
    exact hsign
  · have hxK : ∀ k, x k ∈ K.space := fun k => face_subset_space (hν.1 k) (hx.1 k)
    refine ⟨hx.1, fun i j => ?_⟩
    rw [hagree _ (hxK i) (hfU i), hagree _ (hxK j) (hfU j)]
    exact hx.2 i j
  · obtain ⟨hxf, hag⟩ := hkey ν hν.1 x hx
    exact (localSign_congr (fun i => (((htop ν hν).2 x hxf).1 i).1) hag).symm
  · obtain ⟨ε, hε, h⟩ := (hkey ν hν x hx).2 k
    exact (h (x k) (hx.1 k) (by rw [dist_self]; exact hε)).symm

end AdmissiblePrescribable
