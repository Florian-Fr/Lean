module

public import TopComb.TransformationGroups.SphereInvolutions.LocalFrames
public import TopComb.TransformationGroups.SphereInvolutions.Charts
public import TopComb.Cech.DoubleCoverCohomology
public import TopComb.Cech.ManifoldFinitistic
public import TopComb.Cech.InfiniteSphere

/-!
# The fixed set of a smooth involution of a euclidean space

By the theorem of P. A. Smith, the fixed set `F` of an involution of `ℝᴺ` has the mod `2` cohomology
of a point. For a smooth involution, `F` is therefore a connected manifold without nontrivial double
covers, and so it is orientable.

* `TopComb.isModCohomologyDisk_fixed`: the mod `2` cohomology of `F` is that of a point;
* `TopComb.exists_isFixedFrame_of_isPreconnected`: a connected fixed set has the same dimension at
  all points;
* `TopComb.nonempty_fixedOrientation`: a fixed set without nontrivial double covers is orientable;
* `TopComb.nonempty_fixedOrientation_euclidean`: the fixed set of a smooth involution of `ℝᴺ` is
  orientable.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I 1 M] {T : M → M}

/-- Whether two local orientations agree at a point does not depend on the frame. -/
theorem iff_iff_of_sameSide {F : Type*} [AddCommGroup F] [Module ℝ F] [NeZero k]
    {P P' : (Fin k → F) → Prop} {V V' b b' : Fin k → F} (hP : ∀ b, P b ↔ SameSide b V)
    (hP' : ∀ b, P' b ↔ SameSide b V') (hV : LinearIndependent ℝ V) (hV' : LinearIndependent ℝ V')
    (hb : LinearIndependent ℝ b) (hb' : LinearIndependent ℝ b')
    (hs : ∀ W ∈ ({V, V', b, b'} : Set (Fin k → F)), Submodule.span ℝ (range W) =
      Submodule.span ℝ (range V)) : (P b ↔ P' b) ↔ (P b' ↔ P' b') := by
  have key : ∀ c ∈ ({V, V', b, b'} : Set (Fin k → F)), LinearIndependent ℝ c →
      ((P c ↔ P' c) ↔ SameSide V V') := fun c hc hl => by
    have hm : ∀ W ∈ ({V, V', b, b'} : Set (Fin k → F)), ∀ i, c i ∈ Submodule.span ℝ (range W) :=
      fun W hW i => ((hs c hc).trans (hs W hW).symm) ▸ Submodule.subset_span (mem_range_self i)
    rw [hP, hP']
    refine ⟨fun h => ?_, fun h => ⟨fun h1 => h1.trans h, fun h1 => h1.trans h.symm⟩⟩
    by_cases h1 : SameSide c V
    · exact h1.symm.trans (h.1 h1)
    · exact ((sameSide_flipFrame_iff hl hV (hm V (by simp))).2 h1).symm.trans
        ((sameSide_flipFrame_iff hl hV' (hm V' (by simp))).2 fun h2 => h1 (h.2 h2))
  exact (key b (by simp) hb).trans (key b' (by simp) hb').symm

/-- A local orientation of the fixed set at a point. -/
theorem OrientsNear.at_point {P : ∀ x : M, (Fin k → TangentSpace I x) → Prop} {x : M}
    (h : OrientsNear I T P x) : ∀ᶠ y in 𝓝 x, T y = y → ∃ V, IsFixedFrame I T y V ∧
      ∀ b, P y b ↔ SameSide b V := by
  obtain ⟨V, -, h⟩ := h
  exact h.mono fun y hy hT => ⟨V y, hy hT⟩

omit [IsManifold I 1 M] in
theorem IsFixedFrame.span_eq {x : M} {j : ℕ} {b : Fin k → TangentSpace I x}
    {b' : Fin j → TangentSpace I x} (hb : IsFixedFrame I T x b) (hb' : IsFixedFrame I T x b') :
    Submodule.span ℝ (range b) = Submodule.span ℝ (range b') :=
  SetLike.ext fun v => (hb.2 v).trans (hb'.2 v).symm

omit [IsManifold I 1 M] in
/-- Frames of the fixed set at one point have the same length. -/
theorem IsFixedFrame.card_eq {x : M} {j : ℕ} {b : Fin k → TangentSpace I x}
    {b' : Fin j → TangentSpace I x} (hb : IsFixedFrame I T x b) (hb' : IsFixedFrame I T x b') :
    k = j := by
  have h1 := finrank_span_eq_card (R := ℝ) (M := E) hb.1
  have h2 := finrank_span_eq_card (R := ℝ) (M := E) hb'.1
  rw [Fintype.card_fin] at h1 h2
  exact h1.symm.trans ((congrArg (fun W : Submodule ℝ E => finrank ℝ W) (hb.span_eq hb')).trans h2)

omit [IsManifold I 1 M] in
theorem iff_iff_of_isFixedFrame [NeZero k] {P P' : ∀ x : M, (Fin k → TangentSpace I x) → Prop}
    {x : M} (h : ∃ V, IsFixedFrame I T x V ∧ ∀ b, P x b ↔ SameSide b V)
    (h' : ∃ V, IsFixedFrame I T x V ∧ ∀ b, P' x b ↔ SameSide b V) {b b' : Fin k → TangentSpace I x}
    (hb : IsFixedFrame I T x b) (hb' : IsFixedFrame I T x b') :
    (P x b ↔ P' x b) ↔ (P x b' ↔ P' x b') := by
  obtain ⟨V, hV, h⟩ := h
  obtain ⟨V', hV', h'⟩ := h'
  refine iff_iff_of_sameSide h h' hV.1 hV'.1 hb.1 hb'.1 ?_
  rintro W (rfl | rfl | rfl | rfl)
  exacts [rfl, hV'.span_eq hV, hb.span_eq hV, hb'.span_eq hV]

/-- **Two local orientations of the fixed set** agree at all points near a point, or at none. -/
theorem OrientsNear.eventually_iff_iff [FiniteDimensional ℝ E] [NeZero k]
    {P P' : ∀ x : M, (Fin k → TangentSpace I x) → Prop} {x : M} (hx : T x = x)
    (h : OrientsNear I T P x) (h' : OrientsNear I T P' x)
    {c : ∀ y : M, Fin k → TangentSpace I y} (hc : ∀ y, T y = y → IsFixedFrame I T y (c y)) :
    ∀ᶠ y : {x | T x = x} in 𝓝 ⟨x, hx⟩,
      ((P y.1 (c y) ↔ P' y.1 (c y)) ↔ (P x (c x) ↔ P' x (c x))) := by
  obtain ⟨V, hV, h1⟩ := h
  obtain ⟨V', hV', h1'⟩ := h'
  have hv : ContinuousAt (Subtype.val : {x | T x = x} → M) ⟨x, hx⟩ :=
    continuous_subtype_val.continuousAt
  have h2 := hv.eventually h1
  have h2' := hv.eventually h1'
  have h3 := eventually_sameSide_iff_of_continuousAt (I := I) (b := fun y : {x | T x = x} => V y.1)
    (b' := fun y => V' y.1) (fun i => (hV i).comp hv) (fun i => (hV' i).comp hv) hv
    (h1.self_of_nhds hx).1.1 (h1'.self_of_nhds hx).1.1 (by
      filter_upwards [h2, h2'] with y hy hy' using (hy y.2).1.mem_span (hy' y.2).1)
  have key : ∀ y (hy : T y = y), IsFixedFrame I T y (V y) ∧ (∀ b, P y b ↔ SameSide b (V y)) →
      IsFixedFrame I T y (V' y) ∧ (∀ b, P' y b ↔ SameSide b (V' y)) →
      ((P y (c y) ↔ P' y (c y)) ↔ SameSide (V y) (V' y)) := fun y hy h h' => by
    rw [iff_iff_of_isFixedFrame ⟨_, h⟩ ⟨_, h'⟩ (hc y hy) h.1, h.2, h'.2]
    exact ⟨fun h => h.1 (.refl _), fun h => iff_of_true (.refl _) h⟩
  filter_upwards [h2, h2', h3] with y hy hy' hy3
  exact (key y.1 y.2 (hy y.2) (hy' y.2)).trans
    (hy3.trans (key x hx (h1.self_of_nhds hx) (h1'.self_of_nhds hx)).symm)

omit [IsManifold I 1 M] in
/-- The space of the fixed vectors of the differential of `T` has a basis. -/
theorem exists_isFixedFrame (I : ModelWithCorners ℝ E H) (T : M → M)
    (z : M) [FiniteDimensional ℝ E] :
    ∃ (m : ℕ) (c : Fin m → TangentSpace I z), IsFixedFrame I T z c := by
  let W : Submodule ℝ E := LinearMap.eqLocus (mfderiv I I T z : E →L[ℝ] E).toLinearMap .id
  let B := finBasis ℝ W
  refine ⟨_, fun i => (B i : E), B.linearIndependent.map' W.subtype W.ker_subtype, fun v => ?_⟩
  have h2 : Submodule.span ℝ (range fun i => (B i : E)) = W := by
    rw [show (fun i => (B i : E)) = W.subtype ∘ B from rfl, range_comp, Submodule.span_image,
      B.span_eq, Submodule.map_top, Submodule.range_subtype]
  exact (SetLike.ext_iff.1 h2 v).trans Iff.rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]

/-- **The dimension of a connected fixed set** of a smooth involution is the same at all points. -/
theorem exists_isFixedFrame_of_isPreconnected (hT : Function.Involutive T)
    (hsm : ContMDiff I I ∞ T) (hF : IsPreconnected {x | T x = x}) {x : M}
    {b : Fin k → TangentSpace I x} (hx : T x = x) (hb : IsFixedFrame I T x b) {y : M}
    (hy : T y = y) : ∃ c : Fin k → TangentSpace I y, IsFixedFrame I T y c := by
  let P : M → Prop := fun z => ∃ c : Fin k → TangentSpace I z, IsFixedFrame I T z c
  have h2 := Cech.eq_of_eventually_eq hF (f := P) (fun z hz => by
    obtain ⟨m, c, hc⟩ := exists_isFixedFrame I T z
    obtain ⟨Q, hQ, -⟩ := exists_orientsNear hT hsm hz hc
    have key : ∀ w, (∃ V : Fin m → TangentSpace I w, IsFixedFrame I T w V) → (P w ↔ k = m) := by
      rintro w ⟨V, hV⟩
      refine ⟨fun ⟨c, hc⟩ => hc.card_eq hV, ?_⟩
      rintro rfl
      exact ⟨V, hV⟩
    filter_upwards [nhdsWithin_le_nhds (hQ.self_of_nhds hz).at_point, self_mem_nhdsWithin]
      with w hw hTw
    obtain ⟨V, hV, -⟩ := hw hTw
    exact propext ((key w ⟨V, hV⟩).trans (key z ⟨c, hc⟩).symm)) hx hy
  exact (iff_of_eq h2).2 ⟨b, hb⟩

private theorem iff_iff_aux {a b c : Prop} (h : ¬(a ↔ b)) {m : Prop} (hm : c ↔ ¬m) :
    (b ↔ m) ↔ (a ↔ c) := by tauto

private theorem sheet_aux {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (h : (a ↔ b) ↔ (c ↔ d)) : (if a then 0 else 1 : ZMod 2) - (if b then 0 else 1) =
      (if c then 0 else 1) - (if d then 0 else 1) := by
  by_cases a <;> by_cases b <;> by_cases c <;> by_cases d <;> simp_all

/-- **Fixed sets without nontrivial double covers are orientable.** -/
theorem nonempty_fixedOrientation [NeZero k] (hT : Function.Involutive T)
    (hsm : ContMDiff I I ∞ T)
    (hF : ∀ y, T y = y → ∃ c : Fin k → TangentSpace I y, IsFixedFrame I T y c)
    (h : Cech.TrivialDoubleCoversOn (univ : Set {x | T x = x})) :
    Nonempty (FixedOrientation I T k) := by
  classical
  have hF' : ∀ y, ∃ c : Fin k → TangentSpace I y, T y = y → IsFixedFrame I T y c := fun y => by
    by_cases hy : T y = y
    · exact (hF y hy).imp fun _ h _ => h
    · exact ⟨0, fun h => absurd h hy⟩
  choose c hc using hF'
  have hO : ∀ y : {x | T x = x}, _ := fun y => exists_orientsNear hT hsm y.2 (hc y.1 y.2)
  choose P hP hPc using hO
  have hP' : ∀ y, OrientsNear I T (P y) y.1 := fun y => (hP y).self_of_nhds y.2
  let t : {x | T x = x} → {x | T x = x} → ZMod 2 := fun x y => if P x y.1 (c y.1) then 0 else 1
  have htt : ∀ y, t y y = 0 := fun y => ite_eq_left (hPc y)
  have ht : ∀ x y z w, ((P x z.1 (c z.1) ↔ P y z.1 (c z.1)) ↔ (P x w.1 (c w.1) ↔ P y w.1 (c w.1))) →
      t x z - t y z = t x w - t y w := fun x y z w h => sheet_aux h
  obtain ⟨m, hm⟩ := h t fun x _ => by
    filter_upwards [continuous_subtype_val.continuousAt.eventually (hP x)] with y hy
    exact ((hy y.2).eventually_iff_iff y.2 (hP' y) hc).mono fun z hz => ht x y z y hz
  let Q : ∀ y : M, (Fin k → TangentSpace I y) → Prop := fun y b =>
    IsFixedFrame I T y b ∧ ∃ hy : T y = y, (P ⟨y, hy⟩ y b ↔ m ⟨y, hy⟩ = 0)
  refine ⟨⟨Q, fun h => h.2.1, fun x hx => ?_⟩⟩
  -- Near `x` the family `Q` is the local orientation `P x` or the opposite one.
  have h1 : ∀ᶠ y in 𝓝 x, ∀ hy : T y = y, ∀ b, IsFixedFrame I T y b →
      (Q y b ↔ (P ⟨x, hx⟩ y b ↔ m ⟨x, hx⟩ = 0)) := by
    have h2 := hm ⟨x, hx⟩ (mem_univ _)
    rw [nhds_subtype_eq_comap, eventually_comap] at h2
    filter_upwards [h2, (hP' ⟨x, hx⟩).at_point] with y hy hy' hTy b hb
    have h3 := hy ⟨y, hTy⟩ rfl
    rw [htt, zero_add] at h3
    have h4 := iff_iff_of_isFixedFrame (hy' hTy) ((hP' ⟨y, hTy⟩).at_point.self_of_nhds hTy) hb
      (hc y hTy)
    have h5 : Q y b ↔ (P ⟨y, hTy⟩ y b ↔ m ⟨y, hTy⟩ = 0) := ⟨fun h => h.2.2, fun h => ⟨hb, hTy, h⟩⟩
    have h6 := hPc ⟨y, hTy⟩
    rw [h5, ← h3]
    by_cases h7 : P ⟨x, hx⟩ y (c y)
    · have h8 : t ⟨x, hx⟩ ⟨y, hTy⟩ = 0 := ite_eq_left h7
      rw [h8, zero_add, h4.2 (iff_of_true h7 h6)]
    · have h8 : t ⟨x, hx⟩ ⟨y, hTy⟩ = 1 := ite_eq_right h7
      have h9 : ¬(P ⟨x, hx⟩ y b ↔ P ⟨y, hTy⟩ y b) := fun h => h7 ((h4.1 h).2 h6)
      have h10 : ∀ a : ZMod 2, 1 + a = 0 ↔ ¬a = 0 := by decide
      exact iff_iff_aux h9 (by rw [h8, h10])
  have h2 : ∀ {P' : ∀ y : M, (Fin k → TangentSpace I y) → Prop}, OrientsNear I T P' x →
      (∀ᶠ y in 𝓝 x, T y = y → ∀ b, IsFixedFrame I T y b → (P' y b ↔ Q y b)) →
      OrientsNear I T Q x := by
    rintro P' ⟨V, hV, h⟩ h'
    refine ⟨V, hV, ?_⟩
    filter_upwards [h, h'] with y hy hy' hTy
    refine ⟨(hy hTy).1, fun b => ⟨fun hb => ((hy hTy).2 b).1 ((hy' hTy b hb.1).2 hb), fun hb => ?_⟩⟩
    exact (hy' hTy b (.of_sameSide hb (hy hTy).1)).1 (((hy hTy).2 b).2 hb)
  by_cases h0 : m ⟨x, hx⟩ = 0
  · refine h2 (hP' ⟨x, hx⟩) (h1.mono fun y hy hTy b hb => ?_)
    exact ((hy hTy b hb).trans (iff_true_right h0)).symm
  · refine h2 (hP' ⟨x, hx⟩).reverse ?_
    filter_upwards [h1, (hP' ⟨x, hx⟩).at_point] with y hy hy' hTy b hb
    obtain ⟨V, hV, h3⟩ := hy' hTy
    have h4 := sameSide_flipFrame_iff hb.1 hV.1 (hb.mem_span hV)
    rw [hy hTy b hb, h3, h3, h4, iff_false_right h0]

end Local

section Smith

variable {N : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Euc N) X] [ContractibleSpace X]
  [T2Space X] [ParacompactSpace X] {T : X → X}

include N in
/-- **The fixed set of an involution of a contractible manifold** has the mod `2` cohomology of a
point (theorem of P. A. Smith). -/
theorem isModCohomologyDisk_fixed (hT : Function.Involutive T) (hc : Continuous T) :
    Cech.IsModCohomologyDisk 2 {x | T x = x} ∅ 0 := by
  let := involutionAction T hT
  have : ContinuousConstSMul ℤˣ X := ⟨fun g => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact continuous_id.congr fun x => (one_smul _ x).symm
    · exact hc.congr fun x => (involutionAction_neg_one hT x).symm⟩
  obtain ⟨r, hr, h, -⟩ := Cech.fixed_isModCohomologyDisk (p := 2) (G := ℤˣ) (X := X)
    (IsPGroup.of_card (n := 1) (by simp)) (Cech.finitistic_of_chartedSpace (E := Euc N) _)
    isClosed_empty (fun _ => by simp) (Cech.isAcyclic_of_contractibleSpace.isModCohomologyDisk
      (q := 2))
  obtain rfl : r = 0 := Nat.le_zero.1 hr
  rwa [preimage_empty, fixedPoints_involutionAction hT] at h

end Smith

variable {N k : ℕ} {T : Euc N → Euc N}

theorem connectedSpace_fixed_euclidean (hT : Function.Involutive T) (hc : Continuous T) :
    ConnectedSpace {x | T x = x} :=
  (isModCohomologyDisk_fixed (N := N) hT hc).connectedSpace

theorem isPreconnected_fixed_euclidean (hT : Function.Involutive T) (hc : Continuous T) :
    IsPreconnected {x | T x = x} :=
  have := connectedSpace_fixed_euclidean hT hc
  isPreconnected_iff_preconnectedSpace.2 inferInstance

/-- **The fixed set of a smooth involution of `ℝᴺ` is orientable.** -/
theorem nonempty_fixedOrientation_euclidean [NeZero k] (hT : Function.Involutive T)
    (hsm : ContMDiff (𝓡 N) (𝓡 N) ∞ T) {x : Euc N} (hx : T x = x)
    {b : Fin k → TangentSpace (𝓡 N) x} (hb : IsFixedFrame (𝓡 N) T x b) :
    Nonempty (FixedOrientation (𝓡 N) T k) :=
  have hF := isPreconnected_fixed_euclidean hT hsm.continuous
  nonempty_fixedOrientation hT hsm (fun _ => exists_isFixedFrame_of_isPreconnected hT hsm hF hx hb)
    (Cech.trivialDoubleCoversOn_of_subsingleton_cohomology_one
      (Smith.subsingleton_of_rankENat_eq_zero
        ((isModCohomologyDisk_fixed (N := N) hT hsm.continuous 1).trans (by simp))))

end TopComb
