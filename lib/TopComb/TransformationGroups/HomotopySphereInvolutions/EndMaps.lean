module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.OpenEnds
public import TopComb.TransformationGroups.SphereInvolutions.LocalMaps
public import TopComb.TransformationGroups.SphereInvolutions.Graft

/-!
# Constructions of open product ends

* `TopComb.FixedOrientation.prodLine_reverse`: the opposite orientation of a product with the line;
* `TopComb.SmoothInvolution.isEnd_of_preserves`: open equivariant embeddings of `M × ℝ` that
  preserve the orientations are product ends;
* `TopComb.SmoothInvolution.exists_isEnd`: an open equivariant embedding of `M × ℝ`, for a connected
  manifold `M` with connected fixed set, is a product end for suitable orientations;
* `TopComb.SmoothInvolution.exists_isEnd_orientation`: the same with suitable orientations of the
  target;
* `TopComb.SmoothInvolution.IsEnd.shift`, `TopComb.SmoothInvolution.IsEnd.exists_restrict`:
  translation of an end, restriction to an open submanifold.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module Function

open scoped Manifold ContDiff

namespace TopComb

theorem sameSide_flipFrame_consFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    [NeZero k] {c : Fin k → V} (hl : LinearIndependent ℝ c) :
    SameSide (flipFrame (consFrame ((0 : V), (1 : ℝ)) c)) (consFrame (0, 1) (flipFrame c)) := by
  have hc : ∀ i, c i ∈ Submodule.span ℝ (range (flipFrame c)) := fun i => by
    rw [span_flipFrame]
    exact Submodule.subset_span (mem_range_self i)
  have h3 : ¬SameSide c (flipFrame c) := fun h =>
    (sameSide_flipFrame_iff hl hl fun i => Submodule.subset_span (mem_range_self i)).1 h.symm
      (.refl c)
  have h4 : (0 : V) - ((1 : ℝ) / 1) • (0 : V) ∈ Submodule.span ℝ (range (flipFrame c)) := by
    rw [smul_zero, sub_zero]
    exact Submodule.zero_mem _
  refine (sameSide_flipFrame_iff (E := V × ℝ) (linearIndependent_consFrame one_ne_zero hl)
    (linearIndependent_consFrame one_ne_zero (linearIndependent_flipFrame hl)) ?_).2
    fun h => h3 ((sameSide_consFrame_iff one_pos one_pos h4).1 h)
  refine Fin.cases (Submodule.subset_span ⟨0, rfl⟩) fun i => ?_
  refine (mem_span_consFrame (E := V) one_ne_zero).2 ?_
  have h5 : (consFrame ((0 : V), (1 : ℝ)) c i.succ).1 - ((0 : ℝ) / 1) • (0 : V) = c i := by
    rw [smul_zero, sub_zero]
    rfl
  exact h5 ▸ hc i

section Reverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {T : M → M} {k : ℕ}

/-- **The opposite orientation of a product with the line** is the product of the opposite
orientation. -/
theorem FixedOrientation.prodLine_reverse [NeZero k] (o : FixedOrientation I T k)
    (hT : MDifferentiable I I T) : o.reverse.prodLine hT = (o.prodLine hT).reverse := by
  refine FixedOrientation.ext fun z hz b => ?_
  obtain ⟨c, hc⟩ := o.reverse.exists_positive (congrArg Prod.fst hz)
  have h1 : (o.reverse.prodLine hT).Positive z (consFrame ((0 : E), (1 : ℝ)) c) :=
    ⟨c, hc, .refl _⟩
  have h2 : (o.prodLine hT).reverse.Positive z (consFrame ((0 : E), (1 : ℝ)) c) :=
    ⟨flipFrame c, hc, sameSide_flipFrame_consFrame (V := E) hc.isFixedFrame.1⟩
  exact (h1.iff_sameSide b).trans (h2.iff_sameSide b).symm

end Reverse

namespace SmoothInvolution

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  {J : W → W} {o : FixedOrientation I (id : W → W) (n + 1)} {o' : FixedOrientation I J (k + 1)}
  {A : SmoothInvolution n k M} {e : M × ℝ → W} {U : Set ℝ}

/-- **Embeddings that preserve the orientations are ends.** -/
theorem isEnd_of_preserves (he : IsLocalDiffeomorph (modelQ n) I ∞ e) (hi : Injective e)
    (hc : ∀ x t, e (A x, t) = J (e (x, t)))
    (ho : (A.orientation.prodLine mdifferentiable_id :
      FixedOrientation (modelQ n) (id : M × ℝ → M × ℝ) (n + 1)).Preserves o e)
    (ho' : (A.fixedOrientation.prodLine A.mdifferentiable).Preserves o' e) :
    A.IsEnd o o' e U :=
  ⟨fun p _ => he p, hi.injOn, fun x t _ => hc x t,
    fun x t _ b hb => ho (x, t) (consFrame (0, 1) b) ⟨b, hb, .refl _⟩,
    fun x t _ b hb => ho' (x, t) (consFrame (0, 1) b) ⟨b, hb, .refl _⟩⟩

/-- **Orientations on the source of an embedding.** Let `e` be an open embedding of `M × ℝ` that
carries the product of the involution `A` with the line to `J`. If `M` and the fixed set of `A` are
connected, then `e` is a product end for the involution `A` with suitable orientations. -/
theorem exists_isEnd [NeZero n] [NeZero k] [PreconnectedSpace M] (A : SmoothInvolution n k M)
    (hF : IsPreconnected {x | A x = x}) (hJ : MDifferentiable I I J)
    (he : IsLocalDiffeomorph (modelQ n) I ∞ e) (hi : Injective e)
    (hc : ∀ x t, e (A x, t) = J (e (x, t))) (o : FixedOrientation I (id : W → W) (n + 1))
    (o' : FixedOrientation I J (k + 1)) :
    ∃ A' : SmoothInvolution n k M, (∀ x, A' x = A x) ∧ A'.IsEnd o o' e univ := by
  have key : ∀ {T : M → M} {S : W → W} {m : ℕ} [NeZero m] (α : FixedOrientation (𝓡 n) T m)
      (β : FixedOrientation I S (m + 1)) (hT : MDifferentiable (𝓡 n) (𝓡 n) T),
      MDifferentiable I I S → (∀ x t, e (T x, t) = S (e (x, t))) → IsPreconnected {x | T x = x} →
      (∃ x, T x = x) →
      ∃ α' : FixedOrientation (𝓡 n) T m, (α'.prodLine hT).Preserves β e := by
    intro T S m _ α β hT hS hTS hTF ⟨x, hx⟩
    obtain ⟨c, hc⟩ := α.exists_positive hx
    have hT' : MDifferentiable (modelQ n) (modelQ n) (Prod.map T id : M × ℝ → M × ℝ) :=
      hT.prodMap mdifferentiable_id
    have hTF' : IsPreconnected {p : M × ℝ | Prod.map T id p = p} := by
      convert hTF.prod (isPreconnected_univ (α := ℝ)) using 1
      ext p
      exact ⟨fun h => ⟨congrArg Prod.fst h, mem_univ _⟩, fun h => Prod.ext h.1 rfl⟩
    have hTe : ∀ p, e (Prod.map T id p) = S (e p) := fun p => hTS p.1 p.2
    have h1 : (α.prodLine hT).Positive (x, 0) (consFrame (0, 1) c) := ⟨c, hc, .refl _⟩
    set β' := β.comap he hT' hS hTe with hβ
    have h2 := β.comap_preserves he hT' hS hTe
    have hp : Prod.map T id (x, (0 : ℝ)) = (x, 0) := Prod.ext hx rfl
    by_cases h : β'.Positive (x, 0) (consFrame (0, 1) c)
    · refine ⟨α, ?_⟩
      rw [FixedOrientation.eq_of_isPreconnected hTF' h1 h]
      exact h2
    · refine ⟨α.reverse, ?_⟩
      have h3 := (β'.positive_flipFrame_iff hp h1.isFixedFrame).2 h
      have h4 : (α.prodLine hT).reverse.Positive (x, 0) (flipFrame (consFrame (0, 1) c)) :=
        (congrArg ((α.prodLine hT).Positive (x, 0)) (flipFrame_flipFrame _)).mpr h1
      rw [FixedOrientation.prodLine_reverse, FixedOrientation.eq_of_isPreconnected hTF' h4 h3]
      exact h2
  obtain ⟨x, hx⟩ := A.exists_apply_eq
  obtain ⟨α, hα⟩ := key (S := id) A.orientation o mdifferentiable_id mdifferentiable_id
    (fun _ _ => rfl) (by simpa using isPreconnected_univ) ⟨x, rfl⟩
  obtain ⟨β, hβ⟩ := key A.fixedOrientation o' A.mdifferentiable hJ hc hF ⟨x, hx⟩
  let A' : SmoothInvolution n k M := { A with orientation := α, fixedOrientation := β }
  exact ⟨A', fun _ => rfl, isEnd_of_preserves (A := A') he hi hc hα hβ⟩

/-- **Orientations on the target of an embedding.** Let `e` be an open embedding of `M × ℝ` that
carries the product of the involution `A` with the line to `J`. If `M` and the fixed set of `A` are
connected and the target and the fixed set of `J` are orientable, then `e` is a product end of `A`
for suitable orientations of the target. -/
theorem exists_isEnd_orientation [NeZero n] [NeZero k] [PreconnectedSpace M]
    (A : SmoothInvolution n k M) (hF : IsPreconnected {x | A x = x}) (hJ : MDifferentiable I I J)
    (he : IsLocalDiffeomorph (modelQ n) I ∞ e) (hi : Injective e)
    (hc : ∀ x t, e (A x, t) = J (e (x, t))) (o : FixedOrientation I (id : W → W) (n + 1))
    (o' : FixedOrientation I J (k + 1)) :
    ∃ (o₁ : FixedOrientation I (id : W → W) (n + 1)) (o₁' : FixedOrientation I J (k + 1)),
      A.IsEnd o₁ o₁' e univ := by
  have key : ∀ {T : M → M} {S : W → W} {m : ℕ} [NeZero m] (α : FixedOrientation (𝓡 n) T m)
      (β : FixedOrientation I S (m + 1)) (hT : MDifferentiable (𝓡 n) (𝓡 n) T),
      MDifferentiable I I S → (∀ x t, e (T x, t) = S (e (x, t))) → IsPreconnected {x | T x = x} →
      (∃ x, T x = x) →
      ∃ β' : FixedOrientation I S (m + 1), (α.prodLine hT).Preserves β' e := by
    intro T S m _ α β hT hS hTS hTF ⟨x, hx⟩
    obtain ⟨c, hc⟩ := α.exists_positive hx
    have hT' : MDifferentiable (modelQ n) (modelQ n) (Prod.map T id : M × ℝ → M × ℝ) :=
      hT.prodMap mdifferentiable_id
    have hTF' : IsPreconnected {p : M × ℝ | Prod.map T id p = p} := by
      convert hTF.prod (isPreconnected_univ (α := ℝ)) using 1
      ext p
      exact ⟨fun h => ⟨congrArg Prod.fst h, mem_univ _⟩, fun h => Prod.ext h.1 rfl⟩
    have hTe : ∀ p, e (Prod.map T id p) = S (e p) := fun p => hTS p.1 p.2
    have h1 : (α.prodLine hT).Positive (x, 0) (consFrame (0, 1) c) := ⟨c, hc, .refl _⟩
    have hp : Prod.map T id (x, (0 : ℝ)) = (x, 0) := Prod.ext hx rfl
    by_cases h : (β.comap he hT' hS hTe).Positive (x, 0) (consFrame (0, 1) c)
    · refine ⟨β, ?_⟩
      rw [FixedOrientation.eq_of_isPreconnected hTF' h1 h]
      exact β.comap_preserves he hT' hS hTe
    · refine ⟨β.reverse, ?_⟩
      have h3 := ((β.comap he hT' hS hTe).positive_flipFrame_iff hp h1.isFixedFrame).2 h
      have h4 : (β.reverse.comap he hT' hS hTe).Positive (x, 0) (consFrame (0, 1) c) :=
        ⟨hp, (congrArg (β.Positive (e (x, 0)))
          (flipFrame_map (mfderiv (modelQ n) I e (x, 0)).toLinearMap _)).mpr h3.2⟩
      rw [FixedOrientation.eq_of_isPreconnected hTF' h1 h4]
      exact β.reverse.comap_preserves he hT' hS hTe
  obtain ⟨x, hx⟩ := A.exists_apply_eq
  obtain ⟨α, hα⟩ := key (S := id) A.orientation o mdifferentiable_id mdifferentiable_id
    (fun _ _ => rfl) (by simpa using isPreconnected_univ) ⟨x, rfl⟩
  obtain ⟨β, hβ⟩ := key A.fixedOrientation o' A.mdifferentiable hJ hc hF ⟨x, hx⟩
  exact ⟨α, β, isEnd_of_preserves he hi hc hα hβ⟩

namespace IsEnd

/-- **Translation of an end.** -/
theorem shift (h : A.IsEnd o o' e U) {V : Set ℝ} {c : ℝ} (hV : ∀ t ∈ V, t + c ∈ U) :
    A.IsEnd o o' (fun p => e (p.1, p.2 + c)) V := by
  let g : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    ⟨Equiv.addRight c, (contDiff_id.add contDiff_const).contMDiff,
      (contDiff_id.sub contDiff_const).contMDiff⟩
  have hs : IsLocalDiffeomorph (modelQ n) (modelQ n) ∞ (Prod.map id (· + c) : M × ℝ → M × ℝ) :=
    ((Diffeomorph.refl (𝓡 n) M ∞).prodCongr g).isLocalDiffeomorph
  have hd : ∀ x t, t ∈ V → ∀ {m : ℕ} (b : Fin m → Euc n),
      (fun j => (mfderiv (modelQ n) I (fun p : M × ℝ => e (p.1, p.2 + c)) (x, t)
        (consFrame (0, 1) b j) : E)) =
      fun j => (mfderiv (modelQ n) I e (x, t + c) (consFrame (0, 1) b j) : E) := by
    intro x t ht m b
    funext j
    have h1 := mfderiv_comp_apply (x, t) (g := e) (f := Prod.map id (· + c))
      ((h.diffeo (x, t + c) (hV t ht)).mdifferentiableAt (by simp))
      ((hs (x, t)).mdifferentiableAt (by simp)) (consFrame (0, 1) b j)
    have h2 := mfderiv_prodMap_line (M := M) (M' := M) (x := x) (f := id) (t := t)
      mdifferentiableAt_id ((hasDerivAt_id t).add_const c) (consFrame (0, 1) b j)
    rw [mfderiv_id, mul_one] at h2
    exact h1.trans (congrArg (fun v => (mfderiv (modelQ n) I e (x, t + c) v : E)) h2)
  refine ⟨fun p hp => (hs p).comp (hg := h.diffeo (p.1, p.2 + c) (hV _ hp)),
    fun p hp q hq hpq => ?_,
    fun x t ht => h.apply_eq x _ (hV t ht), fun x t ht b hb => ?_, fun x t ht b hb => ?_⟩
  · have h1 := h.injOn (show (p.1, p.2 + c).2 ∈ U from hV _ hp)
      (show (q.1, q.2 + c).2 ∈ U from hV _ hq) hpq
    exact Prod.ext (Prod.mk.inj h1).1 (add_right_cancel (Prod.mk.inj h1).2)
  · exact (congrArg (o.Positive (e (x, t + c))) (hd x t ht b)).mpr (h.positive x _ (hV t ht) b hb)
  · exact (congrArg (o'.Positive (e (x, t + c))) (hd x t ht b)).mpr
      (h.fixedPositive x _ (hV t ht) b hb)

/-- **Restriction to an open submanifold** that contains the end. -/
theorem exists_restrict (h : A.IsEnd o o' e U) (hU : IsOpen U) (O : TopologicalSpace.Opens W)
    (hO : ∀ p : M × ℝ, p.2 ∈ U → e p ∈ O) (hJ : ContMDiff I I ∞ J) {J' : O → O}
    (hJ' : ∀ w, (J' w : W) = J w) (w₀ : O) :
    ∃ (hs : ContMDiff I I ∞ J') (e' : M × ℝ → O), (∀ p : M × ℝ, p.2 ∈ U → (e' p : W) = e p) ∧
      A.IsEnd (o.comap (T' := id) (ψ := (Subtype.val : O → W))
        TauCeti.isLocalDiffeomorph_subtype_val mdifferentiable_id mdifferentiable_id fun _ => rfl)
        (o'.comap (T' := J') (ψ := (Subtype.val : O → W)) TauCeti.isLocalDiffeomorph_subtype_val
          (hs.mdifferentiable (by simp)) (hJ.mdifferentiable (by simp)) hJ') e' U := by
  classical
  have hs : ContMDiff I I ∞ J' := (ContMDiff.subtypeVal_comp_iff O J').1
    ((hJ.comp contMDiff_subtype_val).congr fun w => hJ' w)
  let e' : M × ℝ → O := fun p => if h : e p ∈ O then ⟨e p, h⟩ else w₀
  have he' : ∀ p : M × ℝ, p.2 ∈ U → (e' p : W) = e p := fun p hp => by
    have h1 : e' p = ⟨e p, hO p hp⟩ := dite_eq_left (hO p hp)
    rw [h1]
  have hev : ∀ p : M × ℝ, p.2 ∈ U → (Subtype.val ∘ e' : M × ℝ → W) =ᶠ[𝓝 p] e := fun p hp => by
    filter_upwards [(hU.preimage continuous_snd).mem_nhds hp] with q hq using he' q hq
  have hdiff : ∀ p : M × ℝ, p.2 ∈ U → IsLocalDiffeomorphAt (modelQ n) I ∞ e' p := fun p hp =>
    IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : O → W))
      (isLocalDiffeomorphAt_congr (h.diffeo p hp) (hev p hp))
      (TauCeti.isLocalDiffeomorph_subtype_val _)
      (Topology.IsInducing.subtypeVal.continuousAt_iff.2
        ((h.diffeo p hp).contMDiffAt.continuousAt.congr (hev p hp).symm))
  have hd : ∀ x t, t ∈ U → ∀ {m : ℕ} (b : Fin m → Euc n),
      (fun j => (mfderiv I I (Subtype.val : O → W) (e' (x, t))
        (mfderiv (modelQ n) I e' (x, t) (consFrame (0, 1) b j)) : E)) =
      fun j => (mfderiv (modelQ n) I e (x, t) (consFrame (0, 1) b j) : E) := by
    intro x t ht m b
    funext j
    have h1 := mfderiv_comp_apply (x, t) (g := (Subtype.val : O → W)) (f := e')
      ((contMDiff_subtype_val (I := I) (n := ∞)).mdifferentiable (by simp) _)
      ((hdiff _ ht).mdifferentiableAt (by simp)) (consFrame (0, 1) b j)
    rw [(hev (x, t) ht).mfderiv_eq] at h1
    exact h1.symm
  refine ⟨hs, e', he', hdiff, fun p hp q hq hpq => h.injOn hp hq ?_, fun x t ht => ?_,
    fun x t ht b hb => ⟨rfl, ?_⟩, fun x t ht b hb => ⟨?_, ?_⟩⟩
  · rw [← he' p hp, ← he' q hq, hpq]
  · refine Subtype.ext ?_
    rw [he' _ ht, hJ', he' _ ht, h.apply_eq x t ht]
  · exact (h.positive x t ht b hb).congr_point (he' _ ht).symm
      fun j => congrFun (hd x t ht b) j
  · refine Subtype.ext ?_
    rw [hJ', he' _ ht, ← h.apply_eq x t ht, A.fixedOrientation.apply_eq_of_positive hb]
  · exact (h.fixedPositive x t ht b hb).congr_point (he' _ ht).symm
      fun j => congrFun (hd x t ht b) j

end IsEnd

end SmoothInvolution

end TopComb
