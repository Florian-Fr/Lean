module

public import TopComb.FixedSetClosing.ClosedUnion
public import TopComb.FixedSetClosing.EndVanishing
public import TopComb.FixedSetClosing.FixedFillings
public import TopComb.FixedSetClosing.PieceIndex
public import TopComb.FixedSetClosing.RepeatedSums

@[expose] public section

/-!
# Closed manifolds from involutions of finite order

Let `T` be an involution of a homotopy sphere and `V` a framed connected manifold with a cylindrical
end over the fixed set of `T`. If `r` times the class of `T` is zero, then `r` copies of `V` and an
acyclic manifold are the pieces of a closed manifold, whose index is, up to the sign, `r` times the
index of `V` (`TopComb.FixedSetClosing.exists_closedSum`).
-/

noncomputable section

open Set Function Topology Manifold TauCeti Module TopologicalSpace

open TopComb.FramedManifolds TopComb.InvolutionSignature TopComb.HomotopySphereInvolution

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

/-! ### Cohomology and orientations -/

section Cohomology

variable {C N : Type} [TopologicalSpace C] [TopologicalSpace N] {k : Type} [CommRing k]

/-- **Restriction to an open subset** is injective if the relative cohomology vanishes. -/
theorem eq_zero_of_absPull_isOpenEmbedding {s : C(N, C)} (hs : IsOpenEmbedding s) {q : ℕ}
    (h : Subsingleton (PairH k C (range s) q)) {x : AbsH k C q} (hx : absPull s q x = 0) :
    x = 0 := by
  let ε : N ≃ₜ range s := hs.isEmbedding.toHomeomorph
  let j : C(range s, C) := ⟨Subtype.val, continuous_subtype_val⟩
  have h1 : absPull (ε : C(N, range s)) q (absPull j q x) = 0 := by
    rw [absPull_absPull]
    exact hx
  have h2 := (bijective_absPull_homeomorph (k := k) ε q).1 (h1.trans (map_zero _).symm)
  obtain ⟨a, ha⟩ := (absPull_val_eq_zero_iff (range s) q x).1 h2
  rw [← ha, Subsingleton.elim a 0, map_zero]

/-- **Orientability**: a closed manifold with `H¹(C; ℤ/2) = 0` in singular cohomology is
orientable. -/
theorem nonempty_homologicalOrientation_of_absH {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [T2Space C] [CompactSpace C] [ChartedSpace E C] {n : ℕ}
    (hn : finrank ℝ E = n) (h : Subsingleton (AbsH (ZMod 2) C 1)) :
    Nonempty (HomologicalOrientation C E n) := by
  have : SecondCountableTopology C := ChartedSpace.secondCountable_of_sigmaCompact E C
  have h1 : Bijective (Cech.cechToSingular (TopCat.of C) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) 1).hom :=
    (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).1
      (Cech.isIso_cechToSingular_of_chartedSpace (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) E 1)
  have h2 := h1.comp (g := (Cech.cechToSingular (TopCat.of C) (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2)) 1).hom) (fieldEquiv 1 (ZMod 2) C).bijective
  exact nonempty_homologicalOrientation_of_cohomology_one hn (@Injective.subsingleton _ _ _ h2.1 h)

end Cohomology

section Orientation

variable {d n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V S_V P S C : Type} [TopologicalSpace V] [T2Space V] [ChartedSpace E V] [TopologicalSpace S_V]
  [ChartedSpace (Euc d) S_V] [TopologicalSpace P] [T2Space P] [ChartedSpace E P]
  [TopologicalSpace S] [ChartedSpace (Euc d) S] {κ : Type} {e : E ≃L[ℝ] ℝ × Euc d}
  {c_V : ℝ × S_V → V} {χ : Euc d → S_V} {c : ℝ × S → P} {ψ : Euc d → S} {u : κ → V → P}

omit [TopologicalSpace S_V] [ChartedSpace (Euc d) S_V] [TopologicalSpace S]
  [ChartedSpace (Euc d) S] in
/-- **Orientations of a union of copies of `V`**: each orientation or its negative restricts to a
given orientation of `V` on every copy. -/
theorem IsPieceUnion.exists_comap_eq (h : IsPieceUnion e c_V χ c ψ u) (hn : finrank ℝ E = n)
    (h₁ : IsOpenEmbedding (endChart e c ψ)) (h₂ : IsOpenEmbedding (endChart e c_V χ))
    (o : HomologicalOrientation P E n) (o' : HomologicalOrientation V E n) :
    (∀ i, o.comap (h.isOpenEmbedding i) = o') ∨ ∀ i, (-o).comap (h.isOpenEmbedding i) = o' := by
  subst hn
  rcases HomologicalOrientation.eq_or_eq_neg rfl (o'.comap h₂) (o.comap h₁) with h3 | h3
  · exact .inl fun i ↦ h.comap_eq o o' h₁ h₂ h3 i _
  · refine .inr fun i ↦ h.comap_eq (-o) o' h₁ h₂ ?_ i _
    rw [HomologicalOrientation.comap_neg, h3, neg_neg]

end Orientation

/-! ### The closed manifold -/

section Closed

variable {n d l : ℕ} {V : Type} [TopologicalSpace V] [T2Space V] [ChartedSpace (Euc (d + 1)) V]
  [IsManifold (𝓡 (d + 1)) ∞ V] [ConnectedSpace V] {K K' : Type} [NormedAddCommGroup K]
  [NormedSpace ℝ K] [FiniteDimensional ℝ K] [NormedAddCommGroup K'] [NormedSpace ℝ K']
  [FiniteDimensional ℝ K']

/-- **Closed manifolds from involutions of finite order.** Let `V` be a connected framed oriented
manifold with a cylindrical end over the fixed set of the involution `A` and with `H¹(V; ℤ/2) = 0`,
and let `B ⊆ V` be a set with compact complement such that `Hˡ(V, B; ℝ) → Hˡ(V; ℝ)` is bijective,
`2l = dim V`, and such that the index of `(V, B)` is not zero. If `r` times the class of `A` is
zero, `r ≥ 1`, for a group structure in which the class of a connected sum is the sum of the
classes, then there are a closed connected oriented manifold `C` whose index is, up to the sign, `r`
times the index of `(V, B)`, and a framed open subset `P` of `C` with `Hⁱ(C, P) = 0` for
`i ≤ d`, for the coefficients `ℤ/2`, `ℚ` and `ℝ`. -/
theorem exists_closedSum (h5 : 5 ≤ n) (hd0 : 0 < d) (hd : d < n)
    (A : HomotopySphereInvolution n d) [ChartedSpace (Euc d) {x | A.involution x = x}]
    [IsManifold (𝓡 d) ∞ {x | A.involution x = x}]
    (hA : IsSmoothlyEmbedded (Euc d) (𝓡 n) (Subtype.val : {x | A.involution x = x} → A.Carrier))
    {c_V : ℝ × {x | A.involution x = x} → V} {H_V : V → ℝ}
    (hc : IsCylinderEnd d (Euc (d + 1)) c_V H_V)
    (hf : haveI : IsManifold (𝓡 (d + 1)) 1 V := .of_le (n := ∞) (by simp)
      HasFraming (𝓡 (d + 1)) V K K') (hV : Subsingleton (AbsH (ZMod 2) V 1))
    (o' : HomologicalOrientation V (Euc (d + 1)) (d + 1)) {B : Set V} (hB : IsCompact Bᶜ)
    (h : l + l = d + 1) (hb : Bijective (toAbs (k := ℝ) B l))
    [FiniteDimensional ℝ (PairH ℝ V B l)]
    (hne : pairIndex B h (endFunctional o' (by simp) hB) ≠ 0) [AddCommGroup (Theta n d)]
    (hadd : ∀ A B C : HomotopySphereInvolution n d, A.IsConnectedSum B C →
      Theta.mk C = Theta.mk A + Theta.mk B) {r : ℕ} (hr : 1 ≤ r) (hA0 : r • Theta.mk A = 0) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace (Euc (d + 1)) C) (_ : T2Space C)
      (_ : IsManifold (𝓡 (d + 1)) ∞ C) (_ : CompactSpace C) (_ : ConnectedSpace C) (P : Opens C)
      (o : HomologicalOrientation C (Euc (d + 1)) (d + 1)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      cupIndex h (topEval (k := ℝ) o (by simp)) =
        ε * (r * pairIndex B h (endFunctional o' (by simp) hB)) ∧
      (haveI : IsManifold (𝓡 (d + 1)) 1 P := .of_le (n := ∞) (by simp)
       HasFraming (𝓡 (d + 1)) P K K') ∧
      ∀ i < d + 1, Subsingleton (PairH (ZMod 2) C P i) ∧ Subsingleton (PairH ℚ C P i) ∧
        Subsingleton (PairH ℝ C P i) := by
  have hE : finrank ℝ (Euc (d + 1)) = d + 1 := by simp
  let e : Euc (d + 1) ≃L[ℝ] ℝ × Euc d := .ofFinrankEq (by simp [add_comm])
  obtain ⟨χ, hχ, hall⟩ := exists_isPieceUnion_fixed h5 hd0 hd A hA hc hf e hadd
  obtain ⟨C₀, _, _, hC₀, hmk, P, _, _, _, _, c, H, κ, _, ψ, u, hκ, hcP, hψ, hu, hfP⟩ := hall r hr
  obtain ⟨g, J, R, hJ, hi, hJT⟩ :=
    exists_end_of_mk_eq_zero h5 hd0.ne' hd hadd (hmk.trans hA0)
  obtain ⟨F, _, _, _, _, _, cF, HF, hcF, ⟨oF⟩, hF⟩ :=
    exists_isCylinderEnd_fixed C₀.involution hC₀ g hJ hi hJT
  have hSc : CompactSpace {x | C₀.involution x = x} := isCompact_iff_compactSpace.1
    (isClosed_eq C₀.involution.contMDiff.continuous continuous_id).isCompact
  have hSn : Nonempty {x | C₀.involution x = x} := C₀.involution.exists_apply_eq.elim fun x hx ↦
    ⟨⟨x, hx⟩⟩
  obtain ⟨C, _, _, _, _, _, s₁, s₂, hU⟩ := hcP.exists_isClosedUnion hcF
  have := hu.connected
  have hCc : ConnectedSpace C := hU.connectedSpace
  have o₁ := hU.isOpenEmbedding₁
  have hvan : ∀ {k : Type} [Field k], (∀ q, 0 < q → Subsingleton (AbsH k F q)) → ∀ i < d + 1,
      Subsingleton (PairH k C (range s₁) i) := fun hk i hi ↦
    hU.subsingleton_pairH (hcF.subsingleton_pairH oF hE hk hi)
  -- the copies of `V` detect the cohomology of `C`
  let v (i : κ) : C(V, C) := ⟨s₁ ∘ u i, o₁.continuous.comp (hu.isOpenEmbedding i).continuous⟩
  have hv : ∀ i, IsOpenEmbedding (v i) := fun i ↦ o₁.comp (hu.isOpenEmbedding i)
  have hdet : ∀ {k : Type} [Field k], (∀ q, 0 < q → Subsingleton (AbsH k F q)) →
      ∀ q, q + 1 < d + 1 → ∀ x : AbsH k C (q + 1), (∀ i, absPull (v i) (q + 1) x = 0) → x = 0 :=
    fun {k} _ hk q hq x hx ↦ by
      refine eq_zero_of_absPull_isOpenEmbedding (s := ⟨s₁, o₁.continuous⟩) o₁ (hvan hk _ hq) ?_
      refine hu.eq_zero k q (fun i ↦ ⟨u i, (hu.isOpenEmbedding i).continuous⟩) (fun _ ↦ rfl) _
        fun i ↦ ?_
      rw [absPull_absPull]
      exact hx i
  obtain ⟨p, rfl⟩ : ∃ p, l = p + 1 := ⟨l - 1, by omega⟩
  have hC1 : Subsingleton (AbsH (ZMod 2) C 1) := subsingleton_of_forall_eq 0 fun x ↦
    hdet (fun q hq ↦ (hF q hq).1) 0 (by omega) x fun i ↦ Subsingleton.elim _ _
  obtain ⟨o, ho⟩ : ∃ o : HomologicalOrientation C (Euc (d + 1)) (d + 1),
      ∀ i, o.comap (hv i) = o' := by
    obtain ⟨o⟩ := nonempty_homologicalOrientation_of_absH hE hC1
    have h1 : ∀ (o : HomologicalOrientation C (Euc (d + 1)) (d + 1)) (i : κ),
        (o.comap o₁).comap (hu.isOpenEmbedding i) = o.comap (hv i) := fun o i ↦
      HomologicalOrientation.comap_comap ..
    rcases hu.exists_comap_eq hE (hcP.isOpenEmbedding_endChart e hψ)
      (hc.isOpenEmbedding_endChart e hχ) (o.comap o₁) o' with h2 | h2
    · exact ⟨o, fun i ↦ (h1 o i).symm.trans (h2 i)⟩
    · refine ⟨-o, fun i ↦ (h1 (-o) i).symm.trans ?_⟩
      rw [HomologicalOrientation.comap_neg]
      exact h2 i
  have hκn : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨ε, hε, hindex⟩ := cupIndex_eq_of_pieces o hE hv
    (fun i j x y hxy ↦ hu.eq_of_eq i j x y (hU.injective₁ hxy)) ho hB h hb
    (hdet (fun q hq ↦ (hF q hq).2.2) p (by omega)) hne
  let P' : Opens C := ⟨range s₁, o₁.isOpen_range⟩
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hCc, P', o,
    ε, hε, ?_, ?_, fun i hi ↦ ⟨hvan (fun q hq ↦ (hF q hq).1) i hi,
      hvan (fun q hq ↦ (hF q hq).2.1) i hi, hvan (fun q hq ↦ (hF q hq).2.2) i hi⟩⟩
  · rw [hindex, hκ]
  · let t : P → P' := fun x ↦ ⟨s₁ x, mem_range_self x⟩
    have ht : IsLocalDiffeomorph (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ t := fun x ↦ by
      have h1 : IsLocalDiffeomorphAt (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ (Subtype.val ∘ t) x :=
        hU.isLocalDiffeomorph₁ x
      exact h1.of_comp_left (isLocalDiffeomorph_subtype_val _)
        (o₁.continuous.subtype_mk _).continuousAt
    have htb : Bijective t := ⟨fun x y hxy ↦ hU.injective₁ (congrArg Subtype.val hxy),
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    exact hfP.of_isLocalDiffeomorph (ht.diffeomorphOfBijective htb).symm.isLocalDiffeomorph

end Closed

end TopComb.FixedSetClosing
