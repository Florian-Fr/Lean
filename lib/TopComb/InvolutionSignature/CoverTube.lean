module

public import TopComb.FramedManifolds.EndForm
public import TopComb.InvolutionSignature.DoubleThom
public import TopComb.OrientationCovers.OrientationClass

@[expose] public section

/-!
# The tube of a bundle and a double cover of its base

Let `p : Y' → Y` be a double cover with involution `τ`, let `ν` be the image bundle of a family `Q`
of idempotents of even rank `r ≥ 2` over the compact space `Y`, and let `Θ ∈ Hʳ(p^*ν, p^*ν ∖ 0; ℝ)`
be a class that is not zero on the fibres with `τ^*Θ = -Θ`. The product `Θ_u ⌣ Θ_w` is invariant,
and so it is the pull-back of a class `Ω` of the tube `N` of `ν ⊕ ν`
(`TopComb.InvolutionSignature.exists_unique_pairPull_eq_tubeClass`), also when `ν` is not
orientable.

There is a functional `λ'` on `H²ᵖ(Y'; ℝ)` that is invariant under `τ` and restricts to the
functional `z ↦ ⟨π^*z ⌣ Ω, [N]⟩` of `Y` (`TopComb.InvolutionSignature.coverFunctional`). The classes
of `Y` are the invariant classes of `Y'`, and the classes of `N` relative to a lower set are the
anti-invariant classes of `Y'`. Therefore the difference of the index of the functional of `Y` and
of the index of the form of `N` is the index of the form `(x, x') ↦ λ'(x ⌣ τ^*x')`
(`TopComb.InvolutionSignature.quadIndex_coverForm`).
-/

noncomputable section

open Set Topology TauCeti Module Function
open TopComb.FramedManifolds TopComb.OrientationCovers TopComb.SimplexCochains

namespace TopComb.InvolutionSignature

section Covers

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {n : ℕ} {p : C(E, B)} {τ : C(E, E)}
  (hp : IsDoubleCover p τ)

namespace IsDoubleCover

include hp in
/-- **The pull-back of real classes to a double cover is injective.** -/
theorem injective_absPull (n : ℕ) : Injective (absPull (k := ℝ) p (n + 1)) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  obtain ⟨a, rfl⟩ := (bijective_toAbs_empty (k := ℝ) (n + 1)).2 a
  have h₁ : toAbs (p ⁻¹' ∅) (n + 1) (pairPull p (mapsTo_preimage' p ∅) (n + 1) a) = 0 :=
    (toAbs_pairPull _ _ _ a).trans ha
  have h₂ := (bijective_toAbs_empty (k := ℝ) (n + 1)).1 (h₁.trans (map_zero _).symm)
  rw [hp.injective_pairPull ∅ n (h₂.trans (map_zero _).symm), map_zero]

include hp in
/-- **The invariant classes are the classes that come from the base.** -/
theorem exists_absPull_eq {b : AbsH ℝ E (n + 1)} (hb : absPull τ (n + 1) b = b) :
    ∃ a, absPull p (n + 1) a = b := by
  obtain ⟨b, rfl⟩ := (bijective_toAbs_empty (k := ℝ) (n + 1)).2 b
  have h₁ : pairPull τ (hp.mapsTo ∅) (n + 1) b = b :=
    (bijective_toAbs_empty (k := ℝ) (n + 1)).1 ((toAbs_pairPull _ _ _ b).trans hb)
  exact ⟨toAbs ∅ (n + 1) (hp.descend ∅ n b),
    (toAbs_pairPull p (mapsTo_preimage' p ∅) _ _).symm.trans
      (congrArg _ (hp.pairPull_descend_of_invariant ∅ h₁))⟩

include hp in
theorem absPull_deck (a : AbsH ℝ B n) : absPull τ n (absPull p n a) = absPull p n a := by
  rw [absPull_absPull, hp.comp_eq]

include hp in
theorem absPull_deck_deck (b : AbsH ℝ E n) : absPull τ n (absPull τ n b) = b := by
  have h : τ.comp τ = ContinuousMap.id E := ContinuousMap.ext hp.invol
  rw [absPull_absPull, h, absPull_id]

/-- The transfer commutes with the change of the subset. -/
theorem res_descend {A A' : Set B} (h : A ⊆ A') (b : PairH ℝ E (p ⁻¹' A') (n + 1)) :
    res h (n + 1) (hp.descend A' n b) = hp.descend A n (res (preimage_mono h) (n + 1) b) := by
  refine hp.injective_pairPull A n ?_
  rw [hp.pairPull_descend, pairPull_res, pairPull_res]
  refine (res_pairPull p (mapsTo_preimage' p A') (preimage_mono h) _ _).symm.trans ?_
  rw [hp.pairPull_descend, map_smul, map_add]
  exact congrArg (fun x ↦ (1 / 2 : ℝ) • (_ + x)) (res_pairPull τ (hp.mapsTo A') _ _ b)

end IsDoubleCover

/-- The singular simplex of a map of the standard simplex. -/
def mkSimplex (g : C(Convexity.StdSimplex ℝ (Fin (n + 1)), E)) : Sing (TopCat.of E) n :=
  ((TopCat.of E).toSSetObjEquiv (Opposite.op (SimplexCategory.mk n))).symm g

theorem simplexMap_mkSimplex (g : C(Convexity.StdSimplex ℝ (Fin (n + 1)), E)) :
    simplexMap (mkSimplex g) = g :=
  ((TopCat.of E).toSSetObjEquiv (Opposite.op (SimplexCategory.mk n))).apply_symm_apply g

theorem simplexMap_injective {t t' : Sing (TopCat.of E) n}
    (h : ∀ x, simplexMap t x = simplexMap t' x) : t = t' :=
  ((TopCat.of E).toSSetObjEquiv (Opposite.op (SimplexCategory.mk n))).injective
    (ContinuousMap.ext h)

end Covers

/-- Products with the classes of the base in a commutative square. -/
theorem cupPull_square {k : Type} [CommRing k] {X X' Y Y' : Type} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y'] {A : Set X} {A' : Set X'}
    {f : C(X, X')} {π : C(X, Y')} {π' : C(X', Y)} {g : C(Y', Y)} (hc : π'.comp f = g.comp π)
    (hf : MapsTo f A A') {p q n : ℕ} (h : p + q = n) {u' : PairH k X' A' q} {u : PairH k X A q}
    (hu : pairPull f hf q u' = u) (z : AbsH k Y p) :
    cupPull A π h u (absPull g p z) = pairPull f hf n (cupPull A' π' h u' z) := by
  rw [pairPull_cupPull, hu, hc, cupPull_comp]

variable {Y Y' V : Type} [TopologicalSpace Y] [TopologicalSpace Y'] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Q : C(Y, V →L[ℝ] V)} {ρ : ℝ} {n m r : ℕ} {p : C(Y', Y)} {τ : C(Y', Y')}

/-- The involution `(y, u, w) ↦ (τ(y), u, w)` of a pulled-back tube. -/
def tubeDeck (Q : C(Y, V →L[ℝ] V)) (ρ : ℝ) (h : ∀ x, p (τ x) = p x) :
    C(doubleTube (Q.comp p) ρ, doubleTube (Q.comp p) ρ) :=
  ⟨fun z ↦ ⟨(τ z.1.1, z.1.2), (congrArg (fun y ↦ Q y z.1.2.1) (h z.1.1)).trans z.2.1,
    (congrArg (fun y ↦ Q y z.1.2.2) (h z.1.1)).trans z.2.2.1, z.2.2.2⟩, by fun_prop⟩

/-- **The tube of the pulled-back bundle is a double cover of the tube.** -/
theorem IsDoubleCover.tube (hp : IsDoubleCover p τ) (Q : C(Y, V →L[ℝ] V)) (ρ : ℝ) :
    IsDoubleCover (tubeMap Q ρ p) (tubeDeck Q ρ hp.apply_eq) where
  comp_eq := ContinuousMap.ext fun z ↦ Subtype.ext (Prod.ext (hp.apply_eq z.1.1) rfl)
  invol z := Subtype.ext (Prod.ext (hp.invol z.1.1) rfl)
  exists_lift n σ := by
    obtain ⟨t, ht⟩ := hp.exists_lift n (push (TopCat.ofHom (tubeProj Q ρ)) σ)
    have h (x) : p (simplexMap t x) = (simplexMap σ x).1.1 :=
      DFunLike.congr_fun (congrArg simplexMap ht) x
    let g : C(Convexity.StdSimplex ℝ (Fin (n + 1)), doubleTube (Q.comp p) ρ) :=
      ⟨fun x ↦ ⟨(simplexMap t x, (simplexMap σ x).1.2),
        (congrArg (fun y ↦ Q y _) (h x)).trans (simplexMap σ x).2.1,
        (congrArg (fun y ↦ Q y _) (h x)).trans (simplexMap σ x).2.2.1,
        (simplexMap σ x).2.2.2⟩, by fun_prop⟩
    refine ⟨mkSimplex g, simplexMap_injective fun x ↦ ?_⟩
    rw [simplexMap_push, simplexMap_mkSimplex]
    exact Subtype.ext (Prod.ext (h x) rfl)
  eq_or_eq n t t' h := by
    have h₁ (x) : tubeMap Q ρ p (simplexMap t x) = tubeMap Q ρ p (simplexMap t' x) :=
      DFunLike.congr_fun (congrArg simplexMap h) x
    have h₂ (x) : (simplexMap t' x).1.2 = (simplexMap t x).1.2 :=
      (congrArg (fun z ↦ z.1.2) (h₁ x)).symm
    let π := tubeProj (Q.comp p) ρ
    have h₃ : push (TopCat.ofHom p) (push (TopCat.ofHom π) t) =
        push (TopCat.ofHom p) (push (TopCat.ofHom π) t') :=
      simplexMap_injective fun x ↦ congrArg (fun z ↦ z.1.1) (h₁ x)
    refine (hp.eq_or_eq n _ _ h₃).imp (fun h ↦ ?_) fun h ↦ ?_
    · refine simplexMap_injective fun x ↦ Subtype.ext (Prod.ext ?_ (h₂ x))
      exact DFunLike.congr_fun (congrArg simplexMap h) x
    · refine simplexMap_injective fun x ↦ Subtype.ext (Prod.ext ?_ (h₂ x))
      exact DFunLike.congr_fun (congrArg simplexMap h) x

variable (hp : IsDoubleCover p τ)
  {Θ : PairH ℝ (imageBundle (Q.comp p)) (imageBundleCompl (Q.comp p)) r}
  (hΘ : pairPull (bundleDeck Q hp.apply_eq) (mapsTo_bundleDeck hp.apply_eq) r Θ = -Θ)

theorem mapsTo_tubeDeck_fst (h : ∀ x, p (τ x) = p x) : MapsTo (tubeDeck Q ρ h)
    (tubeFst (Q.comp p) ρ ⁻¹' imageBundleCompl (Q.comp p))
    (tubeFst (Q.comp p) ρ ⁻¹' imageBundleCompl (Q.comp p)) := fun _ h ↦ h

theorem mapsTo_tubeDeck_snd (h : ∀ x, p (τ x) = p x) : MapsTo (tubeDeck Q ρ h)
    (tubeSnd (Q.comp p) ρ ⁻¹' imageBundleCompl (Q.comp p))
    (tubeSnd (Q.comp p) ρ ⁻¹' imageBundleCompl (Q.comp p)) := fun _ h ↦ h

theorem tubeFst_comp_tubeDeck (h : ∀ x, p (τ x) = p x) : (tubeFst (Q.comp p) ρ).comp
    (tubeDeck Q ρ h) = (bundleDeck Q h).comp (tubeFst (Q.comp p) ρ) := rfl

theorem tubeSnd_comp_tubeDeck (h : ∀ x, p (τ x) = p x) : (tubeSnd (Q.comp p) ρ).comp
    (tubeDeck Q ρ h) = (bundleDeck Q h).comp (tubeSnd (Q.comp p) ρ) := rfl

include hΘ in
/-- **The class `Θ_u ⌣ Θ_w` is invariant** if `Θ` is anti-invariant. -/
theorem pairPull_tubeDeck_tubeClass (hA : MapsTo (tubeDeck Q ρ hp.apply_eq)
      (tubeCompl (Q.comp p) ρ) (tubeCompl (Q.comp p) ρ)) :
    pairPull (tubeDeck Q ρ hp.apply_eq) hA (r + r) (tubeClass ρ Θ) = tubeClass ρ Θ := by
  have h₁ : pairPull (tubeDeck Q ρ hp.apply_eq) (mapsTo_tubeDeck_fst hp.apply_eq) r
      (pairPull (tubeFst (Q.comp p) ρ) (mapsTo_preimage' _ _) r Θ) =
        -pairPull (tubeFst (Q.comp p) ρ) (mapsTo_preimage' _ _) r Θ := by
    refine (pairPull_square (tubeFst_comp_tubeDeck hp.apply_eq) (mapsTo_tubeDeck_fst hp.apply_eq)
      (mapsTo_preimage' _ _) (mapsTo_preimage' _ _) (mapsTo_bundleDeck hp.apply_eq) r Θ).trans ?_
    rw [hΘ, map_neg]
  have h₂ : pairPull (tubeDeck Q ρ hp.apply_eq) (mapsTo_tubeDeck_snd hp.apply_eq) r
      (pairPull (tubeSnd (Q.comp p) ρ) (mapsTo_preimage' _ _) r Θ) =
        -pairPull (tubeSnd (Q.comp p) ρ) (mapsTo_preimage' _ _) r Θ := by
    refine (pairPull_square (tubeSnd_comp_tubeDeck hp.apply_eq) (mapsTo_tubeDeck_snd hp.apply_eq)
      (mapsTo_preimage' _ _) (mapsTo_preimage' _ _) (mapsTo_bundleDeck hp.apply_eq) r Θ).trans ?_
    rw [hΘ, map_neg]
  have hU := isOpen_imageBundleCompl.preimage (tubeFst (Q.comp p) ρ).continuous
  have hW := isOpen_imageBundleCompl.preimage (tubeSnd (Q.comp p) ρ).continuous
  have h₃ := pairPull_unionCup hU hW hU hW rfl (tubeDeck Q ρ hp.apply_eq)
    (mapsTo_tubeDeck_fst hp.apply_eq) (mapsTo_tubeDeck_snd hp.apply_eq)
    (pairPull (tubeFst (Q.comp p) ρ) (mapsTo_preimage' _ _) r Θ)
    (pairPull (tubeSnd (Q.comp p) ρ) (mapsTo_preimage' _ _) r Θ)
  rw [h₁, h₂, map_neg, map_neg, LinearMap.neg_apply, neg_neg] at h₃
  exact h₃

include hΘ in
/-- **The orientation class of `ν ⊕ ν`**: there is one and only one class of the tube with pull-back
`Θ_u ⌣ Θ_w`. -/
theorem exists_unique_pairPull_eq_tubeClass (hr : 1 ≤ r) :
    ∃! Ω : PairH ℝ (doubleTube Q ρ) (tubeCompl Q ρ) (r + r),
      pairPull (tubeMap Q ρ p) (mapsTo_tubeMap p) (r + r) Ω = tubeClass ρ Θ := by
  have key (l : ℕ) (c : PairH ℝ (doubleTube (Q.comp p) ρ) (tubeCompl (Q.comp p) ρ) (l + 1))
      (hc : pairPull (tubeDeck Q ρ hp.apply_eq) ((hp.tube Q ρ).mapsTo (tubeCompl Q ρ)) (l + 1) c =
        c) : ∃! Ω : PairH ℝ (doubleTube Q ρ) (tubeCompl Q ρ) (l + 1),
          pairPull (tubeMap Q ρ p) (mapsTo_tubeMap p) (l + 1) Ω = c :=
    ⟨(hp.tube Q ρ).descend (tubeCompl Q ρ) l c,
      (hp.tube Q ρ).pairPull_descend_of_invariant (tubeCompl Q ρ) hc,
      fun Ω hΩ ↦ (hp.tube Q ρ).injective_pairPull (tubeCompl Q ρ) l
        (hΩ.trans ((hp.tube Q ρ).pairPull_descend_of_invariant (tubeCompl Q ρ) hc).symm)⟩
  have h₁ := pairPull_tubeDeck_tubeClass (ρ := ρ) hp hΘ ((hp.tube Q ρ).mapsTo (tubeCompl Q ρ))
  obtain ⟨l, hl⟩ : ∃ l, r + r = l + 1 := ⟨r + r - 1, by omega⟩
  generalize tubeClass ρ Θ = c at h₁ ⊢
  revert c
  rw [hl]
  exact fun c hc ↦ key l c hc

section Functionals

variable [CompactSpace Y] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [T2Space (doubleTube Q ρ)] [ChartedSpace E (doubleTube Q ρ)] {d : ℕ}
  (o : HomologicalOrientation (doubleTube Q ρ) E (n + 1)) (hn : finrank ℝ E = n + 1)

/-- **The functional of a class `Ω` of the tube**: `z ↦ ⟨π^*z ⌣ Ω, [N]⟩`. -/
def orientedFunctional (hρ : 0 < ρ) {t : ℕ} (Ω : PairH ℝ (doubleTube Q ρ) (tubeCompl Q ρ) t)
    (h : d + t = n + 1) : AbsH ℝ Y d →ₗ[ℝ] ℝ :=
  endFunctional o hn (isCompact_compl_tubeCompl hρ) ∘ₗ cupPull (tubeCompl Q ρ) (tubeProj Q ρ) h Ω

/-- **The functional on the double cover** of a class `W` of the pulled-back tube:
`z ↦ ⟨tr(π^*z ⌣ W), [N]⟩ / 2`. -/
def coverFunctional (hρ : 0 < ρ) {t : ℕ}
    (W : PairH ℝ (doubleTube (Q.comp p) ρ) (tubeMap Q ρ p ⁻¹' tubeCompl Q ρ) t)
    (h : d + t = n + 1) : AbsH ℝ Y' d →ₗ[ℝ] ℝ :=
  endFunctional o hn (isCompact_compl_tubeCompl hρ) ∘ₗ
    (hp.tube Q ρ).descend (tubeCompl Q ρ) n ∘ₗ
      cupPull (tubeMap Q ρ p ⁻¹' tubeCompl Q ρ) (tubeProj (Q.comp p) ρ) h W

variable {t : ℕ} {W : PairH ℝ (doubleTube (Q.comp p) ρ) (tubeMap Q ρ p ⁻¹' tubeCompl Q ρ) t}

theorem coverFunctional_apply (hρ : 0 < ρ) (h : d + t = n + 1) (z : AbsH ℝ Y' d) :
    coverFunctional hp o hn hρ W h z = endFunctional o hn (isCompact_compl_tubeCompl hρ)
      ((hp.tube Q ρ).descend (tubeCompl Q ρ) n
        (cupPull (tubeMap Q ρ p ⁻¹' tubeCompl Q ρ) (tubeProj (Q.comp p) ρ) h W z)) := rfl

theorem orientedFunctional_apply (hρ : 0 < ρ) (Ω : PairH ℝ (doubleTube Q ρ) (tubeCompl Q ρ) t)
    (h : d + t = n + 1) (z : AbsH ℝ Y d) :
    orientedFunctional o hn hρ Ω h z = endFunctional o hn (isCompact_compl_tubeCompl hρ)
      (cupPull (tubeCompl Q ρ) (tubeProj Q ρ) h Ω z) := rfl

/-- On the classes that come from `Y` it is the functional of `Y`. -/
theorem coverFunctional_absPull (hρ : 0 < ρ) {Ω : PairH ℝ (doubleTube Q ρ) (tubeCompl Q ρ) t}
    (hΩ : pairPull (tubeMap Q ρ p) (mapsTo_preimage' _ _) t Ω = W)
    (h : d + t = n + 1) (z : AbsH ℝ Y d) :
    coverFunctional hp o hn hρ W h (absPull p d z) = orientedFunctional o hn hρ Ω h z := by
  have h₁ := cupPull_square (f := tubeMap Q ρ p) (π := tubeProj (Q.comp p) ρ)
    (π' := tubeProj Q ρ) (g := p) rfl (mapsTo_preimage' _ _) h hΩ z
  rw [coverFunctional_apply, orientedFunctional_apply, h₁, IsDoubleCover.descend_pairPull]

/-- The functional on the double cover is invariant. -/
theorem coverFunctional_deck (hρ : 0 < ρ)
    (hW : pairPull (tubeDeck Q ρ hp.apply_eq) ((hp.tube Q ρ).mapsTo (tubeCompl Q ρ)) t W = W)
    (h : d + t = n + 1) (z : AbsH ℝ Y' d) :
    coverFunctional hp o hn hρ W h (absPull τ d z) = coverFunctional hp o hn hρ W h z := by
  have h₁ := cupPull_square (f := tubeDeck Q ρ hp.apply_eq) (π := tubeProj (Q.comp p) ρ)
    (π' := tubeProj (Q.comp p) ρ) (g := τ) rfl ((hp.tube Q ρ).mapsTo (tubeCompl Q ρ)) h hW z
  rw [coverFunctional_apply, coverFunctional_apply, h₁, IsDoubleCover.descend_deck]

end Functionals

section Form

/-- The product of the form of a piece, pulled back along a map `q` that carries the involution to
an involution over `Y'`, on classes that become multiples of a class `θ`. -/
theorem Piece.pairPull_unionCup_eq {k : Type} [CommRing k] {X X' : Type} [TopologicalSpace X]
    [TopologicalSpace X'] (P : Piece X) {q : C(X', X)} {T' : C(X', X')}
    (hq : P.T.comp q = q.comp T') (hT : MapsTo T' (q ⁻¹' P.up) (q ⁻¹' P.low)) {π : C(X', Y')}
    (hπ : π.comp T' = π) {d : ℕ} (h : d + r = m) (hm : m + m = n)
    (h₂ : (d + d) + (r + r) = n) (hr : Even r) (θ : PairH k X' (q ⁻¹' P.low) r)
    {v v' : PairH k X P.low m} {x x' : AbsH k Y' d}
    (hv : pairPull q (mapsTo_preimage' q P.low) m v = cupPull (q ⁻¹' P.low) π h θ x)
    (hv' : pairPull q (mapsTo_preimage' q P.low) m v' = cupPull (q ⁻¹' P.low) π h θ x') :
    pairPull q ((mapsTo_preimage' q P.low).union_union (mapsTo_preimage' q P.up)) n
      (unionCup P.isOpen_low P.isOpen_up hm v (pairPull P.T P.mapsTo_up m v')) =
        cupPull (q ⁻¹' P.low ∪ q ⁻¹' P.up) π h₂
          (unionCup (P.isOpen_low.preimage q.continuous) (P.isOpen_up.preimage q.continuous) rfl θ
            (pairPull T' hT r θ)) (cohomologyCup rfl x x') := by
  have h₁ : pairPull q (mapsTo_preimage' q P.up) m (pairPull P.T P.mapsTo_up m v') =
      cupPull (q ⁻¹' P.up) π h (pairPull T' hT r θ) x' := by
    rw [pairPull_square hq (mapsTo_preimage' q P.up) P.mapsTo_up hT (mapsTo_preimage' q P.low),
      hv', pairPull_cupPull, hπ]
  rw [pairPull_unionCup (P.isOpen_low.preimage q.continuous) (P.isOpen_up.preimage q.continuous)
    P.isOpen_low P.isOpen_up hm q (mapsTo_preimage' q P.low) (mapsTo_preimage' q P.up), hv, h₁]
  exact unionCup_cupPull_cupPull _ _ π h hm h₂ hr _ _ x x'

/-- The preimage of a lower set is a lower set. -/
theorem IsLowerSet.preimage {U : Set (doubleTube Q ρ)} (hU : IsLowerSet U) (g : C(Y', Y)) :
    IsLowerSet (tubeMap Q ρ g ⁻¹' U) where
  fst_ne_zero z hz := hU.fst_ne_zero (tubeMap Q ρ g z) hz
  smul_snd z hz t h₀ h₁ h := hU.smul_snd (tubeMap Q ρ g z) hz t h₀ h₁ h
  smul_fst y u h hy s hs h' := hU.smul_fst (g y) u h hy s hs h'
  exists_radius := by
    obtain ⟨η, h₀, h₁, h₂⟩ := hU.exists_radius
    exact ⟨η, h₀, h₁, fun y u h hη ↦ h₂ (g y) u h hη⟩

/-- The class `Θ_u ⌣ Θ_w` as a class relative to the preimage of the pairs `(u, w) ≠ 0`. -/
def coverClass (ρ : ℝ) (Θ : PairH ℝ (imageBundle (Q.comp p)) (imageBundleCompl (Q.comp p)) r) :
    PairH ℝ (doubleTube (Q.comp p) ρ) (tubeMap Q ρ p ⁻¹' tubeCompl Q ρ) (r + r) := tubeClass ρ Θ

variable {P : Piece (doubleTube Q ρ)} (hT : P.T = tubeSwap Q ρ) (hU : IsLowerSet P.low)

/-- The pull-back of `Θ` to the tube relative to the preimage of a lower set. -/
def lowClass {U : Set (doubleTube Q ρ)} (hU : IsLowerSet U)
    (Θ : PairH ℝ (imageBundle (Q.comp p)) (imageBundleCompl (Q.comp p)) r) :
    PairH ℝ (doubleTube (Q.comp p) ρ) (tubeMap Q ρ p ⁻¹' U) r :=
  pairPull (tubeFst (Q.comp p) ρ) (hU.preimage p).mapsTo_tubeFst r Θ

include hT in
theorem mapsTo_tubeSwap_up : MapsTo (tubeSwap (Q.comp p) ρ) (tubeMap Q ρ p ⁻¹' P.up)
    (tubeMap Q ρ p ⁻¹' P.low) := fun z hz ↦ by
  have h := P.mapsTo_up hz
  rw [hT] at h
  exact h

include hT hU in
theorem union_subset_tubeCompl : P.low ∪ P.up ⊆ tubeCompl Q ρ := by
  rintro z (hz | hz)
  · exact .inl (hU.fst_ne_zero z hz)
  · have h := hU.fst_ne_zero _ (P.mapsTo_up hz)
    rw [hT] at h
    exact .inr h

include hT in
theorem unionCup_lowClass : unionCup (P.isOpen_low.preimage (tubeMap Q ρ p).continuous)
    (P.isOpen_up.preimage (tubeMap Q ρ p).continuous) rfl (lowClass hU Θ)
      (pairPull (tubeSwap (Q.comp p) ρ) (mapsTo_tubeSwap_up hT) r (lowClass hU Θ)) =
        res (preimage_mono (union_subset_tubeCompl hT hU)) (r + r) (coverClass ρ Θ) := by
  have hup : MapsTo (tubeSnd (Q.comp p) ρ) (tubeMap Q ρ p ⁻¹' P.up)
      (imageBundleCompl (Q.comp p)) := fun z hz ↦
    (hU.preimage p).fst_ne_zero _ (mapsTo_tubeSwap_up hT hz)
  have h₁ : tubeMap Q ρ p ⁻¹' P.low ⊆ tubeFst (Q.comp p) ρ ⁻¹' imageBundleCompl (Q.comp p) :=
    (hU.preimage p).mapsTo_tubeFst
  have h₂ : tubeMap Q ρ p ⁻¹' P.up ⊆ tubeSnd (Q.comp p) ρ ⁻¹' imageBundleCompl (Q.comp p) := hup
  have h₄ : pairPull (tubeSwap (Q.comp p) ρ) (mapsTo_tubeSwap_up hT) r (lowClass hU Θ) =
      pairPull (tubeSnd (Q.comp p) ρ) hup r Θ := pairPull_pairPull _ _ _ _ r Θ
  have e₁ : lowClass hU Θ =
      res h₁ r (pairPull (tubeFst (Q.comp p) ρ) (mapsTo_preimage' _ _) r Θ) :=
    (res_pairPull (tubeFst (Q.comp p) ρ) (mapsTo_preimage' _ _) h₁ r Θ).symm
  have e₂ : pairPull (tubeSnd (Q.comp p) ρ) hup r Θ =
      res h₂ r (pairPull (tubeSnd (Q.comp p) ρ) (mapsTo_preimage' _ _) r Θ) :=
    (res_pairPull (tubeSnd (Q.comp p) ρ) (mapsTo_preimage' _ _) h₂ r Θ).symm
  rw [h₄, e₁, e₂]
  exact unionCup_res _ _ (isOpen_imageBundleCompl.preimage (tubeFst (Q.comp p) ρ).continuous)
    (isOpen_imageBundleCompl.preimage (tubeSnd (Q.comp p) ρ).continuous) rfl h₁ h₂ _ _

variable [CompactSpace Y] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [T2Space (doubleTube Q ρ)] [ChartedSpace E (doubleTube Q ρ)] {d : ℕ}
  (o : HomologicalOrientation (doubleTube Q ρ) E (n + 1)) (hn : finrank ℝ E = n + 1)

include hT in
/-- **The form of the tube on the double cover**: if the pull-backs of `v` and `v'` are the products
of `Θ_u` with the classes `x` and `x'` of `Y'`, then the value of the form is `λ'(x ⌣ x')`. -/
theorem form_eq_coverFunctional (hρ : 0 < ρ) (h : d + r = m) (hm : m + m = n + 1)
    (h₂ : (d + d) + (r + r) = n + 1) (hr : Even r) {v v' : PairH ℝ (doubleTube Q ρ) P.low m}
    {x x' : AbsH ℝ Y' d}
    (hv : pairPull (tubeMap Q ρ p) (mapsTo_preimage' _ P.low) m v =
      cupPull (tubeMap Q ρ p ⁻¹' P.low) (tubeProj (Q.comp p) ρ) h (lowClass hU Θ) x)
    (hv' : pairPull (tubeMap Q ρ p) (mapsTo_preimage' _ P.low) m v' =
      cupPull (tubeMap Q ρ p ⁻¹' P.low) (tubeProj (Q.comp p) ρ) h (lowClass hU Θ) x') :
    P.form o hn hm v v' =
      coverFunctional hp o hn hρ (coverClass ρ Θ) h₂ (cohomologyCup rfl x x') := by
  have hc := P.pairPull_unionCup_eq (q := tubeMap Q ρ p) (T' := tubeSwap (Q.comp p) ρ)
    (by rw [hT]; rfl) (mapsTo_tubeSwap_up hT) (π := tubeProj (Q.comp p) ρ) rfl h hm h₂ hr
    (lowClass hU Θ) hv hv'
  rw [unionCup_lowClass hT hU] at hc
  obtain ⟨a, ha⟩ : ∃ a, a = unionCup P.isOpen_low P.isOpen_up hm v
    (pairPull P.T P.mapsTo_up m v') := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = cupPull (tubeMap Q ρ p ⁻¹' tubeCompl Q ρ) (tubeProj (Q.comp p) ρ) h₂
    (coverClass ρ Θ) (cohomologyCup rfl x x') := ⟨_, rfl⟩
  have h₃ : pairPull (tubeMap Q ρ p) (mapsTo_preimage' _ (P.low ∪ P.up)) (n + 1) a =
      res (preimage_mono (union_subset_tubeCompl hT hU)) (n + 1) C := by
    rw [ha, hC]
    refine hc.trans ?_
    exact (pairPull_cupPull (ContinuousMap.id _) (mapsTo_id_of_subset (preimage_mono
      (union_subset_tubeCompl hT hU))) (tubeProj (Q.comp p) ρ) h₂ (coverClass ρ Θ) _).symm
  have h₄ : a = res (union_subset_tubeCompl hT hU) (n + 1)
      ((hp.tube Q ρ).descend (tubeCompl Q ρ) n C) := by
    rw [(hp.tube Q ρ).res_descend, ← h₃, IsDoubleCover.descend_pairPull]
  rw [Piece.form_apply, relCup_apply, res_self, ← ha, h₄,
    endFunctional_res_of_subset o hn P.isCompact (isCompact_compl_tubeCompl hρ),
    coverFunctional_apply, hC]

omit [CompactSpace Y] [T2Space (doubleTube Q ρ)] in
include hU in
/-- The product with `Θ_u` is an isomorphism from the cohomology of `Y'` to the cohomology of the
pulled-back tube relative to the preimage of a lower set. -/
theorem bijective_cupPull_lowClass [FiniteDimensional ℝ V] (hρ : 0 < ρ)
    (hQ : ∀ y, IsIdempotentElem (Q y)) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hF : 2 ≤ finrank ℝ F) (hr : ∀ y, finrank ℝ (Q y : V →ₗ[ℝ] V).range = finrank ℝ F)
    {Θ : PairH ℝ (imageBundle (Q.comp p)) (imageBundleCompl (Q.comp p)) (finrank ℝ F)}
    (hΘ : IsNonzeroOnFibres F Θ) (h : d + finrank ℝ F = m) :
    Bijective (cupPull (tubeMap Q ρ p ⁻¹' P.low) (tubeProj (Q.comp p) ρ) h (lowClass hU Θ)) := by
  refine bijective_of_eq (((hU.preimage p).bijective_pairPull hρ m).comp
    (bijective_cupPull_imageBundle (Q := Q.comp p) (fun y ↦ hQ _) hF (fun y ↦ hr _) hΘ h))
      fun x ↦ ?_
  exact (pairPull_cupPull (tubeFst (Q.comp p) ρ) (hU.preimage p).mapsTo_tubeFst
    (imageBundleProj (Q.comp p)) h Θ x).symm

include hT hU in
/-- **The two forms on the double cover**: the index of the form `(x, x') ↦ λ'(x ⌣ τ^*x')` of `Y'`
is the index of the form of `Y` minus the index of the form of the tube. -/
theorem quadIndex_coverForm [FiniteDimensional ℝ V] (hρ : 0 < ρ)
    (hQ : ∀ y, IsIdempotentElem (Q y)) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hF : 2 ≤ finrank ℝ F) (hr : ∀ y, finrank ℝ (Q y : V →ₗ[ℝ] V).range = finrank ℝ F)
    (he : Even (finrank ℝ F))
    {Θ : PairH ℝ (imageBundle (Q.comp p)) (imageBundleCompl (Q.comp p)) (finrank ℝ F)}
    (hΘ : IsNonzeroOnFibres F Θ)
    (hτ : pairPull (bundleDeck Q hp.apply_eq) (mapsTo_bundleDeck hp.apply_eq) _ Θ = -Θ)
    {Ω : PairH ℝ (doubleTube Q ρ) (tubeCompl Q ρ) (finrank ℝ F + finrank ℝ F)}
    (hΩ : pairPull (tubeMap Q ρ p) (mapsTo_tubeMap p) _ Ω = tubeClass ρ Θ) {j : ℕ}
    (h : j + 1 + finrank ℝ F = m) (hm : m + m = n + 1)
    (h₂ : (j + 1 + (j + 1)) + (finrank ℝ F + finrank ℝ F) = n + 1)
    [FiniteDimensional ℝ (AbsH ℝ Y' (j + 1))] :
    quadIndex (LinearMap.BilinMap.toQuadraticMap ((Piece.baseForm (coverFunctional hp o hn hρ
        (coverClass ρ Θ) h₂)).compl₂ (absPull τ (j + 1)))) =
      quadIndex (LinearMap.BilinMap.toQuadraticMap
        (Piece.baseForm (orientedFunctional o hn hρ Ω h₂))) -
          quadIndex (LinearMap.BilinMap.toQuadraticMap (P.form (k := ℝ) o hn hm)) := by
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  have hdeck : pairPull (tubeDeck Q ρ hp.apply_eq) ((hp.tube Q ρ).mapsTo (tubeCompl Q ρ)) _
      (coverClass ρ Θ) = coverClass ρ Θ := pairPull_tubeDeck_tubeClass hp hτ _
  let Φ := LinearEquiv.ofBijective _ (bijective_cupPull_lowClass hU hρ hQ hF hr hΘ h)
  let q := tubeMap Q ρ p
  let g : PairH ℝ (doubleTube Q ρ) P.low (l + 1) →ₗ[ℝ] AbsH ℝ Y' (j + 1) :=
    Φ.symm.toLinearMap ∘ₗ pairPull q (mapsTo_preimage' q P.low) (l + 1)
  have hg (v) : pairPull q (mapsTo_preimage' q P.low) (l + 1) v = Φ (g v) :=
    (Φ.apply_symm_apply _).symm
  -- the involution on the classes relative to the preimage of the lower set
  have hlow : pairPull (tubeDeck Q ρ hp.apply_eq) ((hp.tube Q ρ).mapsTo P.low) _
      (lowClass hU Θ) = -lowClass hU Θ := by
    refine (pairPull_square (tubeFst_comp_tubeDeck hp.apply_eq) _ _
      (hU.preimage p).mapsTo_tubeFst (mapsTo_bundleDeck hp.apply_eq) _ Θ).trans ?_
    rw [hτ, map_neg]
    rfl
  have hΦ (x) : pairPull (tubeDeck Q ρ hp.apply_eq) ((hp.tube Q ρ).mapsTo P.low) (l + 1) (Φ x) =
      Φ (-absPull τ (j + 1) x) := by
    have h₁ := cupPull_square (f := tubeDeck Q ρ hp.apply_eq) (π := tubeProj (Q.comp p) ρ)
      (π' := tubeProj (Q.comp p) ρ) (g := τ) rfl ((hp.tube Q ρ).mapsTo P.low) h hlow x
    refine h₁.symm.trans ?_
    rw [map_neg, map_neg Φ]
    rfl
  have key := quadIndex_involution (Piece.baseForm (coverFunctional hp o hn hρ (coverClass ρ Θ) h₂))
    (absPull τ (j + 1)) hp.absPull_deck_deck (fun x y ↦ ?_) (absPull p (j + 1)) g
    (hp.injective_absPull j) (Φ.symm.injective.comp ((hp.tube Q ρ).injective_pairPull P.low l))
    hp.absPull_deck (fun v ↦ ?_) (fun x hx ↦ hp.exists_absPull_eq hx) fun x hx ↦ ?_
  · refine key.trans (congrArg₂ (fun a b ↦ quadIndex (LinearMap.BilinMap.toQuadraticMap a) -
      quadIndex (LinearMap.BilinMap.toQuadraticMap b)) ?_ ?_)
    · refine LinearMap.ext₂ fun x y ↦ ?_
      change coverFunctional hp o hn hρ (coverClass ρ Θ) h₂ (cohomologyCup rfl _ _) = _
      rw [← absPull_cohomologyCup, coverFunctional_absPull hp o hn hρ (W := coverClass ρ Θ) hΩ]
      rfl
    · exact LinearMap.ext₂ fun v v' ↦
        (form_eq_coverFunctional hp hT hU o hn hρ h hm h₂ he (hg v) (hg v')).symm
  · change coverFunctional hp o hn hρ (coverClass ρ Θ) h₂ (cohomologyCup rfl _ _) = _
    rw [← absPull_cohomologyCup, coverFunctional_deck hp o hn hρ hdeck]
    rfl
  · have h₁ := hΦ (g v)
    rw [← hg, (hp.tube Q ρ).pairPull_deck, hg] at h₁
    exact (neg_eq_iff_eq_neg.2 (Φ.injective h₁)).symm
  · have h₁ := hΦ x
    rw [hx, neg_neg] at h₁
    refine ⟨(hp.tube Q ρ).descend P.low l (Φ x), Φ.injective ?_⟩
    rw [← hg]
    exact (hp.tube Q ρ).pairPull_descend_of_invariant P.low h₁

end Form

end TopComb.InvolutionSignature
