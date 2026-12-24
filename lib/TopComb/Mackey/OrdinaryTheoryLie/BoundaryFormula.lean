module

public import TopComb.Mackey.OrdinaryTheoryLie.ComplexConstructions

/-!
# The connecting homomorphism as a suspension

Let `(X, A)` be a pair of `G`-spaces such that `A ⊆ X` is a `G`-cofibration. In the collar pair
`(W, W₀) = (1 × X ∪ I × A, 1 × X ∪ 0 × A)` there are the maps

* `GTopPair.collarIncl P : (I × A, ∂I × A) → (W, W₀)`, the inclusion. It induces isomorphisms in
  every equivariant homology theory (`GHomologyTheory.bijective_map_collarIncl`);
* `r : (X, A) → (W, W₀)` with `r(a) = (0, a)` for `a ∈ A`, given by the homotopy extension property
  (`GTopPair.exists_collarMap`).

In every equivariant homology theory `h` the connecting homomorphism `h_{q+1}(X, A) → h_q(A)` is the
composition of `r_*`, the inverse of the isomorphism induced by the inclusion, and the suspension
isomorphism `h_{q+1}(I × A, ∂I × A) ≅ h_q(A)` (`GHomologyTheory.suspension_eq_d`). Hence a family of
homomorphisms which is natural and commutes with suspensions commutes with connecting
homomorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology unitInterval

namespace TopComb

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace GTopPair

variable (P : GTopPair G)

theorem continuous_upperSub_fst : Continuous fun p : P.upperSub => p.1.1 :=
  (continuous_fst : Continuous fun p : GCyl P.carrier => p.1).comp (inclMap P.upperSub).continuous

theorem continuous_upperSub_snd : Continuous fun p : P.upperSub => p.1.2 :=
  (continuous_snd : Continuous fun p : GCyl P.carrier => p.2).comp (inclMap P.upperSub).continuous

/-- The inclusion `(I × A, ∂I × A) → (1 × X ∪ I × A, 1 × X ∪ 0 × A)`. -/
abbrev collarIncl : suspend (ofSpace P.sub) ⟶ P.collar where
  toMap :=
    { toFun := fun p => ⟨(p.1, p.2.1), Or.inr p.2.2⟩
      continuous_toFun := (Continuous.prodMk continuous_fst
        (continuous_subtype_val.comp (continuous_snd (X := I) (Y := P.sub)))).subtype_mk _
      map_smul' := fun _ _ => rfl }
  mapsTo p hp := hp.elim (fun h => h.elim (fun h0 => Or.inr ⟨h0, p.2.2⟩) Or.inl) fun h => h.elim

/-- The end `1 × X` in `1 × X ∪ I × A`. -/
def collarEnd : SubMulAction G P.upperSub := ⟨{p | p.1.1 = 1}, fun _ _ hp => hp⟩

/-- The map `(A, ∅) → (1 × X ∪ 0 × A, 1 × X)`, `a ↦ (0, a)`. -/
abbrev collarZero : (ofSpace P.sub : GTopPair G) ⟶ within P.collar.sub P.collarEnd where
  toMap :=
    { toFun := fun a => ⟨⟨(0, a.1), Or.inr a.2⟩, Or.inr ⟨rfl, a.2⟩⟩
      continuous_toFun := by
        have h1 : Continuous fun a : P.sub => (⟨(0, a.1), Or.inr a.2⟩ : P.upperSub) :=
          (Continuous.prodMk continuous_const continuous_subtype_val).subtype_mk _
        exact h1.subtype_mk _
      map_smul' := fun _ _ => rfl }
  mapsTo _ h := h.elim

variable {P}

/-- For a `G`-cofibration `A ⊆ X` there is a `G`-map
`(X, A) → (1 × X ∪ I × A, 1 × X ∪ 0 × A)` which is `a ↦ (0, a)` on `A`. -/
theorem exists_collarMap (hP : IsGCofibration G (P.sub : Set P.carrier)) :
    ∃ r : P ⟶ P.collar, ∀ a ∈ P.sub, (r.toMap a).1 = (0, a) := by
  obtain ⟨hA, hG, hext⟩ := hP
  classical
  let f : C(P.carrier, P.upperSub) :=
    ⟨fun x => ⟨(1, x), Or.inl rfl⟩, (Continuous.prodMk continuous_const continuous_id).subtype_mk _⟩
  let φ : I × P.carrier → P.upperSub := fun p =>
    if h : p.2 ∈ P.sub then ⟨(σ p.1, p.2), Or.inr h⟩ else f p.2
  have hφ : ∀ t, ∀ a (h : a ∈ P.sub), φ (t, a) = ⟨(σ t, a), Or.inr h⟩ := fun t a h => dite_eq_left h
  obtain ⟨Φ, hΦG, hΦ0, hΦA⟩ := hext P.upperSub f φ (fun _ _ => rfl) (by
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun p : ((univ : Set I) ×ˢ (P.sub : Set P.carrier) : Set _) =>
          (⟨(σ p.1.1, p.1.2), Or.inr p.2.2⟩ : P.upperSub) :=
        (Continuous.prodMk (unitInterval.continuous_symm.comp
          (continuous_fst.comp continuous_subtype_val))
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      convert h1 using 1
      exact funext fun p => hφ p.1.1 p.1.2 p.2.2)
    (fun g t a ha => by
      rw [hφ t a ha, hφ t (g • a) (P.sub.smul_mem g ha)]
      rfl)
    (fun a ha => by
      rw [hφ 0 a ha]
      exact Subtype.ext (Prod.ext unitInterval.symm_zero rfl))
  have h1 : ∀ a ∈ P.sub, (Φ (1, a)).1 = (0, a) := fun a ha => by
    rw [hΦA 1 a ha, hφ 1 a ha]
    exact Prod.ext unitInterval.symm_one rfl
  exact ⟨⟨⟨⟨fun x => Φ (1, x), by fun_prop⟩, fun g x => hΦG g 1 x⟩, fun a ha =>
    (congrArg (· ∈ P.collarSub) (h1 a ha)).mpr (Or.inr ⟨rfl, ha⟩)⟩, h1⟩

end GTopPair

open GTopPair

namespace GHomologyTheory

variable (h : GHomologyTheory.{v} G) {P : GTopPair G}

variable (P) in
theorem bijective_map_collarZero (q : ℤ) : Bijective (h.map q P.collarZero) := by
  let Q : GTopPair G := within P.collar.sub P.collarEnd
  let Y : SubMulAction G P.collar.sub := ⟨{p | p.1.1.1 = 0}, fun _ _ hp => hp⟩
  have hc : Continuous fun p : P.collar.sub => p.1.1.1 :=
    P.continuous_upperSub_fst.comp (inclMap P.collar.sub).continuous
  have hYQ : (Y : Set P.collar.sub)ᶜ = Q.sub := by
    ext p
    refine ⟨fun hp => p.2.resolve_right fun h => hp h.1, fun hp hp' => ?_⟩
    exact zero_ne_one ((show p.1.1.1 = 0 from hp').symm.trans hp)
  have hY1 : IsClosed (Y : Set P.collar.sub) := isClosed_singleton.preimage hc
  have hQ1 : IsClosed (Q.sub : Set P.collar.sub) := isClosed_singleton.preimage hc
  have hQ2 : IsOpen (Q.sub : Set P.collar.sub) := hYQ ▸ hY1.isOpen_compl
  have h3 : closure (Y : Set P.collar.sub)ᶜ ⊆ interior Q.sub := by
    rw [hYQ, hQ1.closure_eq, hQ2.interior_eq]
  let e : (ofSpace P.sub : GTopPair G) ⟶ within Y Q.sub :=
    ⟨⟨⟨fun a => ⟨P.collarZero.toMap a, rfl⟩, P.collarZero.toMap.continuous.subtype_mk _⟩,
      fun _ _ => rfl⟩, fun _ h => h.elim⟩
  have hmem : ∀ y : Y, y.1.1.1.2 ∈ P.sub := fun y => by
    rcases y.1.2 with h1 | h1
    · exact absurd ((show y.1.1.1.1 = 0 from y.2).symm.trans h1) zero_ne_one
    · exact h1.2
  let e' : within Y Q.sub ⟶ (ofSpace P.sub : GTopPair G) :=
    ⟨⟨⟨fun y => ⟨y.1.1.1.2, hmem y⟩, (P.continuous_upperSub_snd.comp
      ((inclMap P.collar.sub).continuous.comp (inclMap Y).continuous)).subtype_mk _⟩,
      fun _ _ => rfl⟩,
      fun y hy => (zero_ne_one ((show y.1.1.1.1 = 0 from y.2).symm.trans hy)).elim⟩
  have he : Bijective (h.map q e) := h.bijective_map_of_inverse q e e' (fun _ => rfl) fun y =>
    Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext (show y.1.1.1.1 = 0 from y.2).symm rfl)))
  have h5 := (h.excision q Q Y h3).comp he
  have h6 : h.map q (withinToPair Y Q.sub) ∘ h.map q e = h.map q P.collarZero :=
    funext fun y => h.map_map q _ _ y
  exact h6 ▸ h5

/-- **The inclusion `(I × A, ∂I × A) → (1 × X ∪ I × A, 1 × X ∪ 0 × A)` induces isomorphisms** if
`A` is closed in `X` and `∂I × A ⊆ I × A` is a `G`-cofibration. -/
theorem bijective_map_collarIncl (hA : IsClosed (P.sub : Set P.carrier))
    (hc : IsGCofibration G ((suspend (ofSpace P.sub) : GTopPair G).sub : Set (GCyl P.sub)))
    (q : ℤ) :
    Bijective (h.map q P.collarIncl) := by
  refine h.bijective_map_of_isQuotientMap P.collarIncl hc ?_ ?_ ?_ q
  · have h1 : IsClosedEmbedding (P.collarIncl.toMap : GCyl P.sub → P.upperSub) := by
      have h2 : IsClosedEmbedding fun p : I × P.sub => ((p.1, p.2.1) : I × P.carrier) :=
        IsClosedEmbedding.id.prodMap hA.isClosedEmbedding_subtypeVal
      exact .of_comp .subtypeVal h2
    have h2 : IsClosed (P.collar.sub : Set P.upperSub) := by
      have hf := P.continuous_upperSub_fst
      exact (isClosed_singleton.preimage hf).union
        ((isClosed_singleton.preimage hf).inter (hA.preimage P.continuous_upperSub_snd))
    refine IsClosedMap.isQuotientMap (h1.isClosedMap.sumElim h2.isClosedMap_subtype_val)
      (h1.continuous.sumElim continuous_subtype_val) ?_
    rintro ⟨⟨t, x⟩, hx⟩
    rcases hx with hx | hx
    · exact ⟨Sum.inr ⟨⟨(t, x), Or.inl hx⟩, Or.inl hx⟩, rfl⟩
    · exact ⟨Sum.inl (t, ⟨x, hx⟩), rfl⟩
  · rintro p (hp | hp)
    · exact Or.inl (Or.inr hp)
    · exact Or.inl (Or.inl hp.1)
  · intro p p' _ hpp
    have h1 : ((p.1, p.2.1) : I × P.carrier) = (p'.1, p'.2.1) := congrArg Subtype.val hpp
    exact Prod.ext (congrArg (fun r : I × P.carrier => r.1) h1)
      (Subtype.ext (congrArg (fun r : I × P.carrier => r.2) h1))

/-- **The connecting homomorphism as a suspension.** Let `r : (X, A) → (W, W₀)` be a `G`-map with
`r(a) = (0, a)` on `A`, `z ∈ h_{q+1}(X, A)`, and let `w ∈ h_{q+1}(I × A, ∂I × A)` have the same
image in `h_{q+1}(W, W₀)` as `z`. Then the suspension isomorphism takes `w` to the boundary of
`z`. -/
theorem suspension_eq_d {r : P ⟶ P.collar} (hr : ∀ a ∈ P.sub, (r.toMap a).1 = (0, a)) {q : ℤ}
    {z : (h.h (q + 1)).obj P} {w : (h.h (q + 1)).obj (suspend (ofSpace P.sub))}
    (hw : h.map (q + 1) P.collarIncl w = h.map (q + 1) r z) :
    h.suspension (ofSpace P.sub) q w = h.d q P z := by
  apply (h.bijective_map_collarZero P q).1
  let A₀ : GTopPair G := ofSpace P.sub
  let g : within (suspend A₀).sub A₀.upperSub ⟶ within P.collar.sub P.collarEnd :=
    withinMap P.collarIncl.toMap P.collarIncl.mapsTo fun p _ hp => hp.resolve_right fun h => h.elim
  have h1 : h.map q P.collarZero (h.suspension A₀ q w) =
      h.map q g (h.tripleδ A₀.upperSub (suspend A₀).sub q w) := by
    rw [← h.map_lowerEnd_suspension, h.map_map]
    rfl
  have h2 : h.map q g (h.tripleδ A₀.upperSub (suspend A₀).sub q w) =
      h.map q (toPair (within P.collar.sub P.collarEnd))
        (h.d q P.collar (h.map (q + 1) P.collarIncl w)) := by
    rw [h.d_map]
    exact (h.map_map q (toPair (within (suspend A₀).sub A₀.upperSub)) g _).trans
      (h.map_map q (ofMap (subMap P.collarIncl))
        (toPair (within P.collar.sub P.collarEnd)) _).symm
  rw [h1, h2, hw, h.d_map]
  refine (h.map_map q (ofMap (subMap r)) _ _).trans ?_
  refine congrArg (fun f => h.map q f (h.d q P z)) (GTopPair.hom_ext fun a => ?_)
  exact Subtype.ext (Subtype.ext (hr a.1 a.2))

end GHomologyTheory

end TopComb
