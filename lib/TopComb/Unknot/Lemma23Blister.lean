module

public import TopComb.Unknot.Blister
public import TopComb.Unknot.Lemma23Base

@[expose] public section

/-!
# Hanging blisters, with the two frontier clauses (interface)

`TopComb.BlisterStmt` (`Blister.lean`) gives the blisters of one stage of Lemma 23. Assembling the
stage needs two clauses per blister `B` beyond the hanging-blister properties, both true for the
blisters constructed in `BlisterProof.lean`:
* **(Fr1)** the boundary `Ḃ` lies in the top. Then two blisters meet only in kept points, the
  raising maps agree on overlaps, and a point of `conv B` removed in step S5 (the blisters onto
  their tops, `TopComb.Unknot.Lemma23Stage`) lies in the open simplex (the Sublemma).
* **(Fr2)** near a point of the bottom off the top, `|C₀|` lies in the bottom (the frontier of the
  bottom in `|C₀|` lies in the top). This is the continuity of the glued raising map and the
  freeness of the collapse of step S5.

In case 1 of `BlisterProof.lean` the blister has bottom `a·B`, top `a·b·Ḃ` and frontier `a·Ḃ`. In
case 2 the bottom `a±·B` is a neighbourhood of `B̊` in the face `vE`.

* `TopComb.BlisterFrStmt`: `BlisterStmt` with (Fr1), (Fr2); verbatim `BlisterStmt`, which states
  both clauses.
* `TopComb.blisterStmt_of_blisterFr`: it implies `BlisterStmt`.
* `TopComb.Stage23.IsBlisterFamily`: the conclusion, as a structure, and
  `TopComb.Stage23.exists_isBlisterFamily` to obtain it.
-/

noncomputable section

open Set Geometry Metric

namespace TopComb

/-- **Hanging blisters with the frontier clauses** (interface). `BlisterStmt`
together with (Fr1) `Ḃ ⊆ top B` and (Fr2) `bot B \ top B` is open in `|C₀|`. See the module
docstring. -/
def BlisterFrStmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (C : SimplicialComplex ℝ E) (v : E) (c : ℕ), IsConeComplex C v (c + 1) →
    ∀ (T TL : SimplicialComplex ℝ E), T.faces.Finite → TL ≤ T →
      T.space = coneSkelSpace C v c →
      (∀ s ∈ T.faces, ∃ f ∈ C.faces, (f.erase v).card ≤ c ∧
        convexHull ℝ (s : Set E) ⊆ convexHull ℝ (f : Set E)) →
      (∀ s ∈ TL.faces, s.card ≤ c) →
      v ∉ TL.space → (∀ y, y ≠ v → {t : ℝ | v + t • (y - v) ∈ TL.space}.Finite) →
    ∀ δ > (0 : ℝ), ∃ (D : Finset E → Finset E) (Z bot top : Finset E → Set E)
      (e : Finset E → E → E),
      ∀ B ∈ TL.faces, B.card = c →
        -- the blister lives in the top simplex `Σ_B = v * D B` of `C`
        (v ∉ D B ∧ (D B).card = c + 1 ∧ insert v (D B) ∈ C.faces ∧
          Z B ⊆ convexHull ℝ (insert v (D B) : Set E)) ∧
        -- shape: the hull of `B` and finitely many points within `δ` of the centroid of `B`
        (∃ W : Finset E, (W : Set E) ⊆ ball (finsetCentroid B) δ ∧
          Z B = convexHull ℝ ((B : Set E) ∪ (W : Set E))) ∧
        convexHull ℝ (B : Set E) ⊆ bot B ∧ bot B ⊆ Z B ∧ top B ⊆ Z B ∧
        top B ∩ convexHull ℝ (B : Set E) ⊆ ⋃ x ∈ B, convexHull ℝ ((B.erase x : Finset E) : Set E) ∧
        -- (Fr1) `Ḃ ⊆ top`
        (∀ x ∈ B, convexHull ℝ ((B.erase x : Finset E) : Set E) ⊆ top B) ∧
        -- (Fr2) the frontier of the bottom in `|C₀|` lies in the top
        (∀ x ∈ bot B \ top B, ∃ ε > (0 : ℝ), ball x ε ∩ coneSkelSpace C v c ⊆ bot B) ∧
        -- (H)
        (∀ p ∈ Z B, ∃ s : ℝ, 0 ≤ s ∧ p + s • (v - finsetCentroid (D B)) ∈ bot B ∧
          segment ℝ p (p + s • (v - finsetCentroid (D B))) ⊆ Z B ∧
          ∀ t > s, p + t • (v - finsetCentroid (D B)) ∉ convexHull ℝ (insert v (D B) : Set E)) ∧
        -- (F), in interior form: a point strictly inside a `u_B`-segment of `Z B` is an interior
        -- point of `Z B` relative to the affine span of `Σ_B`
        (∀ p ∈ Z B, ∀ t : ℝ, 0 < t → p + t • (v - finsetCentroid (D B)) ∈ Z B →
          ∀ s ∈ Ioo (0 : ℝ) t, ∃ ε > (0 : ℝ), ∀ w ∈ vectorSpan ℝ (insert v (D B) : Set E),
            ‖w‖ < ε → p + s • (v - finsetCentroid (D B)) + w ∈ Z B) ∧
        -- (T) step S5: a direction `u'` in `aff Σ_B` along which the topmost points of `Z B` are
        -- exactly its top (case 1: `u' = (a + b)/2 − B̂`; case 2: `u' = −u_B`), and the top is
        -- closed
        (∃ u' ∈ vectorSpan ℝ (insert v (D B) : Set E), u' ≠ 0 ∧
          Cyl.topSet (Z B) u' = top B) ∧ IsClosed (top B) ∧
        -- (B1)
        (∀ B' ∈ TL.faces, B'.card = c → B' ≠ B →
          Z B ∩ Z B' ⊆ convexHull ℝ (B : Set E) ∩ convexHull ℝ (B' : Set E)) ∧
        -- (B2), (B3)
        Z B ∩ coneSkelSpace C v c = bot B ∧ Z B ∩ TL.space = convexHull ℝ (B : Set E) ∧
        -- the raising map: PL, injective, bottom onto top, fixing their common part
        (∃ Tb : SimplicialComplex ℝ E, Tb.faces.Finite ∧ Tb.space = bot B ∧
          ∀ s ∈ Tb.faces, ∃ A : E →ᵃ[ℝ] E, EqOn (e B) A (convexHull ℝ (s : Set E))) ∧
        InjOn (e B) (bot B) ∧ e B '' bot B = top B ∧ ∀ x ∈ bot B ∩ top B, e B x = x

/-- `BlisterFrStmt` is `BlisterStmt`, verbatim. -/
theorem blisterStmt_of_blisterFr (h : BlisterFrStmt) : BlisterStmt := h

namespace Stage23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- **The blisters of one stage**, as delivered by `TopComb.BlisterFrStmt`: for every top simplex
`B` of `TL` (`#B = c`), a blister `Z B` in the top simplex `v * D B` of `C`, with bottom, top and
raising map. -/
structure IsBlisterFamily (C : SimplicialComplex ℝ E) (v : E) (c : ℕ)
    (TL : SimplicialComplex ℝ E) (D : Finset E → Finset E) (Z bot top : Finset E → Set E)
    (e : Finset E → E → E) : Prop where
  simplex : ∀ B ∈ TL.faces, B.card = c → v ∉ D B ∧ (D B).card = c + 1 ∧
    insert v (D B) ∈ C.faces ∧ Z B ⊆ convexHull ℝ (insert v (D B) : Set E)
  hull : ∀ B ∈ TL.faces, B.card = c → ∃ W : Finset E, Z B = convexHull ℝ ((B : Set E) ∪ (W : Set E))
  conv_sub_bot : ∀ B ∈ TL.faces, B.card = c → convexHull ℝ (B : Set E) ⊆ bot B
  bot_sub : ∀ B ∈ TL.faces, B.card = c → bot B ⊆ Z B
  top_sub : ∀ B ∈ TL.faces, B.card = c → top B ⊆ Z B
  top_inter : ∀ B ∈ TL.faces, B.card = c → top B ∩ convexHull ℝ (B : Set E) ⊆ bdry B
  up : ∀ B ∈ TL.faces, B.card = c → ∀ p ∈ Z B, ∃ s : ℝ, 0 ≤ s ∧
    p + s • (v - finsetCentroid (D B)) ∈ bot B ∧
    segment ℝ p (p + s • (v - finsetCentroid (D B))) ⊆ Z B ∧
    ∀ t > s, p + t • (v - finsetCentroid (D B)) ∉ convexHull ℝ (insert v (D B) : Set E)
  uint : ∀ B ∈ TL.faces, B.card = c →
    Stage.UInterior (Z B) (v - finsetCentroid (D B)) (vectorSpan ℝ (insert v (D B) : Set E))
  topSet : ∀ B ∈ TL.faces, B.card = c → ∃ u' ∈ vectorSpan ℝ (insert v (D B) : Set E), u' ≠ 0 ∧
    Cyl.topSet (Z B) u' = top B
  closed_top : ∀ B ∈ TL.faces, B.card = c → IsClosed (top B)
  inter : ∀ B ∈ TL.faces, B.card = c → ∀ B' ∈ TL.faces, B'.card = c → B' ≠ B →
    Z B ∩ Z B' ⊆ convexHull ℝ (B : Set E) ∩ convexHull ℝ (B' : Set E)
  bot_eq : ∀ B ∈ TL.faces, B.card = c → Z B ∩ coneSkelSpace C v c = bot B
  inter_TL : ∀ B ∈ TL.faces, B.card = c → Z B ∩ TL.space = convexHull ℝ (B : Set E)
  raise_pl : ∀ B ∈ TL.faces, B.card = c → ∃ Tb : SimplicialComplex ℝ E, Tb.faces.Finite ∧
    Tb.space = bot B ∧ ∀ s ∈ Tb.faces, ∃ A : E →ᵃ[ℝ] E, EqOn (e B) A (convexHull ℝ (s : Set E))
  raise_inj : ∀ B ∈ TL.faces, B.card = c → InjOn (e B) (bot B)
  raise_image : ∀ B ∈ TL.faces, B.card = c → e B '' bot B = top B
  raise_fix : ∀ B ∈ TL.faces, B.card = c → ∀ x ∈ bot B ∩ top B, e B x = x
  bdry_sub : ∀ B ∈ TL.faces, B.card = c → bdry B ⊆ top B
  fr : ∀ B ∈ TL.faces, B.card = c → ∀ x ∈ bot B \ top B, ∃ ε > (0 : ℝ),
    ball x ε ∩ coneSkelSpace C v c ⊆ bot B

/-- **The blisters exist**, from `TopComb.BlisterFrStmt`. -/
theorem exists_isBlisterFamily (h : BlisterFrStmt) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] {C : SimplicialComplex ℝ E} {v : E}
    {c : ℕ} (hC : IsConeComplex C v (c + 1)) {T TL : SimplicialComplex ℝ E} (hT : T.faces.Finite)
    (hTL : TL ≤ T) (hsp : T.space = coneSkelSpace C v c)
    (hsub : ∀ s ∈ T.faces, ∃ f ∈ C.faces, (f.erase v).card ≤ c ∧
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (f : Set E))
    (hcard : ∀ s ∈ TL.faces, s.card ≤ c) (hv : v ∉ TL.space)
    (hfin : ∀ y, y ≠ v → {t : ℝ | v + t • (y - v) ∈ TL.space}.Finite) :
    ∃ (D : Finset E → Finset E) (Z bot top : Finset E → Set E) (e : Finset E → E → E),
      IsBlisterFamily C v c TL D Z bot top e := by
  obtain ⟨D, Z, bot, top, e, hB⟩ := h E C v c hC T TL hT hTL hsp hsub hcard hv hfin 1 one_pos
  refine ⟨D, Z, bot, top, e, ⟨fun B hB' hc => (hB B hB' hc).1, fun B hB' hc => ?_,
    fun B hB' hc => (hB B hB' hc).2.2.1, fun B hB' hc => (hB B hB' hc).2.2.2.1,
    fun B hB' hc => (hB B hB' hc).2.2.2.2.1, fun B hB' hc => (hB B hB' hc).2.2.2.2.2.1,
    fun B hB' hc => (hB B hB' hc).2.2.2.2.2.2.2.2.1,
    fun B hB' hc => (hB B hB' hc).2.2.2.2.2.2.2.2.2.1,
    fun B hB' hc => (hB B hB' hc).2.2.2.2.2.2.2.2.2.2.1,
    fun B hB' hc => (hB B hB' hc).2.2.2.2.2.2.2.2.2.2.2.1,
    fun B hB' hc => (hB B hB' hc).2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun B hB' hc => (hB B hB' hc).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun B hB' hc => (hB B hB' hc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun B hB' hc => (hB B hB' hc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun B hB' hc => (hB B hB' hc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun B hB' hc => (hB B hB' hc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun B hB' hc => (hB B hB' hc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun B hB' hc => fun y hy => by
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
      exact (hB B hB' hc).2.2.2.2.2.2.1 x hx hyx,
    fun B hB' hc => (hB B hB' hc).2.2.2.2.2.2.2.1⟩⟩
  obtain ⟨W, -, hW⟩ := (hB B hB' hc).2.1
  exact ⟨W, hW⟩

end Stage23

end TopComb
