module

public import TopComb.TutteHomotopy.ElementaryCycles

/-!
# Pushing paths of the Tutte graph into a smaller interval

Let `F ⋖ G` be indecomposable flats. A path of coatoms above `F` that starts at a coatom above `G`
is deformed into a path of coatoms above `G`, followed by at most one edge. The deformation uses the
elementary triangles, the squares of the third kind, and the hypothesis `SpecialHomotopy` that
certain pairs of paths between coatoms `W` and `Y` with a decomposable intersection of corank two
are homotopic.

* `TopComb.TutteHomotopy.Pushable`: the classes of paths with such a deformation.
* `TopComb.TutteHomotopy.pushable_of_corank_three`, `TopComb.TutteHomotopy.pushable_of_adj`: paths
  of length two.
* `TopComb.TutteHomotopy.homotopyOn_of_covBy`: if all paths above `G` with the same ends are
  homotopic for the indecomposable flats `G` that cover `F`, the same holds for the paths above `F`.

## References

* W. T. Tutte, *A homotopy theorem for matroids. I*, Trans. Amer. Math. Soc. 88 (1958), 144–160.
* M. Baker, T. Jin, O. Lorscheid, *A modern perspective on Tutte's homotopy theorem*,
  arXiv:2601.02582, Appendix B.4.
-/

@[expose] public section

open SimpleGraph TopComb.PolygonComplexes

namespace TopComb.TutteHomotopy

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Any two walks with the same ends whose coatoms lie above `F` are homotopic. -/
def HomotopyOn {Γ : Set L} (𝒞 : Set (tutteGraph Γ).Subgraph) (F : L) : Prop :=
  ∀ ⦃X Y : OffCoatom Γ⦄ (p q : (tutteGraph Γ).Walk X Y), OnFlat F p → OnFlat F q →
    cls 𝒞 p = cls 𝒞 q

/-- Let `W` and `Y` be coatoms with a decomposable intersection of corank two, and let `F₁` and `F₂`
be different indecomposable flats of corank three with `F ≤ F₁, F₂ ≤ W ⊓ Y`. Then the walks from `W`
to `Y` above `F₁` are homotopic to the walks above `F₂`. -/
def SpecialHomotopy {Γ : Set L} (𝒞 : Set (tutteGraph Γ).Subgraph) (F : L) : Prop :=
  ∀ ⦃W Y : OffCoatom Γ⦄ ⦃F₁ F₂ : L⦄, Decomposable (W.1 ⊓ Y.1) →
    rk (W.1 ⊓ Y.1) + 2 = rk (⊤ : L) → Indecomposable F₁ → Indecomposable F₂ →
    rk F₁ + 3 = rk (⊤ : L) → rk F₂ + 3 = rk (⊤ : L) → F ≤ F₁ → F ≤ F₂ → F₁ ≤ W.1 ⊓ Y.1 →
    F₂ ≤ W.1 ⊓ Y.1 → F₁ ≠ F₂ → ∀ p q : (tutteGraph Γ).Walk W Y, OnFlat F₁ p → OnFlat F₂ q →
    cls 𝒞 p = cls 𝒞 q

/-- A class of walks is **pushable** to `G` if it contains a walk above `G` followed by at most one
edge. -/
def Pushable {Γ : Set L} {𝒞 : Set (tutteGraph Γ).Subgraph} (G : L) {X Y : OffCoatom Γ}
    (c : WalkClass 𝒞 X Y) : Prop :=
  ∃ (Z : OffCoatom Γ) (p : (tutteGraph Γ).Walk X Z) (q : (tutteGraph Γ).Walk Z Y),
    OnFlat G p ∧ q.length ≤ 1 ∧ c = cls 𝒞 p ⬝ cls 𝒞 q

section Pushable

variable {Γ : Set L} {𝒞 : Set (tutteGraph Γ).Subgraph} {G : L} {X Y Z : OffCoatom Γ}

theorem pushable_edge (hX : G ≤ X.1) (h : (tutteGraph Γ).Adj X Y) :
    Pushable G (edge 𝒞 h) :=
  ⟨X, .nil, .cons h .nil, onFlat_nil.2 hX, by simp, by rw [nil_comp, edge]⟩

theorem pushable_cls {p : (tutteGraph Γ).Walk X Y} (hp : OnFlat G p) : Pushable G (cls 𝒞 p) :=
  ⟨Y, p, .nil, hp, by simp, by rw [comp_nil]⟩

theorem Pushable.cls_comp {p : (tutteGraph Γ).Walk X Y} (hp : OnFlat G p) {c : WalkClass 𝒞 Y Z}
    (hc : Pushable G c) : Pushable G (cls 𝒞 p ⬝ c) := by
  obtain ⟨T, q, r, hq, hr, rfl⟩ := hc
  exact ⟨T, p.append q, r, onFlat_append.2 ⟨hp, hq⟩, hr, by rw [cls_append, comp_assoc]⟩

theorem Pushable.edge_comp (hX : G ≤ X.1) (h : (tutteGraph Γ).Adj X Y) {c : WalkClass 𝒞 Y Z}
    (hc : Pushable G c) : Pushable G (edge 𝒞 h ⬝ c) := by
  have hY : G ≤ Y.1 := by
    obtain ⟨T, q, r, hq, -⟩ := hc
    exact hq.start
  exact hc.cls_comp (p := .cons h .nil) (onFlat_cons.2 ⟨hX, onFlat_nil.2 hY⟩)

end Pushable

variable [Finite L] [IsUpperModularLattice L] [IsAtomistic L] {Γ : Set L}
  {𝒞 : Set (tutteGraph Γ).Subgraph} {F G K K₁ K₂ K' M P : L} {A X B : OffCoatom Γ}

/-- The join of two different flats of corank two above a flat of corank three is a coatom. -/
theorem isCoatom_sup_of_corank_two (hP : rk P + 3 = rk (⊤ : L)) (hPK : P ≤ K) (hPK' : P ≤ K')
    (hK : rk K + 2 = rk (⊤ : L)) (hK' : rk K' + 2 = rk (⊤ : L)) (h : K ≠ K') :
    IsCoatom (K ⊔ K') :=
  isCoatom_iff_rk.2 (by rw [rk_sup_of_covBy (covBy_iff_rk.2 ⟨hPK, by omega⟩)
    (covBy_iff_rk.2 ⟨hPK', by omega⟩) h]; omega)

/-- A coatom above two different flats of corank two is their join. -/
theorem sup_eq_of_corank_two {H : L} (hP : rk P + 3 = rk (⊤ : L)) (hPK : P ≤ K) (hPK' : P ≤ K')
    (hK : rk K + 2 = rk (⊤ : L)) (hK' : rk K' + 2 = rk (⊤ : L)) (h : K ≠ K') (hH : IsCoatom H)
    (hKH : K ≤ H) (hK'H : K' ≤ H) : K ⊔ K' = H :=
  coatom_eq_of_le (isCoatom_sup_of_corank_two hP hPK hPK' hK hK' h) hH (sup_le hKH hK'H)

section CorankThree

/- The setting: `A`, `X`, `B` is a path above the flat `P` of corank three, `A` contains the
flat `M` of corank two, and `K₁`, `K₂`, `M` are flats of corank two above `P`. -/
variable (hΓ : IsModularCut Γ) (h𝒞 : ContainsPlanarCycles Γ 𝒞) (hP : rk P + 3 = rk (⊤ : L))
  (hGM : G ≤ M) (hPM : P ≤ M) (hM : rk M + 2 = rk (⊤ : L)) (hMA : M ≤ A.1)
  (hK₁ : Indecomposable K₁) (hrK₁ : rk K₁ + 2 = rk (⊤ : L)) (hPK₁ : P ≤ K₁) (hK₁A : K₁ ≤ A.1)
  (hK₁X : K₁ ≤ X.1) (hK₂ : Indecomposable K₂) (hrK₂ : rk K₂ + 2 = rk (⊤ : L)) (hPK₂ : P ≤ K₂)
  (hK₂X : K₂ ≤ X.1) (hK₂B : K₂ ≤ B.1) (hK₂A : ¬ K₂ ≤ A.1) (hMK₁ : M ≠ K₁)
  (hZΓ : M ⊔ K₂ ∈ Γ) (hK' : Indecomposable K') (hrK' : rk K' + 2 = rk (⊤ : L)) (hPK' : P ≤ K')
  (hK'B : K' ≤ B.1) (hK'₂ : K' ≠ K₂)

include hΓ hP hPM hM hMA hrK₂ hPK₂ hK₂B hK₂A hZΓ hK' hrK' hPK' hK'B hK'₂ in
/-- The coatom `V = M ⊔ K'` lies outside of `Γ` and is adjacent to `A` and to `B`. -/
theorem exists_offCoatom_V (hK'A : ¬ K' ≤ A.1) : ∃ V : OffCoatom Γ, M ≤ V.1 ∧ K' ≤ V.1 ∧
    (tutteGraph Γ).Adj A V ∧ (tutteGraph Γ).Adj V B := by
  have hMK₂ : M ≠ K₂ := fun h => hK₂A (h ▸ hMA)
  have hMK' : M ≠ K' := fun h => hK'A (h ▸ hMA)
  have hZ := isCoatom_sup_of_corank_two hP hPM hPK₂ hM hrK₂ hMK₂
  have hV := isCoatom_sup_of_corank_two hP hPM hPK' hM hrK' hMK'
  have hZB : M ⊔ K₂ ≠ B.1 := fun h => B.2.2 (h ▸ hZΓ)
  have hVZ : M ⊔ K' ≠ M ⊔ K₂ := fun h => hZB <| by
    rw [← sup_eq_of_corank_two hP hPK₂ hPK' hrK₂ hrK' hK'₂.symm B.2.1 hK₂B hK'B]
    exact (sup_eq_of_corank_two hP hPK₂ hPK' hrK₂ hrK' hK'₂.symm hZ le_sup_right
      (h ▸ le_sup_right)).symm
  have hVΓ := hΓ.notMem_of_ne hM hMA hZ le_sup_left hZΓ hV le_sup_left hVZ
  have hVA : M ⊔ K' ≠ A.1 := fun h => hK'A (h ▸ le_sup_right)
  have hMi : Indecomposable M := indecomposable_of_three hM A.2.1 hZ hV hMA le_sup_left le_sup_left
    (fun h => hK₂A (h ▸ le_sup_right)) hVA.symm hVZ.symm
  refine ⟨⟨M ⊔ K', hV, hVΓ⟩, le_sup_left, le_sup_right,
    adj_of_le hMi hM hMA le_sup_left fun h => hVA (congrArg Subtype.val h).symm,
    adj_of_le hK' hrK' le_sup_right hK'B fun h => hZB ?_⟩
  have h' : M ≤ B.1 := h ▸ le_sup_left
  exact sup_eq_of_corank_two hP hPM hPK₂ hM hrK₂ hMK₂ B.2.1 h' hK₂B

include hΓ h𝒞 hP hGM hPM hM hMA hK₁ hrK₁ hPK₁ hK₁A hK₁X hrK₂ hPK₂ hK₂X hK₂B hK₂A hMK₁ hZΓ hK'
  hrK' hPK' hK'B hK'₂ in
/-- The case of a flat `K' ≤ B` such that `K₁ ⊔ K'` is a coatom outside of `Γ`, or `K' ≤ A`. -/
theorem pushable_of_flat (h : K' ≤ A.1 ∨ K₁ ⊔ K' ∉ Γ) (hAX : (tutteGraph Γ).Adj A X)
    (hXB : (tutteGraph Γ).Adj X B) : Pushable G (edge 𝒞 hAX ⬝ edge 𝒞 hXB) := by
  have hA := hPM.trans hMA
  have hX := hPK₁.trans hK₁X
  have hB := hPK₂.trans hK₂B
  have hAB : A ≠ B := fun h => hK₂A (h ▸ hK₂B)
  by_cases hK'A : K' ≤ A.1
  · have hAB' := adj_of_le hK' hrK' hK'A hK'B hAB
    rw [h𝒞.edge_comp hP.ge hA hX hB hAX hXB hAB']
    exact pushable_edge (hGM.trans hMA) hAB'
  replace h := h.resolve_left hK'A
  have hK₁K' : K₁ ≠ K' := fun h => hK'A (h ▸ hK₁A)
  have hK₁K₂ : K₁ ≠ K₂ := fun h => hK₂A (h ▸ hK₁A)
  have hU := isCoatom_sup_of_corank_two hP hPK₁ hPK' hrK₁ hrK' hK₁K'
  have hXB' : X.1 ≠ B.1 := fun h => hXB.1 (Subtype.ext h)
  have hK₁B : ¬ K₁ ≤ B.1 := fun h => hXB' <| by
    rw [← sup_eq_of_corank_two hP hPK₁ hPK₂ hrK₁ hrK₂ hK₁K₂ X.2.1 hK₁X hK₂X,
      sup_eq_of_corank_two hP hPK₁ hPK₂ hrK₁ hrK₂ hK₁K₂ B.2.1 h hK₂B]
  have hK'X : ¬ K' ≤ X.1 := fun h => hXB' <| by
    rw [← sup_eq_of_corank_two hP hPK' hPK₂ hrK' hrK₂ hK'₂ X.2.1 h hK₂X,
      sup_eq_of_corank_two hP hPK' hPK₂ hrK' hrK₂ hK'₂ B.2.1 hK'B hK₂B]
  obtain ⟨V, hMV, hK'V, hAV, hVB⟩ := exists_offCoatom_V hΓ hP hPM hM hMA hrK₂ hPK₂ hK₂B hK₂A hZΓ
    hK' hrK' hPK' hK'B hK'₂ hK'A
  obtain ⟨U, hUe⟩ : ∃ U : OffCoatom Γ, U.1 = K₁ ⊔ K' := ⟨⟨_, hU, h⟩, rfl⟩
  have hK₁U : K₁ ≤ U.1 := hUe ▸ le_sup_left
  have hK'U : K' ≤ U.1 := hUe ▸ le_sup_right
  have hUV : U ≠ V := fun h => hK'A <| by
    have h₁ := sup_eq_of_corank_two hP hPM hPK₁ hM hrK₁ hMK₁ A.2.1 hMA hK₁A
    have h₂ := sup_eq_of_corank_two hP hPM hPK₁ hM hrK₁ hMK₁ V.2.1 hMV (h ▸ hK₁U)
    exact h₁ ▸ h₂ ▸ hK'V
  have hAU := adj_of_le hK₁ hrK₁ hK₁A hK₁U fun h => hK'A (h ▸ hK'U)
  have hUX := adj_of_le hK₁ hrK₁ hK₁U hK₁X fun h => hK'X (h ▸ hK'U)
  have hUB := adj_of_le hK' hrK' hK'U hK'B fun h => hK₁B (h ▸ hK₁U)
  have hVU := adj_of_le hK' hrK' hK'V hK'U hUV.symm
  have hU' := hPK₁.trans hK₁U
  have hV' := hPM.trans hMV
  rw [← h𝒞.edge_comp hP.ge hA hU' hX hAU hUX hAX, comp_assoc,
    h𝒞.edge_comp hP.ge hU' hX hB hUX hXB hUB, ← h𝒞.edge_comp hP.ge hA hV' hU' hAV hVU hAU,
    comp_assoc, h𝒞.edge_comp hP.ge hV' hU' hB hVU hUB hVB]
  exact (pushable_edge (hGM.trans hMV) hVB).edge_comp (hGM.trans hMA) hAV

include hΓ h𝒞 hP hGM hPM hM hMA hK₁ hrK₁ hPK₁ hK₁A hK₁X hK₂ hrK₂ hPK₂ hK₂X hK₂B hK₂A hMK₁ hZΓ in
/-- The case in which the coatom `M ⊔ K₂` lies in `Γ`. -/
theorem pushable_of_mem (hPi : Indecomposable P) (hMX : ¬ M ≤ X.1) (hAX : (tutteGraph Γ).Adj A X)
    (hXB : (tutteGraph Γ).Adj X B) : Pushable G (edge 𝒞 hAX ⬝ edge 𝒞 hXB) := by
  have hA := hPM.trans hMA
  have hX := hPK₁.trans hK₁X
  have hB := hPK₂.trans hK₂B
  have rB := isCoatom_iff_rk.1 B.2.1
  -- a second indecomposable flat between `P` and `B`
  obtain ⟨K', hK', hrK', hPK', hK'B, hK'₂⟩ : ∃ K', Indecomposable K' ∧ rk K' + 2 = rk (⊤ : L) ∧
      P ≤ K' ∧ K' ≤ B.1 ∧ K' ≠ K₂ := by
    obtain ⟨U, V, hPU, hUB, hPV, hVB, hUV, hU, hV⟩ := exists_two_indecomposable
      (indecomposable_of_isCoatom B.2.1) hPi hB (by omega)
    have rU := rk_of_covBy hUB
    have rV := rk_of_covBy hVB
    by_cases h : U = K₂
    · exact ⟨V, hV, by omega, hPV.le, hVB.le, fun h' => hUV (h.trans h'.symm)⟩
    · exact ⟨U, hU, by omega, hPU.le, hUB.le, h⟩
  by_cases h : K' ≤ A.1 ∨ K₁ ⊔ K' ∉ Γ
  · exact pushable_of_flat hΓ h𝒞 hP hGM hPM hM hMA hK₁ hrK₁ hPK₁ hK₁A hK₁X hrK₂ hPK₂ hK₂X hK₂B hK₂A
      hMK₁ hZΓ hK' hrK' hPK' hK'B hK'₂ h hAX hXB
  obtain ⟨hK'A, hUΓ⟩ : ¬ K' ≤ A.1 ∧ K₁ ⊔ K' ∈ Γ := by simpa [not_or] using h
  have hK₁K' : K₁ ≠ K' := fun h => hK'A (h ▸ hK₁A)
  have hK₁K₂ : K₁ ≠ K₂ := fun h => hK₂A (h ▸ hK₁A)
  have hMK₂ : M ≠ K₂ := fun h => hK₂A (h ▸ hMA)
  have hU := isCoatom_sup_of_corank_two hP hPK₁ hPK' hrK₁ hrK' hK₁K'
  have hZ := isCoatom_sup_of_corank_two hP hPM hPK₂ hM hrK₂ hMK₂
  have hAB : A ≠ B := fun h => hK₂A (h ▸ hK₂B)
  by_cases hall : ∀ K, Indecomposable K → rk K + 2 = rk (⊤ : L) → P ≤ K →
      K ≤ K₁ ⊔ K' ∨ K ≤ M ⊔ K₂
  · -- the square is of the third kind
    obtain ⟨V, hMV, hK'V, hAV, hVB⟩ := exists_offCoatom_V hΓ hP hPM hM hMA hrK₂ hPK₂ hK₂B hK₂A hZΓ
      hK' hrK' hPK' hK'B hK'₂ hK'A
    have hXV : X ≠ V := fun h => hMX (h ▸ hMV)
    have e₁ : A.1 ⊓ X.1 = K₁ := inf_eq_of_corank_two hrK₁ A.2.1 X.2.1
      (fun h => hAX.1 (Subtype.ext h)) hK₁A hK₁X
    have e₂ : X.1 ⊓ B.1 = K₂ := inf_eq_of_corank_two hrK₂ X.2.1 B.2.1
      (fun h => hXB.1 (Subtype.ext h)) hK₂X hK₂B
    have e₃ : B.1 ⊓ V.1 = K' := inf_eq_of_corank_two hrK' B.2.1 V.2.1
      (fun h => hVB.1 (Subtype.ext h.symm)) hK'B hK'V
    have e₄ : V.1 ⊓ A.1 = M := inf_eq_of_corank_two hM V.2.1 A.2.1
      (fun h => hAV.1 (Subtype.ext h.symm)) hMV hMA
    have e : A.1 ⊓ X.1 ⊓ B.1 ⊓ V.1 = P := by
      refine (eq_of_rk_le (le_inf (le_inf (le_inf hA hX) hB) (hPM.trans hMV)) ?_).symm
      have h₁ : A.1 ⊓ X.1 ⊓ B.1 ⊓ V.1 ≤ K₁ := e₁ ▸ inf_le_left.trans inf_le_left
      have h₂ : A.1 ⊓ X.1 ⊓ B.1 ⊓ V.1 ≤ K₂ :=
        e₂ ▸ le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
          (inf_le_left.trans inf_le_right)
      have := rk_lt (h₁.lt_of_ne fun h => hK₁K₂ (eq_of_rk_le (h ▸ h₂) (by omega)))
      omega
    have h3 : IsThirdKind Γ A.1 X.1 B.1 V.1 := by
      refine ⟨by rw [e, hP], K₁ ⊔ K', M ⊔ K₂, hU, hZ, hUΓ, hZΓ, ?_, ?_, ?_, ?_, ?_⟩
      · rw [e₁]; exact le_sup_left
      · rw [e₃]; exact le_sup_right
      · rw [e₂]; exact le_sup_right
      · rw [e₄]; exact le_sup_left
      · rw [e]; exact hall
    rw [edge_comp_of_square hAB hXV (h𝒞.square hAX hXB hVB.symm hAV.symm hAB hXV h3)]
    exact (pushable_edge (hGM.trans hMV) hVB).edge_comp (hGM.trans hMA) hAV
  obtain ⟨N, hN, hrN, hPN, hNU, hNZ⟩ : ∃ N, Indecomposable N ∧ rk N + 2 = rk (⊤ : L) ∧ P ≤ N ∧
      ¬ N ≤ K₁ ⊔ K' ∧ ¬ N ≤ M ⊔ K₂ := by
    simpa only [not_forall, not_or, exists_prop] using hall
  have hNK₁ : N ≠ K₁ := fun h => hNU (h ▸ le_sup_left)
  have hNK' : N ≠ K' := fun h => hNU (h ▸ le_sup_right)
  have hNK₂ : N ≠ K₂ := fun h => hNZ (h ▸ le_sup_right)
  have hNM : N ≠ M := fun h => hNZ (h ▸ le_sup_left)
  -- coatoms generated by `N` and one of the flats that lie below one coatom in `Γ`
  have hNK'Γ : N ⊔ K' ∉ Γ := hΓ.notMem_of_ne (X := B) hrK' hK'B hU le_sup_right hUΓ
    (isCoatom_sup_of_corank_two hP hPN hPK' hrN hrK' hNK') le_sup_right
    fun h => hNU (h ▸ le_sup_left)
  have hNK₂Γ : N ⊔ K₂ ∉ Γ := hΓ.notMem_of_ne (X := X) hrK₂ hK₂X hZ le_sup_right hZΓ
    (isCoatom_sup_of_corank_two hP hPN hPK₂ hrN hrK₂ hNK₂) le_sup_right
    fun h => hNZ (h ▸ le_sup_left)
  have hNMΓ : N ⊔ M ∉ Γ := hΓ.notMem_of_ne (X := A) hM hMA hZ le_sup_left hZΓ
    (isCoatom_sup_of_corank_two hP hPN hPM hrN hM hNM) le_sup_right
    fun h => hNZ (h ▸ le_sup_left)
  have hNK₁Γ : N ⊔ K₁ ∉ Γ := hΓ.notMem_of_ne (X := X) hrK₁ hK₁X hU le_sup_left hUΓ
    (isCoatom_sup_of_corank_two hP hPN hPK₁ hrN hrK₁ hNK₁) le_sup_right
    fun h => hNU (h ▸ le_sup_left)
  obtain ⟨W₁, e₁⟩ : ∃ W : OffCoatom Γ, W.1 = N ⊔ M :=
    ⟨⟨_, isCoatom_sup_of_corank_two hP hPN hPM hrN hM hNM, hNMΓ⟩, rfl⟩
  obtain ⟨W₂, e₂⟩ : ∃ W : OffCoatom Γ, W.1 = N ⊔ K₂ :=
    ⟨⟨_, isCoatom_sup_of_corank_two hP hPN hPK₂ hrN hrK₂ hNK₂, hNK₂Γ⟩, rfl⟩
  obtain ⟨W₃, e₃⟩ : ∃ W : OffCoatom Γ, W.1 = N ⊔ K₁ :=
    ⟨⟨_, isCoatom_sup_of_corank_two hP hPN hPK₁ hrN hrK₁ hNK₁, hNK₁Γ⟩, rfl⟩
  have hNW₁ : N ≤ W₁.1 := e₁ ▸ le_sup_left
  have hMW₁ : M ≤ W₁.1 := e₁ ▸ le_sup_right
  have hNW₂ : N ≤ W₂.1 := e₂ ▸ le_sup_left
  have hK₂W₂ : K₂ ≤ W₂.1 := e₂ ▸ le_sup_right
  have hNW₃ : N ≤ W₃.1 := e₃ ▸ le_sup_left
  have hK₁W₃ : K₁ ≤ W₃.1 := e₃ ▸ le_sup_right
  have hK₂W₁ : ¬ K₂ ≤ W₁.1 := fun h => hNZ <|
    (sup_eq_of_corank_two hP hPM hPK₂ hM hrK₂ hMK₂ W₁.2.1 hMW₁ h).symm ▸ hNW₁
  have hMi (hNA : ¬ N ≤ A.1) : Indecomposable M := indecomposable_of_three hM A.2.1 hZ W₁.2.1 hMA
    le_sup_left hMW₁ (fun h => hK₂A (h ▸ le_sup_right)) (fun h => hNA (h ▸ hNW₁))
    fun h => hNZ (h ▸ hNW₁)
  have hAW₁ (hNA : ¬ N ≤ A.1) : (tutteGraph Γ).Adj A W₁ :=
    adj_of_le (hMi hNA) hM hMA hMW₁ fun h => hNA (h ▸ hNW₁)
  by_cases hNB : N ≤ B.1
  · refine pushable_of_flat hΓ h𝒞 hP hGM hPM hM hMA hK₁ hrK₁ hPK₁ hK₁A hK₁X hrK₂ hPK₂ hK₂X hK₂B hK₂A
      hMK₁ hZΓ hN hrN hPN hNB hNK₂ (.inr ?_) hAX hXB
    rwa [sup_comm]
  by_cases hNX : N ≤ X.1
  · have hNA : ¬ N ≤ A.1 := fun h => hAX.1 <| Subtype.ext <| by
      rw [← sup_eq_of_corank_two hP hPN hPK₁ hrN hrK₁ hNK₁ A.2.1 h hK₁A,
        sup_eq_of_corank_two hP hPN hPK₁ hrN hrK₁ hNK₁ X.2.1 hNX hK₁X]
    have hW₁X : (tutteGraph Γ).Adj W₁ X := adj_of_le hN hrN hNW₁ hNX fun h => hMX (h ▸ hMW₁)
    have := pushable_of_flat (A := W₁) hΓ h𝒞 hP hGM hPM hM hMW₁ hN hrN hPN hNW₁ hNX hrK₂ hPK₂ hK₂X
      hK₂B hK₂W₁ hNM.symm hZΓ hK' hrK' hPK' hK'B hK'₂ (.inr hNK'Γ) hW₁X hXB
    rw [← h𝒞.edge_comp hP.ge hA (hPN.trans hNW₁) hX (hAW₁ hNA) hW₁X hAX, comp_assoc]
    exact this.edge_comp (hGM.trans hMA) _
  have hXW₂ : (tutteGraph Γ).Adj X W₂ := adj_of_le hK₂ hrK₂ hK₂X hK₂W₂ fun h => hNX (h ▸ hNW₂)
  have hW₂B : (tutteGraph Γ).Adj W₂ B := adj_of_le hK₂ hrK₂ hK₂W₂ hK₂B fun h => hNB (h ▸ hNW₂)
  have hPW₂ := hPN.trans hNW₂
  by_cases hNA : N ≤ A.1
  · have hAW₂ : (tutteGraph Γ).Adj A W₂ := adj_of_le hN hrN hNA hNW₂ fun h => hK₂A (h ▸ hK₂W₂)
    rw [← h𝒞.edge_comp hP.ge hX hPW₂ hB hXW₂ hW₂B hXB, ← comp_assoc,
      h𝒞.edge_comp hP.ge hA hX hPW₂ hAX hXW₂ hAW₂]
    exact pushable_of_flat hΓ h𝒞 hP hGM hPM hM hMA hN hrN hPN hNA hNW₂ hrK₂ hPK₂ hK₂W₂ hK₂B hK₂A
      hNM.symm hZΓ hK' hrK' hPK' hK'B hK'₂ (.inr hNK'Γ) hAW₂ hW₂B
  have hPW₁ := hPN.trans hNW₁
  have hPW₃ := hPN.trans hNW₃
  have hAW₃ : (tutteGraph Γ).Adj A W₃ := adj_of_le hK₁ hrK₁ hK₁A hK₁W₃ fun h => hNA (h ▸ hNW₃)
  have hW₃X : (tutteGraph Γ).Adj W₃ X := adj_of_le hK₁ hrK₁ hK₁W₃ hK₁X fun h => hNX (h ▸ hNW₃)
  have hW₁W₂ : (tutteGraph Γ).Adj W₁ W₂ := adj_of_le hN hrN hNW₁ hNW₂ fun h => hK₂W₁ (h ▸ hK₂W₂)
  have hW₁W₃ : (tutteGraph Γ).Adj W₁ W₃ := adj_of_le hN hrN hNW₁ hNW₃ fun h => hNA <|
    sup_eq_of_corank_two hP hPM hPK₁ hM hrK₁ hMK₁ A.2.1 hMA hK₁A ▸
      (sup_eq_of_corank_two hP hPM hPK₁ hM hrK₁ hMK₁ W₁.2.1 hMW₁ (h ▸ hK₁W₃)).symm ▸ hNW₁
  have hW₃W₂ : (tutteGraph Γ).Adj W₃ W₂ := adj_of_le hN hrN hNW₃ hNW₂ fun h => hNX <|
    sup_eq_of_corank_two hP hPK₁ hPK₂ hrK₁ hrK₂ hK₁K₂ X.2.1 hK₁X hK₂X ▸
      (sup_eq_of_corank_two hP hPK₁ hPK₂ hrK₁ hrK₂ hK₁K₂ W₃.2.1 hK₁W₃ (h ▸ hK₂W₂)).symm ▸ hNW₃
  rw [← h𝒞.edge_comp hP.ge hX hPW₂ hB hXW₂ hW₂B hXB,
    ← h𝒞.edge_comp hP.ge hA hPW₃ hX hAW₃ hW₃X hAX, comp_assoc,
    ← comp_assoc (edge 𝒞 hW₃X), h𝒞.edge_comp hP.ge hPW₃ hX hPW₂ hW₃X hXW₂ hW₃W₂,
    ← h𝒞.edge_comp hP.ge hA hPW₁ hPW₃ (hAW₁ hNA) hW₁W₃ hAW₃, comp_assoc,
    ← comp_assoc (edge 𝒞 hW₁W₃), h𝒞.edge_comp hP.ge hPW₁ hPW₃ hPW₂ hW₁W₃ hW₃W₂ hW₁W₂]
  exact (pushable_of_flat (A := W₁) hΓ h𝒞 hP hGM hPM hM hMW₁ hN hrN hPN hNW₁ hNW₂ hrK₂ hPK₂ hK₂W₂
    hK₂B hK₂W₁ hNM.symm hZΓ hK' hrK' hPK' hK'B hK'₂ (.inr hNK'Γ) hW₁W₂ hW₂B).edge_comp
    (hGM.trans hMA) _

end CorankThree

section Push

variable (hΓ : IsModularCut Γ) (h𝒞 : ContainsPlanarCycles Γ 𝒞) (hS : SpecialHomotopy 𝒞 F)
  (hG : Indecomposable G) (hFG : F ⋖ G)
include hΓ h𝒞 hS hG hFG

/-- Paths of length two whose intersection has corank three. -/
theorem pushable_of_corank_three (hAX : (tutteGraph Γ).Adj A X) (hXB : (tutteGraph Γ).Adj X B)
    (hGA : G ≤ A.1) (hGX : ¬ G ≤ X.1) (hFP : F ≤ A.1 ⊓ X.1 ⊓ B.1)
    (hPi : Indecomposable (A.1 ⊓ X.1 ⊓ B.1)) (hP : rk (A.1 ⊓ X.1 ⊓ B.1) + 3 = rk (⊤ : L)) :
    Pushable G (edge 𝒞 hAX ⬝ edge 𝒞 hXB) := by
  obtain ⟨P, hPe⟩ : ∃ P, P = A.1 ⊓ X.1 ⊓ B.1 := ⟨_, rfl⟩
  rw [← hPe] at hFP hPi hP
  have hA : P ≤ A.1 := hPe ▸ inf_le_left.trans inf_le_left
  have hX : P ≤ X.1 := hPe ▸ inf_le_left.trans inf_le_right
  have hB : P ≤ B.1 := hPe ▸ inf_le_right
  have hGP : ¬ G ≤ P := fun h => hGX (h.trans hX)
  have rM := rk_sup_of_covBy_left hFG hFP hGP
  have hM : rk (G ⊔ P) + 2 = rk (⊤ : L) := by omega
  have hMA : G ⊔ P ≤ A.1 := sup_le hGA hA
  have hMX : ¬ G ⊔ P ≤ X.1 := fun h => hGX (le_sup_left.trans h)
  have hK₁ := indecomposable_of_adj hAX
  have hK₂ := indecomposable_of_adj hXB
  have hK₂A : ¬ X.1 ⊓ B.1 ≤ A.1 := fun h => by
    have := rk_le (hPe ▸ le_inf (le_inf h inf_le_left) inf_le_right : X.1 ⊓ B.1 ≤ P)
    have := hXB.2.1
    omega
  by_cases hZΓ : G ⊔ P ⊔ X.1 ⊓ B.1 ∈ Γ
  · exact pushable_of_mem hΓ h𝒞 hP le_sup_left le_sup_right hM hMA hK₁ hAX.2.1 (le_inf hA hX)
      inf_le_left inf_le_right hK₂ hXB.2.1 (le_inf hX hB) inf_le_left inf_le_right hK₂A
      (fun h => hMX (h ▸ inf_le_right)) hZΓ hPi hMX hAX hXB
  obtain ⟨Z, hZe⟩ : ∃ Z : OffCoatom Γ, Z.1 = G ⊔ P ⊔ X.1 ⊓ B.1 :=
    ⟨⟨_, isCoatom_sup_of_corank_two hP le_sup_right (le_inf hX hB) hM hXB.2.1
      fun h => hMX (h ▸ inf_le_left), hZΓ⟩, rfl⟩
  have hMZ : G ⊔ P ≤ Z.1 := hZe ▸ le_sup_left
  have hK₂Z : X.1 ⊓ B.1 ≤ Z.1 := hZe ▸ le_sup_right
  have hZ := le_sup_right.trans hMZ
  have hAZ : A ≠ Z := fun h => hK₂A (h ▸ hK₂Z)
  have hXZ : (tutteGraph Γ).Adj X Z :=
    adj_of_le hK₂ hXB.2.1 inf_le_left hK₂Z fun h => hMX (h ▸ hMZ)
  obtain ⟨q, hq, hqc⟩ : ∃ q : (tutteGraph Γ).Walk A Z, OnFlat G q ∧
      edge 𝒞 hAX ⬝ edge 𝒞 hXZ = cls 𝒞 q := by
    by_cases hMi : Indecomposable (G ⊔ P)
    · have hAZ' := adj_of_le hMi hM hMA hMZ hAZ
      exact ⟨.cons hAZ' .nil, onFlat_cons.2 ⟨hGA, onFlat_nil.2 (le_sup_left.trans hMZ)⟩,
        h𝒞.edge_comp hP.ge hA hX hZ hAX hXZ hAZ'⟩
    · have hMd : Decomposable (G ⊔ P) := not_not.1 hMi
      have hGM : G < G ⊔ P := le_sup_left.lt_of_ne fun h => hMi (h ▸ hG)
      obtain ⟨F', hF', hGF', hF'M, hrF'⟩ := exists_indecomposable_corank_three hMd hM hG hGM
      obtain ⟨q, hq⟩ := exists_walk_on (Γ := Γ) hΓ hF' (hF'M.le.trans hMA) (hF'M.le.trans hMZ)
      have hinf := inf_eq_of_corank_two hM A.2.1 Z.2.1 (fun h => hAZ (Subtype.ext h)) hMA hMZ
      refine ⟨q, hq.mono hGF', ?_⟩
      exact hS (hinf ▸ hMd) (hinf ▸ hM) hPi hF' hP hrF' hFP (hFG.le.trans hGF')
        (hinf ▸ le_sup_right) (hinf ▸ hF'M.le) (fun h => hGP (h ▸ hGF'))
        (.cons hAX (.cons hXZ .nil)) q
        (onFlat_cons.2 ⟨hA, onFlat_cons.2 ⟨hX, onFlat_nil.2 hZ⟩⟩) hq
  by_cases hZB : Z = B
  · subst hZB
    rw [hqc]
    exact pushable_cls hq
  · have hZB' : (tutteGraph Γ).Adj Z B := adj_of_le hK₂ hXB.2.1 hK₂Z inf_le_right hZB
    rw [← h𝒞.edge_comp hP.ge hX hZ hB hXZ hZB' hXB, ← comp_assoc, hqc]
    exact (pushable_edge hq.stop hZB').cls_comp hq

/-- **Paths of length two** that start at a coatom above `G` can be pushed to `G`. -/
theorem pushable_of_adj (hAX : (tutteGraph Γ).Adj A X) (hXB : (tutteGraph Γ).Adj X B)
    (hGA : G ≤ A.1) (hFX : F ≤ X.1) (hFB : F ≤ B.1) :
    Pushable G (edge 𝒞 hAX ⬝ edge 𝒞 hXB) := by
  suffices H : ∀ (P : L) (A X B : OffCoatom Γ) (hAX : (tutteGraph Γ).Adj A X)
      (hXB : (tutteGraph Γ).Adj X B), P = A.1 ⊓ X.1 ⊓ B.1 → G ≤ A.1 → F ≤ X.1 → F ≤ B.1 →
      Pushable G (edge 𝒞 hAX ⬝ edge 𝒞 hXB) from H _ A X B hAX hXB rfl hGA hFX hFB
  intro P
  induction P using (wellFounded_gt (α := L)).induction with
  | _ P ih =>
  intro A X B hAX hXB hPe hGA hFX hFB
  by_cases hGX : G ≤ X.1
  · exact (pushable_edge hGX hXB).edge_comp hGA hAX
  have hA : P ≤ A.1 := hPe ▸ inf_le_left.trans inf_le_left
  have hX : P ≤ X.1 := hPe ▸ inf_le_left.trans inf_le_right
  have hB : P ≤ B.1 := hPe ▸ inf_le_right
  have hFP : F ≤ P := hPe ▸ le_inf (le_inf (hFG.le.trans hGA) hFX) hFB
  have hK₁ := indecomposable_of_adj hAX
  have hK₂ := indecomposable_of_adj hXB
  have hPi : Indecomposable P := hPe ▸ hK₁.inf (indecomposable_of_isCoatom B.2.1)
    fun h => hXB.2.2 (h.mono inf_le_right le_rfl)
  have hPK₁ : P ≤ A.1 ⊓ X.1 := hPe ▸ inf_le_left
  have hrPK₁ := rk_le hPK₁
  have r₁ := hAX.2.1
  have r₂ := hXB.2.1
  by_cases h2 : rk P + 2 = rk (⊤ : L)
  · have e : P = A.1 ⊓ X.1 := eq_of_rk_le hPK₁ (by omega)
    by_cases hAB : A = B
    · subst hAB
      rw [edge_comp_symm hAX]
      exact pushable_cls (onFlat_nil.2 hGA)
    · have hAB' := adj_of_le hPi h2 hA hB hAB
      rw [h𝒞.edge_comp (by omega) hA hX hB hAX hXB hAB']
      exact pushable_edge hGA hAB'
  by_cases h3 : rk P + 3 = rk (⊤ : L)
  · exact pushable_of_corank_three hΓ h𝒞 hS hG hFG hAX hXB hGA hGX (hPe ▸ hFP) (hPe ▸ hPi)
      (hPe ▸ h3)
  -- the intersection has corank at least four
  obtain ⟨K, hPK, hKK₁, hK⟩ := exists_indecomposable_covBy hK₁ hPi
    (hPK₁.lt_of_ne fun h => by rw [h] at h2; omega)
  have rK := rk_of_covBy hKK₁
  have hKA := hKK₁.le.trans inf_le_left
  have hKX := hKK₁.le.trans inf_le_right
  have hKP : rk P < rk K := by omega
  have hFK := hFP.trans hPK
  have rM := rk_sup_of_covBy_left hFG hFK fun h => hGX (h.trans hKX)
  have hM : rk (G ⊔ K) + 2 = rk (⊤ : L) := by omega
  have hMA : G ⊔ K ≤ A.1 := sup_le hGA hKA
  obtain ⟨T, hT, hMT, hTA, hTΓ⟩ : ∃ T, IsCoatom T ∧ G ⊔ K ≤ T ∧ T ≠ A.1 ∧
      (T ∈ Γ ∨ ∀ H, IsCoatom H → G ⊔ K ≤ H → H ∉ Γ) := by
    by_cases h : ∃ T, IsCoatom T ∧ G ⊔ K ≤ T ∧ T ∈ Γ
    · obtain ⟨T, hT, hMT, hTΓ⟩ := h
      exact ⟨T, hT, hMT, fun h => A.2.2 (h ▸ hTΓ), .inl hTΓ⟩
    · obtain ⟨p, hp, -, hpA⟩ := exists_atom_of_lt A.2.1.lt_top
      exact ⟨_, isCoatom_sup_atom hp hM fun h => hpA (h.trans hMA), le_sup_left,
        fun h => hpA (h ▸ le_sup_right), .inr fun H hH hMH hHΓ => h ⟨H, hH, hMH, hHΓ⟩⟩
  have hGT := le_sup_left.trans hMT
  have hK₂T : ¬ X.1 ⊓ B.1 ≤ T := fun h => by
    have hKK₂ : ¬ K ≤ X.1 ⊓ B.1 := fun h' => by
      have := rk_le (hPe ▸ le_inf hKK₁.le (h'.trans inf_le_right) : K ≤ P)
      omega
    have h₁ : X.1 ⊓ B.1 < K ⊔ X.1 ⊓ B.1 := right_lt_sup.2 hKK₂
    have h₂ := rk_lt h₁
    have h₃ : K ⊔ X.1 ⊓ B.1 = X.1 := eq_of_rk_le (sup_le hKX inf_le_left)
      (by have := isCoatom_iff_rk.1 X.2.1; omega)
    have h₄ := coatom_eq_of_le X.2.1 hT (h₃ ▸ sup_le (le_sup_right.trans hMT) h)
    exact hGX (h₄ ▸ hGT)
  obtain ⟨R, hPR, hRK₂, hR, hRT⟩ := exists_indecomposable_covBy_not_le hK₂ hPi
    (le_inf hX hB) (hPK.trans (le_sup_right.trans hMT)) hK₂T
  have rR := rk_of_covBy hPR
  have hRX := hRK₂.trans inf_le_left
  have hRB := hRK₂.trans inf_le_right
  have hRA : ¬ R ≤ A.1 := fun h => hPR.lt.not_ge (hPe ▸ le_inf (le_inf h hRX) hRB)
  have rT' := rk_sup_of_covBy_left hPR (hPK.trans (le_sup_right : K ≤ G ⊔ K))
    fun h => hRA (h.trans hMA)
  have hT'c : IsCoatom (R ⊔ (G ⊔ K)) := isCoatom_iff_rk.2 (by omega)
  have hT'T : R ⊔ (G ⊔ K) ≠ T := fun h => hRT (h ▸ le_sup_left)
  have hT'A : R ⊔ (G ⊔ K) ≠ A.1 := fun h => hRA (h ▸ le_sup_left)
  have hMi : Indecomposable (G ⊔ K) := indecomposable_of_three hM A.2.1 hT hT'c hMA hMT
    le_sup_right hTA.symm hT'A.symm hT'T.symm
  have hT'Γ : R ⊔ (G ⊔ K) ∉ Γ := by
    rcases hTΓ with hTΓ | h
    · exact hΓ.notMem_of_ne hM hMA hT hMT hTΓ hT'c le_sup_right hT'T
    · exact h _ hT'c le_sup_right
  obtain ⟨T', hT'e⟩ : ∃ T' : OffCoatom Γ, T'.1 = R ⊔ (G ⊔ K) := ⟨⟨_, hT'c, hT'Γ⟩, rfl⟩
  have hRT' : R ≤ T'.1 := hT'e ▸ le_sup_left
  have hMT' : G ⊔ K ≤ T'.1 := hT'e ▸ le_sup_right
  have hGT' := le_sup_left.trans hMT'
  have hKT' := le_sup_right.trans hMT'
  have hT'X : T' ≠ X := fun h => hGX (h ▸ hGT')
  have hAT' : (tutteGraph Γ).Adj A T' :=
    adj_of_le hMi hM hMA hMT' fun h => hT'A (h ▸ hT'e.symm)
  have r₃ := rk_sup_of_covBy_left hPR hPK fun h => hRA (h.trans hKA)
  have hrK₃ : rk (R ⊔ K) + 2 = rk (⊤ : L) := by omega
  have hK₃T' : R ⊔ K ≤ T'.1 := sup_le hRT' hKT'
  have hK₃X : R ⊔ K ≤ X.1 := sup_le hRX hKX
  have hrK : rk (⊤ : L) ≤ rk K + 3 := by omega
  have step : ∀ {U : OffCoatom Γ} (hUX : (tutteGraph Γ).Adj U X), G ≤ U.1 → R ≤ U.1 →
      Pushable G (edge 𝒞 hUX ⬝ edge 𝒞 hXB) := fun hUX hGU hRU =>
    ih _ (hPR.lt.trans_le (le_inf (le_inf hRU hRX) hRB)) _ X B hUX hXB rfl hGU hFX hFB
  by_cases hK₃ : Indecomposable (R ⊔ K)
  · have hT'X' := adj_of_le hK₃ hrK₃ hK₃T' hK₃X hT'X
    rw [← h𝒞.edge_comp hrK hKA hKT' hKX hAT' hT'X' hAX, comp_assoc]
    exact (step hT'X' hGT' hRT').edge_comp hGA hAT'
  have hK₃d : Decomposable (R ⊔ K) := not_not.1 hK₃
  obtain ⟨K', hK', hRK', hK'K₃, hrK'⟩ := exists_indecomposable_corank_three hK₃d hrK₃ hR
    (le_sup_left.lt_of_ne fun h => by rw [← h] at hrK₃; omega)
  have hFK' := (hFP.trans hPR.le).trans hRK'
  have hK'T' := hK'K₃.le.trans hK₃T'
  have hK'X := hK'K₃.le.trans hK₃X
  have r₄ := rk_sup_of_covBy_left hFG hFK' fun h => hGX (h.trans hK'X)
  have hrN : rk (G ⊔ K') + 2 = rk (⊤ : L) := by omega
  have hN := indecomposable_of_corank_three hK' hrK' hK₃d hrK₃ hK'K₃.le le_sup_right hrN
    fun h => hGX (le_sup_left.trans (h.le.trans hK₃X))
  obtain ⟨U, hNU, hUT'⟩ := exists_offCoatom_ne (X := T') hΓ hN hrN (sup_le hGT' hK'T')
  have hGU := le_sup_left.trans hNU
  have hK'U := le_sup_right.trans hNU
  have hUX : U ≠ X := fun h => hGX (h ▸ hGU)
  obtain ⟨⟨i₁, s₁⟩, ⟨i₂, s₂⟩, -⟩ := corank_three_inf hK' hrK' hK₃d hrK₃ hK'K₃.le T'.2.1 X.2.1
    (fun h => hT'X (Subtype.ext h)) hK₃T' hK₃X U.2.1 hK'U (fun h => hUT' (Subtype.ext h))
    (fun h => hUX (Subtype.ext h))
  have hT'U : (tutteGraph Γ).Adj T' U := (adj_of_le i₁ s₁ inf_le_left inf_le_right hUT').symm
  have hUX' : (tutteGraph Γ).Adj U X := adj_of_le i₂ s₂ inf_le_left inf_le_right hUX
  have hinf := inf_eq_of_corank_two hrK₃ T'.2.1 X.2.1 (fun h => hT'X (Subtype.ext h)) hK₃T' hK₃X
  have key : edge 𝒞 hAT'.symm ⬝ edge 𝒞 hAX = edge 𝒞 hT'U ⬝ edge 𝒞 hUX' :=
    hS (hinf ▸ hK₃d) (hinf ▸ hrK₃) hK hK' (by omega) hrK' hFK hFK' (hinf ▸ le_sup_right)
      (hinf ▸ hK'K₃.le) (fun h => hRA (h ▸ hRK' |>.trans hKA))
      (.cons hAT'.symm (.cons hAX .nil)) (.cons hT'U (.cons hUX' .nil))
      (onFlat_cons.2 ⟨hKT', onFlat_cons.2 ⟨hKA, onFlat_nil.2 hKX⟩⟩)
      (onFlat_cons.2 ⟨hK'T', onFlat_cons.2 ⟨hK'U, onFlat_nil.2 hK'X⟩⟩)
  have key' : edge 𝒞 hAX = edge 𝒞 hAT' ⬝ (edge 𝒞 hT'U ⬝ edge 𝒞 hUX') := by
    rw [← key, ← comp_assoc, edge_comp_symm, nil_comp]
  rw [key', comp_assoc, comp_assoc]
  exact ((step hUX' hGU (hRK'.trans hK'U)).edge_comp hGT' hT'U).edge_comp hGA hAT'

/-- **Every path** above `F` that starts at a coatom above `G` can be pushed to `G`. -/
theorem pushable_of_onFlat {Y : OffCoatom Γ} (p : (tutteGraph Γ).Walk X Y) (hp : OnFlat F p)
    (hGX : G ≤ X.1) : Pushable G (cls 𝒞 p) := by
  suffices H : ∀ {A X Y : OffCoatom Γ} (p : (tutteGraph Γ).Walk X Y), OnFlat F p →
      ∀ (c : WalkClass 𝒞 A X), Pushable G c → Pushable G (c ⬝ cls 𝒞 p) by
    simpa using H p hp (cls 𝒞 .nil) (pushable_cls (onFlat_nil.2 hGX))
  intro A X Y p
  induction p with
  | nil => intro _ c hc; rwa [comp_nil]
  | @cons X Y Z h p ih =>
    intro hp c hc
    rw [onFlat_cons] at hp
    rw [cls_cons, ← comp_assoc]
    refine ih hp.2 _ ?_
    obtain ⟨T, q, r, hq, hr, rfl⟩ := hc
    rw [comp_assoc]
    refine Pushable.cls_comp hq ?_
    cases r with
    | nil =>
      rw [nil_comp]
      exact pushable_edge hq.stop h
    | cons h' r =>
      cases r with
      | nil => exact pushable_of_adj hΓ h𝒞 hS hG hFG h' h hq.stop hp.1 hp.2.start
      | cons _ _ => simp at hr

end Push

/-- **The induction step of the homotopy theorem.** Let `F` be indecomposable. If the walks above
`G` with the same ends are homotopic for every indecomposable flat `G` that covers `F`, this also
holds for the walks above `F`. -/
theorem homotopyOn_of_covBy (hΓ : IsModularCut Γ) (h𝒞 : ContainsPlanarCycles Γ 𝒞)
    (hS : SpecialHomotopy 𝒞 F) (hF : Indecomposable F)
    (h : ∀ G, F ⋖ G → Indecomposable G → HomotopyOn 𝒞 G) : HomotopyOn 𝒞 F := by
  intro X Y p q hp hq
  refine cls_eq_of_comp_reverse ?_
  have hpq : OnFlat F (p.append q.reverse) := onFlat_append.2 ⟨hp, onFlat_reverse.2 hq⟩
  generalize p.append q.reverse = r at hpq
  by_cases hXF : X.1 ≤ F
  · cases r with
    | nil => rfl
    | @cons _ Z _ h' r =>
      exact absurd (Subtype.ext (coatom_eq_of_le X.2.1 Z.2.1
        (hXF.trans (onFlat_cons.1 hpq).2.start))) h'.1
  obtain ⟨G, hFG, hGX, hG, -⟩ := exists_indecomposable_covBy_not_le
    (indecomposable_of_isCoatom X.2.1) hF hpq.start le_rfl hXF
  obtain ⟨Z, p', q', hp', hq', e⟩ := pushable_of_onFlat hΓ h𝒞 hS hG hFG r hpq hGX
  rw [e, ← cls_append]
  refine h G hFG hG _ _ (onFlat_append.2 ⟨hp', ?_⟩) (onFlat_nil.2 hGX)
  cases q' with
  | nil => exact onFlat_nil.2 hGX
  | cons h' q' =>
    cases q' with
    | nil => exact onFlat_cons.2 ⟨hp'.stop, onFlat_nil.2 hGX⟩
    | cons _ _ => simp at hq'

end TopComb.TutteHomotopy
