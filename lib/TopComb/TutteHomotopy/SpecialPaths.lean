module

public import TopComb.TutteHomotopy.Reduction

/-!
# Special paths: reduction to corank four

Let `W` and `Y` be coatoms outside of the modular cut `Γ` whose intersection is a decomposable flat
of corank two, and let `F₁` and `F₂` be two indecomposable flats of corank three below `W ⊓ Y`, with
intersection `F`. Tutte's lemma on special paths says that a path from `W` to `Y` above `F₁` is
homotopic to a path above `F₂`. In this file it is assumed that this does not hold, although the
walks above every indecomposable flat `H > F` with the same ends are homotopic.

* `TopComb.TutteHomotopy.SpecialConfig`: the assumption.
* `TopComb.TutteHomotopy.SpecialConfig.exists_coatom_T`: then `F` has corank four, and there is a
  coatom `T` outside of `Γ` such that `W ⊓ T` and `Y ⊓ T` are decomposable, and `F₁`, `F₂` do not
  lie below `T`.

## References

* W. T. Tutte, *A homotopy theorem for matroids. I*, Trans. Amer. Math. Soc. 88 (1958), 144–160.
* M. Baker, T. Jin, O. Lorscheid, *A modern perspective on Tutte's homotopy theorem*,
  arXiv:2601.02582, Appendix B.3.
-/

@[expose] public section

open SimpleGraph TopComb.PolygonComplexes

namespace TopComb.TutteHomotopy

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The setting of a minimal counterexample to the lemma on special paths. -/
structure SpecialConfig {Γ : Set L} (𝒞 : Set (tutteGraph Γ).Subgraph) (F : L) (W Y : OffCoatom Γ)
    (F₁ F₂ : L) : Prop where
  /-- `Γ` is a modular cut. -/
  cut : IsModularCut Γ
  /-- The homotopy theorem holds above larger flats. -/
  homotopyOn : ∀ H, Indecomposable H → F < H → HomotopyOn 𝒞 H
  /-- `W ⊓ Y` is decomposable. -/
  dec : Decomposable (W.1 ⊓ Y.1)
  /-- `W ⊓ Y` has corank two. -/
  corank_inf : rk (W.1 ⊓ Y.1) + 2 = rk (⊤ : L)
  /-- `F` is indecomposable. -/
  ind : Indecomposable F
  /-- `F₁` is indecomposable. -/
  ind₁ : Indecomposable F₁
  /-- `F₂` is indecomposable. -/
  ind₂ : Indecomposable F₂
  /-- `F₁` has corank three. -/
  corank₁ : rk F₁ + 3 = rk (⊤ : L)
  /-- `F₂` has corank three. -/
  corank₂ : rk F₂ + 3 = rk (⊤ : L)
  /-- `F₁` lies below `W ⊓ Y`. -/
  le₁ : F₁ ≤ W.1 ⊓ Y.1
  /-- `F₂` lies below `W ⊓ Y`. -/
  le₂ : F₂ ≤ W.1 ⊓ Y.1
  /-- `F` lies below `F₁`. -/
  lt₁ : F < F₁
  /-- `F` lies below `F₂`. -/
  lt₂ : F < F₂
  /-- `F₁` and `F₂` are different. -/
  ne : F₁ ≠ F₂
  /-- No path above `F₁` is homotopic to a path above `F₂`. -/
  not_homotopic : ∀ p q : (tutteGraph Γ).Walk W Y, OnFlat F₁ p → OnFlat F₂ q → cls 𝒞 p ≠ cls 𝒞 q

/-- **Transversals** of `F`, of rank `rk F + 2`: indecomposable flats that lie neither below `W` nor
below `Y`. -/
structure IsTransversal (F W Y B : L) : Prop where
  /-- `B` is indecomposable. -/
  ind : Indecomposable B
  /-- `F` lies below `B`. -/
  le : F ≤ B
  /-- The rank. -/
  rk_eq : rk B = rk F + 2
  /-- `B` does not lie below `W`. -/
  not_le_left : ¬ B ≤ W
  /-- `B` does not lie below `Y`. -/
  not_le_right : ¬ B ≤ Y

theorem IsTransversal.swap {F W Y B : L} (h : IsTransversal F W Y B) : IsTransversal F Y W B :=
  ⟨h.ind, h.le, h.rk_eq, h.not_le_right, h.not_le_left⟩

namespace SpecialConfig

variable {Γ : Set L} {𝒞 : Set (tutteGraph Γ).Subgraph} {F F₁ F₂ A B B' : L}
  {W Y X' Z' I : OffCoatom Γ}

theorem swap (h : SpecialConfig 𝒞 F W Y F₁ F₂) : SpecialConfig 𝒞 F Y W F₁ F₂ where
  __ := h
  dec := by rw [inf_comm]; exact h.dec
  corank_inf := by rw [inf_comm]; exact h.corank_inf
  le₁ := by rw [inf_comm]; exact h.le₁
  le₂ := by rw [inf_comm]; exact h.le₂
  not_homotopic p q hp hq hpq := by
    have := cls_reverse_eq hpq
    exact h.not_homotopic p.reverse q.reverse (onFlat_reverse.2 hp) (onFlat_reverse.2 hq) this

theorem flip (h : SpecialConfig 𝒞 F W Y F₁ F₂) : SpecialConfig 𝒞 F W Y F₂ F₁ where
  __ := h
  ind₁ := h.ind₂
  ind₂ := h.ind₁
  corank₁ := h.corank₂
  corank₂ := h.corank₁
  le₁ := h.le₂
  le₂ := h.le₁
  lt₁ := h.lt₂
  lt₂ := h.lt₁
  ne := h.ne.symm
  not_homotopic p q hp hq hpq := h.not_homotopic q p hq hp hpq.symm

variable [Finite L] [IsUpperModularLattice L] [IsAtomistic L] (h : SpecialConfig 𝒞 F W Y F₁ F₂)
include h

omit [IsAtomistic L] in
theorem ne_coatom : W.1 ≠ Y.1 := fun e => by
  have h₁ := h.corank_inf
  rw [e, inf_idem] at h₁
  have := isCoatom_iff_rk.1 Y.2.1
  omega

theorem covering : Covering W.1 Y.1 := by
  by_contra hc
  exact (indecomposable_inf_iff W.2.1 Y.2.1 h.ne_coatom h.corank_inf).2 hc h.dec

/-- The coatoms above `W ⊓ Y` are `W` and `Y`. -/
theorem eq_or_eq {H : L} (hH : IsCoatom H) (hle : W.1 ⊓ Y.1 ≤ H) : H = W.1 ∨ H = Y.1 :=
  h.dec.eq_or_eq h.corank_inf W.2.1 Y.2.1 h.ne_coatom inf_le_left inf_le_right hH hle

/-- An indecomposable flat `A` that covers `F` and does not lie below `W ⊓ Y` generates together
with `F₁` an indecomposable flat of corank two. -/
theorem sup_corank_two (hA : F ⋖ A) (hA' : ¬ A ≤ W.1 ⊓ Y.1) :
    rk (A ⊔ F₁) + 2 = rk (⊤ : L) ∧ Indecomposable (A ⊔ F₁) := by
  have h₁ := rk_sup_of_covBy_left hA h.lt₁.le fun h' => hA' (h'.trans h.le₁)
  have h₂ := h.corank₁
  refine ⟨by omega, indecomposable_of_corank_three h.ind₁ h.corank₁ h.dec h.corank_inf h.le₁
    le_sup_right (by omega) fun e => hA' (e ▸ le_sup_left)⟩

/-- A transversal generates together with `F₁` a coatom. -/
theorem isCoatom_sup (hB : IsTransversal F W.1 Y.1 B) : IsCoatom (B ⊔ F₁) := by
  have h₁ := rk_sup_le hB.le h.lt₁.le
  have h₂ := hB.rk_eq
  have h₃ := h.corank₁
  have h₄ : F₁ < B ⊔ F₁ := right_lt_sup.2 fun h' => hB.not_le_left (h'.trans
    (h.le₁.trans inf_le_left))
  have h₅ := rk_lt h₄
  by_cases hr : rk (B ⊔ F₁) + 2 = rk (⊤ : L)
  · exact ((le_or_le_of_corank_three h.corank₁ h.dec h.corank_inf h.le₁ W.2.1 Y.2.1 h.ne_coatom
      inf_le_left inf_le_right le_sup_right hr).elim (fun h' => hB.not_le_left
        (le_sup_left.trans h')) fun h' => hB.not_le_right (le_sup_left.trans h')).elim
  · exact isCoatom_iff_rk.2 (by omega)

/-- A transversal intersects `W` in an indecomposable flat that covers `F` and does not lie below
`Y`. -/
theorem inf_left (hB : IsTransversal F W.1 Y.1 B) :
    F ⋖ B ⊓ W.1 ∧ Indecomposable (B ⊓ W.1) ∧ ¬ B ⊓ W.1 ≤ Y.1 := by
  obtain ⟨U, V, hU, hUB, hV, hVB, hUV, hUi, hVi⟩ := exists_two_indecomposable hB.ind h.ind hB.le
    hB.rk_eq
  have key : ∀ {U}, F ⋖ U → U ≤ W.1 ∨ U ≤ Y.1 := by
    intro U hU
    obtain ⟨p, hp, -, rfl⟩ := exists_eq_sup_atom hU
    exact (h.covering p hp).imp (sup_le (h.lt₁.le.trans (h.le₁.trans inf_le_left)))
      (sup_le (h.lt₁.le.trans (h.le₁.trans inf_le_right)))
  have hsup : U ⊔ V = B := (hUB.eq_or_eq le_sup_left (sup_le hUB.le hVB.le)).resolve_left
    fun h' => hUV (hU.eq_or_eq hV.le (le_sup_right.trans_eq h') |>.resolve_left hV.ne').symm
  have fin : ∀ {U}, F ⋖ U → U ⋖ B → Indecomposable U → U ≤ W.1 → ¬ U ≤ Y.1 →
      F ⋖ B ⊓ W.1 ∧ Indecomposable (B ⊓ W.1) ∧ ¬ B ⊓ W.1 ≤ Y.1 := by
    intro U hU hUB hUi hUW hUY
    have e : B ⊓ W.1 = U := inf_eq_of_not_le hUB.le (rk_of_covBy hUB).le hUW hB.not_le_left
    exact e ▸ ⟨hU, hUi, hUY⟩
  by_cases hUW : U ≤ W.1
  · by_cases hUY : U ≤ Y.1
    · rcases key hV with hVW | hVY
      · exact absurd (hsup ▸ sup_le hUW hVW) hB.not_le_left
      · exact absurd (hsup ▸ sup_le hUY hVY) hB.not_le_right
    · exact fin hU hUB hUi hUW hUY
  · have hUY := (key hU).resolve_left hUW
    have hVY : ¬ V ≤ Y.1 := fun h' => hB.not_le_right (hsup ▸ sup_le hUY h')
    exact fin hV hVB hVi ((key hV).resolve_right hVY) hVY

/-- A coatom outside of `Γ` that contains `F₁` and a transversal is adjacent to `W`. -/
theorem adj_left (hB : IsTransversal F W.1 Y.1 B) (hBX : B ≤ X'.1) (hX : F₁ ≤ X'.1) :
    (tutteGraph Γ).Adj W X' := by
  obtain ⟨h₁, -, h₃⟩ := h.inf_left hB
  obtain ⟨h₄, h₅⟩ := h.sup_corank_two h₁ fun h' => h₃ (h'.trans inf_le_right)
  exact adj_of_le h₅ h₄ (sup_le inf_le_right (h.le₁.trans inf_le_left))
    (sup_le (inf_le_left.trans hBX) hX) fun e => hB.not_le_left (e ▸ hBX)

theorem adj_right (hB : IsTransversal F W.1 Y.1 B) (hBX : B ≤ X'.1) (hX : F₁ ≤ X'.1) :
    (tutteGraph Γ).Adj X' Y := (h.swap.adj_left hB.swap hBX hX).symm

/-- The path from `W` over `X'` to `Y` above `F₁` is not homotopic to the path over `Z'` above
`F₂`. -/
theorem edge_comp_ne (hB : IsTransversal F W.1 Y.1 B) (hBX : B ≤ X'.1) (hX : F₁ ≤ X'.1)
    (hB' : IsTransversal F W.1 Y.1 B') (hBZ : B' ≤ Z'.1) (hZ : F₂ ≤ Z'.1) :
    edge 𝒞 (h.adj_left hB hBX hX) ⬝ edge 𝒞 (h.adj_right hB hBX hX) ≠
      edge 𝒞 (h.flip.adj_left hB' hBZ hZ) ⬝ edge 𝒞 (h.flip.adj_right hB' hBZ hZ) :=
  h.not_homotopic (.cons (h.adj_left hB hBX hX) (.cons (h.adj_right hB hBX hX) .nil))
    (.cons (h.flip.adj_left hB' hBZ hZ) (.cons (h.flip.adj_right hB' hBZ hZ) .nil))
    (onFlat_cons.2 ⟨h.le₁.trans inf_le_left, onFlat_cons.2 ⟨hX, onFlat_nil.2
      (h.le₁.trans inf_le_right)⟩⟩)
    (onFlat_cons.2 ⟨h.le₂.trans inf_le_left, onFlat_cons.2 ⟨hZ, onFlat_nil.2
      (h.le₂.trans inf_le_right)⟩⟩)

/-- **The poles of a transversal**: the coatoms generated by a transversal with `F₁` and with `F₂`
do not both lie outside of `Γ`. -/
theorem poles (hB : IsTransversal F W.1 Y.1 B) (hBX : B ≤ X'.1) (hX : F₁ ≤ X'.1) (hBZ : B ≤ Z'.1)
    (hZ : F₂ ≤ Z'.1) : False := by
  obtain ⟨ε, hε⟩ := exists_walk_on (Γ := Γ) h.cut hB.ind hBX hBZ
  obtain ⟨h₁, h₂, -⟩ := h.inf_left hB
  obtain ⟨h₃, h₄, -⟩ := h.swap.inf_left hB.swap
  refine h.edge_comp_ne hB hBX hX hB hBZ hZ ?_
  have c₁ : edge 𝒞 (h.adj_left hB hBX hX) ⬝ cls 𝒞 ε = edge 𝒞 (h.flip.adj_left hB hBZ hZ) :=
    h.homotopyOn _ h₂ h₁.lt (.cons (h.adj_left hB hBX hX) ε)
      (.cons (h.flip.adj_left hB hBZ hZ) .nil)
      (onFlat_cons.2 ⟨inf_le_right, hε.mono inf_le_left⟩)
      (onFlat_cons.2 ⟨inf_le_right, onFlat_nil.2 (inf_le_left.trans hBZ)⟩)
  have c₂ : edge 𝒞 (h.adj_right hB hBX hX) = cls 𝒞 ε ⬝ edge 𝒞 (h.flip.adj_right hB hBZ hZ) :=
    h.homotopyOn _ h₄ h₃.lt (.cons (h.adj_right hB hBX hX) .nil)
      (ε.append (.cons (h.flip.adj_right hB hBZ hZ) .nil))
      (onFlat_cons.2 ⟨inf_le_left.trans hBX, onFlat_nil.2 inf_le_right⟩)
      (onFlat_append.2 ⟨hε.mono inf_le_left, onFlat_cons.2 ⟨inf_le_left.trans hBZ,
        onFlat_nil.2 inf_le_right⟩⟩)
  rw [c₂, ← comp_assoc, c₁]

theorem sup_mem_or (hB : IsTransversal F W.1 Y.1 B) : B ⊔ F₁ ∈ Γ ∨ B ⊔ F₂ ∈ Γ := by
  by_contra! h'
  exact h.poles hB (X' := ⟨_, h.isCoatom_sup hB, h'.1⟩) (Z' := ⟨_, h.flip.isCoatom_sup hB, h'.2⟩)
    le_sup_left le_sup_right le_sup_left le_sup_right

/-- Let `B` and `B'` be transversals above `A > F` such that `B` and `F₁`, and `B'` and `F₂`, lie
below coatoms outside of `Γ`. Then every coatom `I ∉ Γ` above `B` and `B'` intersects `Y` in a
decomposable flat. -/
theorem decomposable_inf (hA : Indecomposable A) (hFA : F < A) (hAW : A ≤ W.1) (hAB : A ≤ B)
    (hAB' : A ≤ B') (hB : IsTransversal F W.1 Y.1 B) (hB' : IsTransversal F W.1 Y.1 B')
    (hBX : B ≤ X'.1) (hX : F₁ ≤ X'.1) (hBZ : B' ≤ Z'.1) (hZ : F₂ ≤ Z'.1) (hBI : B ≤ I.1)
    (hBI' : B' ≤ I.1) : Decomposable (Y.1 ⊓ I.1) := by
  by_contra hi
  obtain ⟨ε₀, h₀⟩ := exists_walk_on (Γ := Γ) h.cut hi inf_le_left inf_le_right
  obtain ⟨ε₁, h₁⟩ := exists_walk_on (Γ := Γ) h.cut hB.ind hBX hBI
  obtain ⟨ε₂, h₂⟩ := exists_walk_on (Γ := Γ) h.cut hB'.ind hBZ hBI'
  obtain ⟨h₃, h₄, -⟩ := h.swap.inf_left hB.swap
  obtain ⟨h₅, h₆, -⟩ := h.swap.inf_left hB'.swap
  refine h.edge_comp_ne hB hBX hX hB' hBZ hZ ?_
  have c₁ : edge 𝒞 (h.adj_right hB hBX hX) ⬝ cls 𝒞 ε₀ = cls 𝒞 ε₁ :=
    h.homotopyOn _ h₄ h₃.lt (.cons (h.adj_right hB hBX hX) ε₀) ε₁
      (onFlat_cons.2 ⟨inf_le_left.trans hBX, h₀.mono (le_inf inf_le_right
        (inf_le_left.trans hBI))⟩) (h₁.mono inf_le_left)
  have c₂ : edge 𝒞 (h.flip.adj_right hB' hBZ hZ) ⬝ cls 𝒞 ε₀ = cls 𝒞 ε₂ :=
    h.homotopyOn _ h₆ h₅.lt (.cons (h.flip.adj_right hB' hBZ hZ) ε₀) ε₂
      (onFlat_cons.2 ⟨inf_le_left.trans hBZ, h₀.mono (le_inf inf_le_right
        (inf_le_left.trans hBI'))⟩) (h₂.mono inf_le_left)
  have c₃ : edge 𝒞 (h.adj_left hB hBX hX) ⬝ cls 𝒞 ε₁ =
      edge 𝒞 (h.flip.adj_left hB' hBZ hZ) ⬝ cls 𝒞 ε₂ :=
    h.homotopyOn _ hA hFA (.cons (h.adj_left hB hBX hX) ε₁)
      (.cons (h.flip.adj_left hB' hBZ hZ) ε₂) (onFlat_cons.2 ⟨hAW, h₁.mono hAB⟩)
      (onFlat_cons.2 ⟨hAW, h₂.mono hAB'⟩)
  rw [← c₁, ← c₂, ← comp_assoc, ← comp_assoc] at c₃
  have := congrArg (· ⬝ cls 𝒞 ε₀.reverse) c₃
  simpa only [comp_assoc _ (cls 𝒞 ε₀) _, comp_reverse, comp_nil] using this

/-- Above an indecomposable flat `A ≤ W` that covers `F` and does not lie below `Y` there is a
transversal `B` that lies together with `F₁` below a coatom outside of `Γ`. -/
theorem exists_isTransversal (hA : Indecomposable A) (hFA : F ⋖ A) (hAW : A ≤ W.1)
    (hAY : ¬ A ≤ Y.1) : ∃ (B : L) (X' : OffCoatom Γ), IsTransversal F W.1 Y.1 B ∧ A ≤ B ∧
      B ≤ X'.1 ∧ F₁ ≤ X'.1 := by
  obtain ⟨h₁, h₂⟩ := h.sup_corank_two hFA fun h' => hAY (h'.trans inf_le_right)
  obtain ⟨X', hX, hXW⟩ := exists_offCoatom_ne (X := W) h.cut h₂ h₁
    (sup_le hAW (h.le₁.trans inf_le_left))
  obtain ⟨B, hAB, hBX, hB, hBW⟩ := exists_indecomposable_covBy_not_le
    (indecomposable_of_isCoatom X'.2.1) hA (le_sup_left.trans hX) hAW
    fun h' => hXW (Subtype.ext (coatom_eq_of_le X'.2.1 W.2.1 h'))
  exact ⟨B, X', ⟨hB, hFA.le.trans hAB.le, by rw [rk_of_covBy hAB, rk_of_covBy hFA], hBW,
    fun h' => hAY (hAB.le.trans h')⟩, hAB.le, hBX, le_sup_right.trans hX⟩

/-- There is a flat `T ∉ Γ` of rank `rk F + 3` such that every coatom `I ∉ Γ` above `T` intersects
`W` and `Y` in decomposable flats, and `T ⊔ F₁ = T ⊔ F₂ = ⊤`. -/
theorem exists_flat_T : ∃ T, F ≤ T ∧ rk T = rk F + 3 ∧ T ∉ Γ ∧ F₁ ⊔ T = ⊤ ∧ F₂ ⊔ T = ⊤ ∧
    (¬ T ≤ W.1 ∧ ¬ T ≤ Y.1) ∧ ∀ I : OffCoatom Γ, T ≤ I.1 →
      Decomposable (W.1 ⊓ I.1) ∧ Decomposable (Y.1 ⊓ I.1) := by
  have hFW : F ≤ W.1 := h.lt₁.le.trans (h.le₁.trans inf_le_left)
  have hFY : F ≤ Y.1 := h.lt₁.le.trans (h.le₁.trans inf_le_right)
  obtain ⟨A, hFA, hAW, hA, hAY⟩ := exists_indecomposable_covBy_not_le
    (indecomposable_of_isCoatom W.2.1) h.ind hFW hFY
    fun h' => h.ne_coatom (coatom_eq_of_le W.2.1 Y.2.1 h')
  obtain ⟨B, X', hB, hAB, hBX, hX⟩ := h.exists_isTransversal hA hFA hAW hAY
  obtain ⟨B', Z', hB', hAB', hBZ, hZ⟩ := h.flip.exists_isTransversal hA hFA hAW hAY
  have rA := rk_of_covBy hFA
  have rB := hB.rk_eq
  have rB' := hB'.rk_eq
  have hBB' : B ≠ B' := fun e => h.poles hB hBX hX (e ▸ hBZ) hZ
  have cB : A ⋖ B := covBy_iff_rk.2 ⟨hAB, by omega⟩
  have cB' : A ⋖ B' := covBy_iff_rk.2 ⟨hAB', by omega⟩
  have rT := rk_sup_of_covBy cB cB' hBB'
  have eX : B ⊔ F₁ = X'.1 := coatom_eq_of_le (h.isCoatom_sup hB) X'.2.1 (sup_le hBX hX)
  have eZ : B' ⊔ F₂ = Z'.1 := coatom_eq_of_le (h.flip.isCoatom_sup hB') Z'.2.1 (sup_le hBZ hZ)
  have hU₁ : B' ⊔ F₁ ∈ Γ := (h.sup_mem_or hB').resolve_right fun h' => Z'.2.2 (eZ ▸ h')
  have hU₂ : B ⊔ F₂ ∈ Γ := (h.sup_mem_or hB).resolve_left fun h' => X'.2.2 (eX ▸ h')
  have cU₁ := h.isCoatom_sup hB'
  have cU₂ := h.flip.isCoatom_sup hB
  have hBU₁ : ¬ B ≤ B' ⊔ F₁ := fun h' => X'.2.2 <| by
    rw [← eX, coatom_eq_of_le (h.isCoatom_sup hB) cU₁ (sup_le h' le_sup_right)]
    exact hU₁
  have hB'U₂ : ¬ B' ≤ B ⊔ F₂ := fun h' => Z'.2.2 <| by
    rw [← eZ, coatom_eq_of_le (h.flip.isCoatom_sup hB') cU₂ (sup_le h' le_sup_right)]
    exact hU₂
  refine ⟨B ⊔ B', hB.le.trans le_sup_left, by omega, fun hT => ?_, ?_, ?_, ⟨fun h' =>
    hB.not_le_left (le_sup_left.trans h'), fun h' => hB.not_le_right (le_sup_left.trans h')⟩, ?_⟩
  · refine Z'.2.2 (h.cut.isUpperSet hBZ (h.cut.mem_of_covBy cU₁ hU₁ hT ?_ le_sup_left
      fun h' => hBU₁ (le_sup_left.trans h')))
    exact covBy_iff_rk.2 ⟨le_sup_right, by omega⟩
  · by_contra hne
    obtain ⟨H, hH, hle⟩ := exists_coatom_ge hne
    exact hBU₁ (coatom_eq_of_le cU₁ hH (sup_le ((le_sup_right.trans le_sup_right).trans hle)
      (le_sup_left.trans hle)) ▸ (le_sup_left.trans le_sup_right).trans hle)
  · by_contra hne
    obtain ⟨H, hH, hle⟩ := exists_coatom_ge hne
    exact hB'U₂ (coatom_eq_of_le cU₂ hH (sup_le ((le_sup_left.trans le_sup_right).trans hle)
      (le_sup_left.trans hle)) ▸ (le_sup_right.trans le_sup_right).trans hle)
  intro I hTI
  have hBI := le_sup_left.trans hTI
  have hYI := h.decomposable_inf hA hFA.lt hAW hAB hAB' hB hB' hBX hX hBZ hZ hBI
    (le_sup_right.trans hTI)
  refine ⟨?_, hYI⟩
  -- the same argument with `W` and `Y` exchanged, starting with `B ⊓ Y`
  obtain ⟨c₁, c₂, c₃⟩ := h.swap.inf_left hB.swap
  obtain ⟨B'', Z'', hB'', hAB'', hBZ'', hZ''⟩ :=
    h.swap.flip.exists_isTransversal c₂ c₁ inf_le_right c₃
  refine h.swap.decomposable_inf c₂ c₁.lt inf_le_right inf_le_left hAB'' hB.swap hB'' hBX hX hBZ''
    hZ'' hBI ?_
  have hneYI : Y.1 ≠ I.1 := fun e => hB.not_le_right (e ▸ hBI)
  have hr := (corank_two_of_decomposable Y.2.1 I.2.1 hneYI hYI).1
  have h₁ := rk_sup_le hAB'' (le_inf inf_le_right (inf_le_left.trans hBI) :
    B ⊓ Y.1 ≤ Y.1 ⊓ I.1)
  have h₂ := rk_of_covBy c₁
  have h₃ := hB''.rk_eq
  obtain ⟨H, hH, hle⟩ := exists_coatom_ge (x := B'' ⊔ Y.1 ⊓ I.1) fun e => by
    rw [e] at h₁
    omega
  rcases hYI.eq_or_eq hr Y.2.1 I.2.1 hneYI inf_le_left inf_le_right hH (le_sup_right.trans hle)
    with rfl | rfl
  · exact absurd (le_sup_left.trans hle) hB''.not_le_left
  · exact le_sup_left.trans hle

/-- **The flat `F` has corank four**, and there is a coatom `T ∉ Γ` that intersects `W` and `Y` in
decomposable flats and does not contain `F₁` or `F₂`. -/
theorem exists_coatom_T : rk F + 4 = rk (⊤ : L) ∧ ∃ T : OffCoatom Γ, F ≤ T.1 ∧ T ≠ W ∧ T ≠ Y ∧
    Decomposable (W.1 ⊓ T.1) ∧ Decomposable (Y.1 ⊓ T.1) ∧ ¬ F₁ ≤ T.1 ∧ ¬ F₂ ≤ T.1 := by
  obtain ⟨T, hFT, hrT, hTΓ, hT₁, hT₂, hTWY, hT⟩ := h.exists_flat_T
  have r₁ := h.corank₁
  have r₀ := rk_lt h.lt₁
  have not₁ : ∀ I : OffCoatom Γ, T ≤ I.1 → ¬ F₁ ≤ I.1 := fun I hTI hI =>
    I.2.1.1 (top_unique (hT₁ ▸ sup_le hI hTI))
  have not₂ : ∀ I : OffCoatom Γ, T ≤ I.1 → ¬ F₂ ≤ I.1 := fun I hTI hI =>
    I.2.1.1 (top_unique (hT₂ ▸ sup_le hI hTI))
  have hr : rk F + 4 = rk (⊤ : L) := by
    by_contra hr
    obtain ⟨I₀, hI₀⟩ := h.cut.exists_offCoatom (T := T) (fun e => by rw [e] at hrT; omega) hTΓ
    obtain ⟨G, ⟨hG, hFG, hGF₁, I₁, hTI₁, hGI₁⟩, hmax⟩ := Set.exists_max_image
      {G : L | Indecomposable G ∧ F ≤ G ∧ G ≤ F₁ ∧ ∃ I : OffCoatom Γ, T ≤ I.1 ∧ G ≤ I.1} rk
      (Set.toFinite _) ⟨F, h.ind, le_rfl, h.lt₁.le, I₀, hI₀, hFT.trans hI₀⟩
    have hGF₁' : G < F₁ := hGF₁.lt_of_ne fun e => not₁ I₁ hTI₁ (e ▸ hGI₁)
    have rG := rk_lt hGF₁'
    -- `G ⊔ T` is a coatom outside of `Γ`
    have hGT : G ⊔ T ≤ I₁.1 := sup_le hGI₁ hTI₁
    have hGTΓ : G ⊔ T ∉ Γ := fun h' => I₁.2.2 (h.cut.isUpperSet hGT h')
    obtain ⟨M, hM, hGM, hMΓ⟩ : ∃ M, IsCoatom M ∧ G ⊔ T ≤ M ∧
        (M ∈ Γ ∨ ∀ H, IsCoatom H → G ⊔ T ≤ H → H ∉ Γ) := by
      by_cases h' : ∃ M, IsCoatom M ∧ G ⊔ T ≤ M ∧ M ∈ Γ
      · obtain ⟨M, h₁, h₂, h₃⟩ := h'
        exact ⟨M, h₁, h₂, .inl h₃⟩
      · exact ⟨I₁.1, I₁.2.1, hGT, .inr fun H h₁ h₂ h₃ => h' ⟨H, h₁, h₂, h₃⟩⟩
    obtain ⟨G', hGG', hG'F₁, hG', hG'M⟩ := exists_indecomposable_covBy_not_le h.ind₁ hG hGF₁
      (le_sup_left.trans hGM) fun h' => hM.1 (top_unique (hT₁ ▸ sup_le h'
        (le_sup_right.trans hGM)))
    have rG' := rk_of_covBy hGG'
    have rGT := rk_sup_of_covBy_left hGG' (le_sup_left : G ≤ G ⊔ T) fun h' => hG'M (h'.trans hGM)
    have hsup : G' ⊔ (G ⊔ T) = ⊤ := by
      by_contra hne
      have hmem : G' ⊔ (G ⊔ T) ∈ Γ := by
        by_contra hnΓ
        obtain ⟨I, hI⟩ := h.cut.exists_offCoatom hne hnΓ
        have := hmax G' ⟨hG', hFG.trans hGG'.le, hG'F₁, I, (le_sup_right.trans le_sup_right).trans
          hI, le_sup_left.trans hI⟩
        omega
      rcases hMΓ with hMΓ | hMΓ
      · exact hGTΓ (h.cut.mem_of_covBy hM hMΓ hmem (covBy_iff_rk.2 ⟨le_sup_right, rGT⟩) hGM
          fun h' => hG'M (le_sup_left.trans h'))
      · obtain ⟨H, hH, hle⟩ := exists_coatom_ge hne
        exact hMΓ H hH (le_sup_right.trans hle) (h.cut.isUpperSet hle hmem)
    rw [hsup] at rGT
    have hI₁ : G ⊔ T = I₁.1 := coatom_eq_of_le (isCoatom_iff_rk.2 rGT.symm) I₁.2.1 hGT
    have hrG : rk G + 4 = rk (⊤ : L) := by
      have := rk_sup_le hFG hFT
      omega
    have hFG' : F < G := hFG.lt_of_ne fun e => hr (e ▸ hrG)
    -- a third indecomposable flat `F₃` of corank three below `W ⊓ Y`
    obtain ⟨R, hFR, hRF₂, hR, hRI⟩ := exists_indecomposable_covBy_not_le h.ind₂ h.ind h.lt₂.le
      (hFG.trans hGI₁) (not₂ I₁ hTI₁)
    have rF₃ := rk_sup_of_covBy_left hFR hFG fun h' => hRI (h'.trans hGI₁)
    have hF₃ : R ⊔ G ≤ W.1 ⊓ Y.1 := sup_le (hRF₂.trans h.le₂) (hGF₁.trans h.le₁)
    have hDI : ¬ W.1 ⊓ Y.1 ≤ I₁.1 := fun h' => (h.eq_or_eq I₁.2.1 h').elim
      (fun e => hTWY.1 (e ▸ hTI₁)) fun e => hTWY.2 (e ▸ hTI₁)
    obtain ⟨K, hK, hGK, hKI, hKD, hrK⟩ := exists_indecomposable_complement
      (indecomposable_of_isCoatom I₁.2.1) hG hGI₁ (hGF₁.trans h.le₁)
      (I₁.2.1.2 _ (left_lt_sup.2 hDI))
    have r₂ := h.corank_inf
    have hrK' : rk K + 2 = rk (⊤ : L) := by omega
    have hKW : ¬ K ≤ W.1 := fun h' => W.2.1.1 (top_unique (hKD ▸ sup_le h' inf_le_left))
    have hKY : ¬ K ≤ Y.1 := fun h' => Y.2.1.1 (top_unique (hKD ▸ sup_le h' inf_le_right))
    have coat : ∀ {F'}, G ≤ F' → rk F' + 3 = rk (⊤ : L) → ¬ F' ≤ I₁.1 → IsCoatom (K ⊔ F') := by
      intro F' hGF' hrF' hF'I
      have h₁ := rk_sup_le hGK hGF'
      have h₂ : rk K < rk (K ⊔ F') := rk_lt (left_lt_sup.2 fun h' => hF'I (h'.trans hKI))
      exact isCoatom_iff_rk.2 (by omega)
    have cX₁ := coat hGF₁ h.corank₁ (not₁ I₁ hTI₁)
    have hF₃I : ¬ R ⊔ G ≤ I₁.1 := fun h' => hRI (le_sup_left.trans h')
    have cX₃ := coat (le_sup_right : G ≤ R ⊔ G) (by omega) hF₃I
    have hcW := (corank_two_of_decomposable W.2.1 I₁.2.1 (fun e => hTWY.1 (e ▸ hTI₁))
      (hT I₁ hTI₁).1).2
    have hcY := (corank_two_of_decomposable Y.2.1 I₁.2.1 (fun e => hTWY.2 (e ▸ hTI₁))
      (hT I₁ hTI₁).2).2
    have e₁ := inf_eq_of_corank_two hrK' cX₃ I₁.2.1 (fun e => hF₃I (e ▸ le_sup_right)) le_sup_left
      hKI
    have nW : K ⊔ F₁ ≠ W.1 := fun e => hKW (e ▸ le_sup_left)
    have nY : K ⊔ F₁ ≠ Y.1 := fun e => hKY (e ▸ le_sup_left)
    obtain ⟨⟨i₁, s₁⟩, ⟨i₂, s₂⟩, -⟩ := corank_three_inf h.ind₁ h.corank₁ h.dec h.corank_inf h.le₁
      W.2.1 Y.2.1 h.ne_coatom inf_le_left inf_le_right cX₁ le_sup_right nW nY
    have cov : ∀ {V : L}, IsCoatom V → K ⊔ F₁ ≠ V → rk ((K ⊔ F₁) ⊓ V) + 2 = rk (⊤ : L) →
        Indecomposable ((K ⊔ F₁) ⊓ V) → Covering V I₁.1 → ¬ Covering (K ⊔ (R ⊔ G)) V := by
      intro V hV hne hrV hi hc
      obtain ⟨p, hp, hpX, hpV⟩ := not_covering_iff.1 ((indecomposable_inf_iff cX₁ hV hne hrV).1 hi)
      refine not_covering_iff.2 ⟨p, hp, fun h' => hpX ?_, hpV⟩
      exact ((le_inf h' ((hc p hp).resolve_left hpV)).trans e₁.le).trans le_sup_left
    have hF₃i : Indecomposable (R ⊔ G) := by
      have hi := ((indecomposable_of_isCoatom cX₃).inf (indecomposable_of_isCoatom W.2.1)
        (cov W.2.1 nW s₁ i₁ hcW)).inf (indecomposable_of_isCoatom Y.2.1)
        fun hc => cov Y.2.1 nY s₂ i₂ hcY (hc.mono inf_le_left le_rfl)
      have e : R ⊔ G = (K ⊔ (R ⊔ G)) ⊓ W.1 ⊓ Y.1 := by
        refine eq_of_rk_le (le_inf (le_inf le_sup_right (hF₃.trans inf_le_left))
          (hF₃.trans inf_le_right)) ?_
        have hle : (K ⊔ (R ⊔ G)) ⊓ W.1 ⊓ Y.1 ≤ W.1 ⊓ Y.1 := inf_le_inf_right _ inf_le_right
        have := rk_lt (hle.lt_of_ne fun e => cX₃.1 (top_unique (hKD ▸ sup_le le_sup_left
          (e ▸ inf_le_left.trans inf_le_left))))
        omega
      exact e ▸ hi
    have w₁ := h.le₁.trans inf_le_left
    obtain ⟨p, hp⟩ := exists_walk_on (Γ := Γ) h.cut h.ind₁ (h.le₁.trans inf_le_left)
      (h.le₁.trans inf_le_right)
    obtain ⟨q, hq⟩ := exists_walk_on (Γ := Γ) h.cut h.ind₂ (h.le₂.trans inf_le_left)
      (h.le₂.trans inf_le_right)
    obtain ⟨ε, hε⟩ := exists_walk_on (Γ := Γ) h.cut hF₃i (hF₃.trans inf_le_left)
      (hF₃.trans inf_le_right)
    exact h.not_homotopic p q hp hq
      ((h.homotopyOn G hG hFG' p ε (hp.mono hGF₁) (hε.mono le_sup_right)).trans
        (h.homotopyOn R hR hFR.lt ε q (hε.mono le_sup_left) (hq.mono hRF₂)))
  have cT : IsCoatom T := isCoatom_iff_rk.2 (by omega)
  obtain ⟨d₁, d₂⟩ := hT ⟨T, cT, hTΓ⟩ le_rfl
  exact ⟨hr, ⟨T, cT, hTΓ⟩, hFT, fun e => hTWY.1 (e ▸ le_rfl), fun e => hTWY.2 (e ▸ le_rfl), d₁, d₂,
    not₁ _ le_rfl, not₂ _ le_rfl⟩

end SpecialConfig

end TopComb.TutteHomotopy
