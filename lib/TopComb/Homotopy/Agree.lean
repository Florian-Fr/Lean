module

public import TauCeti.Topology.Homotopy.Extension.Prod
public import TopComb.Homotopy.Cube

@[expose] public section

/-!
# Agreement along a boundary homotopy

[Sk17 §3]: maps `φ, ψ : X → Y` **agree along** a homotopy `α : φ|_A ≃ ψ|_A` if `α` extends to a
homotopy `φ ≃ ψ`. This is the bookkeeping of the local realization theorem and of the
globalization.

* `TopComb.BdryHomotopy A φ ψ`: a homotopy between the restrictions `φ|_A` and `ψ|_A` (Mathlib's
  `ContinuousMap.Homotopy`, so `trans`, `symm` come for free).
* `TopComb.AgreeAlong α`, with `AgreeAlong.trans`, `.symm`, `.map`, `agreeAlong_ofHomotopy`.
* `TopComb.AgreeAlong.of_homotopicRel`: agreement along `α` depends only on
  `α` up to homotopy rel the ends `{0, 1} × A`, when `A` is closed with the homotopy extension
  property. The proof is TauCeti's HEP of `{0,1} × X ∪ I × A` in `I × X`
  (`zero_one_prod_univ_union_univ_prod`, Strøm).
* `TopComb.agreeAlong_iff_exists_extension`: agreement is extension of the glued map on
  `{0,1} × X ∪ I × A` over `I × X`.

The `π_n`-valued difference element `relDiff` is not in this file (agreement is all that the
interfaces of the globalization use).
-/

namespace TopComb

open Set ContinuousMap unitInterval

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A homotopy on `A ⊆ X` between the boundary values `φ|_A` and `ψ|_A`. -/
abbrev BdryHomotopy (A : Set X) (φ ψ : C(X, Y)) := (φ.restrict A).Homotopy (ψ.restrict A)

/-- [Sk17 §3] **`φ` and `ψ` agree along `α`**: `α` extends to a homotopy from `φ` to `ψ`. -/
def AgreeAlong {A : Set X} {φ ψ : C(X, Y)} (α : BdryHomotopy A φ ψ) : Prop :=
  ∃ G : φ.Homotopy ψ, ∀ (t : I) (a : A), G (t, a) = α (t, a)

variable {A : Set X} {φ ψ χ : C(X, Y)}

/-- The restriction of a homotopy to `A`. -/
def BdryHomotopy.ofHomotopy (F : φ.Homotopy ψ) : BdryHomotopy A φ ψ where
  toFun p := F (p.1, p.2)
  continuous_toFun := by fun_prop
  map_zero_left a := F.apply_zero a
  map_one_left a := F.apply_one a

theorem agreeAlong_ofHomotopy (F : φ.Homotopy ψ) :
    AgreeAlong (BdryHomotopy.ofHomotopy (A := A) F) :=
  ⟨F, fun _ _ => rfl⟩

theorem AgreeAlong.symm {α : BdryHomotopy A φ ψ} (h : AgreeAlong α) : AgreeAlong α.symm := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G.symm, fun t a => by simp [Homotopy.symm_apply, hG]⟩

theorem AgreeAlong.trans {α : BdryHomotopy A φ ψ} {β : BdryHomotopy A ψ χ} (hα : AgreeAlong α)
    (hβ : AgreeAlong β) : AgreeAlong (α.trans β) := by
  obtain ⟨G, hG⟩ := hα
  obtain ⟨K, hK⟩ := hβ
  refine ⟨G.trans K, fun t a => ?_⟩
  rw [Homotopy.trans_apply, Homotopy.trans_apply]
  split_ifs
  · exact hG _ _
  · exact hK _ _

/-- Postcomposition of a boundary homotopy with a map `g : Y → Z`. -/
def BdryHomotopy.map (g : C(Y, Z)) (α : BdryHomotopy A φ ψ) :
    BdryHomotopy A (g.comp φ) (g.comp ψ) where
  toFun p := g (α p)
  continuous_toFun := by fun_prop
  map_zero_left a := by simp
  map_one_left a := by simp

theorem AgreeAlong.map (g : C(Y, Z)) {α : BdryHomotopy A φ ψ} (h : AgreeAlong α) :
    AgreeAlong (α.map g) := by
  obtain ⟨G, hG⟩ := h
  refine ⟨⟨⟨fun p => g (G p), by fun_prop⟩, fun x => by simp, fun x => by simp⟩, fun t a => ?_⟩
  change g (G (t, a)) = g (α (t, a))
  rw [hG]

/-- **Agreement is extension**: `φ` and `ψ` agree along `α` iff there is a map on `I × X` equal to
`φ` on `{0} × X`, to `ψ` on `{1} × X` and to `α` on `I × A`. -/
theorem agreeAlong_iff_exists_extension (α : BdryHomotopy A φ ψ) :
    AgreeAlong α ↔ ∃ G : C(I × X, Y), (∀ x, G (0, x) = φ x) ∧ (∀ x, G (1, x) = ψ x) ∧
      ∀ (t : I) (a : A), G (t, a) = α (t, a) := by
  constructor
  · rintro ⟨G, hG⟩
    exact ⟨G.toContinuousMap, G.apply_zero, G.apply_one, hG⟩
  · rintro ⟨G, h0, h1, hG⟩
    exact ⟨⟨G, h0, h1⟩, hG⟩

/-- **Agreement depends only on the boundary homotopy up to homotopy rel its ends.** If `A` is
closed with the homotopy extension property, `φ` and `ψ` agree along `α`, and `α` is homotopic to
`α'` relative to `{0, 1} × A`, then `φ` and `ψ` agree along `α'`. -/
theorem AgreeAlong.of_homotopicRel (hA : IsClosed A) (hhep : TauCeti.HasHomotopyExtensionProperty A)
    {α α' : BdryHomotopy A φ ψ}
    (hαα' : (α.toContinuousMap).HomotopicRel α'.toContinuousMap {p : I × A | p.1 = 0 ∨ p.1 = 1})
    (h : AgreeAlong α) : AgreeAlong α' := by
  classical
  obtain ⟨G, hG⟩ := h
  obtain ⟨K⟩ := hαα'
  -- The homotopy on `B = {0,1} × X ∪ I × A`, as a function on `I × (I × X)`.
  let h : I × (I × X) → Y := fun q =>
    if hx : q.2.2 ∈ A then K (q.1, (q.2.1, ⟨q.2.2, hx⟩)) else G q.2
  have hK0 : ∀ (s t : I) (a : A), (t = 0 ∨ t = 1) → K (s, (t, a)) = G (t, a) := by
    intro s t a ht
    rw [K.eq_fst s (show (t, a) ∈ {p : I × A | p.1 = 0 ∨ p.1 = 1} from ht)]
    exact (hG t a).symm
  set B : Set (I × X) := ({0, 1} : Set I) ×ˢ (univ : Set X) ∪ univ ×ˢ A with hB
  have hB1 : IsClosed (({0, 1} : Set I) ×ˢ (univ : Set X)) :=
    (toFinite _).isClosed.prod isClosed_univ
  have hB2 : IsClosed ((univ : Set I) ×ˢ A) := isClosed_univ.prod hA
  have hBc : IsClosed B := hB1.union hB2
  have hc1 : ContinuousOn h (univ ×ˢ (({0, 1} : Set I) ×ˢ (univ : Set X))) := by
    refine (G.continuous.comp continuous_snd).continuousOn.congr fun q hq => ?_
    simp only [h, Function.comp_apply]
    split_ifs with hx
    · have ht : q.2.1 = 0 ∨ q.2.1 = 1 := by simpa using hq.2.1
      exact hK0 q.1 q.2.1 ⟨q.2.2, hx⟩ ht
    · rfl
  have hc2 : ContinuousOn h (univ ×ˢ ((univ : Set I) ×ˢ A)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (univ ×ˢ ((univ : Set I) ×ˢ A)).domRestrict h =
        fun q : (univ ×ˢ ((univ : Set I) ×ˢ A) : Set (I × (I × X))) =>
          K (q.1.1, (q.1.2.1, (⟨q.1.2.2, q.2.2.2⟩ : A))) := by
      funext q
      change (if hx : _ then _ else _) = _
      rw [dite_eq_left_of_eq_true (eq_true q.2.2.2)]
    rw [this]
    exact K.continuous.comp (by fun_prop)
  have hcB : ContinuousOn h (univ ×ˢ B) := by
    rw [hB, prod_union]
    exact hc1.union_of_isClosed hc2 (isClosed_univ.prod hB1) (isClosed_univ.prod hB2)
  let H : C(I × B, Y) := ⟨fun q => h (q.1, q.2), by
    have := continuousOn_iff_continuous_domRestrict.1 hcB
    exact this.comp (f := fun q : I × B => (⟨(q.1, q.2), ⟨mem_univ _, q.2.2⟩⟩ :
      (univ ×ˢ B : Set (I × (I × X))))) (by fun_prop)⟩
  have hHEP := (TauCeti.hasHomotopyExtensionProperty_zero_one.prod_univ_union_univ_prod
    (toFinite _).isClosed hhep hA)
  obtain ⟨F, hF0, hFB⟩ := hHEP.exists_extension_of_isClosed hBc G.toContinuousMap H
    (fun b => by
      change h (0, b) = G b
      simp only [h]
      split_ifs with hx
      · obtain ⟨⟨t, x⟩, hb⟩ := b
        rw [K.apply_zero]
        exact (hG t ⟨x, hx⟩).symm
      · rfl)
  have hF : ∀ (s : I) (q : I × X) (hq : q ∈ B), F (s, q) = h (s, q) := fun s q hq => hFB s ⟨q, hq⟩
  refine ⟨⟨⟨fun q => F (1, q), by fun_prop⟩, fun x => ?_, fun x => ?_⟩, fun t a => ?_⟩
  · change F (1, (0, x)) = φ x
    rw [hF 1 (0, x) (Or.inl ⟨by simp, mem_univ _⟩)]
    simp only [h]
    split_ifs with hx
    · rw [hK0 1 0 ⟨x, hx⟩ (Or.inl rfl)]
      exact G.apply_zero x
    · exact G.apply_zero x
  · change F (1, (1, x)) = ψ x
    rw [hF 1 (1, x) (Or.inl ⟨by simp, mem_univ _⟩)]
    simp only [h]
    split_ifs with hx
    · rw [hK0 1 1 ⟨x, hx⟩ (Or.inr rfl)]
      exact G.apply_one x
    · exact G.apply_one x
  · change F (1, (t, (a : X))) = α' (t, a)
    rw [hF 1 (t, a) (Or.inr ⟨mem_univ _, a.2⟩)]
    simp only [h, dite_eq_left_of_eq_true (eq_true a.2)]
    exact K.apply_one (t, a)

/-- `AgreeAlong.of_homotopicRel` for the cube `[-1,1]^m` with its boundary. -/
theorem AgreeAlong.of_homotopicRel_cube {m : ℕ} {φ ψ : C(Cube m, Y)}
    {α α' : BdryHomotopy (Subtype.val ⁻¹' CubeBd m) φ ψ}
    (hαα' : (α.toContinuousMap).HomotopicRel α'.toContinuousMap
      {p : I × (Subtype.val ⁻¹' CubeBd m : Set (Cube m)) | p.1 = 0 ∨ p.1 = 1})
    (h : AgreeAlong α) : AgreeAlong α' :=
  h.of_homotopicRel (Metric.isClosed_sphere.preimage continuous_subtype_val)
    (hasHomotopyExtensionProperty_cubeBd m) hαα'

end TopComb
