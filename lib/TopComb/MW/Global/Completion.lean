module

public import TopComb.MW.Global.BallModel
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Topology.LocallyFinite

@[expose] public section

/-!
# Completion: extending a local homotopy over the complex

[Sk17, proof of Thm 4.1, "Completion"]: a homotopy of `f|N` with values in `β`, fixed on `∂N`,
extends to a homotopy of `f` on `|K|`, with values in `β` on `f⁻¹β` and fixed off `f⁻¹β`
(`BallData.exists_completion`). The homotopy is given in the cube coordinates of the Ball data
(`L t i : [-1,1]^{nᵢ} → [-1,1]^d`, with `f = h' ∘ L 0 i ∘ g'ᵢ` on `Nᵢ`). The extension over `f⁻¹β`
is Tietze into the closed unit ball `[-1,1]^d ≅ β` (BallLemma♭'s Completion♭).
-/

namespace TopComb.MW

open Set Metric TopComb
open Finset (card)

/-- Tietze into the closed unit ball of `ℝ^d`. -/
theorem exists_extension_closedBall {X : Type*} [TopologicalSpace X] [NormalSpace X] {d : ℕ}
    {s : Set X} (hs : IsClosed s) {φ : X → Fin d → ℝ} (hφ : ContinuousOn φ s)
    (hm : MapsTo φ s (closedBall 0 1)) :
    ∃ ψ : X → Fin d → ℝ, Continuous ψ ∧ (∀ x, ψ x ∈ closedBall (0 : Fin d → ℝ) 1) ∧ EqOn ψ φ s := by
  let φ' : C(s, Fin d → ℝ) := ⟨s.domRestrict φ, hφ.domRestrict⟩
  obtain ⟨ψ, hψ, hψs⟩ := φ'.exists_forall_mem_restrict_eq hs (t := closedBall 0 1)
    fun x => hm x.2
  refine ⟨ψ, ψ.continuous, hψ, fun x hx => ?_⟩
  have := congrArg (fun F : C(s, Fin d → ℝ) => F ⟨x, hx⟩) hψs
  exact this

variable {r N d : ℕ} {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {σ : Fin r → Finset (Fin (N + 1))}

namespace BallData

variable (D : BallData K f σ)

theorem β_eq_image : D.β = D.h' '' Cube d := by
  ext y
  refine ⟨fun hy => ⟨D.h y, D.h_mapsTo hy, D.h'_h y hy⟩, ?_⟩
  rintro ⟨u, hu, rfl⟩
  exact D.h'_mapsTo hu

theorem isCompact_β : IsCompact D.β := by
  rw [β_eq_image]
  exact (isCompact_closedBall 0 1).image_of_continuousOn D.h'_cont

theorem isClosed_β : IsClosed D.β := D.isCompact_β.isClosed

theorem isClosed_Nset (hf : ContinuousOn f K.space) (hσK : ∀ i, σ i ∈ K.faces) (i : Fin r) :
    IsClosed (D.Nset i) :=
  (hf.mono (K.face_subset_space (hσK i))).preimage_isClosed_of_isClosed (isClosed_face _)
    D.isClosed_β

theorem Nset_disjoint (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) {i j : Fin r}
    {x : Fin (N + 1) → ℝ} (hi : x ∈ D.Nset i) (hj : x ∈ D.Nset j) : i = j := by
  by_contra hne
  obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex hi.1.1
  exact Finset.disjoint_left.1 (hdisj i j hne) (hi.1.2 hv) (hj.1.2 hv)

/-- On `∂Nᵢ` the parameter `g'ᵢ x` is on the unit sphere. -/
theorem norm_g'_eq_one {i : Fin r} {x} (hx : x ∈ D.Nset i) (hfr : f x ∉ interior D.β) :
    ‖D.g' i x‖ = 1 := by
  have hu := D.g'_mapsTo i hx
  refine le_antisymm (mem_closedBall_zero_iff.1 hu) ?_
  by_contra hlt
  push Not at hlt
  have := (D.g_lt i _ hu).1 hlt
  rw [D.g_g' i x hx.1 hx.2] at this
  exact hfr this

theorem family_g' {i : Fin r} {x} (hx : x ∈ D.Nset i) : D.family i (D.g' i x) = D.h (f x) := by
  simp only [family, D.g_g' i x hx.1 hx.2]

/-- **Completion.** A homotopy `L` of the family `F = h ∘ f ∘ g` in cube coordinates, fixed on the
boundary, extends to a homotopy `f_t` of `f` on `|K|`: `f_t = h' ∘ L t i ∘ g'ᵢ` on `Nᵢ`, `f_t = f`
off `f⁻¹β`, and `f_t(f⁻¹β) ⊆ β`. -/
theorem exists_completion (hf : ContinuousOn f K.space) (hσK : ∀ i, σ i ∈ K.faces)
    (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) (L : ℝ → CubeFamily r d (dims σ))
    (hLc : ∀ i, ContinuousOn (fun p : ℝ × (Fin (dims σ i) → ℝ) => L p.1 i p.2)
      (Icc 0 1 ×ˢ Cube (dims σ i)))
    (hLm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, MapsTo (L t i) (Cube (dims σ i)) (Cube d))
    (hL0 : ∀ i, EqOn (L 0 i) (D.family i) (Cube (dims σ i)))
    (hLb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, EqOn (L t i) (D.family i) (sphere 0 1)) :
    ∃ ft : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ,
      ContinuousOn (fun p : ℝ × (Fin (N + 1) → ℝ) => ft p.1 p.2) (Icc 0 1 ×ˢ K.space) ∧
      (∀ x ∈ K.space, ft 0 x = f x) ∧
      (∀ t, ∀ x, f x ∉ D.β → ft t x = f x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, f x ∈ D.β → ft t x ∈ D.β) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ D.Nset i, ft t x = D.h' (L t i (D.g' i x))) := by
  classical
  have hKc : IsClosed K.space := by
    rw [K.space_eq_biUnion]
    exact K.faces.toFinite.isClosed_biUnion fun σ _ => isClosed_face σ
  set Dom : Set (Fin (N + 1) → ℝ) := K.space ∩ f ⁻¹' D.β
  set Fr : Set (Fin (N + 1) → ℝ) := K.space ∩ f ⁻¹' (D.β \ interior D.β)
  have hDom : IsClosed Dom := hf.preimage_isClosed_of_isClosed hKc D.isClosed_β
  have hFr : IsClosed Fr :=
    hf.preimage_isClosed_of_isClosed hKc (D.isClosed_β.sdiff isOpen_interior)
  have hNsub : ∀ i, D.Nset i ⊆ K.space := fun i x hx => K.face_subset_space (hσK i) hx.1
  -- the map on the closed set
  let Φ : ℝ × (Fin (N + 1) → ℝ) → Fin d → ℝ := fun p =>
    if hp : ∃ i, p.2 ∈ D.Nset i then L p.1 hp.choose (D.g' hp.choose p.2) else D.h (f p.2)
  have hΦN : ∀ i, ∀ p : ℝ × (Fin (N + 1) → ℝ), p.2 ∈ D.Nset i →
      Φ p = L p.1 i (D.g' i p.2) := by
    intro i p hp
    have hex : ∃ j, p.2 ∈ D.Nset j := ⟨i, hp⟩
    simp only [Φ, hex, ↓reduceDIte]
    have e : hex.choose = i := D.Nset_disjoint hdisj hex.choose_spec hp
    generalize hc : hex.choose = c at e ⊢
    subst e
    rfl
  have hΦO : ∀ p : ℝ × (Fin (N + 1) → ℝ), (¬ ∃ i, p.2 ∈ D.Nset i) → Φ p = D.h (f p.2) :=
    fun p hp => by simp only [Φ, hp, ↓reduceDIte]
  -- `Φ = h ∘ f` at time `0` on `Dom` and on `[0,1] × Fr`
  have hΦhf : ∀ p : ℝ × (Fin (N + 1) → ℝ), p.2 ∈ Dom → (p.1 = 0 ∨ (p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Fr)) →
      Φ p = D.h (f p.2) := by
    intro p hpD hp
    by_cases hN : ∃ i, p.2 ∈ D.Nset i
    · obtain ⟨i, hi⟩ := hN
      rw [hΦN i p hi]
      rcases hp with h0 | ⟨ht, hF⟩
      · rw [h0, hL0 i (D.g'_mapsTo i hi), D.family_g' hi]
      · rw [hLb _ ht i (mem_sphere_zero_iff_norm.2 (D.norm_g'_eq_one hi hF.2.2)), D.family_g' hi]
    · exact hΦO p hN
  set C : Set (ℝ × (Fin (N + 1) → ℝ)) :=
    ({0} ×ˢ Dom) ∪ (⋃ i, Icc 0 1 ×ˢ D.Nset i) ∪ (Icc 0 1 ×ˢ Fr)
  have hhf : ContinuousOn (fun p : ℝ × (Fin (N + 1) → ℝ) => D.h (f p.2)) (univ ×ˢ Dom) :=
    D.h_cont.comp (hf.comp continuous_snd.continuousOn
      fun (p : ℝ × (Fin (N + 1) → ℝ)) (hp : p ∈ univ ×ˢ Dom) => hp.2.1)
      fun (p : ℝ × (Fin (N + 1) → ℝ)) (hp : p ∈ univ ×ˢ Dom) => hp.2.2
  have hC : IsClosed C :=
    ((isClosed_singleton.prod hDom).union (isClosed_iUnion_of_finite fun i =>
      isClosed_Icc.prod (D.isClosed_Nset hf hσK i))).union (isClosed_Icc.prod hFr)
  have hΦc : ContinuousOn Φ C := by
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_singleton.prod hDom) (isClosed_iUnion_of_finite fun i =>
        isClosed_Icc.prod (D.isClosed_Nset hf hσK i)))
      ?_ ((isClosed_singleton.prod hDom).union (isClosed_iUnion_of_finite fun i =>
        isClosed_Icc.prod (D.isClosed_Nset hf hσK i))) (isClosed_Icc.prod hFr)
    · exact (hhf.mono (prod_mono (subset_univ _) subset_rfl)).congr fun p hp =>
        hΦhf p hp.2 (Or.inl hp.1)
    · refine (locallyFinite_of_finite _).continuousOn_iUnion
        (fun i => isClosed_Icc.prod (D.isClosed_Nset hf hσK i)) fun i => ?_
      refine ContinuousOn.congr ?_ fun p hp => hΦN i p hp.2
      exact (hLc i).comp (continuous_fst.continuousOn.prodMk ((D.g'_cont i).comp
        continuous_snd.continuousOn
          fun (p : ℝ × (Fin (N + 1) → ℝ)) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ D.Nset i) => hp.2))
        fun (p : ℝ × (Fin (N + 1) → ℝ)) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ D.Nset i) =>
          ⟨hp.1, D.g'_mapsTo i hp.2⟩
    · exact (hhf.mono (prod_mono (subset_univ _)
        fun (x : Fin (N + 1) → ℝ) (hx : x ∈ Fr) => (⟨hx.1, hx.2.1⟩ : x ∈ Dom))).congr fun p hp =>
        hΦhf p ⟨hp.2.1, hp.2.2.1⟩ (Or.inr hp)
  have hΦm : MapsTo Φ C (closedBall 0 1) := by
    rintro p ((hp | hp) | hp)
    · rw [hΦhf p hp.2 (Or.inl hp.1)]; exact D.h_mapsTo hp.2.2
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      rw [hΦN i p hi.2]; exact hLm _ hi.1 i (D.g'_mapsTo i hi.2)
    · rw [hΦhf p ⟨hp.2.1, hp.2.2.1⟩ (Or.inr hp)]; exact D.h_mapsTo hp.2.2.1
  obtain ⟨Ψ, hΨc, hΨm, hΨC⟩ := exists_extension_closedBall hC hΦc hΦm
  refine ⟨fun t x => if f x ∈ D.β then D.h' (Ψ (t, x)) else f x, ?_, ?_, ?_, ?_, ?_⟩
  · -- continuity
    have hsplit : Icc (0 : ℝ) 1 ×ˢ K.space =
        (Icc 0 1 ×ˢ Dom) ∪ (Icc 0 1 ×ˢ (K.space ∩ f ⁻¹' (interior D.β)ᶜ)) := by
      rw [← prod_union]
      congr 1
      ext x
      simp only [Dom, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]
      constructor
      · intro hx; by_cases h : f x ∈ D.β
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, fun h' => h (interior_subset h')⟩
      · rintro (h | h) <;> exact h.1
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod hDom)
      (isClosed_Icc.prod (hf.preimage_isClosed_of_isClosed hKc isOpen_interior.isClosed_compl))
    · refine (D.h'_cont.comp hΨc.continuousOn fun p _ => hΨm p).congr fun p hp => ?_
      have hpβ : f p.2 ∈ D.β := hp.2.2
      simp only [hpβ, ↓reduceIte, Function.comp]
    · refine (hf.comp continuous_snd.continuousOn
        fun (p : ℝ × (Fin (N + 1) → ℝ))
          (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (K.space ∩ f ⁻¹' (interior D.β)ᶜ)) => hp.2.1).congr
        fun p hp => ?_
      simp only [Function.comp]
      split_ifs with h
      · have hpC : p ∈ C := Or.inr ⟨hp.1, hp.2.1, h, hp.2.2⟩
        rw [hΨC hpC, hΦhf p ⟨hp.2.1, h⟩ (Or.inr ⟨hp.1, hp.2.1, h, hp.2.2⟩), D.h'_h _ h]
      · rfl
  · intro x hx
    simp only
    split_ifs with h
    · have hxD : x ∈ Dom := ⟨hx, h⟩
      have hpC : ((0 : ℝ), x) ∈ C := Or.inl (Or.inl ⟨mem_singleton _, hxD⟩)
      rw [hΨC hpC, hΦhf ((0 : ℝ), x) hxD (Or.inl rfl), D.h'_h _ h]
    · rfl
  · intro t x hx
    simp only [hx, ↓reduceIte]
  · intro t _ x hx
    simp only [hx, ↓reduceIte]
    exact D.h'_mapsTo (hΨm _)
  · intro t ht i x hx
    simp only [hx.2, ↓reduceIte]
    have hpC : (t, x) ∈ C := Or.inl (Or.inr (mem_iUnion.2 ⟨i, ht, hx⟩))
    rw [hΨC hpC, hΦN i (t, x) hx]

end BallData

end TopComb.MW
