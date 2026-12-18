module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section

/-!
# Sweeps: injectivity of a moved sheet

The injective Whitney move (`WhitneyConeInj`, `PLTop/Whitney/InjStatement.lean`) replaces a sheet
`F` on a box `U` by `F' u = Φ u (σ u)`, where `Φ u s` is a *sweep*: `Φ u 0 = F u`, and `s ↦ Φ u s`
moves the point across a thickened disk. This file proves the general facts the move uses.

* `injOn_sweep` (the sweep reduction): if `Φ` is injective on a set `Ω` of pairs containing the
  points `(u, σ u)` and misses `F` outside the box, then `F'` (equal to `F` off `U`) is injective
  wherever `F` is.
* `exists_isOpen_injOn_of_locally`: a map continuous on a compact set `Ω` that is injective on a
  compact core `K` and injective near each point of `K` is injective on `Ω ∩ U` for an open
  `U ⊇ K`. This turns local injectivity of a thickening into injectivity of a thin thickening.
* `injOn_add_of_le`: a map with a linear lower bound `c ‖x - y‖ ≤ ‖f x - f y‖` stays injective
  after adding an `L`-Lipschitz map, `L < c`.
-/

noncomputable section

open Set Filter Topology

namespace TopComb

/-- **The sweep reduction.** Let `F` be injective on `A ⊇ U`, and let `Φ` be injective on a set
`Ω` of pairs that contains `(u, σ u)` for `u ∈ U` and whose image misses `F(A \ U)`. Then the map
equal to `Φ u (σ u)` on `U` and to `F` off `U` is injective on `A`. -/
theorem injOn_sweep {E V : Type*} {F : E → V} {A U : Set E} [DecidablePred (· ∈ U)]
    (hF : InjOn F A)
    {Φ : E → ℝ → V} {σ : E → ℝ} {Ω : Set (E × ℝ)} (hΩ : ∀ u ∈ U, (u, σ u) ∈ Ω)
    (hΦ : InjOn (fun x : E × ℝ => Φ x.1 x.2) Ω)
    (hΦF : ∀ x ∈ Ω, ∀ u ∈ A, u ∉ U → Φ x.1 x.2 ≠ F u) :
    InjOn (U.piecewise (fun u => Φ u (σ u)) F) A := by
  intro u hu u' hu' heq
  by_cases h1 : u ∈ U <;> by_cases h2 : u' ∈ U
  · rw [piecewise_eq_of_mem _ _ _ h1, piecewise_eq_of_mem _ _ _ h2] at heq
    exact congrArg Prod.fst (hΦ (hΩ u h1) (hΩ u' h2) heq)
  · rw [piecewise_eq_of_mem _ _ _ h1, piecewise_eq_of_notMem _ _ _ h2] at heq
    exact absurd heq (hΦF _ (hΩ u h1) u' hu' h2)
  · rw [piecewise_eq_of_notMem _ _ _ h1, piecewise_eq_of_mem _ _ _ h2] at heq
    exact absurd heq.symm (hΦF _ (hΩ u' h2) u hu h1)
  · rw [piecewise_eq_of_notMem _ _ _ h1, piecewise_eq_of_notMem _ _ _ h2] at heq
    exact hF hu hu' heq

/-- **Injectivity near a compact core.** Let `Φ` be continuous on a compact set `Ω`, injective on a
compact set `K`, and injective on `N ∩ Ω` for some neighbourhood `N` of each point of `K`. Then
`Φ` is injective on `U ∩ Ω` for some open `U ⊇ K`. -/
theorem exists_isOpen_injOn_of_locally {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {Φ : X → Y} {Ω K : Set X} (hΩ : IsCompact Ω)
    (hΦ : ContinuousOn Φ Ω) (hK : IsCompact K) (hinj : InjOn Φ K)
    (hloc : ∀ x ∈ K, ∃ N ∈ 𝓝 x, InjOn Φ (N ∩ Ω)) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ InjOn Φ (U ∩ Ω) := by
  choose! N hN hNinj using hloc
  -- open neighbourhoods inside the given ones
  have hN' : ∀ x ∈ K, ∃ O, IsOpen O ∧ x ∈ O ∧ O ⊆ N x := fun x hx => by
    obtain ⟨O, hON, hO, hxO⟩ := mem_nhds_iff.1 (hN x hx)
    exact ⟨O, hO, hxO, hON⟩
  choose! O hO hxO hON using hN'
  -- the pairs with equal images, and the part of them away from the diagonal near `K`
  set P : Set (X × X) := (Ω ×ˢ Ω) ∩ (fun z : X × X => (Φ z.1, Φ z.2)) ⁻¹' {w | w.1 = w.2}
    with hPdef
  have hPc : IsCompact P := by
    refine (hΩ.prod hΩ).of_isClosed_subset ?_ inter_subset_left
    have hc : ContinuousOn (fun z : X × X => (Φ z.1, Φ z.2)) (Ω ×ˢ Ω) :=
      (hΦ.comp continuousOn_fst fun z (hz : z ∈ Ω ×ˢ Ω) => hz.1).prodMk
        (hΦ.comp continuousOn_snd fun z (hz : z ∈ Ω ×ˢ Ω) => hz.2)
    exact hc.preimage_isClosed_of_isClosed (hΩ.prod hΩ).isClosed
      (isClosed_eq continuous_fst continuous_snd)
  set W : Set (X × X) := ⋃ x ∈ K, O x ×ˢ O x with hWdef
  have hW : IsOpen W := isOpen_biUnion fun x hx => (hO x hx).prod (hO x hx)
  set Q := P \ W with hQdef
  have hQ : IsCompact Q := hPc.diff hW
  have hKQ : K ×ˢ K ⊆ Qᶜ := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨⟨⟨haΩ, hbΩ⟩, hab⟩, hnW⟩
    have hab' : a = b := hinj ha hb hab
    subst hab'
    exact hnW (mem_biUnion ha ⟨hxO a ha, hxO a ha⟩)
  obtain ⟨u, v, hu, hv, hKu, hKv, huv⟩ :=
    generalized_tube_lemma hK hK hQ.isClosed.isOpen_compl hKQ
  refine ⟨u ∩ v, hu.inter hv, subset_inter hKu hKv, ?_⟩
  rintro a ⟨⟨hau, hav⟩, haΩ⟩ b ⟨⟨hbu, hbv⟩, hbΩ⟩ hab
  have hP : (a, b) ∈ P := ⟨⟨haΩ, hbΩ⟩, hab⟩
  by_cases hWab : (a, b) ∈ W
  · obtain ⟨x, hx, hax, hbx⟩ := mem_iUnion₂.1 hWab
    exact hNinj x hx ⟨hON x hx hax, haΩ⟩ ⟨hON x hx hbx, hbΩ⟩ hab
  · exact absurd ⟨hP, hWab⟩ (huv ⟨hau, hbv⟩)

/-- **Stability of injectivity.** If `c ‖x - y‖ ≤ ‖f x - f y‖` on `S` and `g` is `L`-Lipschitz on
`S` with `L < c`, then `f + g` satisfies `(c - L) ‖x - y‖ ≤ ‖(f + g) x - (f + g) y‖` on `S`. -/
theorem le_norm_add_sub_add_of_le {E V : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup V] {f g : E → V} {S : Set E} {c L : ℝ}
    (hf : ∀ x ∈ S, ∀ y ∈ S, c * ‖x - y‖ ≤ ‖f x - f y‖)
    (hg : ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ L * ‖x - y‖) :
    ∀ x ∈ S, ∀ y ∈ S, (c - L) * ‖x - y‖ ≤ ‖(f x + g x) - (f y + g y)‖ := by
  intro x hx y hy
  have h1 := hf x hx y hy
  have h2 := hg x hx y hy
  have h3 : ‖f x - f y‖ ≤ ‖(f x + g x) - (f y + g y)‖ + ‖g x - g y‖ := by
    calc ‖f x - f y‖ = ‖((f x + g x) - (f y + g y)) - (g x - g y)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  nlinarith

/-- **Stability of injectivity.** If `c ‖x - y‖ ≤ ‖f x - f y‖` on `S` and `g` is `L`-Lipschitz on
`S` with `L < c`, then `f + g` is injective on `S`. -/
theorem injOn_add_of_le {E V : Type*} [NormedAddCommGroup E] [SeminormedAddCommGroup V]
    {f g : E → V} {S : Set E} {c L : ℝ}
    (hf : ∀ x ∈ S, ∀ y ∈ S, c * ‖x - y‖ ≤ ‖f x - f y‖)
    (hg : ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ L * ‖x - y‖) (hL : L < c) :
    InjOn (fun x => f x + g x) S := by
  intro x hx y hy hxy
  have h := le_norm_add_sub_add_of_le hf hg x hx y hy
  simp only at hxy
  rw [hxy, sub_self, norm_zero] at h
  have h0 : ‖x - y‖ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have := mul_pos (sub_pos.2 hL) hpos
    linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

end TopComb
