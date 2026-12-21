module

public import TopComb.HW.FKTLemma5Bottom
public import TopComb.Unknot.FaceGlue

@[expose] public section

/-!
# Step B of Weber's theorem: the collar ball `J = E ∪ κ (D × [0, η])` (W4)

Weber's ball `J` of Lemma 5 is taken to be the
relative regular neighbourhood `E` of `C₄` together with a thin collar `κ (D × [0, η])` over
the ball `D = Δ * B ⊆ ∂N`. This file shows, for any two-sided collar `κ` of a hypersurface `L`
in `Q ⊆ ℝ^(m+2)` and any PL ball `E` on the outer side that is a product along the half collar:

* `isPLBallE_union_collar`: if `E ∩ L` is a PL `(m+1)`-ball contained in a PL `(m+1)`-ball
  `D ⊆ L`, then `J = E ∪ κ (D × [0, η])` (`0 < η < 1/2`) is a PL `(m+2)`-ball with
  `J ∩ L = D` and `D ⊆ ∂J`. Route: `E` with the collar below level `η` removed is a ball (the
  collar shift `collarShift`), and it meets the slab `κ (D × [0, η])` in the face
  `κ ((E ∩ L) × {η})` (`IsPLBallE.union_of_face`); boundaries in `ℝ^(m+2)` are frontiers.

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Filter Topology

namespace TopComb.HW

theorem IsCompactPolyhedron.isPolyhedron {s : ℕ} {X : Set (Fin s → ℝ)}
    (hX : IsCompactPolyhedron X) : IsPolyhedron X := by
  obtain ⟨S, hSf, hS, rfl⟩ := isCompactPolyhedron_iff_cells.1 hX
  have : Finite S := hSf.to_subtype
  rw [sUnion_eq_iUnion]
  exact isPolyhedron_iUnion_of_isConvexPolyhedron fun C => (hS C.1 C.2).1

section CollarGlue

variable {m : ℕ} {Q L : Set (Fin (m + 2) → ℝ)} {κ : (Fin (m + 2) → ℝ) × ℝ → Fin (m + 2) → ℝ}
  {ρ : (Fin (m + 2) → ℝ) → (Fin (m + 2) → ℝ) × ℝ} {g : (Fin (m + 2) → ℝ) → ℝ}

/-- The collar shift: `κ (y, t) ↦ κ (y, η + (1 - 2η) t)` on the half collar `0 ≤ t ≤ 1/2`, the
identity beyond it. -/
def collarShift (κ : (Fin (m + 2) → ℝ) × ℝ → Fin (m + 2) → ℝ)
    (ρ : (Fin (m + 2) → ℝ) → (Fin (m + 2) → ℝ) × ℝ) (g : (Fin (m + 2) → ℝ) → ℝ) (η : ℝ)
    (x : Fin (m + 2) → ℝ) : Fin (m + 2) → ℝ :=
  if g x - 1 / 2 ≤ 0 then κ ((ρ x).1, η + (1 - 2 * η) * g x) else x

/-- A point of a closed set that is a limit of points outside it is a frontier point. -/
theorem mem_frontier_of_tendsto {X : Set (Fin (m + 2) → ℝ)} (hX : IsClosed X)
    {x : Fin (m + 2) → ℝ} (hx : x ∈ X) {f : ℝ → Fin (m + 2) → ℝ} {l : Filter ℝ} [l.NeBot]
    (hf : Tendsto f l (𝓝 x)) (hout : ∀ᶠ t in l, f t ∉ X) : x ∈ frontier X := by
  rw [frontier, hX.closure_eq]
  refine ⟨hx, fun hint => ?_⟩
  obtain ⟨t, ht1, ht2⟩ := (hout.and (hf.eventually (isOpen_interior.mem_nhds hint))).exists
  exact ht1 (interior_subset ht2)

/-- **The pieces of the collar ball** (`isPLBallE_union_collar`): `E_η = E ∩ {g ≥ η}` is a PL
ball, PL homeomorphic to `E` by the collar shift, as a pair with any `V` that is a product along
the half collar; the slab `P = κ (D × [0, η])` is a PL ball; they meet in the face
`F = κ ((E ∩ L) × η)`, a PL ball in both boundaries; and `J = E ∪ P = E_η ∪ P`. -/
theorem unionCollar_facts (hc : RelRegNbhd.IsTwoSidedCollar Q L κ ρ g)
    {E D : Set (Fin (m + 2) → ℝ)} (hE : IsPLBallE (m + 2) E) (hEQ : E ⊆ Q)
    (hEg : ∀ x ∈ E, 0 ≤ g x) (hEprod : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) (1 / 2), (κ (y, t) ∈ E ↔ y ∈ E))
    (hE' : IsPLBallE (m + 1) (E ∩ L)) (hD : IsPLBallE (m + 1) D) (hDL : D ⊆ L)
    (hED : E ∩ L ⊆ D) {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) {V : Set (Fin (m + 2) → ℝ)}
    (hV : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) (1 / 2), (κ (y, t) ∈ V ↔ y ∈ V)) :
    IsPLBallE (m + 2) (E ∩ {x | η ≤ g x}) ∧
      PairPLHomeomorphic E V (E ∩ {x | η ≤ g x}) V ∧
      IsPLBallE (m + 2) (κ '' (D ×ˢ Icc 0 η)) ∧
      IsPLBallE (m + 1) (κ '' ((E ∩ L) ×ˢ ({η} : Set ℝ))) ∧
      (E ∩ {x | η ≤ g x}) ∩ κ '' (D ×ˢ Icc 0 η) = κ '' ((E ∩ L) ×ˢ ({η} : Set ℝ)) ∧
      κ '' ((E ∩ L) ×ˢ ({η} : Set ℝ)) ⊆ plBoundary (m + 2) (E ∩ {x | η ≤ g x}) ∧
      κ '' ((E ∩ L) ×ˢ ({η} : Set ℝ)) ⊆ plBoundary (m + 2) (κ '' (D ×ˢ Icc 0 η)) ∧
      E ∪ κ '' (D ×ˢ Icc 0 η) = (E ∩ {x | η ≤ g x}) ∪ κ '' (D ×ˢ Icc 0 η) ∧
      IsPLBallE (m + 2) (E ∪ κ '' (D ×ˢ Icc 0 η)) ∧ (E ∪ κ '' (D ×ˢ Icc 0 η)) ∩ L = D ∧
      D ⊆ plBoundary (m + 2) (E ∪ κ '' (D ×ˢ Icc 0 η)) := by
  classical
  have hQg := hc.plg
  have hgc : ContinuousOn g Q := hQg.continuousOn
  have hκc : ContinuousOn κ (L ×ˢ Icc (-1 : ℝ) 1) := hc.plκ.continuousOn
  have hEp := hE.isCompactPolyhedron'
  have hEc : IsClosed E := hEp.isCompact.isClosed
  -- the curve `t ↦ κ (y, t)`
  have hcurve : ∀ y ∈ L, ∀ t₀ ∈ Icc (-1 : ℝ) 1,
      Tendsto (fun t => κ (y, t)) (𝓝[Icc (-1 : ℝ) 1] t₀) (𝓝 (κ (y, t₀))) := by
    intro y hy t₀ ht₀
    have h1 : ContinuousWithinAt (fun t : ℝ => (y, t)) (Icc (-1 : ℝ) 1) t₀ :=
      (continuous_const.prodMk continuous_id).continuousWithinAt
    exact (hκc.continuousWithinAt ⟨hy, ht₀⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h1.tendsto, eventually_nhdsWithin_of_forall fun t ht =>
        ⟨hy, ht⟩⟩)
  have hgκ : ∀ y ∈ L, ∀ t ∈ Icc (-1 : ℝ) 1, g (κ (y, t)) = t := fun y hy t ht => hc.gκ _ ⟨hy, ht⟩
  -- the pieces
  set Eη := E ∩ {x | η ≤ g x} with hEη_def
  set P := κ '' (D ×ˢ Icc 0 η) with hP_def
  set F := κ '' ((E ∩ L) ×ˢ ({η} : Set ℝ)) with hF_def
  have hIη : Icc (0 : ℝ) η ⊆ Icc (-1 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- `E` below level `1/2` is the cylinder over `E ∩ L`
  have hEcyl : ∀ x ∈ E, g x ≤ 1 / 2 → (ρ x).1 ∈ E ∩ L ∧ κ ((ρ x).1, g x) = x := by
    intro x hx hx2
    obtain ⟨hyL, hκ⟩ := hc.decomp (hEQ hx) (by linarith [hEg x hx]) (by linarith)
    refine ⟨⟨(hEprod _ hyL (g x) ⟨hEg x hx, hx2⟩).1 (by rw [hκ]; exact hx), hyL⟩, hκ⟩
  -- the shift
  set Θ := collarShift κ ρ g η with hΘ
  have hΘlow : ∀ x ∈ E, g x ≤ 1 / 2 → Θ x = κ ((ρ x).1, η + (1 - 2 * η) * g x) := by
    intro x _ hx2
    simp only [hΘ, collarShift, show g x - 1 / 2 ≤ 0 by linarith, ↓reduceIte]
  have hΘhigh : ∀ x, 1 / 2 < g x → Θ x = x := by
    intro x hx2
    simp only [hΘ, collarShift, show ¬ g x - 1 / 2 ≤ 0 by linarith, ↓reduceIte]
  have hsh : ∀ t ∈ Icc (0 : ℝ) (1 / 2), η + (1 - 2 * η) * t ∈ Icc η (1 / 2) := by
    intro t ht
    constructor <;> nlinarith [ht.1, ht.2]
  have hΘmem : ∀ x ∈ E, Θ x ∈ Eη ∧ g (Θ x) = if g x ≤ 1 / 2 then η + (1 - 2 * η) * g x
      else g x := by
    intro x hx
    by_cases hx2 : g x ≤ 1 / 2
    · obtain ⟨hyE, -⟩ := hEcyl x hx hx2
      have hs := hsh (g x) ⟨hEg x hx, hx2⟩
      have hs' : η + (1 - 2 * η) * g x ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [hs.1, hη], by linarith [hs.2]⟩
      rw [hΘlow x hx hx2]
      simp only [hx2, ↓reduceIte]
      rw [hgκ _ hyE.2 _ hs']
      exact ⟨⟨(hEprod _ hyE.2 _ ⟨by linarith [hs.1], hs.2⟩).2 hyE.1, by
        show η ≤ g _; rw [hgκ _ hyE.2 _ hs']; exact hs.1⟩, rfl⟩
    · rw [hΘhigh x (not_le.1 hx2)]
      simp only [hx2, ↓reduceIte]
      exact ⟨⟨hx, by show η ≤ g x; linarith [not_le.1 hx2, hη2]⟩, trivial⟩
  have hΘinj : InjOn Θ E := by
    intro x hx x' hx' h
    have hg := (hΘmem x hx).2
    have hg' := (hΘmem x' hx').2
    rw [h] at hg
    rw [hg] at hg'
    have hcases : ∀ z ∈ E, g z ≤ 1 / 2 ↔ g (Θ z) ≤ 1 / 2 := by
      intro z hz
      rw [(hΘmem z hz).2]
      split_ifs with hz2
      · exact ⟨fun _ => (hsh _ ⟨hEg z hz, hz2⟩).2, fun _ => hz2⟩
      · exact ⟨fun h => absurd h hz2, fun h => h⟩
    by_cases hx2 : g x ≤ 1 / 2
    · have hx2' : g x' ≤ 1 / 2 := (hcases x' hx').2 (h ▸ (hcases x hx).1 hx2)
      simp only [hx2, hx2', ↓reduceIte] at hg'
      have hgg : g x = g x' := by
        have h12 : (1 - 2 * η) ≠ 0 := by linarith
        have := hg'.symm
        field_simp at this
        nlinarith [this]
      rw [hΘlow x hx hx2, hΘlow x' hx' hx2'] at h
      have hy := hEcyl x hx hx2
      have hy' := hEcyl x' hx' hx2'
      have hmem := fun z (hz : z ∈ E) (hz2 : g z ≤ 1 / 2) =>
        (⟨(hEcyl z hz hz2).1.2, (show η + (1 - 2 * η) * g z ∈ Icc (-1 : ℝ) 1 from
          ⟨by linarith [(hsh _ ⟨hEg z hz, hz2⟩).1], by linarith [(hsh _ ⟨hEg z hz, hz2⟩).2]⟩)⟩ :
          ((ρ z).1, η + (1 - 2 * η) * g z) ∈ L ×ˢ Icc (-1 : ℝ) 1)
      have := congrArg ρ h
      rw [hc.ρκ _ (hmem x hx hx2), hc.ρκ _ (hmem x' hx' hx2')] at this
      simp only [Prod.mk.injEq] at this
      have h1 : (ρ x).1 = (ρ x').1 := this.1
      rw [← hy.2, ← hy'.2, h1, hgg]
    · have hx2' : ¬ g x' ≤ 1 / 2 := fun h' => hx2 ((hcases x hx).2 (h ▸ (hcases x' hx').1 h'))
      rwa [hΘhigh x (not_le.1 hx2), hΘhigh x' (not_le.1 hx2')] at h
  have hΘim : Θ '' E = Eη := by
    apply Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact (hΘmem x hx).1)
    rintro z ⟨hzE, hzη⟩
    have hzη' : η ≤ g z := hzη
    by_cases hz2 : g z ≤ 1 / 2
    · obtain ⟨hyE, hκz⟩ := hEcyl z hzE hz2
      set t := (g z - η) / (1 - 2 * η) with ht
      have h12 : 0 < 1 - 2 * η := by linarith
      have ht0 : 0 ≤ t := div_nonneg (by linarith) h12.le
      have ht2 : t ≤ 1 / 2 := by rw [ht, div_le_iff₀ h12]; linarith
      have hti : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨κ ((ρ z).1, t), (hEprod _ hyE.2 t ⟨ht0, ht2⟩).2 hyE.1, ?_⟩
      have hx2 : g (κ ((ρ z).1, t)) ≤ 1 / 2 := by rw [hgκ _ hyE.2 t hti]; exact ht2
      rw [hΘlow _ ((hEprod _ hyE.2 t ⟨ht0, ht2⟩).2 hyE.1) hx2, hgκ _ hyE.2 t hti]
      have hρ1 : (ρ (κ ((ρ z).1, t))).1 = (ρ z).1 := by rw [hc.ρκ ((ρ z).1, t) ⟨hyE.2, hti⟩]
      have hmul : (1 - 2 * η) * t = g z - η := by rw [ht]; field_simp
      rw [hρ1, show η + (1 - 2 * η) * t = g z by linarith, hκz]
    · exact ⟨z, hzE, hΘhigh z (not_le.1 hz2)⟩
  -- `Θ` is PL on `E`
  have hEpoly : IsPolyhedron E := IsCompactPolyhedron.isPolyhedron hEp
  have hφ : TauCeti.IsPiecewiseAffineOn (fun x => g x - 1 / 2) E :=
    ((hQg.mono hEQ).sub (TauCeti.isPiecewiseAffineOn_const _ _))
  have hlowpl : TauCeti.IsPiecewiseAffineOn (fun x => κ ((ρ x).1, η + (1 - 2 * η) * g x))
      (E ∩ {x | g x - 1 / 2 ≤ 0}) := by
    have hsub : E ∩ {x | g x - 1 / 2 ≤ 0} ⊆ {x | x ∈ Q ∧ -1 ≤ g x ∧ g x ≤ 1} := fun x hx =>
      ⟨hEQ hx.1, by linarith [hEg x hx.1], by linarith [show g x - 1 / 2 ≤ 0 from hx.2]⟩
    have hin : TauCeti.IsPiecewiseAffineOn (fun x => ((ρ x).1, η + (1 - 2 * η) * g x))
        (E ∩ {x | g x - 1 / 2 ≤ 0}) :=
      ((TauCeti.isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ (Fin (m + 2) → ℝ) ℝ).toContinuousAffineMap univ).comp
          (hc.plρ.mono hsub) (mapsTo_univ _ _)).prodMk ((TauCeti.isPiecewiseAffineOn_const _ _).add
        ((TauCeti.isPiecewiseAffineOn_continuousAffineMap
          ((1 - 2 * η) • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap univ).comp
          (hQg.mono (show E ∩ {x | g x - 1 / 2 ≤ 0} ⊆ Q from fun x hx => hEQ hx.1))
          (mapsTo_univ _ _)))
    refine hc.plκ.comp hin fun x hx => ?_
    have h2 : g x ≤ 1 / 2 := by linarith [show g x - 1 / 2 ≤ 0 from hx.2]
    have hs := hsh (g x) ⟨hEg x hx.1, h2⟩
    exact ⟨(hEcyl x hx.1 h2).1.2, by linarith [hs.1], by linarith [hs.2]⟩
  have hidpl : TauCeti.IsPiecewiseAffineOn (fun x : Fin (m + 2) → ℝ => x)
      (E ∩ {x | 0 ≤ g x - 1 / 2}) :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.id ℝ (Fin (m + 2) → ℝ)).toContinuousAffineMap _
  have hΘpl : TauCeti.IsPiecewiseAffineOn Θ E :=
    TauCeti.IsPiecewiseAffineOn.glue_le hEpoly hφ hlowpl hidpl (fun x hx h0 => by
        have h2 : g x = 1 / 2 := by linarith
        show κ ((ρ x).1, η + (1 - 2 * η) * g x) = x
        rw [show η + (1 - 2 * η) * g x = g x by rw [h2]; ring]
        exact (hc.decomp (hEQ hx) (by linarith) (by linarith)).2)
  have hEηball : IsPLBallE (m + 2) Eη :=
    hE.of_plEquiv (PLEquiv.ofInjOn' hEp hΘpl.isPLOn hΘinj hΘim)
  have hΘV : PairPLHomeomorphic E V Eη V := by
    refine ⟨PLEquiv.ofInjOn' hEp hΘpl.isPLOn hΘinj hΘim, fun x => ?_⟩
    rw [PLEquiv.ofInjOn'_apply]
    by_cases hx2 : g x ≤ 1 / 2
    · obtain ⟨hyE, hκx⟩ := hEcyl x x.2 hx2
      have hs := hsh (g x) ⟨hEg x x.2, hx2⟩
      rw [hΘlow x x.2 hx2, hV _ hyE.2 _ ⟨by linarith [hs.1], hs.2⟩]
      conv_rhs => rw [← hκx]
      rw [hV _ hyE.2 _ ⟨hEg x x.2, hx2⟩]
    · rw [hΘhigh x (not_le.1 hx2)]
  -- the slab `P` and the face `F`
  have hκinj : InjOn κ (L ×ˢ Icc (-1 : ℝ) 1) := fun p hp p' hp' h => by
    rw [← hc.ρκ p hp, ← hc.ρκ p' hp', h]
  obtain ⟨eD, -⟩ := exists_crossChart hD
  obtain ⟨fD, gD, hfD, -, hfDm, hgDm, hgfD, hfgD, -, -⟩ := UKCollar.exists_maps' eD
  have hcol := column_facts (isCell_crossBall (m + 1))
    (by rw [interior_crossBall]; exact ⟨0, by simp [l1Norm_zero]⟩) hη
  have hfst : TauCeti.IsPiecewiseAffineOn (fun q : (Fin (m + 1) → ℝ) × ℝ => q.1)
      (crossBall (m + 1) ×ˢ Icc 0 η) :=
    (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℝ) ℝ).toContinuousAffineMap _).congr
      fun _ _ => rfl
  have hsnd : TauCeti.IsPiecewiseAffineOn (fun q : (Fin (m + 1) → ℝ) × ℝ => q.2)
      (crossBall (m + 1) ×ˢ Icc 0 η) :=
    (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) ℝ).toContinuousAffineMap _).congr
      fun _ _ => rfl
  have hfDpa := hfD.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    (isCompact_crossBall (m + 1))
  have hmapsP : MapsTo (fun q : (Fin (m + 1) → ℝ) × ℝ => (fD q.1, q.2))
      (crossBall (m + 1) ×ˢ Icc 0 η) (L ×ˢ Icc (-1 : ℝ) 1) := fun q hq =>
    ⟨hDL (hfDm hq.1), hIη hq.2⟩
  have hPpl : TauCeti.IsPiecewiseAffineOn (fun q : (Fin (m + 1) → ℝ) × ℝ => κ (fD q.1, q.2))
      (crossBall (m + 1) ×ˢ Icc 0 η) :=
    hc.plκ.comp ((hfDpa.comp hfst fun q hq => hq.1).prodMk hsnd) hmapsP
  have hfDinj : InjOn fD (crossBall (m + 1)) := fun x hx x' hx' h => by
    rw [← hgfD x hx, ← hgfD x' hx', h]
  have hfDim : fD '' crossBall (m + 1) = D := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hfDm hx
    · intro hy
      exact ⟨gD y, hgDm hy, hfgD y hy⟩
  have hPinj : InjOn (fun q : (Fin (m + 1) → ℝ) × ℝ => κ (fD q.1, q.2))
      (crossBall (m + 1) ×ˢ Icc 0 η) := fun q hq q' hq' h => by
    have := hκinj (hmapsP hq) (hmapsP hq') h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (hfDinj hq.1 hq'.1 this.1) this.2
  have hPim : (fun q : (Fin (m + 1) → ℝ) × ℝ => κ (fD q.1, q.2)) ''
      (crossBall (m + 1) ×ˢ Icc 0 η) = P := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨(fD q.1, q.2), ⟨hfDm hq.1, hq.2⟩, rfl⟩
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      rw [← hfDim] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
  have hPball : IsPLBallE (m + 2) P :=
    hcol.1.of_plEquiv (PLEquiv.ofInjOn' (hcol.1.isCompactPolyhedron') hPpl.isPLOn hPinj hPim)
  have hFball : IsPLBallE (m + 1) F := by
    have hE'p := hE'.isCompactPolyhedron'
    have hpl : TauCeti.IsPLOn (fun y => κ (y, η)) (E ∩ L) :=
      (hc.plκ.comp ((TauCeti.isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.id ℝ (Fin (m + 2) → ℝ)).toContinuousAffineMap _).prodMk
        (TauCeti.isPiecewiseAffineOn_const _ _))
        fun y (hy : y ∈ E ∩ L) => ⟨hy.2, hIη ⟨hη.le, le_rfl⟩⟩).isPLOn
    have hinj : InjOn (fun y => κ (y, η)) (E ∩ L) := fun y hy y' hy' h => by
      have := hκinj ⟨hy.2, hIη ⟨hη.le, le_rfl⟩⟩ ⟨hy'.2, hIη ⟨hη.le, le_rfl⟩⟩ h
      exact congrArg Prod.fst this
    have him : (fun y => κ (y, η)) '' (E ∩ L) = F := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨(y, η), ⟨hy, rfl⟩, rfl⟩
      · rintro ⟨⟨y, t⟩, ⟨hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    exact hE'.of_plEquiv (PLEquiv.ofInjOn' hE'p hpl hinj him)
  -- closedness and frontiers
  have hEηc : IsClosed Eη := hEηball.isCompactPolyhedron'.isCompact.isClosed
  have hPc : IsClosed P := hPball.isCompactPolyhedron'.isCompact.isClosed
  have hPg : ∀ z ∈ P, 0 ≤ g z ∧ g z ≤ η := by
    rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    rw [hgκ y (hDL hy) t (hIη ht)]; exact ht
  have hinter : Eη ∩ P = F := by
    ext z
    constructor
    · rintro ⟨⟨hzE, hzη⟩, ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩⟩
      have hgt : g (κ (y, t)) = t := hgκ y (hDL hy) t (hIη ht)
      have htη : t = η := le_antisymm ht.2 (hgt ▸ hzη)
      subst htη
      exact ⟨(y, t), ⟨⟨(hEprod y (hDL hy) t ⟨ht.1, hη2.le⟩).1 hzE, hDL hy⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨y, t⟩, ⟨hy, rfl⟩, rfl⟩
      refine ⟨⟨(hEprod y hy.2 t ⟨hη.le, hη2.le⟩).2 hy.1, ?_⟩,
        ⟨(y, t), ⟨hED hy, ⟨hη.le, le_rfl⟩⟩, rfl⟩⟩
      show t ≤ g _; rw [hgκ y hy.2 t (hIη ⟨hη.le, le_rfl⟩)]
  have hJg : ∀ z ∈ E ∪ P, 0 ≤ g z := by
    rintro z (hz | hz)
    · exact hEg z hz
    · exact (hPg z hz).1
  -- one-sided limits along the collar lines
  have hleft : ∀ y ∈ L, ∀ t ∈ Ioc (-1 : ℝ) 1, ∀ X : Set (Fin (m + 2) → ℝ), IsClosed X →
      κ (y, t) ∈ X → (∀ s ∈ Ioo (-1 : ℝ) t, κ (y, s) ∉ X) → κ (y, t) ∈ frontier X := by
    intro y hy t ht X hX hmem hout
    have : (𝓝[Ioo (-1 : ℝ) t] t).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT ht.1]; infer_instance
    exact mem_frontier_of_tendsto hX hmem ((hcurve y hy t ⟨ht.1.le, ht.2⟩).mono_left
      (nhdsWithin_mono _ fun s (hs : s ∈ Ioo (-1 : ℝ) t) => ⟨hs.1.le, by linarith [hs.2, ht.2]⟩))
      (eventually_nhdsWithin_of_forall hout)
  have hright : ∀ y ∈ L, ∀ t ∈ Ico (-1 : ℝ) 1, ∀ X : Set (Fin (m + 2) → ℝ), IsClosed X →
      κ (y, t) ∈ X → (∀ s ∈ Ioo t 1, κ (y, s) ∉ X) → κ (y, t) ∈ frontier X := by
    intro y hy t ht X hX hmem hout
    have : (𝓝[Ioo t 1] t).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT ht.2]; infer_instance
    exact mem_frontier_of_tendsto hX hmem ((hcurve y hy t ⟨ht.1, ht.2.le⟩).mono_left
      (nhdsWithin_mono _ fun s (hs : s ∈ Ioo t 1) => ⟨by linarith [hs.1, ht.1], hs.2.le⟩))
      (eventually_nhdsWithin_of_forall hout)
  have hFEη : F ⊆ plBoundary (m + 2) Eη := by
    rw [plBoundary_eq_frontier hEηball hEηc]
    rintro _ ⟨⟨y, t⟩, ⟨hy, rfl⟩, rfl⟩
    refine hleft y hy.2 _ ⟨by linarith, by linarith⟩ _ hEηc
      (hinter.ge ⟨(y, _), ⟨hy, rfl⟩, rfl⟩).1 fun s hs hsE => ?_
    have := hsE.2
    simp only [mem_ofPred_eq] at this
    rw [hgκ y hy.2 s ⟨hs.1.le, by linarith [hs.2]⟩] at this
    linarith [hs.2]
  have hFP : F ⊆ plBoundary (m + 2) P := by
    rw [plBoundary_eq_frontier hPball hPc]
    rintro _ ⟨⟨y, t⟩, ⟨hy, rfl⟩, rfl⟩
    refine hright y hy.2 _ ⟨by linarith, by linarith⟩ _ hPc
      (hinter.ge ⟨(y, _), ⟨hy, rfl⟩, rfl⟩).2 fun s hs hsP => ?_
    have := (hPg _ hsP).2
    rw [hgκ y hy.2 s ⟨by linarith [hs.1], hs.2.le⟩] at this
    linarith [hs.1]
  -- the ball
  have hJeq : E ∪ P = Eη ∪ P := by
    apply Subset.antisymm _ (union_subset_union_left _ inter_subset_left)
    rintro x (hx | hx)
    · by_cases hxη : η ≤ g x
      · exact Or.inl ⟨hx, hxη⟩
      · have hx2 : g x ≤ 1 / 2 := by linarith [not_le.1 hxη]
        obtain ⟨hyE, hκx⟩ := hEcyl x hx hx2
        exact Or.inr ⟨((ρ x).1, g x), ⟨hED hyE, hEg x hx, (not_le.1 hxη).le⟩, hκx⟩
    · exact Or.inr hx
  have hJball : IsPLBallE (m + 2) (E ∪ P) := by
    rw [hJeq]; exact (IsPLBallE.union_of_face hEηball hPball hFball hinter hFEη hFP).1
  refine ⟨hEηball, hΘV, hPball, hFball, hinter, hFEη, hFP, hJeq, hJball, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨hy | ⟨⟨y', t⟩, ⟨hy', ht⟩, rfl⟩, hyL⟩
      · exact hED ⟨hy, hyL⟩
      · have h0 := hc.g_eq_zero hyL
        rw [hgκ y' (hDL hy') t (hIη ht)] at h0
        subst h0
        rw [hc.zero y' (hDL hy')]; exact hy'
    · intro hy
      refine ⟨Or.inr ⟨(y, 0), ⟨hy, le_rfl, hη.le⟩, hc.zero y (hDL hy)⟩, hDL hy⟩
  · intro y hy
    have hJc : IsClosed (E ∪ P) := hEc.union hPc
    rw [plBoundary_eq_frontier hJball hJc, ← hc.zero y (hDL hy)]
    refine hleft y (hDL hy) 0 ⟨by norm_num, by norm_num⟩ _ hJc
      (by rw [hc.zero y (hDL hy)]; exact Or.inr ⟨(y, 0), ⟨hy, le_rfl, hη.le⟩,
        hc.zero y (hDL hy)⟩) fun s hs hsJ => ?_
    have := hJg _ hsJ
    rw [hgκ y (hDL hy) s ⟨hs.1.le, by linarith [hs.2]⟩] at this
    linarith [hs.2]

/-- **The collar ball.** Let `κ` be a two-sided collar of `L` in `Q ⊆ ℝ^(m+2)`, `E ⊆ Q` a PL
`(m+2)`-ball on the outer side `g ≥ 0` that is a product along the half collar
(`κ (y, t) ∈ E ↔ y ∈ E` for `y ∈ L`, `0 ≤ t ≤ 1/2`) with `E ∩ L` a PL `(m+1)`-ball, and `D ⊆ L`
a PL `(m+1)`-ball containing `E ∩ L`. Then for `0 < η < 1/2`, `J = E ∪ κ (D × [0, η])` is a PL
`(m+2)`-ball with `J ∩ L = D` and `D ⊆ ∂J`. -/
theorem isPLBallE_union_collar (hc : RelRegNbhd.IsTwoSidedCollar Q L κ ρ g)
    {E D : Set (Fin (m + 2) → ℝ)} (hE : IsPLBallE (m + 2) E) (hEQ : E ⊆ Q)
    (hEg : ∀ x ∈ E, 0 ≤ g x) (hEprod : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) (1 / 2), (κ (y, t) ∈ E ↔ y ∈ E))
    (hE' : IsPLBallE (m + 1) (E ∩ L)) (hD : IsPLBallE (m + 1) D) (hDL : D ⊆ L)
    (hED : E ∩ L ⊆ D) {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) :
    IsPLBallE (m + 2) (E ∪ κ '' (D ×ˢ Icc 0 η)) ∧ (E ∪ κ '' (D ×ˢ Icc 0 η)) ∩ L = D ∧
      D ⊆ plBoundary (m + 2) (E ∪ κ '' (D ×ˢ Icc 0 η)) :=
  (unionCollar_facts hc hE hEQ hEg hEprod hE' hD hDL hED hη hη2 (V := univ)
    fun _ _ _ _ => iff_of_true trivial trivial).2.2.2.2.2.2.2.2

end CollarGlue

end TopComb.HW
