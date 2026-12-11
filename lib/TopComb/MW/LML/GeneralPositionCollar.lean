module

public import TopComb.MW.LML.Cup
public import TopComb.MW.LML.GeneralPositionSheet
public import TopComb.MW.LinearFrame.Cap.PLTools
public import TopComb.Unknot.BallLocal

@[expose] public section

/-!
# Attaching a straight strip to a raised spanning disk

The cup coordinates parametrise the lid and its vertical wall together. On
the lid use the given disk parametrization. On the wall translate the boundary
in the transverse direction. The same PL formula gives both maps.
-/

noncomputable section

open Set Metric TauCeti

namespace TopComb.MW.LML

open LinearFrame LinearFrame.LML LinearFrame.SwapModel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A straight strip descending from `v` to `u`, including both ends. -/
def descendingStrip (S : Set E) (v u : F) : Set (E × F) :=
  {p | p.1 ∈ S ∧ ∃ t ∈ Icc (0 : ℝ) 1, p.2 = v + t • (u - v)}

/-- Attaching the strip moves the PL boundary of the ball to the new level.
The only intersection required of the original ball is its prescribed rim. -/
theorem attach_straightStrip {n : ℕ} {B : Set (E × F)} {S : Set E} {v u : F}
    (hB : IsPLBallE n B) (hbd : plBoundary n B = S ×ˢ {v})
    (htrace : B ∩ descendingStrip S v u = S ×ˢ {v}) (hne : u ≠ v) :
    IsPLBallE n (B ∪ descendingStrip S v u) ∧ plBoundary n (B ∪ descendingStrip S v u) = S ×ˢ {u} := by
  classical
  let e := (plEquivCubeBall n).symm.trans hB.some
  obtain ⟨f, fi, hf, _, hfB, hfi, hif, hff, hfe, _⟩ := UKCollar.exists_maps' e
  have hfinj : InjOn f (Cube n) := fun x hx y hy he => by rw [← hif x hx, he, hif y hy]
  have hfbd (x) (hx : x ∈ Cube n) : f x ∈ S ×ˢ {v} ↔ x ∈ CubeBd n := by
    rw [← hbd, hfe x hx, e.image_plBoundary (isPLBall_closedBall n) ⟨x, hx⟩, plBoundary_closedBall]
  let K := cupSet (d := n) 2 1 (3 / 2)
  let t (s : ℝ) := (2 - s) * (2 / 3)
  let g (p : (Fin n → ℝ) × ℝ) := f p.1 + t p.2 • ((0 : E), u - v)
  have ht : Function.Injective t := fun x y h => by dsimp [t] at h; linarith
  have hts : Function.Injective (fun s : ℝ => v + t s • (u - v)) :=
    fun _ _ h => ht (smul_left_injective ℝ (sub_ne_zero.2 hne) (add_left_cancel h))
  have ht2 : t 2 = 0 := by norm_num [t]
  have htR : t (1 / 2) = 1 := by norm_num [t]
  have hcap (x : Fin n → ℝ) : g (x, 2) = f x := by simp [g, ht2]
  have hside (x) (hx : x ∈ CubeBd n) (s : ℝ) : g (x, s) = ((f x).1, v + t s • (u - v)) := by
    obtain ⟨_, hv⟩ := (hfbd x (sphere_subset_closedBall hx)).2 hx
    apply Prod.ext
    · change (f x).1 + t s • (0 : E) = _
      simp
    · change (f x).2 + t s • (u - v) = v + t s • (u - v)
      rw [mem_singleton_iff.1 hv]
  have hKx : MapsTo Prod.fst K (Cube n) := by
    rintro ⟨x, s⟩ (h | h)
    · exact mem_closedBall_zero_iff.2 h.1
    · exact mem_closedBall_zero_iff.2 h.1.le
  have hwall {x : Fin n → ℝ} {s : ℝ} (hp : (x, s) ∈ K) (hs : s ≠ 2) :
      x ∈ CubeBd n ∧ t s ∈ Icc (0 : ℝ) 1 := by
    rcases hp with h | ⟨hx, c, hc, he⟩
    · exact (hs h.2).elim
    · refine ⟨mem_sphere_zero_iff_norm.2 hx, ?_⟩
      change s = 2 - 1 * c at he
      constructor <;> dsimp [t] <;> linarith [hc.1, hc.2]
  have hsideS {x : Fin n → ℝ} {s : ℝ} (hp : (x, s) ∈ K) (hs : s ≠ 2) :
      g (x, s) ∈ descendingStrip S v u := by
    obtain ⟨hx, hts'⟩ := hwall hp hs
    rw [hside x hx s]
    exact ⟨((hfbd x (sphere_subset_closedBall hx)).2 hx).1, t s, hts', rfl⟩
  have hback {x : Fin n → ℝ} {s : ℝ} (hp : (x, s) ∈ K) (hgB : g (x, s) ∈ B) : s = 2 := by
    by_contra hs
    have h : g (x, s) ∈ S ×ˢ {v} := htrace ▸ (show g (x, s) ∈ B ∩ descendingStrip S v u from ⟨hgB, hsideS hp hs⟩)
    rw [hside x (hwall hp hs).1 s] at h
    apply hs
    apply hts
    change v + t s • (u-v) = v + t 2 • (u-v)
    rw [ht2, zero_smul, add_zero]
    exact mem_singleton_iff.1 h.2
  have hginj : InjOn g K := by
    rintro ⟨x, s⟩ hp ⟨y, r⟩ hq he
    by_cases hs : s = 2
    · subst s
      have hr := hback hq (he ▸ (hcap x).symm ▸ hfB (hKx hp))
      subst r
      exact Prod.ext (hfinj (hKx hp) (hKx hq) (by rwa [hcap, hcap] at he)) rfl
    · have hr : r ≠ 2 := by
        rintro rfl
        exact hs (hback hp (he.symm ▸ (hcap y).symm ▸ hfB (hKx hq)))
      have hx := (hwall hp hs).1
      have hy := (hwall hq hr).1
      have hfx := (hfbd x (hKx hp)).2 hx
      have hfy := (hfbd y (hKx hq)).2 hy
      rw [hside x hx s, hside y hy r] at he
      have hfst := (Prod.mk.inj he).1
      exact Prod.ext (hfinj (hKx hp) (hKx hq) (Prod.ext hfst
        ((mem_singleton_iff.1 hfx.2).trans (mem_singleton_iff.1 hfy.2).symm))) (hts (congrArg Prod.snd he))
  have hgPL : TauCeti.IsPLOn g K := by
    have hfs := hf.comp (Cap.isPLOn_clm (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ) K) hKx
    have hts' := Cap.isPLOn_smul_const (Cap.isPLOn_sub (Cap.isPLOn_const (2 : ℝ) K)
      (Cap.isPLOn_clm (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ) K)) ((2 / 3 : ℝ) • ((0 : E), u - v))
    exact (Cap.isPLOn_add hfs hts').congr fun p _ => by simp [g, t, smul_smul]
  have hgi : g '' K = B ∪ descendingStrip S v u := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x, s⟩, hp, rfl⟩
      by_cases hs : s = 2
      · subst s; exact Or.inl ((hcap x).symm ▸ hfB (hKx hp))
      · exact Or.inr (hsideS hp hs)
    · rintro p (hp | ⟨hp, r, hr, he⟩)
      · exact ⟨(fi p, 2), Or.inl ⟨mem_closedBall_zero_iff.1 (hfi hp), rfl⟩, (hcap _).trans (hff p hp)⟩
      · have hb : (p.1, v) ∈ B := plBoundary_subset _ _ (hbd.symm ▸ (show (p.1, v) ∈ S ×ˢ {v} from ⟨hp, rfl⟩))
        let x := fi (p.1, v)
        have hfx : f x = (p.1, v) := hff _ hb
        have hx : x ∈ CubeBd n := (hfbd x (hfi hb)).1 (hfx.symm ▸ (show (p.1, v) ∈ S ×ˢ {v} from ⟨hp, rfl⟩))
        let s := 2 - 1 * (3 / 2 * r)
        refine ⟨(x, s), Or.inr ⟨mem_sphere_zero_iff_norm.1 hx, 3 / 2 * r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, rfl⟩, ?_⟩
        rw [hside x hx s, hfx]
        exact Prod.ext rfl (by change v + t s • (u-v) = p.2; rw [show t s = r by dsimp [s, t]; ring, ← he])
  have hcup : MapsTo cupDisk (Cube n) K := image_subset_iff.1 (le_of_eq image_cupDisk)
  let φ := PLEquiv.ofInjOn' (isCell_closedBall n).isCompactPolyhedron
    (hgPL.comp (isPLOn_cupDisk.mono (subset_univ _)) hcup) (hginj.comp cupDisk_inj hcup)
    (show (g ∘ cupDisk) '' Cube n = B ∪ descendingStrip S v u by rw [image_comp, image_cupDisk]; exact hgi)
  refine ⟨(isPLBall_closedBall n).of_plEquiv φ, ?_⟩
  rw [φ.plBoundary_target (isPLBall_closedBall n), plBoundary_closedBall]
  have hrim (x) (hx : x ∈ CubeBd n) : g (cupDisk x) = ((f x).1, u) := by
    rw [cupDisk_apply_rim hx, hside x hx (1 / 2), htR, one_smul, add_sub_cancel]
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [φ, PLEquiv.ofInjOn'_apply, Function.comp_apply]
    rw [hrim x hx]
    exact ⟨((hfbd x x.2).2 hx).1, rfl⟩
  · rintro ⟨hp, hpu⟩
    have hb : (p.1, v) ∈ B := plBoundary_subset _ _ (hbd.symm ▸ (show (p.1, v) ∈ S ×ˢ {v} from ⟨hp, rfl⟩))
    let x := fi (p.1, v)
    have hfx : f x = (p.1, v) := hff _ hb
    have hx := (hfbd x (hfi hb)).1 (hfx.symm ▸ (show (p.1, v) ∈ S ×ˢ {v} from ⟨hp, rfl⟩))
    refine ⟨⟨x, hfi hb⟩, hx, ?_⟩
    simp only [φ, PLEquiv.ofInjOn'_apply, Function.comp_apply]
    rw [hrim x hx, hfx]
    exact Prod.ext rfl (mem_singleton_iff.1 hpu)

end TopComb.MW.LML
