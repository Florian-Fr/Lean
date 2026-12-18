module

public import TopComb.Manifold.Surface.A3Handles
public import TopComb.Manifold.Surface.A3Square

/-!
# Attaching arcs of a `1`-handle on the boundary cycles

Half A3 of the normal form of closed surfaces (track SF of Theorem 1.7(b) of arXiv:2107.09816).
The attaching region of a `1`-handle is a pair of arcs in the free boundary. After making their
four end points vertices (`exists_model_isStart`), an arc on a boundary cycle is, after rotating
and possibly reversing the cycle, the curve of the cycle on `[0, p / n]`, run through by a
strictly monotone parametrization (`Bdry.normalize_arc`). A point of a free edge that is not
among the edges run through by the arc lies on the arc only at its end points
(`Bdry.eq_end_of_curve_eq`).
-/

@[expose] public section

open Set Topology Function Real CategoryTheory Limits

noncomputable section

universe u

namespace TopComb.Surface

namespace PolyComplex

variable {C : PolyComplex}

namespace Bdry

variable (B : C.Bdry)

theorem isStart_iff {v : C.Space} : B.IsStart v ↔ v ∈ B.cyc.flatten.map C.startPt := by
  constructor
  · rintro ⟨L, hL, x, hx, rfl⟩
    exact List.mem_map.2 ⟨x, List.mem_flatten.2 ⟨L, hL, hx⟩, rfl⟩
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    obtain ⟨L, hL, hx⟩ := List.mem_flatten.1 hx
    exact ⟨L, hL, x, hx, rfl⟩

theorem isStart_iff_of_perm {B' : C.Bdry}
    (h : (B.cyc.flatten.map C.startPt).Perm (B'.cyc.flatten.map C.startPt)) {v : C.Space} :
    B.IsStart v ↔ B'.IsStart v := by
  rw [isStart_iff, isStart_iff]; exact h.mem_iff

theorem map_startPt_revL {L : List C.OEdge} (hl : CycChain C.Link L) :
    ((C.revL L).map C.startPt).Perm (L.map C.startPt) := by
  simp only [revL, List.map_map]
  have : (C.startPt ∘ C.revO) = C.endPt := funext C.startPt_revO
  rw [this, List.map_reverse, C.map_endPt hl]
  exact (List.reverse_perm _).trans (List.rotate_perm _ _)

theorem isStart_rotateHead {L : List C.OEdge} {rest : List (List C.OEdge)}
    (hcyc : B.cyc = L :: rest) (r : ℕ) {v : C.Space} :
    (B.rotateHead hcyc r).IsStart v ↔ B.IsStart v := by
  apply isStart_iff_of_perm
  rw [rotateHead_cyc, hcyc]
  simp only [List.flatten_cons, List.map_append]
  refine List.Perm.append_right _ ?_
  rw [List.map_rotate]; exact List.rotate_perm _ _

theorem isStart_revHead {L : List C.OEdge} {rest : List (List C.OEdge)}
    (hcyc : B.cyc = L :: rest) {v : C.Space} :
    (B.revHead hcyc).IsStart v ↔ B.IsStart v := by
  apply isStart_iff_of_perm
  rw [revHead_cyc, hcyc]
  simp only [List.flatten_cons, List.map_append]
  exact List.Perm.append_right _
    (map_startPt_revL (B.link L (by rw [hcyc]; exact List.mem_cons_self)))

theorem isStart_ofPerm {cyc' : List (List C.OEdge)} (h : B.cyc.Perm cyc') {v : C.Space} :
    (B.ofPerm h).IsStart v ↔ B.IsStart v := by
  apply isStart_iff_of_perm
  exact ((h.flatten).map _).symm

/-- **Points of other free edges on an arc of a cycle** are its end points. -/
theorem eq_end_of_curve_eq {L : List C.OEdge} (hL : L ∈ B.cyc) {i q : ℕ}
    (hiq : i + q ≤ L.length) {t : ℝ}
    (ht : t ∈ Icc ((i : ℝ) / L.length) (((i + q : ℕ) : ℝ) / L.length))
    {f : C.ι × ℕ} (hf : C.IsEdge f) (hfree : C.pair f = f) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (h : C.curve L (B.ne_nil L hL) t = C.proj (C.point f τ))
    (hnot : ∀ k (hk : k < L.length), i ≤ k → k < i + q → L[k].1 ≠ f) :
    t = i / L.length ∨ t = ((i + q : ℕ) : ℝ) / L.length := by
  obtain ⟨N, hN, x, hx, hxf⟩ := B.cover f hf hfree
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have h2 := C.curve_eq (B.ne_nil N hN) (B.link N hN) hk (τ := flipParam N[k].2 τ)
    (flipParam_mem hτ) 0
  rw [Int.cast_zero, add_zero] at h2
  have h3 : C.curve L (B.ne_nil L hL) t =
      C.curve N (B.ne_nil N hN) ((k + flipParam N[k].2 τ) / N.length) := by
    rw [h, h2, opt, flipParam_flipParam, hxf]
  obtain ⟨rfl, M, hM⟩ := B.curve_eq_curve hL hN h3
  set n := L.length with hn
  have hn0 : 0 < n := List.length_pos_of_ne_nil (B.ne_nil L hL)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  set σ := flipParam L[k].2 τ with hσ
  have hσ01 := flipParam_mem (b := L[k].2) hτ
  rw [← hσ] at hσ01
  have hT : (n : ℝ) * t = k + σ + n * M := by
    rw [hM]; field_simp
  have ht1 : (i : ℝ) ≤ n * t := by
    have := ht.1; rw [div_le_iff₀ hn'] at this; linarith
  have ht2 : n * t ≤ ((i + q : ℕ) : ℝ) := by
    have := ht.2; rw [le_div_iff₀ hn'] at this; linarith
  have hiqr : ((i + q : ℕ) : ℝ) ≤ n := by exact_mod_cast hiq
  have hkr : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hM1 : (M : ℝ) < 2 := by
    by_contra hc; push Not at hc
    have : (n : ℝ) * 2 ≤ n * M := mul_le_mul_of_nonneg_left hc hn'.le
    linarith [hσ01.1]
  have hM2 : (-2 : ℝ) < M := by
    by_contra hc; push Not at hc
    have : (n : ℝ) * M ≤ n * (-2) := mul_le_mul_of_nonneg_left hc hn'.le
    linarith [hσ01.2]
  have hM1' : M < 2 := by exact_mod_cast hM1
  have hM2' : -2 < M := by exact_mod_cast hM2
  have key : (n : ℝ) * t = i ∨ (n : ℝ) * t = ((i + q : ℕ) : ℝ) := by
    rcases (show M = -1 ∨ M = 0 ∨ M = 1 by omega) with rfl | rfl | rfl
    · left; push_cast at hT; linarith [hσ01.2]
    · simp only [Int.cast_zero, mul_zero, add_zero] at hT
      by_cases hki : k < i
      · left
        have : (k : ℝ) + 1 ≤ i := by exact_mod_cast hki
        linarith [hσ01.2]
      by_cases hkq : k < i + q
      · exact absurd hxf (hnot k hk (by omega) hkq)
      · right
        have : ((i + q : ℕ) : ℝ) ≤ k := by exact_mod_cast (show i + q ≤ k by omega)
        linarith [hσ01.1]
    · right; push_cast at hT ht2 hiqr ⊢; linarith [hσ01.1]
  rcases key with h | h
  · left; rw [eq_div_iff hn'.ne']; linarith
  · right; rw [eq_div_iff hn'.ne']; linarith

/-- **Normalizing an arc on a boundary cycle.** An embedded arc `h` of `[-1, 1]` on the first
cycle, with end points that are vertices, is, after rotating and possibly reversing that cycle,
the curve of the cycle on `[0, p / n]`, by a strictly increasing parametrization. -/
theorem normalize_arc [T2Space C.Space] {L : List C.OEdge} {rest : List (List C.OEdge)}
    (hcyc : B.cyc = L :: rest) {h : ℝ → C.Space} (hh : ContinuousOn h (Icc (-1) 1))
    (hinj : InjOn h (Icc (-1) 1))
    (hsub : h '' Icc (-1) 1 ⊆ range (C.curve L (B.ne_nil L (by rw [hcyc]; exact
      List.mem_cons_self))))
    (hs1 : B.IsStart (h (-1))) (hs2 : B.IsStart (h 1)) :
    ∃ (B' : C.Bdry) (L' : List C.OEdge) (_ : B'.cyc = L' :: rest) (hL' : L' ≠ []) (p : ℕ)
      (lam : ℝ → ℝ), (∀ v, B'.IsStart v ↔ B.IsStart v) ∧ 0 < p ∧ p < L'.length ∧
      ContinuousOn lam (Icc (-1) 1) ∧ StrictMonoOn lam (Icc (-1) 1) ∧ lam (-1) = 0 ∧
      lam 1 = p / L'.length ∧ ∀ y ∈ Icc (-1 : ℝ) 1, h y = C.curve L' hL' (lam y) := by
  have hL : L ∈ B.cyc := by rw [hcyc]; exact List.mem_cons_self
  obtain ⟨t₀, lam, hc, hmono, hmaps, heq⟩ := exists_lift_of_range_subset
    (C.curve_add_one L (B.ne_nil L hL)) (C.continuous_curve _ (B.link L hL)) (B.curve_injOn hL)
    hh hinj hsub
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  -- the increasing case
  have main : ∀ (B₁ : C.Bdry) (L₁ : List C.OEdge) (hcyc₁ : B₁.cyc = L₁ :: rest)
      (hL₁ : L₁ ∈ B₁.cyc) (_ : ∀ v, B₁.IsStart v ↔ B.IsStart v) (lam₁ : ℝ → ℝ) (t₁ : ℝ),
      ContinuousOn lam₁ (Icc (-1) 1) → StrictMonoOn lam₁ (Icc (-1) 1) →
      MapsTo lam₁ (Icc (-1) 1) (Ioo t₁ (t₁ + 1)) →
      (∀ y ∈ Icc (-1 : ℝ) 1, h y = C.curve L₁ (B₁.ne_nil L₁ hL₁) (lam₁ y)) →
      ∃ (B' : C.Bdry) (L' : List C.OEdge) (_ : B'.cyc = L' :: rest) (hL' : L' ≠ []) (p : ℕ)
        (lam : ℝ → ℝ), (∀ v, B'.IsStart v ↔ B.IsStart v) ∧ 0 < p ∧ p < L'.length ∧
        ContinuousOn lam (Icc (-1) 1) ∧ StrictMonoOn lam (Icc (-1) 1) ∧ lam (-1) = 0 ∧
        lam 1 = p / L'.length ∧ ∀ y ∈ Icc (-1 : ℝ) 1, h y = C.curve L' hL' (lam y) := by
    intro B₁ L₁ hcyc₁ hL₁ hst lam₁ t₁ hc₁ hm₁ hmaps₁ heq₁
    have hne := B₁.ne_nil L₁ hL₁
    set n := L₁.length with hn
    have hn0 : 0 < n := List.length_pos_of_ne_nil hne
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    -- the end points are vertices of `L₁`
    have hvert : ∀ y ∈ Icc (-1 : ℝ) 1, B₁.IsStart (h y) →
        ∃ (k : ℕ) (M : ℤ), k < n ∧ lam₁ y = k / n + M := by
      intro y hy hst'
      obtain ⟨N, hN, x, hx, hxs⟩ := hst'
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      rw [B₁.startPt_eq_curve hN hk, heq₁ y hy] at hxs
      obtain ⟨rfl, M, hM⟩ := B₁.curve_eq_curve hL₁ hN hxs.symm
      exact ⟨k, M, hk, hM⟩
    obtain ⟨k, M₀, hk, hk'⟩ := hvert (-1) hm1 ((hst _).2 hs1)
    obtain ⟨k', M₁, -, hk''⟩ := hvert 1 hp1 ((hst _).2 hs2)
    let B₂ := B₁.rotateHead hcyc₁ k
    have hcyc₂ : B₂.cyc = L₁.rotate k :: rest := B₁.rotateHead_cyc hcyc₁ k
    have hne₂ : L₁.rotate k ≠ [] := by simpa using hne
    set z : ℤ := (k' : ℤ) - k + n * (M₁ - M₀) with hz
    have hlam1 : lam₁ 1 - lam₁ (-1) = z / n := by
      rw [hk', hk'', hz]; push_cast; field_simp; ring
    have hpos : 0 < lam₁ 1 - lam₁ (-1) := sub_pos.2 (hm₁ hm1 hp1 (by norm_num))
    have hlt : lam₁ 1 - lam₁ (-1) < 1 := by
      have := hmaps₁ hm1; have := hmaps₁ hp1; simp only [mem_Ioo] at *; linarith
    have hz0 : 0 < z := by
      have : (0 : ℝ) < z := by rw [hlam1] at hpos; exact (div_pos_iff_of_pos_right hn').1 hpos
      exact_mod_cast this
    have hzn : z < n := by
      have : (z : ℝ) < n := by
        rw [hlam1, div_lt_one hn'] at hlt; exact hlt
      exact_mod_cast this
    refine ⟨B₂, L₁.rotate k, hcyc₂, hne₂, z.toNat, fun y => lam₁ y - k / n - M₀,
      fun v => (B₁.isStart_rotateHead hcyc₁ k).trans (hst v), by omega,
      by rw [List.length_rotate]; omega,
      (hc₁.sub continuousOn_const).sub continuousOn_const, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      simp only
      linarith [hm₁ ha hb hab]
    · simp only; rw [hk']; ring
    · simp only
      rw [List.length_rotate]
      have : ((z.toNat : ℕ) : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hz0.le
      rw [this, ← hlam1, hk']; ring
    · intro y hy
      rw [heq₁ y hy, C.curve_rotate hne (B₁.link L₁ hL₁) k hne₂]
      rw [show lam₁ y - k / n - M₀ + k / L₁.length = lam₁ y + ((-M₀ : ℤ) : ℝ) by
        rw [← hn]; push_cast; ring, curve_add_int]
  rcases hmono with hmono | hanti
  · exact main B L hcyc hL (fun _ => Iff.rfl) lam t₀ hc hmono hmaps heq
  · refine main (B.revHead hcyc) (C.revL L) (B.revHead_cyc hcyc)
      (by rw [B.revHead_cyc hcyc]; exact List.mem_cons_self)
      (fun v => B.isStart_revHead hcyc) (fun y => -lam y) (-t₀ - 1) hc.neg
      (fun a ha b hb hab => neg_lt_neg (hanti ha hb hab)) ?_ ?_
    · intro y hy
      have := hmaps hy
      simp only [mem_Ioo] at this ⊢
      constructor <;> linarith [this.1, this.2]
    · intro y hy
      rw [heq y hy]
      have := C.curve_revL (B.ne_nil L hL) (B.link L hL) (-lam y)
      rw [neg_neg] at this
      exact this.symm

end Bdry

end PolyComplex

/-! ### Making the corners vertices -/

variable {X : Type u} [TopologicalSpace X]

theorem exists_model_isStart {B : Set X} (M : Model X B) (xs : List X)
    (hxs : ∀ x ∈ xs, x ∈ B) : ∃ M' : Model X B, ∀ x ∈ xs, M'.bd.IsStart (M'.e x) := by
  induction xs with
  | nil => exact ⟨M, by simp⟩
  | cons x xs ih =>
    obtain ⟨M₁, h₁⟩ := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    have hq : M₁.e x ∈ M₁.C.freeBoundary := by
      rw [← M₁.he]; exact ⟨x, hxs x List.mem_cons_self, rfl⟩
    obtain ⟨C', B', h, hfb, h2, hx, hv⟩ := PolyComplex.exists_isStart M₁.bd M₁.two hq
    refine ⟨⟨C', M₁.e.trans h, ?_, h2, B'⟩, ?_⟩
    · rw [show ⇑(M₁.e.trans h) = h ∘ M₁.e from rfl, image_comp, M₁.he, hfb]
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact hv _ (h₁ y hy)

/-! ### The points `±1` of `∂𝔻 1` and the attaching arcs -/

/-- The point `s = ±1` of `∂𝔻 1`. -/
def bpt (s : ℝ) (hs : |s| = 1) : TopCat.diskBoundary.{u} 1 :=
  (ULift.up ⟨EuclideanSpace.single 0 s, by
    rw [mem_sphere_zero_iff_norm, norm_fin_one]; simpa using hs⟩ :
    ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))

theorem c1_incl_bpt (s : ℝ) (hs : |s| = 1) :
    c1 (TopCat.diskBoundaryInclusion 1 (bpt.{u} s hs)) = s := by
  rw [c1, dvec_incl]; simp [bpt]

theorem eq_bpt (b : TopCat.diskBoundary.{u} 1) :
    b = bpt 1 (by norm_num) ∨ b = bpt (-1) (by norm_num) := by
  have h := (mem_range_incl_one (TopCat.diskBoundaryInclusion 1 b)).1 ⟨b, rfl⟩
  rcases abs_eq zero_le_one |>.1 h with h1 | h1
  · left; apply incl_injective 1; apply c1_injective; rw [h1, c1_incl_bpt]
  · right; apply incl_injective 1; apply c1_injective; rw [h1, c1_incl_bpt]

theorem bpt_ne : bpt.{u} 1 (by norm_num) ≠ bpt (-1) (by norm_num) := by
  intro h
  have := congrArg (fun b => c1 (TopCat.diskBoundaryInclusion 1 b)) h
  simp only [c1_incl_bpt] at this
  norm_num at this

/-- The point of `𝔻 1` with coordinate `y`, clamped to `[-1, 1]`. -/
def dmkc (y : ℝ) : TopCat.disk.{u} 1 :=
  diskOneHomeomorph.symm (projIcc (-1) 1 (by norm_num) y)

theorem continuous_dmkc : Continuous dmkc.{u} :=
  diskOneHomeomorph.symm.continuous.comp continuous_projIcc

theorem c1_dmkc {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : c1 (dmkc.{u} y) = y := by
  rw [dmkc, c1_diskOneHomeomorph_symm, projIcc_of_mem _ hy]

theorem dmkc_c1 (w : TopCat.disk.{u} 1) : dmkc (c1 w) = w :=
  c1_injective (c1_dmkc (c1_mem w))

/-- An attaching arc of a `1`-handle, in a model. -/
def arc {P : PolyComplex} (e : X ≃ₜ P.Space)
    (α : TopCat.of (TopCat.diskBoundary.{u} 1 × TopCat.disk.{u} (2 - 1)) ⟶ TopCat.of X)
    (s : ℝ) (hs : |s| = 1) (y : ℝ) : P.Space :=
  e (α (bpt s hs, dmkc y))

theorem continuous_arc {P : PolyComplex} (e : X ≃ₜ P.Space)
    (α : TopCat.of (TopCat.diskBoundary.{u} 1 × TopCat.disk.{u} (2 - 1)) ⟶ TopCat.of X)
    (s : ℝ) (hs : |s| = 1) : Continuous (arc e α s hs) :=
  e.continuous.comp (α.hom.continuous.comp (continuous_const.prodMk continuous_dmkc))

theorem injOn_arc {P : PolyComplex} (e : X ≃ₜ P.Space)
    (α : TopCat.of (TopCat.diskBoundary.{u} 1 × TopCat.disk.{u} (2 - 1)) ⟶ TopCat.of X)
    (hα : Injective α) (s : ℝ) (hs : |s| = 1) : InjOn (arc e α s hs) (Icc (-1) 1) :=
  fun y hy y' hy' h => by
    have := (Prod.mk.inj (hα (e.injective h))).2
    have h' := congrArg c1 this
    rwa [c1_dmkc hy, c1_dmkc hy'] at h'

end TopComb.Surface
